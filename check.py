"""Cold project build, declaration audit, and one kernel replay per module."""
import hashlib, json, os, re, subprocess, sys, tomllib
from pathlib import Path
root=Path(__file__).resolve().parent
project=root/'Lean'
tests=root/'tests'
objects=project/'.lake/build/lib/lean'
packages=Path(os.environ.get('P73_PACKAGES',project/'.lake/packages')).resolve()
reports=root/'results'
def check(ok,reason):
    if not ok: raise ValueError(reason)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def inputs():
    return {x.name:digest(x) for x in project.iterdir() if x.is_file()}
def run(*args,cwd=project):
    p=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(' '.join(map(str,args)), 'exit',p.returncode,flush=True)
    if p.returncode: print(p.stdout);p.check_returncode()
    return p.stdout
def audit(data):
    check(data==(tests/'expected.txt').read_bytes(),'full type, order, body or axiom mismatch')
    rows=re.findall(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",data.decode(),re.M)
    check(len(rows)==len(set(x for x,_ in rows))==203,'audit count')
    for name,axs in rows:
        check({x.strip() for x in axs.split(',') if x.strip()} <= {'Classical.choice','Quot.sound','propext'},name)
    return dict(rows)
def main():
    os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0')
    for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT']:os.environ.pop(k,None)
    initial=inputs()
    check(not objects.exists(),'use a clean checkout')
    reports.mkdir()
    objects.mkdir(parents=True)
    version=run('lean','--version')
    print(version,run('lake','--version'),run('git','--version'),sys.version)
    check('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'Lean revision')
    paths=[objects]
    for p in json.loads((project/'lake-manifest.json').read_text())['packages']:
        d=packages/p['name']
        check(p['type']=='git' and run('git','rev-parse','HEAD',cwd=d).strip()==p['rev'],p['name'])
        check(not run('git','status','--porcelain','--untracked-files=all',cwd=d),p['name']+' dirty')
        print(p['name'],p['rev'])
        lib=d/'.lake/build/lib/lean'
        if lib.is_dir():paths.append(lib)
    os.environ['LEAN_PATH']=os.pathsep.join(map(str,paths))
    mods={p.stem:p.read_text() for p in project.glob('*.lean')}
    order=[]
    def visit(m):
        if m in order:return
        for child in re.findall(r'^import (\w+)$',mods[m],re.M):
            if child in mods:visit(child)
        order.append(m)
    visit('Contract')
    check(set(order)==set(mods)==set(tomllib.loads((project/'lakefile.toml').read_text())['lean_lib'][0]['roots']),'closure')
    for m in order:
        check(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|extern|implemented_by|native_decide)\b',mods[m]),m)
        check(not run('lean','-j1','-DwarningAsError=true','-o','.lake/build/lib/lean/'+m+'.olean',m+'.lean'),m)
    for name in ['Targets','Regression','Audit']:
        out=run('lean','-j1','-DwarningAsError=true','../tests/'+name+'.lean')
        if name=='Audit':
            (reports/'audit.log').write_text(out)
            print('complete declarations',len(audit(out.encode())))
        else:check(not out,name)
    with (reports/'kernel.log').open('x') as f:
        for m in order:
            out=run('leanchecker','--verbose',m)
            check(out.strip()=='replaying '+m,m)
            f.write(out)
    for name in ['first','verify']:
        out=run(sys.executable,'-IB',name+'.py',cwd=tests)
        check(out==(tests/(name+'.log')).read_text(),name)
    check(inputs()==initial,'source drift')
    print('PASS',len(order),'modules, 203 declarations and both exact cross-checks')
if __name__=='__main__':main()

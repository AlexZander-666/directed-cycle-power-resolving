# Counting fault-tolerant resolving sets in directed cycle powers

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo, luoxj@ecust.edu.cn.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean contracts](Lean/Contract.lean) · [Type and axiom reference](tests/expected.txt)

For integers t ≥ 2 and s ≥ 1 take n = ts + 1 labelled vertices. From each vertex move forward by any of 1 through s. After at most f landmark failures every two distinct vertices must have distinct distances from some surviving landmark. Failed landmarks remain in the graph. If f exceeds t the family is empty. Otherwise the minimum is ⌈n(f+1)/(t+1)⌉. The paper counts all sets by size, including distinct rotations of periodic words.

## Reproduce an example

Run from the repository root with Python 3.11 or later.

```sh
python3 -IB tests/solve.py 3 3 1
```

The first two inputs are decimal, the last binary. The three lines give binary coefficients in increasing degree, the minimum (or NONE), and the number of minimizers.

```text
0 0 0 0 0 10 1000110 1011010 101101 1010 1
101
10
```

For fixed t the row algorithm is polynomial in n and the bit length of f. Its state count grows exponentially in t. The bit bound uses standard encodings of t and s. Reading extra input characters costs extra time and the Python interface buffers input.

## Verify the proofs

Use a clean checkout with Git, Python 3.11+ and Lean 4.33.1 on PATH, including lake and leanchecker. The proof dependencies must be available at the exact Git revisions in [the manifest](Lean/lake-manifest.json), with compiled libraries and clean worktrees. Set P73_PACKAGES to their common packages directory if outside Lean/.lake/packages. For an existing cache on Linux run

```sh
export P73_PACKAGES=/absolute/path/to/.lake/packages
python3 -IBu check.py
```

The script requires an empty project output location and no existing results directory. Each run builds the project from source in dependency order, compares the complete audit transcript to the stored reference, checks each module with leanchecker, runs 16 solver guards and compares two independent finite tests with their recorded output. It writes results/audit.log and results/kernel.log. Use a fresh checkout to repeat. The external library cache is trusted. The exact transcript is pinned to the stated toolchain.

| Question | Lean declaration or file |
| --- | --- |
| Walks, distance, endpoints and a common edge | [P73Graph](Lean/P73Graph.lean), P73.geometry |
| All failure sets and labelled windows | [P73Window](Lean/P73Window.lean), P73.good_iff_windows |
| Trace, sizes, empty family and equality count | [P73.solution](Lean/P73.lean) |
| Full windows and saturation | P73.boundaries in [Contract](Lean/Contract.lean) |
| Binary solver output | [P73.run_correct](Lean/P73Run.lean) |
| Layer payload and output charges | [P73.tableColumns_le](Lean/P73Schedule.lean) |

The payload model counts table reads, writes, diagonal reductions, binary scanning and output. The row scheduling argument is in the paper. Python execution and hardware costs are outside the Lean claim. The allowed axioms are propext, Classical.choice and Quot.sound.

## Attribution and rights

Bowen Zuo provided the ideas, decisions and methods. AI assisted with tasks including writing code. Xiaojuan Luo oversaw the research direction. The paper describes related work and parameter overlaps.

Original code and tests are licensed under [Apache-2.0](LICENSE). The authors retain rights to the paper and its TeX source. No third-party dependency sources or binaries are bundled.

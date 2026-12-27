# Counting fault-tolerant resolving sets in directed cycle powers

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology. Version 1.0.0.

On a directed cycle of order n = ts + 1 with forward steps 1 through s, t ≥ 2 and s ≥ 1, we count all labelled sets that resolve every pair after at most f landmark failures. The minimum is ⌈n(f+1)/(t+1)⌉ when f ≤ t. For larger budgets no set qualifies. The paper proves a cyclic window criterion and a trace formula, including short periods and full windows.

[Paper](https://github.com/AlexZander-666/directed-cycle-power-resolving/blob/8a11c4ca367d9ac806b66664ed177ebdaabb05d7/paper/main.pdf) · [LaTeX](https://github.com/AlexZander-666/directed-cycle-power-resolving/blob/8a11c4ca367d9ac806b66664ed177ebdaabb05d7/paper/main.tex)

[Lean statements](https://github.com/AlexZander-666/directed-cycle-power-resolving/blob/27968d0e8189df51c264c6f2b93d1e52db33378a/Lean/Contract.lean) · [Build record](https://github.com/AlexZander-666/directed-cycle-power-resolving/blob/8a11c4ca367d9ac806b66664ed177ebdaabb05d7/evidence/run.json) · [Kernel replay](https://github.com/AlexZander-666/directed-cycle-power-resolving/blob/8a11c4ca367d9ac806b66664ed177ebdaabb05d7/evidence/kernel.log)

P73.geometry gives the common edge and window equivalence. P73.solution gives the enumeration and attainable sizes. P73.boundaries supplies the limiting formulas. P73.run_correct verifies the binary solver. P73.tableColumns_le bounds table payload charges. The bit scheduling argument is in the paper.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with tasks including writing code. Xiaojuan Luo oversaw the research direction.

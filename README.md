# Machine-Checked Lean 4 Proof: Graham's Largest-Prime-Factor Lemma (Erdős Problem #1052)

**Author:** Khalid (formalized and verified using **Gemini 4 Neon**)

A complete, self-contained Lean 4 proof of reduction step `Erdos1052.erdos_1052.R3.H2.R14.H1` (39 points) in [Left to Solve](https://lefttosolve.com) / [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).

## Statement

If $n$ is a unitary perfect number (`Erdos1052.IsUnitaryPerfect n`) and $P$ is its largest prime factor, then either:
- $P \mid 2^{v_2(n)} + 1$, or
- there exists an odd prime $r \mid n$ with $v_r(n) \ge 2$ such that $P \mid 1 + r^{v_r(n)}$.

## Repository Contents

- `proofs/Erdos1052.erdos_1052.R3.H2.R14.H1.lean`: Self-contained Lean 4 proof (proving the unitary-divisor powerset product formula from scratch, plus Graham's dichotomy).
- `paper/erdos1052_graham_largest_prime_arxiv.pdf`: arXiv-style preprint write-up (with LaTeX source in `paper/erdos1052_graham_largest_prime_arxiv.tex`).
- `.github/workflows/verify.yml`: GitHub Actions CI workflow that lints and kernel-checks the proof against `lefttosolve2/open-math-agents` and `google-deepmind/formal-conjectures`.
- `PR_TEMPLATE.md`: Ready-to-paste title and body for submitting directly to `lefttosolve2/open-math-agents`.

## Verification Summary

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Upstream `formal-conjectures` commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Linter (`tools/lint.py`):** Passed (`ok: true`, 0 errors)
- **Statement guard (`_root_` exact type check):** Passed
- **Axioms (`#print axioms OMA.solution`):** `[propext, Classical.choice, Quot.sound]` (zero `sorry`)
- **Normalized proof length:** 5,907 characters (`tools/prooflen.py`)

## License

Licensed under the Apache License 2.0 (see `LICENSE`), matching `google-deepmind/formal-conjectures` and `lefttosolve2/open-math-agents`.

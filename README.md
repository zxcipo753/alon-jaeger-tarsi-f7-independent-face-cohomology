# Independent-face cohomology and the Alon–Jaeger–Tarsi conjecture over F₇

**Peiwei Wu and Qian Peng** · Version 1.1.0 · December 19, 2026 · [Concept DOI](https://doi.org/10.5281/zenodo.25404076)  
Correspondence: [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint](main.pdf) · [LaTeX source](main.tex) · [Verification script](verify.py) · [Lean 4 formalization](lean/) · [Audit logs](audit/)

## Results

**Theorem 1.** For every prime $p\ge 7$, let $V$ be a finite-dimensional
$\mathbb F_p$-space and $E$ a multiset of nonzero forms in $V$. If every
subspace $W$ contains at most $2\dim W$ labels, counted with multiplicity,
then their product is nonzero in $\operatorname{Sym}(V)/(v^p:v\in V)$.

**Corollary 1.** For every $n\ge 1$, every invertible $n\times n$ matrix
$M$ over such a field, and arbitrary offsets $a,b$, some $x$ makes both
$x+a$ and $Mx+b$ nowhere zero. This includes $\mathbb F_7$ in all dimensions.

**Theorem 2.** Over $\mathbb F_5$, either condition suffices for the same
product nonvanishing and hence for affine avoidance:

- **Density:** $3f_E(W)<5\dim W+4$ for every nonzero $W$, where $f_E(W)$ counts the labels in $W$.
- **Projection:** Each direction has weight at most four and $F_E(W)\le 2\dim W+2$ for every $W$.

The unrestricted conjecture over $\mathbb F_5$ remains open.

## Lean 4 formalization (`lean/`, `AJTF7Lean`)

The complete proofs of **Theorems 1 and 2, Corollary 1 (including both affine and classical $\mathbb{F}_7$ statements in all dimensions), Lemma A, Lemma B (including exact label-generation $U = \langle E \cap U \rangle$), and an equivalent scaled form of Lemma C** are unconditionally formalized end-to-end in Lean 4.35.0 + Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`) across **11 `.lean` files (15,656 lines)** with **zero `sorry`, zero custom axioms, zero `native_decide`, zero `unsafe`, and zero unproved external hypotheses**.

`lean/AJTF7Lean/SpecGate.lean` checks 9 raw-Mathlib definitional unfolding gates and 10 explicit raw-Mathlib type gates (zero project vocabulary in expected types), and `lean/AJTF7Lean/Audit.lean` confirms across all 37 audited declarations that only `[propext, Classical.choice, Quot.sound]` are used.

| Check | Command / Tool | Result | Log |
|---|---|---|---|
| Cold strict build | `lake --wfail build AJTF7Lean AJTF7Lean.Audit` | `EXIT 0` (2,067 jobs, 0 errors, 0 warnings) | [`audit/k1_lake_build.log`](audit/k1_lake_build.log) |
| Standard Lean replay | `leanchecker --verbose --from-export ajtf7.export` | `EXIT 0` (`9m52s`) | [`audit/k2_leanchecker.log`](audit/k2_leanchecker.log) |
| Paranoid Lean replay | `leanchecker-paranoid --verbose --from-export ajtf7.export` | `EXIT 0` (`13m00s`) | [`audit/k3_leanchecker_paranoid.log`](audit/k3_leanchecker_paranoid.log) |
| Independent Rust replay | `nanoda_bin nanoda_config.json` | `EXIT 0` (`39s`, 26,088 declarations from 573 roots, 0 errors, strictly `[propext, Quot.sound, Classical.choice]`) | [`audit/k4_nanoda.log`](audit/k4_nanoda.log) |

The compressed proof export (`ajtf7_export.ndjson.gz`, 34 MiB, SHA-256 `bc9dc161615eed4d37555c267d20b25297c974ba445d533d442849124c71fca5`; raw export SHA-256 `4851450c137a2199ea6cfa1c24221984d71d5a7233b5fb0ec68abafc60e49815`) is attached to the GitHub `v1.1.0` Release. All file digests are anchored in [`audit/verification_manifest.txt`](audit/verification_manifest.txt).

## Reproduce locally

Use Python 3.8+ (standard library only), Tectonic, and Lean 4.35.0:

```sh
python3 -B verify.py
tectonic main.tex
cd lean && lake --wfail build AJTF7Lean AJTF7Lean.Audit
```

## Citation

See [CITATION.cff](CITATION.cff) for the preferred citation and [.zenodo.json](.zenodo.json) for preprint metadata.

# Independent-face cohomology and the Alon–Jaeger–Tarsi conjecture over F₇

**Peiwei Wu and Qian Peng** · December 19, 2026 · v1.0.0  
Correspondence: [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Preprint](main.pdf) · [LaTeX source](main.tex) · [Verification script](verify.py) · [Repository](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology)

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

A direction's weight is its original multiplicity. To compute $F_E(W)$,
start with $|E|$ and subtract the largest original weight in each distinct
nonzero direction modulo $W$. The unrestricted conjecture over $\mathbb F_5$
remains open.

## Reproduce locally

Use Python 3.8 or newer (standard library only) and Tectonic. From the
repository root, run:

```sh
python3 -B verify.py
tectonic main.tex
```

For an offline build with the TeX resources already cached, use
`tectonic main.tex --only-cached`. The bibliography is embedded in `main.tex`.
The script needs no input files and ends with `All finite checks passed.`
on success. These are finite consistency checks, not a formal verification
of the proofs in arbitrary dimension.

| Computation | Over F₅ | Over F₇ |
| --- | ---: | ---: |
| Rank-two lists with direction weights 0, 1 or 2 | 729 | 6,561 |
| Inclusion-minimal vanishing lists among them | 31 | 57 |
| Roots requiring a positive diagonal index in the specified rank-three example | 5 | 7 |
| Unordered normalized rank-three bases tested against the coordinate basis | 3,875 | 26,068 |

The script checks compositions of consecutive differentials, 414 pivot
implications across both fields, and the multiplicity inequalities. It also
runs auxiliary finite tests over F₅ for simultaneous divisibility, paired
coordinate restrictions with fixed-seed extra rows, and deletion profiles.
The minimal vanishing examples test Lemma B; they are not counterexamples
to the matrix assertion.

## Citation

See [CITATION.cff](CITATION.cff) for the preferred citation and
[.zenodo.json](.zenodo.json) for the preprint metadata.

# Independent-face cohomology and the Alon–Jaeger–Tarsi conjecture over F₇

**Peiwei Wu and Qian Peng**  
December 19, 2026; expanded December 25, 2026  
[Correspondence with Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · [December 19 archive and formalization](https://doi.org/10.5281/zenodo.25417824)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [License](LICENSE)

## Results

For a list $E$ of nonzero forms in $V$, write $f_E(W)$ for the number of labels in $W$, including repetitions, and $P_E$ for their product. Over a field of order $Q$ the algebra is $\operatorname{Sym}(V)/(v^Q:v\in V)$. A list is $2$-sparse if $f_E(W)\le 2\dim W$ for every subspace.

**Theorem 1 and Corollary 1.** Over every prime field with $p\ge 7$, a $2$-sparse product is nonzero. In particular for every invertible matrix $M$ and any offsets $a,b$, there is an $x$ such that both $x+a$ and $Mx+b$ are nowhere zero.

**Theorem 2.** Over $\mathbb F_5$, either $3f_E(W)<5\dim W+4$ on every nonzero subspace, or the projection bound $F_E(W)\le 2\dim W+2$ on all subspaces with each direction of weight at most four, suffices for nonvanishing and affine avoidance. The unrestricted five-element matrix problem is outside the conclusion.

**Theorem 3.** For each nonzero $W$ put $r=\dim W$. The following bounds apply simultaneously to all such $W$.

| Prime field | Integer degree | Bound |
|---|---|---|
| $p\ge7$ | $0\le d\le p-4$ | $f_E(W)+d\le2r+p-3$ |
| $p=5$ | $0\le d\le2$ | $3(f_E(W)+d)\le 5r+8$ |

Multiplication by $P_E$ has a kernel through degree $d$ exactly when $p+1-d$ distinct directions occur in a plane. Evaluation of polynomials of total degree at most $d$ on the set avoiding prescribed values fails to be injective exactly when such a configuration occurs with a common point of its forbidden hyperplanes. At $d=0$ this describes failure of affine avoidance.

**Theorems 4 and 5.** For $2$-sparse lists over $\mathbb F_p$ with $p\ge7$, the first possible kernel is in degree $p-3$. A basis is indexed by the sets of four directions in a plane and the copies, up to rescaling, of $x,y,z,x-y,x-z,y-z$ with $x,y,z$ independent. The corresponding translated polynomials for concurrent copies form a basis of the polynomials of degree at most $p-3$ vanishing on the affine avoidance set.

**Corollary 2.** Theorems 3–5 extend to fields of order $Q\ge7$ with $p$ replaced by $Q$. For even $Q$ at $d=Q-4$, Theorem 3 also allows the seven nonzero binary combinations of three independent forms, with concurrency required for the evaluation obstruction.

## Scope of verification

The [Lean 4 sources](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/tree/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/lean) cover the full original statements of **Theorems 1 and 2 and Corollary 1**. This includes every prime and dimension in the stated ranges, both five-element criteria, and separate affine and homogeneous results over the seven-element field. There are no additional mathematical hypotheses. The formalization also proves Lemmas A and B, including generation of the subspace by its labels, and the inequality in Lemma C in scaled form. In the latter, take the dimension penalty to be zero and use twice the direction price.

**The added results have paper proofs.** These include the multiplier extension, the merger equality analysis, Lemmas D–F, Proposition 1, Theorems 3–5 and Corollary 2. The archive covers the original proofs of the original results. It does not certify these additions or the reorganized proof via Lemma D.

The [specification checks](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/blob/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/lean/AJTF7Lean/SpecGate.lean) and [archived build and replay logs](https://github.com/zxcipo753/alon-jaeger-tarsi-f7-independent-face-cohomology/tree/3fdc5c9445b754c335da6ae91cc9be8dd455ae05/audit) accompany Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The reported axiom dependencies for the audited declarations are contained in `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

The manuscript is self-contained. From this directory run the following commands with Tectonic and Python 3.8 or later. The script uses only the standard library.

~~~sh
tectonic main.tex
python3 -I -B verify.py
~~~

The finite checks are independent of the proofs. They include the following families.

- Face differentials and 414 pivot implications, the two-dimensional root tests over the fields of orders five and seven, and examples requiring a positive diagonal index.
- Plane products, affine pencils and the intermediate degrees of Theorem 3. The rank-three density tests over the field of order five use simple spanning lists containing a fixed basis.
- Multiplication ranks for pairs of bases in dimension three over the fields of orders seven and eleven, modulo change of coordinates, individual rescaling and ordering. The critical nullity is compared with the configuration count.
- A family of 401 normalized four-dimensional lifts over the field of order seven. Direct evaluation on affine complements is also tested in dimensions two through four.
- All 586 offset classes of the displayed Fano configuration over the field of order eight, after translation and common dilation. Field arithmetic uses $t^3=t+1$ over the binary field.

These calculations test the stated families only. No theorem requires an enumeration or a stored certificate.

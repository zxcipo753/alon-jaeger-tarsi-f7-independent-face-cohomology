module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

namespace AJTF7

open Module MvPolynomial

/-! ## Section 1: Homogeneous pieces of `SymmetricAlgebra` -/

section SymPow

variable (R : Type*) [CommRing R] (V : Type*) [AddCommGroup V] [Module R V]

/-- The degree-`d` homogeneous submodule of `SymmetricAlgebra R V`. -/
def symPow (d : ℕ) : Submodule R (SymmetricAlgebra R V) :=
  (LinearMap.range (SymmetricAlgebra.ι R V)) ^ d

/-- Functorial algebra map on `SymmetricAlgebra` induced by a linear map. -/
def symMap {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) :
    SymmetricAlgebra R V →ₐ[R] SymmetricAlgebra R W :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι R W ∘ₗ f)

@[simp]
lemma symMap_ι {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (v : V) :
    symMap R V f (SymmetricAlgebra.ι R V v) = SymmetricAlgebra.ι R W (f v) := by
  simp [symMap]

lemma one_mem_symPow_zero : (1 : SymmetricAlgebra R V) ∈ symPow R V 0 := by
  simp [symPow, Submodule.one_eq_range]

lemma algebraMap_mem_symPow_zero (r : R) :
    algebraMap R (SymmetricAlgebra R V) r ∈ symPow R V 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_symPow_zero R V)

lemma ι_mem_symPow_one (v : V) :
    SymmetricAlgebra.ι R V v ∈ symPow R V 1 := by
  simp [symPow]

lemma mul_mem_symPow {a b : ℕ} {x y : SymmetricAlgebra R V}
    (hx : x ∈ symPow R V a) (hy : y ∈ symPow R V b) :
    x * y ∈ symPow R V (a + b) := by
  rw [symPow, pow_add]
  exact Submodule.mul_mem_mul hx hy

lemma pow_mem_symPow {a : ℕ} {x : SymmetricAlgebra R V}
    (hx : x ∈ symPow R V a) (n : ℕ) :
    x ^ n ∈ symPow R V (a * n) := by
  induction n with
  | zero => simp [one_mem_symPow_zero]
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact mul_mem_symPow R V ih hx

lemma list_prod_ι_mem_symPow (L : List V) :
    (L.map (SymmetricAlgebra.ι R V)).prod ∈ symPow R V L.length := by
  induction L with
  | nil => simp [one_mem_symPow_zero]
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have h := mul_mem_symPow R V (ι_mem_symPow_one R V v) ih
    rwa [Nat.add_comm] at h

lemma symMap_mem_symPow {W : Type*} [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) {d : ℕ} {x : SymmetricAlgebra R V} (hx : x ∈ symPow R V d) :
    symMap R V f x ∈ symPow R W d := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact algebraMap_mem_symPow_zero R W r
  | add x y _ _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | mem_mul a ha k b _ ihb =>
    rcases ha with ⟨v, rfl⟩
    rw [map_mul, symMap_ι]
    have h := mul_mem_symPow R W (ι_mem_symPow_one R W (f v)) ihb
    rwa [Nat.add_comm] at h

/-- Under `SymmetricAlgebra.equivMvPolynomial b`, `symPow R V d` corresponds
exactly to `MvPolynomial.homogeneousSubmodule κ R d`. -/
lemma mem_symPow_iff_equivMvPolynomial {κ : Type*} (b : Basis κ R V)
    (d : ℕ) (x : SymmetricAlgebra R V) :
    x ∈ symPow R V d ↔
      SymmetricAlgebra.equivMvPolynomial b x ∈ MvPolynomial.homogeneousSubmodule κ R d := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgEquiv.commutes]
      exact MvPolynomial.isHomogeneous_C κ r
    | add a c _ _ _ iha ihc =>
      rw [map_add]
      exact Submodule.add_mem _ iha ihc
    | mem_mul a ha k c _ ihc =>
      rcases ha with ⟨v, rfl⟩
      rw [map_mul]
      have hv : SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R V v) ∈
          MvPolynomial.homogeneousSubmodule κ R 1 := by
        have hrepr : v = (b.repr v).sum fun i r => r • b i := (b.linearCombination_repr v).symm
        have hsum : SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι R V v) =
            (b.repr v).sum fun i r => r • MvPolynomial.X i := by
          conv_lhs => rw [hrepr]
          rw [Finsupp.sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply]
        rw [hsum, Finsupp.sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        exact Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X R i)
      have hmul := MvPolynomial.IsHomogeneous.mul hv ihc
      rwa [Nat.add_comm] at hmul
  · intro hx
    set f := SymmetricAlgebra.equivMvPolynomial b x
    have hxf : x = (SymmetricAlgebra.equivMvPolynomial b).symm f := by simp [f]
    rw [hxf, f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : m.sum (fun _ e => e) = d := by
      have h := hx (Finsupp.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using h
    have hmon : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.C (f.coeff m) * ∏ i ∈ m.support, (MvPolynomial.X i) ^ (m i) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
    rw [hmon, map_mul, map_prod]
    have hC : (SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.C (f.coeff m)) =
        algebraMap R (SymmetricAlgebra R V) (f.coeff m) :=
      (SymmetricAlgebra.equivMvPolynomial b).symm.commutes (f.coeff m)
    rw [hC]
    have hprod : ∏ i ∈ m.support,
        ((SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.X i ^ m i)) ∈
        symPow R V (∑ i ∈ m.support, m i) := by
      clear hdeg hmon hC hm hx hxf f x
      induction m.support using Finset.induction_on with
      | empty => simp [one_mem_symPow_zero]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have ha_mem : (SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.X a ^ m a) ∈
            symPow R V (m a) := by
          rw [map_pow, SymmetricAlgebra.equivMvPolynomial_symm_X]
          simpa using pow_mem_symPow R V (ι_mem_symPow_one R V (b a)) (m a)
        exact mul_mem_symPow R V ha_mem ih
    have hsum_eq : ∑ i ∈ m.support, m i = d := hdeg
    rw [hsum_eq] at hprod
    have h0 := algebraMap_mem_symPow_zero R V (f.coeff m)
    have hmul := mul_mem_symPow R V h0 hprod
    simpa using hmul

end SymPow

/-! ## Section 2: Monomial-truncation ideals in `MvPolynomial` via `Finsupp.filter` -/

section MonomialTrunc

variable {K : Type*} [CommRing K] {ι : Type*}

/-- A monomial `m : ι →₀ ℕ` respects optional variable-wise upper bounds `cap`. -/
def BoundedMonomial (cap : ι → Option ℕ) (m : ι →₀ ℕ) : Prop :=
  ∀ i b, cap i = some b → m i < b

/-- The ideal generated by `X i ^ b` for each variable `i` with `cap i = some b`. -/
noncomputable def truncIdeal (K : Type*) [CommRing K] {ι : Type*} (cap : ι → Option ℕ) :
    Ideal (MvPolynomial ι K) :=
  Ideal.span { f : MvPolynomial ι K | ∃ i b, cap i = some b ∧ f = MvPolynomial.X i ^ b }

/-- Golden characterization: a polynomial lies in `truncIdeal K cap` iff every
monomial respecting `cap` has coefficient `0`. -/
theorem mem_truncIdeal_iff (cap : ι → Option ℕ) (f : MvPolynomial ι K) :
    f ∈ truncIdeal K cap ↔ ∀ m : ι →₀ ℕ, BoundedMonomial cap m → f.coeff m = 0 := by
  classical
  constructor
  · intro hf
    let J : Ideal (MvPolynomial ι K) :=
      { carrier := { g | ∀ m, BoundedMonomial cap m → g.coeff m = 0 }
        zero_mem' := fun m _ => by simp
        add_mem' := fun {a b} ha hb m hm => by
          have : (a + b : MvPolynomial ι K).coeff m = a.coeff m + b.coeff m := by simp
          rw [this, ha m hm, hb m hm, add_zero]
        smul_mem' := fun c g hg m hm => by
          change (c * g).coeff m = 0
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxm : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
          have hbm : BoundedMonomial cap x.2 := fun i b hib => by
            have hle : x.2 i ≤ m i := by
              rw [← hxm, Finsupp.add_apply]
              exact Nat.le_add_left _ _
            exact lt_of_le_of_lt hle (hm i b hib)
          rw [hg x.2 hbm, mul_zero] }
    have hle : truncIdeal K cap ≤ J := by
      rw [truncIdeal, Ideal.span_le]
      rintro g ⟨i, b, hib, rfl⟩ m hm
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exfalso
        have hlt := hm i b hib
        rw [← h, Finsupp.single_eq_same] at hlt
        exact lt_irrefl _ hlt
      · rfl
    exact hle hf
  · intro hzero
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hne : f.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hnb : ¬ BoundedMonomial cap m := fun hb => hne (hzero m hb)
    simp only [BoundedMonomial, not_forall, not_lt] at hnb
    rcases hnb with ⟨i, b, hib, hle⟩
    have hsplit : m = (m - Finsupp.single i b) + Finsupp.single i b := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; omega
      · omega
    have hmon : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.monomial (m - Finsupp.single i b) (f.coeff m) * MvPolynomial.X i ^ b := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← hsplit]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, b, hib, rfl⟩)

/-- Canonical `K`-linear projection keeping only `BoundedMonomial cap` terms. -/
noncomputable def truncReduce (K : Type*) [CommRing K] {ι : Type*} (cap : ι → Option ℕ) :
    MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  letI : DecidablePred (BoundedMonomial cap) := Classical.decPred _
  { toFun := fun f => AddMonoidAlgebra.ofCoeff (Finsupp.filter (BoundedMonomial cap) f.coeff)
    map_add' := fun f g => by
      change AddMonoidAlgebra.ofCoeff
        (Finsupp.filter (BoundedMonomial cap) (f.coeff + g.coeff)) = _
      rw [Finsupp.filter_add, AddMonoidAlgebra.ofCoeff_add]
    map_smul' := fun r f => by
      change AddMonoidAlgebra.ofCoeff
        (Finsupp.filter (BoundedMonomial cap) (r • f.coeff)) = _
      rw [Finsupp.filter_smul, AddMonoidAlgebra.ofCoeff_smul]
      rfl }

lemma coeff_truncReduce (cap : ι → Option ℕ) (f : MvPolynomial ι K) (m : ι →₀ ℕ) :
    letI : DecidablePred (BoundedMonomial cap) := Classical.decPred _
    (truncReduce K cap f).coeff m = if BoundedMonomial cap m then f.coeff m else 0 := by
  classical
  change (Finsupp.filter (BoundedMonomial cap) f.coeff) m = _
  rw [Finsupp.filter_apply]

lemma truncReduce_sub_mem_truncIdeal (cap : ι → Option ℕ) (f : MvPolynomial ι K) :
    f - truncReduce K cap f ∈ truncIdeal K cap := by
  classical
  rw [mem_truncIdeal_iff]
  intro m hm
  have hsub : (f - truncReduce K cap f).coeff m = f.coeff m - (truncReduce K cap f).coeff m := by
    simp
  rw [hsub, coeff_truncReduce]
  simp [hm]

lemma truncReduce_eq_zero_iff (cap : ι → Option ℕ) (f : MvPolynomial ι K) :
    truncReduce K cap f = 0 ↔ f ∈ truncIdeal K cap := by
  classical
  rw [mem_truncIdeal_iff, MvPolynomial.ext_iff]
  constructor
  · intro h m hm
    have h' := h m
    rw [coeff_truncReduce] at h'
    simpa [hm] using h'
  · intro h m
    rw [coeff_truncReduce]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hm
    · exact h m hm
    · rfl

lemma truncReduce_idem (cap : ι → Option ℕ) (f : MvPolynomial ι K) :
    truncReduce K cap (truncReduce K cap f) = truncReduce K cap f := by
  classical
  ext m
  rw [coeff_truncReduce, coeff_truncReduce]
  split_ifs <;> rfl

lemma truncReduce_mem_homogeneousSubmodule (cap : ι → Option ℕ) (d : ℕ)
    {f : MvPolynomial ι K} (hf : f ∈ MvPolynomial.homogeneousSubmodule ι K d) :
    truncReduce K cap f ∈ MvPolynomial.homogeneousSubmodule ι K d := by
  classical
  intro m hm
  rw [coeff_truncReduce] at hm
  split_ifs at hm with hbm
  · exact hf hm
  · exact absurd rfl hm

lemma truncReduce_eq_self_of_bounded (cap : ι → Option ℕ) {f : MvPolynomial ι K}
    (hf : ∀ m ∈ f.support, BoundedMonomial cap m) :
    truncReduce K cap f = f := by
  classical
  ext m
  rw [coeff_truncReduce]
  split_ifs with hbm
  · rfl
  · symm
    by_contra hne
    exact hbm (hf m (Finsupp.mem_support_iff.mpr hne))

end MonomialTrunc

/-! ## Section 3: The Frobenius-truncated symmetric algebra `T(V)` -/

section TruncSymDef

variable (p : ℕ) [Fact p.Prime]

/-- The Frobenius ideal `(v^p : v ∈ V)` inside `SymmetricAlgebra (ZMod p) V`. -/
def frobIdeal (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    Ideal (SymmetricAlgebra (ZMod p) V) :=
  Ideal.span { x : SymmetricAlgebra (ZMod p) V |
    ∃ v : V, x = (SymmetricAlgebra.ι (ZMod p) V v) ^ p }

/-- The Frobenius-truncated symmetric algebra `T(V) = Sym(V) / (v^p : v ∈ V)`. -/
abbrev TruncSym (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :=
  SymmetricAlgebra (ZMod p) V ⧸ frobIdeal p V

/-- Canonical `ZMod p`-linear inclusion `V → T(V)`. -/
def truncMk {V : Type*} [AddCommGroup V] [Module (ZMod p) V] :
    V →ₗ[ZMod p] TruncSym p V :=
  (Ideal.Quotient.mkₐ (ZMod p) (frobIdeal p V)).toLinearMap ∘ₗ
    SymmetricAlgebra.ι (ZMod p) V

/-- Product `P_E = ∏_{ℓ ∈ E} ℓ` in `T(V)`. -/
def prodForms {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (E : List V) :
    TruncSym p V :=
  (E.map (truncMk p)).prod

@[simp]
lemma prodForms_nil {V : Type*} [AddCommGroup V] [Module (ZMod p) V] :
    prodForms p ([] : List V) = 1 := rfl

@[simp]
lemma prodForms_cons {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (v : V) (E : List V) :
    prodForms p (v :: E) = truncMk p v * prodForms p E := rfl

lemma prodForms_append {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (E₁ E₂ : List V) :
    prodForms p (E₁ ++ E₂) = prodForms p E₁ * prodForms p E₂ := by
  simp [prodForms]

lemma prodForms_perm {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {E₁ E₂ : List V}
    (h : E₁.Perm E₂) : prodForms p E₁ = prodForms p E₂ :=
  (h.map (truncMk p)).prod_eq

lemma prodForms_dvd_of_sublist {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {E₁ E₂ : List V} (hsub : E₁.Sublist E₂) :
    ∃ r : TruncSym p V, prodForms p E₂ = prodForms p E₁ * r := by
  induction hsub with
  | slnil => exact ⟨1, by simp⟩
  | cons a _ ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨truncMk p a * r, ?_⟩
    rw [prodForms_cons, hr]
    ring
  | cons_cons a _ ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [prodForms_cons, prodForms_cons, hr]
    ring

lemma prodForms_eq_zero_of_sublist {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {E₁ E₂ : List V} (hsub : E₁.Sublist E₂) (h0 : prodForms p E₁ = 0) :
    prodForms p E₂ = 0 := by
  rcases prodForms_dvd_of_sublist p hsub with ⟨r, hr⟩
  rw [hr, h0, zero_mul]

/-- Functorial algebra map `T(V) → T(W)` induced by any `ZMod p`-linear map `f : V → W`. -/
def truncSymMap {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] (f : V →ₗ[ZMod p] W) :
    TruncSym p V →ₐ[ZMod p] TruncSym p W :=
  Ideal.Quotient.liftₐ (frobIdeal p V)
    ((Ideal.Quotient.mkₐ (ZMod p) (frobIdeal p W)).comp (symMap (ZMod p) V f))
    (by
      intro x hx
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hle : Ideal.map (symMap (ZMod p) V f).toRingHom (frobIdeal p V) ≤ frobIdeal p W := by
        rw [frobIdeal, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        exact Ideal.subset_span ⟨f v, by simp⟩
      exact hle (Ideal.mem_map_of_mem _ hx))

@[simp]
lemma truncSymMap_truncMk {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] (f : V →ₗ[ZMod p] W) (v : V) :
    truncSymMap p f (truncMk p v) = truncMk p (f v) := by
  change ((Ideal.Quotient.mkₐ (ZMod p) (frobIdeal p W)).comp (symMap (ZMod p) V f))
    (SymmetricAlgebra.ι (ZMod p) V v) = truncMk p (f v)
  simp [truncMk]

lemma truncSymMap_prodForms {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] (f : V →ₗ[ZMod p] W) (E : List V) :
    truncSymMap p f (prodForms p E) = prodForms p (E.map f) := by
  induction E with
  | nil => simp
  | cons v vs ih => simp [ih]

/-- Under a basis `b : Basis κ (ZMod p) V`, the Frobenius ideal `frobIdeal p V`
maps exactly to `truncIdeal (ZMod p) (fun _ => some p)`. -/
lemma map_frobIdeal_equivMvPolynomial {V κ : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis κ (ZMod p) V) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial b).toRingHom (frobIdeal p V) =
      truncIdeal (ZMod p) (fun _ : κ => some p) := by
  apply le_antisymm
  · rw [frobIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    have hval : (SymmetricAlgebra.equivMvPolynomial b).toRingHom
        ((SymmetricAlgebra.ι (ZMod p) V v) ^ p) =
        (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι (ZMod p) V v)) ^ p :=
      map_pow _ _ _
    rw [hval]
    have hrepr : v = (b.repr v).sum fun i r => r • b i := (b.linearCombination_repr v).symm
    have hsum : SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι (ZMod p) V v) =
        ∑ i ∈ (b.repr v).support, (b.repr v i) • MvPolynomial.X i := by
      conv_lhs => rw [hrepr]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply]
    rw [hsum]
    have : CharP (MvPolynomial κ (ZMod p)) p :=
      MvPolynomial.instCharP κ (ZMod p) p
    rw [← frobenius_def, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [frobenius_def, Algebra.smul_def, mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, p, rfl, rfl⟩)
  · rw [truncIdeal, Ideal.span_le]
    rintro _ ⟨i, q, hq, rfl⟩
    injection hq with hqp
    subst hqp
    have hmem : (SymmetricAlgebra.ι (ZMod p) V (b i)) ^ p ∈ frobIdeal p V :=
      Ideal.subset_span ⟨b i, rfl⟩
    have himg := Ideal.mem_map_of_mem (SymmetricAlgebra.equivMvPolynomial b).toRingHom hmem
    have hcast : (SymmetricAlgebra.equivMvPolynomial b).toRingHom
        ((SymmetricAlgebra.ι (ZMod p) V (b i)) ^ p) = MvPolynomial.X i ^ p := by
      rw [map_pow]
      exact congrArg (· ^ p) (SymmetricAlgebra.equivMvPolynomial_ι_apply b i)
    rwa [hcast] at himg

/-- Algebra equivalence `T(V) ≃ₐ[ZMod p] MvPolynomial κ (ZMod p) ⧸ (X i ^ p)`. -/
noncomputable def truncSymEquivMvPoly {V κ : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis κ (ZMod p) V) :
    TruncSym p V ≃ₐ[ZMod p]
      (MvPolynomial κ (ZMod p) ⧸ truncIdeal (ZMod p) (fun _ : κ => some p)) :=
  Ideal.quotientEquivAlg (frobIdeal p V) (truncIdeal (ZMod p) (fun _ : κ => some p))
    (SymmetricAlgebra.equivMvPolynomial b)
    (map_frobIdeal_equivMvPolynomial p b).symm

/-- Characterization of `x = 0` in `T(V)` via coordinates in a basis `b`. -/
lemma mk_eq_zero_in_truncSym_iff {V κ : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis κ (ZMod p) V) (x : SymmetricAlgebra (ZMod p) V) :
    Ideal.Quotient.mk (frobIdeal p V) x = 0 ↔
      ∀ m : κ →₀ ℕ, (∀ i, m i < p) →
        (SymmetricAlgebra.equivMvPolynomial b x).coeff m = 0 := by
  have heq : Ideal.Quotient.mk (frobIdeal p V) x = 0 ↔
      truncSymEquivMvPoly p b (Ideal.Quotient.mk (frobIdeal p V) x) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h => (truncSymEquivMvPoly p b).injective (by simpa using h)⟩
  rw [heq]
  change Ideal.Quotient.mk (truncIdeal (ZMod p) (fun _ : κ => some p))
      (SymmetricAlgebra.equivMvPolynomial b x) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal_iff]
  constructor
  · intro h m hm
    exact h m (fun i q hq => by injection hq with hqp; subst hqp; exact hm i)
  · intro h m hm
    exact h m (fun i => hm i p rfl)

lemma prodForms_eq_mk_list_prod {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (E : List V) :
    prodForms p E = Ideal.Quotient.mk (frobIdeal p V)
      (E.map (SymmetricAlgebra.ι (ZMod p) V)).prod := by
  induction E with
  | nil => rfl
  | cons v vs ih =>
    simp only [prodForms_cons, List.map_cons, List.prod_cons, ih]
    rfl

lemma prodForms_ne_zero_iff_basis {V κ : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (b : Basis κ (ZMod p) V) (E : List V) :
    prodForms p E ≠ 0 ↔
      ∃ m : κ →₀ ℕ, (∀ i, m i < p) ∧
        (SymmetricAlgebra.equivMvPolynomial b
          (E.map (SymmetricAlgebra.ι (ZMod p) V)).prod).coeff m ≠ 0 := by
  rw [prodForms_eq_mk_list_prod, ne_eq, mk_eq_zero_in_truncSym_iff p b]
  push Not
  rfl

/-- For any subspace `W ≤ V`, the canonical map `T(W) → T(V)` is injective. -/
lemma truncSymMap_subtype_injective {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] (W : Submodule (ZMod p) V) :
    Function.Injective (truncSymMap p W.subtype) := by
  classical
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis (ZMod p) W
  let bW' := Module.finBasis (ZMod p) W'
  let eSplit : (W × W') ≃ₗ[ZMod p] V := Submodule.prodEquivOfIsCompl W W' hW'
  let bV : Basis (Fin (Module.finrank (ZMod p) W) ⊕ Fin (Module.finrank (ZMod p) W')) (ZMod p) V :=
    (bW.prod bW').map eSplit
  rw [injective_iff_map_eq_zero]
  intro q hq
  rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
  rw [mk_eq_zero_in_truncSym_iff p bW]
  have h0 : Ideal.Quotient.mk (frobIdeal p V) (symMap (ZMod p) W W.subtype x) = 0 := hq
  rw [mk_eq_zero_in_truncSym_iff p bV] at h0
  have hren : SymmetricAlgebra.equivMvPolynomial bV (symMap (ZMod p) W W.subtype x) =
      MvPolynomial.rename Sum.inl (SymmetricAlgebra.equivMvPolynomial bW x) := by
    have hcomp :
        (SymmetricAlgebra.equivMvPolynomial bV).toAlgHom.comp (symMap (ZMod p) W W.subtype) =
        (MvPolynomial.rename Sum.inl).comp (SymmetricAlgebra.equivMvPolynomial bW).toAlgHom := by
      apply SymmetricAlgebra.algHom_ext
      apply bW.ext
      intro i
      change SymmetricAlgebra.equivMvPolynomial bV (symMap (ZMod p) W W.subtype (SymmetricAlgebra.ι (ZMod p) W (bW i))) =
        MvPolynomial.rename Sum.inl (SymmetricAlgebra.equivMvPolynomial bW (SymmetricAlgebra.ι (ZMod p) W (bW i)))
      rw [symMap_ι, SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.rename_X]
      have hbi : bV (Sum.inl i) = (bW i : V) := by
        simp [bV, eSplit, Basis.map_apply, Basis.prod_apply]
      change SymmetricAlgebra.equivMvPolynomial bV (SymmetricAlgebra.ι (ZMod p) V (bW i : V)) = _
      rw [← hbi, SymmetricAlgebra.equivMvPolynomial_ι_apply]
    exact AlgHom.congr_fun hcomp x
  intro m hm
  let m' : (Fin (Module.finrank (ZMod p) W) ⊕ Fin (Module.finrank (ZMod p) W')) →₀ ℕ :=
    m.mapDomain Sum.inl
  have hm' : ∀ j, m' j < p := by
    intro j
    cases j with
    | inl i =>
      have hval : m' (Sum.inl i) = m i :=
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective m i
      rw [hval]
      exact hm i
    | inr k =>
      have hnot : Sum.inr k ∉ Set.range (Sum.inl : Fin (Module.finrank (ZMod p) W) → _) := by
        rintro ⟨i, hi⟩
        exact Sum.inl_ne_inr hi
      have hval : m' (Sum.inr k) = 0 := Finsupp.mapDomain_of_notMem_range m _ hnot
      rw [hval]
      exact (Fact.out : p.Prime).pos
  have hcoeff := h0 m' hm'
  rw [hren] at hcoeff
  have hrc : (MvPolynomial.rename Sum.inl (SymmetricAlgebra.equivMvPolynomial bW x)).coeff m' =
      (SymmetricAlgebra.equivMvPolynomial bW x).coeff m :=
    MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective _ m
  rw [hrc] at hcoeff
  exact hcoeff

end TruncSymDef

/-! ## Section 4: Affine Avoidance via `redExp` Interpolation -/

section AffineAvoidance

/-- Exponent reduction modulo `X^p - X`: sends `0 ↦ 0` and `k ≥ 1 ↦ ((k - 1) % (p - 1)) + 1`. -/
def redExp (p k : ℕ) : ℕ :=
  if k = 0 then 0 else (k - 1) % (p - 1) + 1

lemma redExp_zero (p : ℕ) : redExp p 0 = 0 := by simp [redExp]

lemma redExp_le (p k : ℕ) : redExp p k ≤ k := by
  unfold redExp
  split_ifs with hk
  · omega
  · have hle := Nat.mod_le (k - 1) (p - 1)
    omega

lemma redExp_eq_self_of_lt {p k : ℕ} (hk : k < p) : redExp p k = k := by
  unfold redExp
  split_ifs with h0
  · exact h0.symm
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

variable (p : ℕ) [Fact p.Prime]

lemma redExp_lt (k : ℕ) : redExp p k < p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold redExp
  split_ifs with hk
  · omega
  · have hpos : 0 < p - 1 := by omega
    have hlt := Nat.mod_lt (k - 1) hpos
    omega

lemma zmod_pow_redExp (x : ZMod p) (k : ℕ) : x ^ redExp p k = x ^ k := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold redExp
  split_ifs with hk
  · subst hk; rfl
  · by_cases hx : x = 0
    · subst hx
      have hpos1 : (k - 1) % (p - 1) + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [zero_pow hpos1, zero_pow hk]
    · have hfermat : x ^ (p - 1) = 1 := by
        have := FiniteField.pow_card_sub_one_eq_one x hx
        simpa [ZMod.card] using this
      have hdiv : k - 1 = (p - 1) * ((k - 1) / (p - 1)) + (k - 1) % (p - 1) :=
        (Nat.div_add_mod (k - 1) (p - 1)).symm
      have hk_eq : k = (p - 1) * ((k - 1) / (p - 1)) + ((k - 1) % (p - 1) + 1) := by omega
      conv_rhs => rw [hk_eq, pow_add, pow_mul, hfermat, one_pow, one_mul]

/-- Linear operator reducing every monomial of `MvPolynomial (Fin n) (ZMod p)`
modulo `X_i^p - X_i`. -/
noncomputable def redPoly (n : ℕ) :
    MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  let f : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun m => m.mapRange (redExp p) (redExp_zero p)
  { toFun := fun F => AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain f F.coeff)
    map_add' := fun F G => by
      change AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain f (F.coeff + G.coeff)) = _
      rw [Finsupp.mapDomain_add, AddMonoidAlgebra.ofCoeff_add]
    map_smul' := fun r F => by
      change AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain f (r • F.coeff)) = _
      rw [Finsupp.mapDomain_smul, AddMonoidAlgebra.ofCoeff_smul]
      rfl }

lemma redPoly_monomial (n : ℕ) (m : Fin n →₀ ℕ) (c : ZMod p) :
    redPoly p n (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m.mapRange (redExp p) (redExp_zero p)) c := by
  change AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain _ (Finsupp.single m c)) =
    AddMonoidAlgebra.ofCoeff (Finsupp.single _ c)
  rw [Finsupp.mapDomain_single]

lemma eval_redPoly (n : ℕ) (x : Fin n → ZMod p) (F : MvPolynomial (Fin n) (ZMod p)) :
    MvPolynomial.eval x (redPoly p n F) = MvPolynomial.eval x F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [redPoly_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finsupp.mapRange_apply, zmod_pow_redExp]
      · intro i _; simp
    · intro i _; simp
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg]

lemma redPoly_support_lt (n : ℕ) (F : MvPolynomial (Fin n) (ZMod p))
    {m : Fin n →₀ ℕ} (hm : m ∈ (redPoly p n F).support) (i : Fin n) :
    m i < p := by
  have hm' : m ∈ (Finsupp.mapDomain (fun a : Fin n →₀ ℕ => a.mapRange (redExp p) (redExp_zero p))
      F.coeff).support := hm
  have hmem := Finsupp.mapDomain_support hm'
  rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩
  rw [Finsupp.mapRange_apply]
  exact redExp_lt p (a i)

lemma coeff_redPoly_top_degree (n : ℕ) (F : MvPolynomial (Fin n) (ZMod p)) (M : ℕ)
    (hdeg : ∀ a ∈ F.support, a.sum (fun _ e => e) ≤ M)
    (d : Fin n →₀ ℕ) (hd_deg : d.sum (fun _ e => e) = M) (hd_lt : ∀ i, d i < p) :
    (redPoly p n F).coeff d = F.coeff d := by
  let f : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun m => m.mapRange (redExp p) (redExp_zero p)
  have hred_d : f d = d := by
    ext i
    simp only [f, Finsupp.mapRange_apply]
    exact redExp_eq_self_of_lt (hd_lt i)
  change (Finsupp.mapDomain f F.coeff) d = F.coeff d
  conv_lhs => rw [← hred_d, Finsupp.mapDomain_apply_eq_sum]
  have huniq : ∀ a ∈ F.support, f a = d → a = d := by
    intro a ha hmap
    have ha_le : ∑ i : Fin n, a i ≤ M := by
      have h1 := hdeg a ha
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      exact h1
    have hd_sum : ∑ i : Fin n, d i = M := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd_deg
      exact hd_deg
    have hpt : ∀ i : Fin n, d i ≤ a i := by
      intro i
      have hi := DFunLike.congr_fun hmap i
      simp only [f, Finsupp.mapRange_apply] at hi
      rw [← hi]
      exact redExp_le p (a i)
    have hsum_eq : ∑ i : Fin n, d i = ∑ i : Fin n, a i := by
      have hle_sum : ∑ i : Fin n, d i ≤ ∑ i : Fin n, a i :=
        Finset.sum_le_sum fun i _ => hpt i
      omega
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), d i = a i :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hpt i)).mp hsum_eq
    ext i
    exact (hall i (Finset.mem_univ i)).symm
  by_cases hd : d ∈ F.coeff.support
  · rw [Finset.sum_eq_single d]
    · intro a ha hne
      exfalso
      have ha_supp : a ∈ F.support := (Finset.mem_filter.mp ha).1
      have ha_map : f a = d := by rw [← hred_d]; exact (Finset.mem_filter.mp ha).2
      exact hne (huniq a ha_supp ha_map)
    · intro hd_not
      exfalso
      exact hd_not (Finset.mem_filter.mpr ⟨hd, rfl⟩)
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hd).symm
    · intro a ha
      exfalso
      have ha_supp : a ∈ F.support := (Finset.mem_filter.mp ha).1
      have ha_map : f a = d := by rw [← hred_d]; exact (Finset.mem_filter.mp ha).2
      rw [huniq a ha_supp ha_map] at ha_supp
      exact hd ha_supp

/-- A nonzero polynomial over `ZMod p` with all individual degrees `< p` does not vanish
on `(Fin n → ZMod p)`. -/
lemma exists_eval_ne_zero_of_support_lt :
    ∀ (n : ℕ) (G : MvPolynomial (Fin n) (ZMod p)),
      G ≠ 0 → (∀ m ∈ G.support, ∀ i, m i < p) →
      ∃ x : Fin n → ZMod p, MvPolynomial.eval x G ≠ 0
  | 0, G, hG, _ => by
    refine ⟨Fin.elim0, ?_⟩
    intro heval
    apply hG
    ext m
    have hm : m = 0 := by ext i; exact i.elim0
    subst hm
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    have h0 : MvPolynomial.eval Fin.elim0 G = G.coeff 0 := by
      rw [G.as_sum, map_sum, Finset.sum_eq_single 0]
      · simp
      · intro a _ ha
        exfalso; apply ha; ext i; exact i.elim0
      · intro h0
        simp [Finsupp.notMem_support_iff.mp h0]
    rwa [← h0]
  | n + 1, G, hG, hlt => by
    let P : Polynomial (MvPolynomial (Fin n) (ZMod p)) := MvPolynomial.finSuccEquiv (ZMod p) n G
    have hP_ne : P ≠ 0 := fun h => hG ((MvPolynomial.finSuccEquiv (ZMod p) n).map_eq_zero_iff.mp h)
    set k := P.natDegree
    have hlc_ne : P.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hlc_lt : ∀ m ∈ (P.coeff k).support, ∀ i : Fin n, m i < p := by
      intro m hm i
      have hcoeff_eq : (P.coeff k).coeff m = G.coeff (m.cons k) :=
        MvPolynomial.finSuccEquiv_coeff_coeff m G k
      have hmemG : m.cons k ∈ G.support := by
        rw [MvPolynomial.mem_support_iff, ← hcoeff_eq]
        exact Finsupp.mem_support_iff.mp hm
      have := hlt (m.cons k) hmemG i.succ
      simpa using this
    have hk_lt : k < p := by
      rcases Finsupp.support_nonempty_iff.mpr (show (P.coeff k).coeff ≠ 0 from fun h =>
        hlc_ne (AddMonoidAlgebra.coeff_injective h)) with ⟨m, hm⟩
      have hcoeff_eq : (P.coeff k).coeff m = G.coeff (m.cons k) :=
        MvPolynomial.finSuccEquiv_coeff_coeff m G k
      have hmemG : m.cons k ∈ G.support := by
        rw [MvPolynomial.mem_support_iff, ← hcoeff_eq]
        exact Finsupp.mem_support_iff.mp hm
      have := hlt (m.cons k) hmemG 0
      simpa using this
    obtain ⟨x', hx'⟩ := exists_eval_ne_zero_of_support_lt n (P.coeff k) hlc_ne hlc_lt
    let q : Polynomial (ZMod p) := P.map (MvPolynomial.eval x')
    have hqk : q.coeff k ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact hx'
    have hq_ne : q ≠ 0 := fun h => hqk (by simp [h])
    have hq_deg : q.natDegree ≤ k := Polynomial.natDegree_map_le
    have hroots_lt : q.roots.card < Fintype.card (ZMod p) := by
      calc q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ k := hq_deg
        _ < p := hk_lt
        _ = Fintype.card (ZMod p) := (ZMod.card p).symm
    have hex_a : ∃ a : ZMod p, q.eval a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (ZMod p)).val ≤ q.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro a _
        exact (Polynomial.mem_roots hq_ne).mpr (hall a)
      have hle : Fintype.card (ZMod p) ≤ q.roots.card := by
        simpa [Finset.card_univ] using Multiset.card_le_card hsub
      omega
    obtain ⟨a, ha⟩ := hex_a
    refine ⟨Fin.cons a x', ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval' x' a G]
    exact ha

/-- For any product of affine forms `∏ (ℓ_i + c_i)`, every term has total degree ≤ list length,
and terms of total degree = list length match the homogeneous product `∏ ℓ_i`. -/
lemma prod_affine_degree_and_top {n : ℕ} (E : List (MvPolynomial (Fin n) (ZMod p) × ZMod p))
    (h1 : ∀ e ∈ E, e.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) 1) :
    (∀ m ∈ (E.map (fun e => e.1 + MvPolynomial.C e.2)).prod.support,
        m.sum (fun _ k => k) ≤ E.length) ∧
    (∀ m : Fin n →₀ ℕ, m.sum (fun _ k => k) = E.length →
        (E.map (fun e => e.1 + MvPolynomial.C e.2)).prod.coeff m =
        (E.map Prod.fst).prod.coeff m) := by
  induction E with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro m hm
      simp only [List.map_nil, List.prod_nil, List.length_nil] at hm ⊢
      have hm0 : m = 0 := by
        by_contra hne
        have : (1 : MvPolynomial (Fin n) (ZMod p)).coeff m = 0 := by
          rw [MvPolynomial.coeff_one]
          simp [Ne.symm hne]
        exact Finsupp.mem_support_iff.mp hm this
      subst hm0; simp
    · intro m _; simp
  | cons e es ih =>
    have he1 : e.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) 1 :=
      h1 e (List.mem_cons_self ..)
    have hes1 : ∀ x ∈ es, x.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) 1 :=
      fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    obtain ⟨ih_deg, ih_top⟩ := ih hes1
    set F_es := (es.map (fun x => x.1 + MvPolynomial.C x.2)).prod
    refine ⟨?_, ?_⟩
    · intro m hm
      simp only [List.map_cons, List.prod_cons, List.length_cons] at hm ⊢
      have hcoeff_ne : ((e.1 + MvPolynomial.C e.2) * F_es).coeff m ≠ 0 :=
        Finsupp.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_mul] at hcoeff_ne
      obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
      have hab_eq : a + b = m := Finset.mem_antidiagonal.mp hab
      have ha_ne : (e.1 + MvPolynomial.C e.2).coeff a ≠ 0 := left_ne_zero_of_mul hterm
      have hb_ne : F_es.coeff b ≠ 0 := right_ne_zero_of_mul hterm
      have hb_le : b.sum (fun _ k => k) ≤ es.length := ih_deg b (Finsupp.mem_support_iff.mpr hb_ne)
      have ha_le : a.sum (fun _ k => k) ≤ 1 := by
        have hadd : (e.1 + MvPolynomial.C e.2).coeff a = e.1.coeff a + (MvPolynomial.C e.2).coeff a := by
          simp
        rw [hadd] at ha_ne
        by_cases ha1 : e.1.coeff a ≠ 0
        · have hw := he1 ha1
          have : a.sum (fun _ k => k) = 1 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
          omega
        · push Not at ha1
          rw [ha1, zero_add, MvPolynomial.coeff_C] at ha_ne
          split_ifs at ha_ne with h0
          · subst h0; simp
          · exact absurd rfl ha_ne
      have hsum_add : m.sum (fun _ k => k) = a.sum (fun _ k => k) + b.sum (fun _ k => k) := by
        rw [← hab_eq]
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      omega
    · intro m hm
      simp only [List.map_cons, List.prod_cons, List.length_cons] at hm ⊢
      have hadd : ((e.1 + MvPolynomial.C e.2) * F_es).coeff m =
          (e.1 * F_es).coeff m + (MvPolynomial.C e.2 * F_es).coeff m := by
        rw [add_mul]; simp
      rw [hadd]
      have hC_zero : (MvPolynomial.C e.2 * F_es).coeff m = 0 := by
        rw [MvPolynomial.coeff_C_mul]
        have hm_not : m ∉ F_es.support := by
          intro hmem
          have hle := ih_deg m hmem
          omega
        rw [Finsupp.notMem_support_iff.mp hm_not, mul_zero]
      rw [hC_zero, add_zero, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hab_eq : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      by_cases ha : e.1.coeff ab.1 = 0
      · simp [ha]
      · have hw := he1 ha
        have ha1 : ab.1.sum (fun _ k => k) = 1 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
        have hsum_add : m.sum (fun _ k => k) = ab.1.sum (fun _ k => k) + ab.2.sum (fun _ k => k) := by
          rw [← hab_eq]
          exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        have hb_deg : ab.2.sum (fun _ k => k) = es.length := by omega
        rw [ih_top ab.2 hb_deg]

/-- **Affine Avoidance Theorem** (Section 1 proof of Corollary 1):
Over any prime field `ZMod p`, if `P_E ≠ 0` in `T(V)`, then for ANY affine offsets `c_ℓ ∈ ZMod p`,
there exists a dual vector `x : Module.Dual (ZMod p) V` avoiding `-c_ℓ` on every form `ℓ`. -/
theorem exists_affine_avoidance_of_prodForms_ne_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List (V × ZMod p))
    (hne : prodForms p (E.map Prod.fst) ≠ 0) :
    ∃ x : Module.Dual (ZMod p) V, ∀ e ∈ E, x e.1 + e.2 ≠ 0 := by
  let b := Module.finBasis (ZMod p) V
  set n := Module.finrank (ZMod p) V
  let φ := SymmetricAlgebra.equivMvPolynomial b
  let Epoly : List (MvPolynomial (Fin n) (ZMod p) × ZMod p) :=
    E.map fun e => (φ (SymmetricAlgebra.ι (ZMod p) V e.1), e.2)
  have h1 : ∀ e ∈ Epoly, e.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) 1 := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨v, c⟩, _, rfl⟩
    exact (mem_symPow_iff_equivMvPolynomial (ZMod p) V b 1 _).mp (ι_mem_symPow_one (ZMod p) V v)
  obtain ⟨d, hd_lt, hd_ne⟩ := (prodForms_ne_zero_iff_basis p b (E.map Prod.fst)).mp hne
  have hmap_prod :
      φ ((E.map Prod.fst).map (SymmetricAlgebra.ι (ZMod p) V)).prod =
      (Epoly.map Prod.fst).prod := by
    simp only [Epoly, List.map_map, Function.comp_def]
    rw [map_list_prod, List.map_map]
    rfl
  rw [hmap_prod] at hd_ne
  have hd_deg : d.sum (fun _ k => k) = Epoly.length := by
    have hhom : (Epoly.map Prod.fst).prod ∈
        MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) Epoly.length := by
      have hlen : (E.map Prod.fst).length = Epoly.length := by simp [Epoly]
      rw [← hmap_prod, ← hlen]
      exact (mem_symPow_iff_equivMvPolynomial (ZMod p) V b _ _).mp
        (list_prod_ι_mem_symPow (ZMod p) V (E.map Prod.fst))
    have hw := hhom hd_ne
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  set F : MvPolynomial (Fin n) (ZMod p) := (Epoly.map (fun e => e.1 + MvPolynomial.C e.2)).prod
  obtain ⟨hF_deg, hF_top⟩ := prod_affine_degree_and_top p Epoly h1
  have hred_coeff : (redPoly p n F).coeff d ≠ 0 := by
    rw [coeff_redPoly_top_degree p n F Epoly.length hF_deg d hd_deg hd_lt, hF_top d hd_deg]
    exact hd_ne
  have hred_ne : redPoly p n F ≠ 0 := fun h => hred_coeff (by simp [h])
  obtain ⟨y, hy⟩ := exists_eval_ne_zero_of_support_lt p n (redPoly p n F) hred_ne
    (fun m hm i => redPoly_support_lt p n F hm i)
  rw [eval_redPoly] at hy
  let x : Module.Dual (ZMod p) V := b.constr (ZMod p) y
  have hx_eval : ∀ v : V, MvPolynomial.eval y (φ (SymmetricAlgebra.ι (ZMod p) V v)) = x v := by
    intro v
    have hrepr : v = (b.repr v).sum fun i r => r • b i := (b.linearCombination_repr v).symm
    conv_lhs => rw [hrepr]
    conv_rhs => rw [hrepr]
    rw [Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply,
      Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_smul, Basis.constr_basis, smul_eq_mul]
  refine ⟨x, ?_⟩
  intro e he hzero
  apply hy
  have hfac : φ (SymmetricAlgebra.ι (ZMod p) V e.1) + MvPolynomial.C e.2 ∈
      Epoly.map (fun u => u.1 + MvPolynomial.C u.2) := by
    refine List.mem_map.mpr ⟨(φ (SymmetricAlgebra.ι (ZMod p) V e.1), e.2), ?_, rfl⟩
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  rw [show F = (Epoly.map (fun u => u.1 + MvPolynomial.C u.2)).prod from rfl, map_list_prod]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨_, hfac, ?_⟩)
  rw [map_add, MvPolynomial.eval_C, hx_eval, hzero]

end AffineAvoidance

/-! ## Section 5: Lemma A (Lowest Inside Degree) -/

section LowestInsideDegree

variable (p : ℕ) [Fact p.Prime]

/-- **Lemma A (Lowest inside degree, `lem:split`)**:
For any subspace `W ≤ V` and list `E` of forms in `V`, partitioned into inside forms `E_in` in `W`
and outside forms `E_out`, with `G = E_out.map W.mkQ` in `V ⧸ W`:
if `P_{E_in} ≠ 0` in `T(W)` and `P_G ≠ 0` in `T(V ⧸ W)`, then `P_E ≠ 0` in `T(V)`. -/
theorem prodForms_ne_zero_of_inside_and_quotient
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (W : Submodule (ZMod p) V)
    (E : List V)
    (E_in : List W) (E_out : List V)
    (hpart : E.Perm (E_in.map Subtype.val ++ E_out))
    (h_in : prodForms p E_in ≠ 0)
    (h_out : prodForms p (E_out.map (Submodule.mkQ W)) ≠ 0) :
    prodForms p E ≠ 0 := by
  classical
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let eQ : W' ≃ₗ[ZMod p] (V ⧸ W) := (Submodule.quotientEquivOfIsCompl W W' hW').symm
  let eSplit : (W × W') ≃ₗ[ZMod p] V := Submodule.prodEquivOfIsCompl W W' hW'
  let r := Module.finrank (ZMod p) W
  let s := Module.finrank (ZMod p) W'
  let bW : Basis (Fin r) (ZMod p) W := Module.finBasis (ZMod p) W
  let bW' : Basis (Fin s) (ZMod p) W' := Module.finBasis (ZMod p) W'
  let bQ : Basis (Fin s) (ZMod p) (V ⧸ W) := bW'.map eQ
  let bV : Basis (Fin r ⊕ Fin s) (ZMod p) V := (bW.prod bW').map eSplit
  obtain ⟨mL, hmL_lt, hmL_ne⟩ := (prodForms_ne_zero_iff_basis p bW E_in).mp h_in
  obtain ⟨mR, hmR_lt, hmR_ne⟩ :=
    (prodForms_ne_zero_iff_basis p bQ (E_out.map (Submodule.mkQ W))).mp h_out
  rw [prodForms_perm p hpart]
  rw [prodForms_ne_zero_iff_basis p bV]
  let m : (Fin r ⊕ Fin s) →₀ ℕ := mL.mapDomain Sum.inl + mR.mapDomain Sum.inr
  have hnot_inl : ∀ k, Sum.inr k ∉ Set.range (Sum.inl : Fin r → Fin r ⊕ Fin s) := by
    rintro k ⟨i, hi⟩; exact Sum.inl_ne_inr hi
  have hnot_inr : ∀ i, Sum.inl i ∉ Set.range (Sum.inr : Fin s → Fin r ⊕ Fin s) := by
    rintro i ⟨k, hk⟩; exact Sum.inr_ne_inl hk
  refine ⟨m, ?_, ?_⟩
  · intro j
    cases j with
    | inl i =>
      have h0 : (mR.mapDomain Sum.inr) (Sum.inl i) = 0 :=
        Finsupp.mapDomain_of_notMem_range mR _ (hnot_inr i)
      have h1 : (mL.mapDomain (Sum.inl : Fin r → Fin r ⊕ Fin s)) (Sum.inl i) = mL i :=
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective mL i
      simp [m, h0, h1, hmL_lt i]
    | inr k =>
      have h0 : (mL.mapDomain Sum.inl) (Sum.inr k) = 0 :=
        Finsupp.mapDomain_of_notMem_range mL _ (hnot_inl k)
      have h1 : (mR.mapDomain (Sum.inr : Fin s → Fin r ⊕ Fin s)) (Sum.inr k) = mR k :=
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective mR k
      simp [m, h0, h1, hmR_lt k]
  · set φV := SymmetricAlgebra.equivMvPolynomial bV
    set φW := SymmetricAlgebra.equivMvPolynomial bW
    set φQ := SymmetricAlgebra.equivMvPolynomial bQ
    rw [List.map_append, List.prod_append, map_mul]
    let degL : ((Fin r ⊕ Fin s) →₀ ℕ) → ℕ := fun a => ∑ i : Fin r, a (Sum.inl i)
    have hbi_W : ∀ i : Fin r, bV (Sum.inl i) = (bW i : V) := fun i => by
      simp [bV, eSplit, Basis.map_apply, Basis.prod_apply]
    have hbi_W' : ∀ k : Fin s, bV (Sum.inr k) = (bW' k : V) := fun k => by
      simp [bV, eSplit, Basis.map_apply, Basis.prod_apply]
    have hcompW : ∀ w : W, φV (SymmetricAlgebra.ι (ZMod p) V (w : V)) =
        MvPolynomial.rename Sum.inl (φW (SymmetricAlgebra.ι (ZMod p) W w)) := by
      intro w
      have hrepr : w = (bW.repr w).sum fun i c => c • bW i := (bW.linearCombination_repr w).symm
      conv_lhs => rw [hrepr]
      conv_rhs => rw [hrepr]
      rw [Finsupp.sum, Submodule.coe_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Submodule.coe_smul_of_tower, map_smul, SymmetricAlgebra.equivMvPolynomial_ι_apply,
        MvPolynomial.rename_X, φV, φW]
      rw [← hbi_W i, SymmetricAlgebra.equivMvPolynomial_ι_apply]
    have hIn_eq : φV ((E_in.map Subtype.val).map (SymmetricAlgebra.ι (ZMod p) V)).prod =
        MvPolynomial.rename Sum.inl (φW (E_in.map (SymmetricAlgebra.ι (ZMod p) W)).prod) := by
      have hgen : ∀ L : List W,
          φV ((L.map Subtype.val).map (SymmetricAlgebra.ι (ZMod p) V)).prod =
          MvPolynomial.rename Sum.inl (φW (L.map (SymmetricAlgebra.ι (ZMod p) W)).prod) := by
        intro L
        induction L with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.prod_cons, map_mul]
          rw [hcompW w, ih]
      exact hgen E_in
    have hsplit_v : ∀ v : V, ∃ fL : MvPolynomial (Fin r ⊕ Fin s) (ZMod p),
        (∀ a ∈ fL.support, 1 ≤ degL a) ∧
        φV (SymmetricAlgebra.ι (ZMod p) V v) =
          fL + MvPolynomial.rename Sum.inr (φQ (SymmetricAlgebra.ι (ZMod p) (V ⧸ W) (Submodule.mkQ W v))) := by
      intro v
      rcases eSplit.surjective v with ⟨⟨w, w'⟩, rfl⟩
      refine ⟨MvPolynomial.rename Sum.inl (φW (SymmetricAlgebra.ι (ZMod p) W w)), ?_, ?_⟩
      · intro a ha
        have hhom : φW (SymmetricAlgebra.ι (ZMod p) W w) ∈
            MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) 1 :=
          (mem_symPow_iff_equivMvPolynomial (ZMod p) W bW 1 _).mp (ι_mem_symPow_one (ZMod p) W w)
        have hcoeff_ne : (MvPolynomial.rename Sum.inl (φW (SymmetricAlgebra.ι (ZMod p) W w))).coeff a ≠ 0 :=
          Finsupp.mem_support_iff.mp ha
        obtain ⟨aL, haL_eq, haL_ne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hcoeff_ne
        subst haL_eq
        have hdeg1 : aL.sum (fun _ k => k) = 1 := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hhom haL_ne
        have hdegL : degL (aL.mapDomain Sum.inl) = 1 := by
          simp only [degL]
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg1
          have hpt : ∀ i : Fin r, (aL.mapDomain (Sum.inl : Fin r → Fin r ⊕ Fin s)) (Sum.inl i) = aL i :=
            fun i => Finsupp.mapDomain_apply_of_injective Sum.inl_injective aL i
          simp_rw [hpt]
          exact hdeg1
        omega
      · have hv_eq : eSplit (w, w') = (w : V) + (w' : V) := rfl
        have hmkQ : Submodule.mkQ W ((w : V) + (w' : V)) = eQ w' := by
          rw [map_add]
          have hw0 : Submodule.mkQ W (w : V) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr w.2
          rw [hw0, zero_add]
          change Submodule.mkQ W (w' : V) = (Submodule.quotientEquivOfIsCompl W W' hW').symm w'
          apply (Submodule.quotientEquivOfIsCompl W W' hW').injective
          simp [Submodule.quotientEquivOfIsCompl]
        rw [hv_eq, hmkQ, map_add, map_add]
        congr 1
        · exact hcompW w
        · have hrepr : w' = (bW'.repr w').sum fun k c => c • bW' k :=
            (bW'.linearCombination_repr w').symm
          conv_lhs => rw [hrepr]
          conv_rhs => rw [hrepr]
          rw [Finsupp.sum, Submodule.coe_sum, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Submodule.coe_smul_of_tower, map_smul, φV, φQ]
          have hbkQ : bQ k = eQ (bW' k) := by simp [bQ]
          rw [← hbi_W' k, ← hbkQ, SymmetricAlgebra.equivMvPolynomial_ι_apply,
            SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.rename_X]
    have hOut_deg0 : ∀ (L : List V) (aR : Fin s →₀ ℕ),
        (φV (L.map (SymmetricAlgebra.ι (ZMod p) V)).prod).coeff (aR.mapDomain Sum.inr) =
        (φQ ((L.map (Submodule.mkQ W)).map (SymmetricAlgebra.ι (ZMod p) (V ⧸ W))).prod).coeff aR := by
      intro L
      induction L with
      | nil =>
        intro aR
        simp only [List.map_nil, List.prod_nil, map_one, MvPolynomial.coeff_one]
        by_cases h0 : aR = 0
        · subst h0; simp
        · have h0' : aR.mapDomain (Sum.inr : Fin s → Fin r ⊕ Fin s) ≠ 0 := by
            intro h
            apply h0
            ext k
            have := DFunLike.congr_fun h (Sum.inr k)
            rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at this
            simpa using this
          simp [Ne.symm h0', Ne.symm h0]
      | cons v vs ih =>
        intro aR
        simp only [List.map_cons, List.prod_cons, map_mul]
        obtain ⟨fL, hfL, hv_eq⟩ := hsplit_v v
        rw [hv_eq, add_mul]
        have hadd : (fL * φV (vs.map (SymmetricAlgebra.ι (ZMod p) V)).prod +
            MvPolynomial.rename Sum.inr (φQ (SymmetricAlgebra.ι (ZMod p) (V ⧸ W) (Submodule.mkQ W v))) *
            φV (vs.map (SymmetricAlgebra.ι (ZMod p) V)).prod).coeff (aR.mapDomain Sum.inr) =
            (fL * φV (vs.map (SymmetricAlgebra.ι (ZMod p) V)).prod).coeff (aR.mapDomain Sum.inr) +
            (MvPolynomial.rename Sum.inr (φQ (SymmetricAlgebra.ι (ZMod p) (V ⧸ W) (Submodule.mkQ W v))) *
            φV (vs.map (SymmetricAlgebra.ι (ZMod p) V)).prod).coeff (aR.mapDomain Sum.inr) := by
          simp
        rw [hadd]
        have hfL_zero : (fL * φV (vs.map (SymmetricAlgebra.ι (ZMod p) V)).prod).coeff
            (aR.mapDomain Sum.inr) = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hab_eq : ab.1 + ab.2 = aR.mapDomain Sum.inr := Finset.mem_antidiagonal.mp hab
          by_cases h1 : ab.1 ∈ fL.support
          · exfalso
            have hge := hfL ab.1 h1
            have hdeg_zero : degL (aR.mapDomain Sum.inr) = 0 :=
              Finset.sum_eq_zero fun i _ => Finsupp.mapDomain_of_notMem_range aR _ (hnot_inr i)
            have hdeg_add : degL ab.1 + degL ab.2 = degL (aR.mapDomain Sum.inr) := by
              simp only [degL, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← hab_eq, Finsupp.add_apply]
            omega
          · rw [Finsupp.notMem_support_iff.mp h1, zero_mul]
        rw [hfL_zero, zero_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_bij'
          (fun x _ => (x.1.comapDomain Sum.inr Sum.inr_injective.injOn,
                       x.2.comapDomain Sum.inr Sum.inr_injective.injOn))
          (fun y _ => (y.1.mapDomain Sum.inr, y.2.mapDomain Sum.inr))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_antidiagonal] at hx ⊢
          ext k
          have hk := DFunLike.congr_fun hx (Sum.inr k)
          rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hk
          simpa using hk
        · intro y hy
          rw [Finset.mem_antidiagonal] at hy ⊢
          rw [← Finsupp.mapDomain_add, hy]
        · intro x hx
          rw [Finset.mem_antidiagonal] at hx
          apply Prod.ext <;> ext j <;> cases j with
          | inl i =>
            have hi := DFunLike.congr_fun hx (Sum.inl i)
            have h0 : (aR.mapDomain Sum.inr) (Sum.inl i) = 0 :=
              Finsupp.mapDomain_of_notMem_range aR _ (hnot_inr i)
            rw [h0, Finsupp.add_apply] at hi
            rw [Finsupp.mapDomain_of_notMem_range _ _ (hnot_inr i)]
            omega
          | inr k =>
            rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
            rfl
        · intro y _
          apply Prod.ext <;> ext k <;>
            exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ k
        · intro x hx
          rw [Finset.mem_antidiagonal] at hx
          have hx1_eq : x.1 = (x.1.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr := by
            ext j; cases j with
            | inl i =>
              have hi := DFunLike.congr_fun hx (Sum.inl i)
              have h0 : (aR.mapDomain Sum.inr) (Sum.inl i) = 0 :=
                Finsupp.mapDomain_of_notMem_range aR _ (hnot_inr i)
              rw [h0, Finsupp.add_apply] at hi
              rw [Finsupp.mapDomain_of_notMem_range _ _ (hnot_inr i)]
              omega
            | inr k =>
              rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
              rfl
          have hx2_eq : x.2 = (x.2.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr := by
            ext j; cases j with
            | inl i =>
              have hi := DFunLike.congr_fun hx (Sum.inl i)
              have h0 : (aR.mapDomain Sum.inr) (Sum.inl i) = 0 :=
                Finsupp.mapDomain_of_notMem_range aR _ (hnot_inr i)
              rw [h0, Finsupp.add_apply] at hi
              rw [Finsupp.mapDomain_of_notMem_range _ _ (hnot_inr i)]
              omega
            | inr k =>
              rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
              rfl
          conv_lhs => rw [hx1_eq, hx2_eq]
          rw [MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective, ih]
    rw [hIn_eq, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (mL.mapDomain Sum.inl, mR.mapDomain Sum.inr)]
    · rw [MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective, hOut_deg0 E_out mR]
      exact mul_ne_zero hmL_ne hmR_ne
    · intro ab hab hne
      have hab_eq : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
      by_cases h1 : (MvPolynomial.rename Sum.inl (φW (E_in.map (SymmetricAlgebra.ι (ZMod p) W)).prod)).coeff ab.1 = 0
      · rw [h1, zero_mul]
      · exfalso
        have hhom_in : φW (E_in.map (SymmetricAlgebra.ι (ZMod p) W)).prod ∈
            MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) E_in.length :=
          (mem_symPow_iff_equivMvPolynomial (ZMod p) W bW _ _).mp
            (list_prod_ι_mem_symPow (ZMod p) W E_in)
        obtain ⟨aL, haL_eq, haL_ne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ h1
        have haL_deg : aL.sum (fun _ k => k) = E_in.length := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hhom_in haL_ne
        have hmL_deg : mL.sum (fun _ k => k) = E_in.length := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hhom_in hmL_ne
        have hle : ∀ i : Fin r, aL i ≤ mL i := by
          intro i
          have hi := DFunLike.congr_fun hab_eq (Sum.inl i)
          have h0 : (mR.mapDomain Sum.inr) (Sum.inl i) = 0 :=
            Finsupp.mapDomain_of_notMem_range mR _ (hnot_inr i)
          rw [← haL_eq, Finsupp.add_apply,
            Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hi
          simp only [m, Finsupp.add_apply, h0, add_zero,
            Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hi
          omega
        have hsum_aL : ∑ i : Fin r, aL i = ∑ i : Fin r, mL i := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at haL_deg hmL_deg
          omega
        have heq_aL : aL = mL := by
          ext i
          exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum_aL i (Finset.mem_univ i)
        subst heq_aL
        have hab2 : ab.2 = mR.mapDomain Sum.inr := by
          have : Finsupp.mapDomain Sum.inl aL + ab.2 =
              Finsupp.mapDomain Sum.inl aL + Finsupp.mapDomain Sum.inr mR := by
            simpa [haL_eq, m] using hab_eq
          exact add_left_cancel this
        apply hne
        exact Prod.ext haL_eq.symm hab2
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr rfl)

end LowestInsideDegree

end AJTF7

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Submodule.Basic

@[expose] public section

namespace AJTF7

open scoped TensorProduct

universe uK u v w

/-! ## Elementary Cochain Complex Engine over a Field `K` -/

/-- A cochain complex of `K`-vector spaces indexed by `ℕ`. -/
structure CochainComplex (K : Type uK) [Field K] where
  obj : ℕ → Type u
  [addCommGroup : ∀ j, AddCommGroup (obj j)]
  [module : ∀ j, Module K (obj j)]
  d : ∀ j, obj j →ₗ[K] obj (j + 1)
  d_comp_d : ∀ j x, d (j + 1) (d j x) = 0

attribute [instance] CochainComplex.addCommGroup CochainComplex.module

/-- A cochain map between two cochain complexes. -/
structure CochainMap {K : Type uK} [Field K]
    (A : CochainComplex.{uK, u} K) (B : CochainComplex.{uK, v} K) where
  f : ∀ j, A.obj j →ₗ[K] B.obj j
  comm : ∀ j x, B.d j (f j x) = f (j + 1) (A.d j x)

/-- `z ∈ C.obj j` is a coboundary (for `j = 0`, `z = 0`; for `j = m + 1`, `z ∈ range (d m)`). -/
def IsCoboundary {K : Type uK} [Field K] (C : CochainComplex.{uK, u} K) :
    ∀ j, C.obj j → Prop
  | 0, z => z = 0
  | j + 1, z => ∃ w : C.obj j, C.d j w = z

/-- Nonvanishing of cohomology `H^j(C) ≠ 0`. -/
def HasNonzeroCohom {K : Type uK} [Field K] (C : CochainComplex.{uK, u} K) (j : ℕ) : Prop :=
  ∃ z : C.obj j, C.d j z = 0 ∧ ¬ IsCoboundary C j z

/-- Degreewise short exact sequence `0 → A -f→ B -g→ C → 0` of cochain complexes. -/
def IsShortExact {K : Type uK} [Field K]
    {A : CochainComplex.{uK, u} K} {B : CochainComplex.{uK, v} K} {C : CochainComplex.{uK, w} K}
    (f : CochainMap A B) (g : CochainMap B C) : Prop :=
  ∀ j, Function.Injective (f.f j) ∧ Function.Surjective (g.f j) ∧
    ∀ x : B.obj j, g.f j x = 0 ↔ ∃ a : A.obj j, f.f j a = x

namespace CochainComplex

variable {K : Type uK} [Field K]

/-- Zero cochain complex (in universe `u`). -/
def zero (K : Type uK) [Field K] : CochainComplex.{uK, u} K where
  obj := fun _ => PUnit
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  d := fun _ => 0
  d_comp_d := fun _ _ => rfl

lemma not_hasNonzeroCohom_of_subsingleton (C : CochainComplex.{uK, u} K)
    (h : ∀ j, Subsingleton (C.obj j)) (j : ℕ) : ¬ HasNonzeroCohom C j := by
  rintro ⟨z, -, hnc⟩
  have := h j
  cases j with
  | zero => exact hnc (Subsingleton.elim z 0)
  | succ m => exact hnc ⟨0, Subsingleton.elim (C.d m 0) z⟩

/-- Degreewise linear equivalence of cochain complexes preserves nonvanishing cohomology. -/
lemma hasNonzeroCohom_of_equiv {A : CochainComplex.{uK, u} K} {B : CochainComplex.{uK, v} K}
    (e : ∀ j, A.obj j ≃ₗ[K] B.obj j)
    (hcomm : ∀ j x, B.d j (e j x) = e (j + 1) (A.d j x))
    {j : ℕ} (hA : HasNonzeroCohom A j) : HasNonzeroCohom B j := by
  rcases hA with ⟨z, hz, hnc⟩
  refine ⟨e j z, ?_, ?_⟩
  · rw [hcomm, hz, map_zero]
  · intro hcb
    apply hnc
    cases j with
    | zero =>
      change e 0 z = 0 at hcb
      exact (e 0).injective (by rw [hcb, map_zero])
    | succ m =>
      rcases hcb with ⟨w, hw⟩
      refine ⟨(e m).symm w, (e (m + 1)).injective ?_⟩
      rw [← hcomm, LinearEquiv.apply_symm_apply, hw]

lemma hasNonzeroCohom_iff_of_equiv {A : CochainComplex.{uK, u} K} {B : CochainComplex.{uK, v} K}
    (e : ∀ j, A.obj j ≃ₗ[K] B.obj j)
    (hcomm : ∀ j x, B.d j (e j x) = e (j + 1) (A.d j x))
    (j : ℕ) : HasNonzeroCohom A j ↔ HasNonzeroCohom B j := by
  refine ⟨hasNonzeroCohom_of_equiv e hcomm, hasNonzeroCohom_of_equiv (fun i => (e i).symm) ?_⟩
  intro i y
  apply (e (i + 1)).injective
  rw [← hcomm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Lemma H1 (Middle of SES)**: `H^j(B) ≠ 0 → H^j(A) ≠ 0 ∨ H^j(C) ≠ 0`. -/
lemma hasNonzeroCohom_middle_of_ses
    {A : CochainComplex.{uK, u} K} {B : CochainComplex.{uK, v} K} {C : CochainComplex.{uK, w} K}
    {f : CochainMap A B} {g : CochainMap B C} (hses : IsShortExact f g)
    {j : ℕ} (hB : HasNonzeroCohom B j) :
    HasNonzeroCohom A j ∨ HasNonzeroCohom C j := by
  rcases hB with ⟨z, hz, hnc⟩
  have hgz : C.d j (g.f j z) = 0 := by rw [g.comm, hz, map_zero]
  by_cases hcbC : IsCoboundary C j (g.f j z)
  · left
    cases j with
    | zero =>
      have hg0 : g.f 0 z = 0 := hcbC
      obtain ⟨a, ha⟩ := ((hses 0).2.2 z).mp hg0
      refine ⟨a, ?_, ?_⟩
      · apply (hses 1).1
        rw [← f.comm, ha, hz, map_zero]
      · intro ha0
        apply hnc
        change z = 0
        rw [← ha, ha0, map_zero]
    | succ m =>
      rcases hcbC with ⟨c, hc⟩
      obtain ⟨b, hb⟩ := (hses m).2.1 c
      have hgsub : g.f (m + 1) (z - B.d m b) = 0 := by
        rw [map_sub, ← g.comm, hb, hc, sub_self]
      obtain ⟨a, ha⟩ := ((hses (m + 1)).2.2 (z - B.d m b)).mp hgsub
      refine ⟨a, ?_, ?_⟩
      · apply (hses (m + 2)).1
        rw [← f.comm, ha, map_sub, hz, B.d_comp_d, sub_self, map_zero]
      · rintro ⟨a', ha'⟩
        apply hnc
        refine ⟨b + f.f m a', ?_⟩
        rw [map_add, f.comm, ha', ha]
        abel
  · exact Or.inr ⟨g.f j z, hgz, hcbC⟩

/-- **Lemma H2 (Connecting homomorphism)**: `H^j(C) ≠ 0 → H^j(B) ≠ 0 ∨ H^{j+1}(A) ≠ 0`. -/
lemma hasNonzeroCohom_connecting_of_ses
    {A : CochainComplex.{uK, u} K} {B : CochainComplex.{uK, v} K} {C : CochainComplex.{uK, w} K}
    {f : CochainMap A B} {g : CochainMap B C} (hses : IsShortExact f g)
    {j : ℕ} (hC : HasNonzeroCohom C j) :
    HasNonzeroCohom B j ∨ HasNonzeroCohom A (j + 1) := by
  rcases hC with ⟨z, hz, hnc⟩
  obtain ⟨b, hb⟩ := (hses j).2.1 z
  have hgdb : g.f (j + 1) (B.d j b) = 0 := by
    rw [← g.comm, hb, hz]
  obtain ⟨a, ha⟩ := ((hses (j + 1)).2.2 (B.d j b)).mp hgdb
  have hda : A.d (j + 1) a = 0 := by
    apply (hses (j + 2)).1
    rw [← f.comm, ha, B.d_comp_d, map_zero]
  by_cases hcbA : IsCoboundary A (j + 1) a
  · left
    rcases hcbA with ⟨a', ha'⟩
    let b' : B.obj j := b - f.f j a'
    refine ⟨b', ?_, ?_⟩
    · simp only [b', map_sub, f.comm, ha', ha, sub_self]
    · intro hcbB
      apply hnc
      have hgb' : g.f j b' = z := by
        simp only [b', map_sub]
        have hgf : g.f j (f.f j a') = 0 := ((hses j).2.2 _).mpr ⟨a', rfl⟩
        rw [hgf, sub_zero, hb]
      cases j with
      | zero =>
        change b' = 0 at hcbB
        change z = 0
        rw [← hgb', hcbB, map_zero]
      | succ m =>
        rcases hcbB with ⟨w, hw⟩
        refine ⟨g.f m w, ?_⟩
        rw [g.comm, hw, hgb']
  · exact Or.inr ⟨a, hda, hcbA⟩

/-- **Lemma H3 (Contractible complex)**: existence of a contracting homotopy kills all cohomology. -/
lemma not_hasNonzeroCohom_of_contractible (C : CochainComplex.{uK, u} K)
    (s : ∀ j, C.obj (j + 1) →ₗ[K] C.obj j)
    (h0 : ∀ x : C.obj 0, s 0 (C.d 0 x) = x)
    (hsucc : ∀ j (x : C.obj (j + 1)), C.d j (s j x) + s (j + 1) (C.d (j + 1) x) = x)
    (j : ℕ) : ¬ HasNonzeroCohom C j := by
  rintro ⟨z, hz, hnc⟩
  cases j with
  | zero =>
    apply hnc
    change z = 0
    rw [← h0 z, hz, map_zero]
  | succ m =>
    apply hnc
    refine ⟨s m z, ?_⟩
    have h := hsucc m z
    rw [hz, map_zero, add_zero] at h
    exact h

/-- **Lemma H6 (Diagonal cohomology from a finite exact resolution)**:
Given `0 → Z_{k+1} → X_k → Z_k → 0` for `0 ≤ k ≤ N` with `Z_{N+1} = 0`,
if `H^0(Z_0) ≠ 0`, then `∃ q ≤ N, H^q(X_q) ≠ 0`. -/
lemma exists_diagonal_of_resolution
    (X : ℕ → CochainComplex.{uK, u} K) (Z : ℕ → CochainComplex.{uK, v} K)
    (N : ℕ)
    (hZN : ∀ j, Subsingleton ((Z (N + 1)).obj j))
    (f : ∀ k ≤ N, CochainMap (Z (k + 1)) (X k))
    (g : ∀ k ≤ N, CochainMap (X k) (Z k))
    (hses : ∀ k (hk : k ≤ N), IsShortExact (f k hk) (g k hk))
    (hZ0 : HasNonzeroCohom (Z 0) 0) :
    ∃ q ≤ N, HasNonzeroCohom (X q) q := by
  suffices h : ∀ d ≤ N + 1,
      HasNonzeroCohom (Z (N + 1 - d)) (N + 1 - d) →
      ∃ q, N + 1 - d ≤ q ∧ q ≤ N ∧ HasNonzeroCohom (X q) q by
    rcases h (N + 1) le_rfl (by simpa using hZ0) with ⟨q, -, hqN, hXq⟩
    exact ⟨q, hqN, hXq⟩
  intro d
  induction d with
  | zero =>
    intro _ hZ
    simp only [Nat.sub_zero] at hZ
    exact absurd hZ (not_hasNonzeroCohom_of_subsingleton (Z (N + 1)) hZN (N + 1))
  | succ d ih =>
    intro hd hZ
    set k := N + 1 - (d + 1)
    have hkN : k ≤ N := by omega
    have hk1 : k + 1 = N + 1 - d := by omega
    rcases hasNonzeroCohom_connecting_of_ses (hses k hkN) hZ with hXk | hZk1
    · exact ⟨k, le_rfl, hkN, hXk⟩
    · rw [hk1] at hZk1
      rcases ih (by omega) hZk1 with ⟨q, hkq, hqN, hXq⟩
      exact ⟨q, by omega, hqN, hXq⟩

/-- **Lemma H7 (Finite filtration)**:
Given `0 → F_{t+1} → F_t → G_t → 0` for `t < M` with `F_M = 0`,
`H^ℓ(F_0) ≠ 0 → ∃ t < M, H^ℓ(G_t) ≠ 0`. -/
lemma exists_graded_of_filtration
    (F : ℕ → CochainComplex.{uK, u} K) (G : ℕ → CochainComplex.{uK, v} K)
    (M : ℕ)
    (hFM : ∀ j, Subsingleton ((F M).obj j))
    (f : ∀ t < M, CochainMap (F (t + 1)) (F t))
    (g : ∀ t < M, CochainMap (F t) (G t))
    (hses : ∀ t (ht : t < M), IsShortExact (f t ht) (g t ht))
    {ℓ : ℕ} (hF0 : HasNonzeroCohom (F 0) ℓ) :
    ∃ t < M, HasNonzeroCohom (G t) ℓ := by
  suffices h : ∀ d ≤ M,
      HasNonzeroCohom (F (M - d)) ℓ → ∃ t < M, HasNonzeroCohom (G t) ℓ by
    exact h M le_rfl (by simpa using hF0)
  intro d
  induction d with
  | zero =>
    intro _ hF
    simp only [Nat.sub_zero] at hF
    exact absurd hF (not_hasNonzeroCohom_of_subsingleton (F M) hFM ℓ)
  | succ d ih =>
    intro hd hF
    set t := M - (d + 1)
    have htM : t < M := by omega
    have ht1 : t + 1 = M - d := by omega
    rcases hasNonzeroCohom_middle_of_ses (hses t htM) hF with hFt1 | hGt
    · rw [ht1] at hFt1
      exact ih (by omega) hFt1
    · exact ⟨t, htM, hGt⟩

/-- Degree shift of a cochain complex by `m` (`obj j = C.obj (m + j)`), multiplying `d` by `(-1)^m`. -/
def shiftSign (C : CochainComplex.{uK, u} K) (m : ℕ) : CochainComplex.{uK, u} K where
  obj := fun j => C.obj (m + j)
  addCommGroup := fun j => C.addCommGroup (m + j)
  module := fun j => C.module (m + j)
  d := fun j => ((-1 : K) ^ m) • C.d (m + j)
  d_comp_d := fun j x => by
    simp only [LinearMap.smul_apply, map_smul]
    change ((-1 : K) ^ m) • ((-1 : K) ^ m) • C.d ((m + j) + 1) (C.d (m + j) x) = 0
    rw [C.d_comp_d (m + j) x, smul_zero, smul_zero]

/-- If `C` vanishes below degree `m` and has nonzero `H^ℓ`, then `m ≤ ℓ` and `H^{ℓ - m}(C.shiftSign m) ≠ 0`. -/
lemma hasNonzeroCohom_shiftSign (C : CochainComplex.{uK, u} K) (m : ℕ)
    (hvan : ∀ j < m, Subsingleton (C.obj j))
    {ℓ : ℕ} (hC : HasNonzeroCohom C ℓ) :
    m ≤ ℓ ∧ HasNonzeroCohom (C.shiftSign m) (ℓ - m) := by
  have hm_le : m ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    have : Subsingleton (C.obj ℓ) := hvan ℓ hlt
    rcases hC with ⟨z, -, hnc⟩
    cases ℓ with
    | zero => exact hnc (Subsingleton.elim z 0)
    | succ r => exact hnc ⟨0, Subsingleton.elim (C.d r 0) z⟩
  refine ⟨hm_le, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm_le
  rw [Nat.add_sub_cancel_left]
  rcases hC with ⟨z, hz, hnc⟩
  refine ⟨z, ?_, ?_⟩
  · change ((-1 : K) ^ m) • C.d (m + k) z = 0
    rw [hz, smul_zero]
  · intro hcb
    apply hnc
    cases k with
    | zero =>
      change z = 0 at hcb
      cases m with
      | zero => exact hcb
      | succ m' =>
        refine ⟨0, ?_⟩
        rw [map_zero, hcb]
    | succ r =>
      rcases hcb with ⟨w, hw⟩
      let w' : C.obj (m + r) := w
      have hw' : ((-1 : K) ^ m) • C.d (m + r) w' = z := hw
      refine ⟨((-1 : K) ^ m) • w', ?_⟩
      rw [map_smul]
      exact hw'

/-- Product (direct sum when finite) of a family of cochain complexes. -/
def pi {ι : Type v} (C : ι → CochainComplex.{uK, u} K) : CochainComplex.{uK, max v u} K where
  obj := fun j => ∀ i : ι, (C i).obj j
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  d := fun j =>
    { toFun := fun x i => (C i).d j (x i)
      map_add' := fun x y => by ext i; exact map_add ((C i).d j) (x i) (y i)
      map_smul' := fun r x => by ext i; exact map_smul ((C i).d j) r (x i) }
  d_comp_d := fun j x => by ext i; exact (C i).d_comp_d j (x i)

/-- **Lemma H5**: If `H^ℓ(∏_i C_i) ≠ 0`, then `H^ℓ(C_i) ≠ 0` for some `i`. -/
lemma exists_hasNonzeroCohom_of_pi {ι : Type v} (C : ι → CochainComplex.{uK, u} K)
    {ℓ : ℕ} (h : HasNonzeroCohom (CochainComplex.pi C) ℓ) :
    ∃ i : ι, HasNonzeroCohom (C i) ℓ := by
  rcases h with ⟨z, hz, hnc⟩
  by_contra hall
  push Not at hall
  have hcb_all : ∀ i : ι, IsCoboundary (C i) ℓ (z i) := by
    intro i
    by_contra hni
    exact hall i ⟨z i, congr_fun hz i, hni⟩
  apply hnc
  cases ℓ with
  | zero =>
    funext i
    exact hcb_all i
  | succ r =>
    choose w hw using hcb_all
    refine ⟨w, ?_⟩
    funext i
    exact hw i

/-- Tensoring a cochain complex on the left with a constant `K`-vector space `V₀`. -/
noncomputable def tensorLeft (V₀ : Type v) [AddCommGroup V₀] [Module K V₀]
    (C : CochainComplex.{uK, u} K) : CochainComplex.{uK, max v u} K where
  obj := fun j => V₀ ⊗[K] C.obj j
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  d := fun j => (C.d j).lTensor V₀
  d_comp_d := fun j x => by
    change ((C.d (j + 1)).lTensor V₀ ∘ₗ (C.d j).lTensor V₀) x = 0
    rw [← LinearMap.lTensor_comp]
    have h0 : C.d (j + 1) ∘ₗ C.d j = 0 := LinearMap.ext (C.d_comp_d j)
    rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- **Lemma H8 (Constant vector space tensor factor)**:
`H^ℓ(V₀ ⊗_K C) ≠ 0 → H^ℓ(C) ≠ 0`. -/
lemma hasNonzeroCohom_of_tensorLeft (V₀ : Type v) [AddCommGroup V₀] [Module K V₀]
    (C : CochainComplex.{uK, u} K) {ℓ : ℕ}
    (h : HasNonzeroCohom (C.tensorLeft V₀) ℓ) :
    HasNonzeroCohom C ℓ := by
  let b := Module.Basis.ofVectorSpace K V₀
  let proj : Module.Basis.ofVectorSpaceIndex K V₀ → ∀ j, (V₀ ⊗[K] C.obj j) →ₗ[K] C.obj j :=
    fun i j => (TensorProduct.lid K (C.obj j)).toLinearMap ∘ₗ (b.coord i).rTensor (C.obj j)
  have hproj_comm : ∀ i j (x : V₀ ⊗[K] C.obj j),
      C.d j (proj i j x) = proj i (j + 1) ((C.d j).lTensor V₀ x) := by
    intro i j x
    induction x using TensorProduct.inductionOn with
    | tmul v c => simp [proj, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hdecomp : ∀ (j : ℕ) (x : V₀ ⊗[K] C.obj j),
      ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K V₀),
        x = ∑ i ∈ s, b i ⊗ₜ[K] proj i j x := by
    intro j x
    induction x using TensorProduct.inductionOn with
    | tmul v c =>
      refine ⟨(b.repr v).support, ?_⟩
      have hrepr : v = ∑ i ∈ (b.repr v).support, (b.repr v i) • b i :=
        (b.linearCombination_repr v).symm
      conv_lhs => rw [hrepr]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul]
      simp [proj]
    | add x y hx hy =>
      classical
      rcases hx with ⟨sx, hsx⟩
      rcases hy with ⟨sy, hsy⟩
      refine ⟨sx ∪ sy, ?_⟩
      have hzero_x : ∀ i ∉ sx, proj i j x = 0 := by
        intro i hi
        rw [hsx, map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        change (b.coord i (b k)) • proj k j x = 0
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
          zero_smul]
      have hzero_y : ∀ i ∉ sy, proj i j y = 0 := by
        intro i hi
        rw [hsy, map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        change (b.coord i (b k)) • proj k j y = 0
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm,
          zero_smul]
      have hx_ext : x = ∑ i ∈ sx ∪ sy, b i ⊗ₜ[K] proj i j x := by
        conv_lhs => rw [hsx]
        refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
        rw [hzero_x i hi, TensorProduct.tmul_zero]
      have hy_ext : y = ∑ i ∈ sx ∪ sy, b i ⊗ₜ[K] proj i j y := by
        conv_lhs => rw [hsy]
        refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
        rw [hzero_y i hi, TensorProduct.tmul_zero]
      conv_lhs => rw [hx_ext, hy_ext]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, TensorProduct.tmul_add]
  rcases h with ⟨z, hz, hnc⟩
  let z' : V₀ ⊗[K] C.obj ℓ := z
  have hz' : (C.d ℓ).lTensor V₀ z' = 0 := hz
  by_contra hno
  have hcb_all : ∀ i, IsCoboundary C ℓ (proj i ℓ z') := by
    intro i
    by_contra hni
    exact hno ⟨proj i ℓ z', by rw [hproj_comm i ℓ z', hz', map_zero], hni⟩
  obtain ⟨s, hs⟩ := hdecomp ℓ z'
  apply hnc
  cases ℓ with
  | zero =>
    change z' = 0
    rw [hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : proj i 0 z' = 0 := hcb_all i
    rw [h0, TensorProduct.tmul_zero]
  | succ r =>
    choose w hw using hcb_all
    refine ⟨(∑ i ∈ s, b i ⊗ₜ[K] w i : V₀ ⊗[K] C.obj r), ?_⟩
    change (C.d r).lTensor V₀ (∑ i ∈ s, b i ⊗ₜ[K] w i) = z'
    rw [map_sum, hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.lTensor_tmul, hw i]

end CochainComplex

end AJTF7

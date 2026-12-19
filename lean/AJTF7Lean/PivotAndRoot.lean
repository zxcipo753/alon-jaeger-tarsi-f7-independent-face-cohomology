module

public import AJTF7Lean.Contraction
public import AJTF7Lean.KoszulDiagonal
public import AJTF7Lean.RootExtract

@[expose] public section

namespace AJTF7

open Module
open scoped TensorProduct Classical

universe uK u

/-! ## Section 1: Deletion and Parallel Labels (Section 3.4, First Paragraph) -/

section DeletionAndParallel

variable {K : Type uK} [Field K] {L : Type u} [AddCommGroup L] [Module K L]

/-- Raw order-preserving embedding of `Fin (A.len - 1)` onto `Finset.univ.erase i`. -/
noncomputable def deleteEmbRaw (A : WeightedList K L) (i : Fin A.len) :
    Fin (A.len - 1) ↪o Fin A.len :=
  (Finset.univ.erase i).orderEmbOfFin (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])

/-- Delete label `i` from a weighted list `A`. -/
noncomputable def WeightedList.delete (A : WeightedList K L) (i : Fin A.len) :
    WeightedList K L where
  len := A.len - 1
  vec := fun j => A.vec (deleteEmbRaw A i j)
  wt := fun j => A.wt (deleteEmbRaw A i j)
  vec_ne := fun j => A.vec_ne (deleteEmbRaw A i j)
  wt_pos := fun j => A.wt_pos (deleteEmbRaw A i j)

/-- Order-preserving embedding of `Fin (A.delete i).len` onto `Finset.univ.erase i`. -/
noncomputable def deleteEmb (A : WeightedList K L) (i : Fin A.len) :
    Fin (A.delete i).len ↪o Fin A.len :=
  deleteEmbRaw A i

@[simp]
lemma delete_vec (A : WeightedList K L) (i : Fin A.len) (j : Fin (A.delete i).len) :
    (A.delete i).vec j = A.vec (deleteEmb A i j) := rfl

@[simp]
lemma delete_wt (A : WeightedList K L) (i : Fin A.len) (j : Fin (A.delete i).len) :
    (A.delete i).wt j = A.wt (deleteEmb A i j) := rfl

lemma deleteEmb_ne (A : WeightedList K L) (i : Fin A.len) (j : Fin (A.delete i).len) :
    deleteEmb A i j ≠ i := by
  have hmem : deleteEmb A i j ∈ Finset.univ.erase i :=
    Finset.orderEmbOfFin_mem (Finset.univ.erase i) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; rfl) j
  exact (Finset.mem_erase.mp hmem).1

lemma range_deleteEmb (A : WeightedList K L) (i : Fin A.len) :
    Set.range (deleteEmb A i) = (Finset.univ.erase i : Set (Fin A.len)) :=
  Finset.range_orderEmbOfFin _ _

lemma exists_deleteEmb_of_ne (A : WeightedList K L) (i : Fin A.len) {x : Fin A.len} (hne : x ≠ i) :
    ∃ r : Fin (A.delete i).len, deleteEmb A i r = x := by
  have hmem : x ∈ Set.range (deleteEmb A i) := by
    rw [range_deleteEmb]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
  exact hmem

lemma faceSpan_delete (A : WeightedList K L) (i : Fin A.len) (S : Finset (Fin (A.delete i).len)) :
    faceSpan (A.delete i) S = faceSpan A (S.image (deleteEmb A i)) := by
  unfold faceSpan
  congr 1
  ext v
  simp [delete_vec]

lemma faceIdeal_delete (A : WeightedList K L) (i : Fin A.len) (S : Finset (Fin (A.delete i).len)) :
    faceIdeal (A.delete i) S = faceIdeal A (S.image (deleteEmb A i)) := by
  unfold faceIdeal
  congr 1
  ext x
  simp [delete_vec, delete_wt]

lemma isFace_delete_iff (A : WeightedList K L) (i : Fin A.len)
    (S : Finset (Fin (A.delete i).len)) :
    IsFace (A.delete i) S ↔ IsFace A (S.image (deleteEmb A i)) := by
  unfold IsFace
  let e : S ≃ S.image (deleteEmb A i) :=
    { toFun := fun j => ⟨deleteEmb A i j.1, Finset.mem_image_of_mem _ j.2⟩
      invFun := fun x =>
        ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
      left_inv := fun j => Subtype.ext ((deleteEmb A i).injective
        (Finset.mem_image.mp (Finset.mem_image_of_mem (deleteEmb A i) j.2)).choose_spec.2)
      right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
  have hcomp : (fun x : S.image (deleteEmb A i) => A.vec x.1) ∘ e =
      fun j : S => (A.delete i).vec j.1 := rfl
  exact linearIndependent_equiv' (R := K) e hcomp

/-- Canonical linear equivalence `facePolyDeg (A.delete i) d S ≃ₗ[K] facePolyDeg A d (S.image (deleteEmb A i))`. -/
noncomputable def deletePolyEquiv (A : WeightedList K L) (i : Fin A.len) (d : ℕ)
    (S : Finset (Fin (A.delete i).len)) :
    facePolyDeg (A.delete i) d S ≃ₗ[K] facePolyDeg A d (S.image (deleteEmb A i)) := by
  have heq : faceIdeal (A.delete i) S = faceIdeal A (S.image (deleteEmb A i)) := faceIdeal_delete A i S
  let f : facePolyDeg (A.delete i) d S →ₗ[K] facePolyDeg A d (S.image (deleteEmb A i)) :=
    (Ideal.Quotient.factorₐ K (le_of_eq heq)).toLinearMap.restrict
      (p := facePolyDeg (A.delete i) d S) (q := facePolyDeg A d (S.image (deleteEmb A i)))
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, Ideal.Quotient.factor_mk (le_of_eq heq) x⟩)
  let g : facePolyDeg A d (S.image (deleteEmb A i)) →ₗ[K] facePolyDeg (A.delete i) d S :=
    (Ideal.Quotient.factorₐ K (le_of_eq heq.symm)).toLinearMap.restrict
      (p := facePolyDeg A d (S.image (deleteEmb A i))) (q := facePolyDeg (A.delete i) d S)
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, Ideal.Quotient.factor_mk (le_of_eq heq.symm) x⟩)
  exact LinearEquiv.ofLinearMap f g
    (by
      ext ⟨q, hq⟩
      rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
      change Ideal.Quotient.factor (le_of_eq heq)
        (Ideal.Quotient.factor (le_of_eq heq.symm)
          (Ideal.Quotient.mk (faceIdeal A (S.image (deleteEmb A i))) x)) =
        Ideal.Quotient.mk (faceIdeal A (S.image (deleteEmb A i))) x
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk])
    (by
      ext ⟨q, hq⟩
      rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
      change Ideal.Quotient.factor (le_of_eq heq.symm)
        (Ideal.Quotient.factor (le_of_eq heq)
          (Ideal.Quotient.mk (faceIdeal (A.delete i) S) x)) =
        Ideal.Quotient.mk (faceIdeal (A.delete i) S) x
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk])

lemma deletePolyEquiv_mk (A : WeightedList K L) (i : Fin A.len) (d : ℕ)
    (S : Finset (Fin (A.delete i).len)) (x : SymmetricAlgebra K L) (hx : x ∈ symPow K L d) :
    (deletePolyEquiv A i d S ⟨Ideal.Quotient.mk (faceIdeal (A.delete i) S) x, ⟨x, hx, rfl⟩⟩).1 =
      Ideal.Quotient.mk (faceIdeal A (S.image (deleteEmb A i))) x := by
  change Ideal.Quotient.factor (le_of_eq (faceIdeal_delete A i S))
    (Ideal.Quotient.mk (faceIdeal (A.delete i) S) x) =
    Ideal.Quotient.mk (faceIdeal A (S.image (deleteEmb A i))) x
  rw [Ideal.Quotient.factor_mk]

/-- Canonical linear equivalence `faceExt (A.delete i) k S ≃ₗ[K] faceExt A k (S.image (deleteEmb A i))`. -/
noncomputable def deleteExtEquiv (A : WeightedList K L) (i : Fin A.len) (k : ℕ)
    (S : Finset (Fin (A.delete i).len)) :
    faceExt (A.delete i) k S ≃ₗ[K] faceExt A k (S.image (deleteEmb A i)) :=
  let eQ := Submodule.quotEquivOfEq _ _ (faceSpan_delete A i S)
  LinearEquiv.ofLinearMap (exteriorPower.map k eQ.toLinearMap) (exteriorPower.map k eQ.symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have h : eQ.toLinearMap ∘ₗ eQ.symm.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp]
      have h : eQ.symm.toLinearMap ∘ₗ eQ.toLinearMap = LinearMap.id := by ext x; simp
      rw [h, exteriorPower.map_id])

/-- Canonical face term equivalence `faceTerm (A.delete i) d k S ≃ₗ[K] faceTerm A d k (S.image (deleteEmb A i))`. -/
noncomputable def deleteTermEquiv (A : WeightedList K L) (i : Fin A.len) (d k : ℕ)
    (S : Finset (Fin (A.delete i).len)) :
    faceTerm (A.delete i) d k S ≃ₗ[K] faceTerm A d k (S.image (deleteEmb A i)) :=
  TensorProduct.congr (deletePolyEquiv A i d S) (deleteExtEquiv A i k S)

lemma deleteTermEquiv_comm (A : WeightedList K L) (i : Fin A.len) (d k : ℕ)
    {S T : Finset (Fin (A.delete i).len)} (hST : S ⊆ T)
    (x : faceTerm (A.delete i) d k S) :
    faceTermRes A d k (Finset.image_subset_image hST) (deleteTermEquiv A i d k S x) =
      deleteTermEquiv A i d k T (faceTermRes (A.delete i) d k hST x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rcases a with ⟨qa, y, hy, rfl⟩
    simp only [deleteTermEquiv, TensorProduct.congr_tmul, faceTermRes, TensorProduct.map_tmul]
    refine congrArg₂ (· ⊗ₜ[K] ·) ?_ ?_
    · apply Subtype.ext
      change facePolyQuotRes A (Finset.image_subset_image hST)
          (Ideal.Quotient.factor (le_of_eq (faceIdeal_delete A i S))
            (Ideal.Quotient.mk (faceIdeal (A.delete i) S) y)) =
        Ideal.Quotient.factor (le_of_eq (faceIdeal_delete A i T))
          (facePolyQuotRes (A.delete i) hST (Ideal.Quotient.mk (faceIdeal (A.delete i) S) y))
      rw [Ideal.Quotient.factor_mk, facePolyQuotRes_mk, facePolyQuotRes_mk, Ideal.Quotient.factor_mk]
    · change (exteriorPower.map k (Submodule.factor _) ∘ₗ
          exteriorPower.map k (Submodule.quotEquivOfEq _ _ _).toLinearMap) b =
        (exteriorPower.map k (Submodule.quotEquivOfEq _ _ _).toLinearMap ∘ₗ
          exteriorPower.map k (Submodule.factor _)) b
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
      congr 2; ext v; rfl
  | add x y hx hy =>
    rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, LinearEquiv.map_add, hx, hy]

set_option maxHeartbeats 400000 in
/-- Order-preserving identification between `faceComplex (A.delete i) d k` and the downward-closed
quotient of `faceComplex A d k` on faces not containing `i`. -/
lemma hasNonzeroCohom_delete_iff_quotNotMem (A : WeightedList K L) (i : Fin A.len) (d k ℓ : ℕ) :
    HasNonzeroCohom (faceComplex (A.delete i) d k) ℓ ↔
      HasNonzeroCohom
        ((faceSystem A d k).quotOfUpward (fun S => i ∈ S) (fun hST hi => hST hi)).toCochainComplex ℓ := by
  let Q := (faceSystem A d k).quotOfUpward (fun S => i ∈ S) (fun hST hi => hST hi)
  have himg_card : ∀ S : Finset (Fin (A.delete i).len), (S.image (deleteEmb A i)).card = S.card :=
    fun S => Finset.card_image_of_injective S (deleteEmb A i).injective
  have himg_notMem : ∀ S : Finset (Fin (A.delete i).len), i ∉ S.image (deleteEmb A i) := by
    intro S hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact deleteEmb_ne A i j hj
  have hpre : ∀ T : Finset (Fin A.len), i ∉ T →
      ∃ S : Finset (Fin (A.delete i).len), S.image (deleteEmb A i) = T := by
    intro T hiT
    refine ⟨Finset.univ.filter (fun j => deleteEmb A i j ∈ T), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hxT
      have hne : x ≠ i := fun h => hiT (h ▸ hxT)
      have hmem : x ∈ Set.range (deleteEmb A i) := by
        rw [range_deleteEmb]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, hxT, rfl⟩
  let Φ : ∀ j, Q.toCochainComplex.obj j →ₗ[K] (faceComplex (A.delete i) d k).obj j := fun j =>
    { toFun := fun y S => (deleteTermEquiv A i d k S.1).symm
        (y ⟨S.1.image (deleteEmb A i), by rw [himg_card, S.2.1],
          (isFace_delete_iff A i S.1).mp S.2.2, himg_notMem S.1⟩)
      map_add' := fun y₁ y₂ => by
        funext S
        let T' : Q.ValidFace j := ⟨S.1.image (deleteEmb A i), by rw [himg_card, S.2.1],
          (isFace_delete_iff A i S.1).mp S.2.2, himg_notMem S.1⟩
        exact LinearEquiv.map_add (deleteTermEquiv A i d k S.1).symm (y₁ T') (y₂ T')
      map_smul' := fun c y => by
        funext S
        let T' : Q.ValidFace j := ⟨S.1.image (deleteEmb A i), by rw [himg_card, S.2.1],
          (isFace_delete_iff A i S.1).mp S.2.2, himg_notMem S.1⟩
        exact LinearEquiv.map_smul (deleteTermEquiv A i d k S.1).symm c (y T') }
  have hbij : ∀ j, Function.Bijective (Φ j) := by
    intro j
    constructor
    · intro y₁ y₂ hy
      funext T
      obtain ⟨S, hST⟩ := hpre T.1 T.2.2.2
      have hScard : S.card = j := by rw [← himg_card S, hST, T.2.1]
      have hSface : IsFace (A.delete i) S := (isFace_delete_iff A i S).mpr (hST.symm ▸ T.2.2.1)
      have hpt := congr_fun hy ⟨S, hScard, hSface⟩
      let T' : Q.ValidFace j := ⟨S.image (deleteEmb A i), by rw [himg_card, hScard],
        (isFace_delete_iff A i S).mp hSface, himg_notMem S⟩
      have hpt' : (deleteTermEquiv A i d k S).symm (y₁ T') = (deleteTermEquiv A i d k S).symm (y₂ T') := hpt
      have hpt2 := (deleteTermEquiv A i d k S).symm.injective hpt'
      have hTeq : T' = T := Subtype.ext hST
      exact hTeq ▸ hpt2
    · intro x
      have hex : ∀ T : Q.ValidFace j, ∃ v : faceTerm A d k T.1,
          ∀ (S : Finset (Fin (A.delete i).len)) (hScard : S.card = j)
            (hSface : IsFace (A.delete i) S) (hEq : S.image (deleteEmb A i) = T.1),
            (deleteTermEquiv A i d k S).symm (hEq.symm ▸ v) = x ⟨S, hScard, hSface⟩ := by
        intro T
        obtain ⟨S₀, hST⟩ := hpre T.1 T.2.2.2
        have hS₀card : S₀.card = j := by rw [← himg_card S₀, hST, T.2.1]
        have hS₀face : IsFace (A.delete i) S₀ := (isFace_delete_iff A i S₀).mpr (hST.symm ▸ T.2.2.1)
        refine ⟨hST ▸ deleteTermEquiv A i d k S₀ (x ⟨S₀, hS₀card, hS₀face⟩), ?_⟩
        intro S hScard hSface hEq
        have hSS₀ : S = S₀ := by
          ext r
          have hmem : deleteEmb A i r ∈ S.image (deleteEmb A i) ↔
              deleteEmb A i r ∈ S₀.image (deleteEmb A i) := by rw [hEq, hST]
          simpa [Finset.mem_image, (deleteEmb A i).injective.eq_iff] using hmem
        subst hSS₀
        have hcast_id : ∀ {U₁ U₂ : Finset (Fin A.len)} (h : U₁ = U₂) (v : faceTerm A d k U₁),
            (h.symm ▸ (h ▸ v : faceTerm A d k U₂)) = v := by rintro _ _ rfl v; rfl
        rw [hcast_id hST]
        exact LinearEquiv.symm_apply_apply (deleteTermEquiv A i d k S) (x ⟨S, hScard, hSface⟩)
      choose y hy using hex
      refine ⟨y, ?_⟩
      funext S
      exact hy ⟨S.1.image (deleteEmb A i), by rw [himg_card, S.2.1],
        (isFace_delete_iff A i S.1).mp S.2.2, himg_notMem S.1⟩ S.1 S.2.1 S.2.2 rfl
  let E : ∀ j, Q.toCochainComplex.obj j ≃ₗ[K] (faceComplex (A.delete i) d k).obj j :=
    fun j => LinearEquiv.ofBijective (Φ j) (hbij j)
  symm
  refine CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ
  intro j y
  funext T
  have hTcard : (T.1.image (deleteEmb A i)).card = j + 1 := by rw [himg_card, T.2.1]
  let T' : Q.ValidFace (j + 1) := ⟨T.1.image (deleteEmb A i), hTcard,
    (isFace_delete_iff A i T.1).mp T.2.2, himg_notMem T.1⟩
  have hlhs : ((faceComplex (A.delete i) d k).d j (E j y)) T =
      ∑ r ∈ T.1.attach,
        if h : IsFace (A.delete i) (T.1.erase r.1) then
          faceSign K T.1 r.1 • faceTermRes (A.delete i) d k (Finset.erase_subset r.1 T.1)
            ((deleteTermEquiv A i d k (T.1.erase r.1)).symm
              (y ⟨(T.1.erase r.1).image (deleteEmb A i),
                by rw [himg_card, FaceSystem.card_erase_of_valid T r],
                show Q.valid ((T.1.erase r.1).image (deleteEmb A i)) from
                  ⟨(isFace_delete_iff A i _).mp h, himg_notMem _⟩⟩))
        else 0 :=
    FaceSystem.toCochainComplex_d_apply (faceSystem (A.delete i) d k) j (E j y) T
  have hrhs : E (j + 1) (Q.toCochainComplex.d j y) T =
      (deleteTermEquiv A i d k T.1).symm.toLinearMap
        (∑ z ∈ (T.1.image (deleteEmb A i)).attach,
          if h : Q.valid ((T.1.image (deleteEmb A i)).erase z.1) then
            faceSign K (T.1.image (deleteEmb A i)) z.1 •
              faceTermRes A d k (Finset.erase_subset z.1 (T.1.image (deleteEmb A i)))
                (y ⟨(T.1.image (deleteEmb A i)).erase z.1,
                  FaceSystem.card_erase_of_valid T' z, h⟩)
          else 0) := by
    change (deleteTermEquiv A i d k T.1).symm (Q.toCochainComplex.d j y T') = _
    rw [FaceSystem.toCochainComplex_d_apply]
    rfl
  rw [hlhs, hrhs, map_sum]
  refine Finset.sum_bij (fun r _ => ⟨deleteEmb A i r.1, Finset.mem_image_of_mem _ r.2⟩) ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_attach _ _
  · intro r₁ _ r₂ _ h
    have h1 : deleteEmb A i r₁.1 = deleteEmb A i r₂.1 := Subtype.mk.inj h
    exact Subtype.ext ((deleteEmb A i).injective h1)
  · intro z _
    rcases Finset.mem_image.mp z.2 with ⟨r, hr, hzr⟩
    exact ⟨⟨r, hr⟩, Finset.mem_attach _ _, Subtype.ext hzr⟩
  · intro r _
    have herase : (T.1.image (deleteEmb A i)).erase (deleteEmb A i r.1) =
        (T.1.erase r.1).image (deleteEmb A i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩
        exact ⟨a, ⟨fun h => hne (congrArg (deleteEmb A i) h), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h => hne ((deleteEmb A i).injective h), a, ha, rfl⟩
    have hsign : faceSign K (T.1.image (deleteEmb A i)) (deleteEmb A i r.1) = faceSign K T.1 r.1 := by
      unfold faceSign
      congr 1
      have hfilt : (T.1.image (deleteEmb A i)).filter (· < deleteEmb A i r.1) =
          (T.1.filter (· < r.1)).image (deleteEmb A i) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hlt⟩; exact ⟨a, ⟨ha, (deleteEmb A i).lt_iff_lt.mp hlt⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (deleteEmb A i).lt_iff_lt.mpr hlt⟩
      rw [hfilt, Finset.card_image_of_injective _ (deleteEmb A i).injective]
    by_cases hF : IsFace (A.delete i) (T.1.erase r.1)
    · have hQ : Q.valid ((T.1.image (deleteEmb A i)).erase (deleteEmb A i r.1)) := by
        change IsFace A _ ∧ i ∉ _
        rw [herase]; exact ⟨(isFace_delete_iff A i _).mp hF, himg_notMem _⟩
      rw [dite_eq_left_of_eq_true (eq_true hF), dite_eq_left_of_eq_true (eq_true hQ), hsign]
      change faceSign K T.1 r.1 • _ = (deleteTermEquiv A i d k T.1).symm (faceSign K T.1 r.1 • _)
      rw [LinearEquiv.map_smul (deleteTermEquiv A i d k T.1).symm]
      congr 1
      have hQimg : Q.valid ((T.1.erase r.1).image (deleteEmb A i)) :=
        ⟨(isFace_delete_iff A i _).mp hF, himg_notMem _⟩
      let v : faceTerm A d k ((T.1.erase r.1).image (deleteEmb A i)) :=
        y ⟨(T.1.erase r.1).image (deleteEmb A i),
          by rw [himg_card, FaceSystem.card_erase_of_valid T r], hQimg⟩
      have hres_symm : faceTermRes (A.delete i) d k (Finset.erase_subset r.1 T.1)
          ((deleteTermEquiv A i d k (T.1.erase r.1)).symm v) =
          (deleteTermEquiv A i d k T.1).symm
            (faceTermRes A d k (Finset.image_subset_image (Finset.erase_subset r.1 T.1)) v) := by
        apply (deleteTermEquiv A i d k T.1).injective
        rw [← deleteTermEquiv_comm,
          LinearEquiv.apply_symm_apply (deleteTermEquiv A i d k T.1),
          LinearEquiv.apply_symm_apply (deleteTermEquiv A i d k (T.1.erase r.1))]
      change faceTermRes (A.delete i) d k (Finset.erase_subset r.1 T.1)
          ((deleteTermEquiv A i d k (T.1.erase r.1)).symm v) = _
      rw [hres_symm]
      congr 1
      have hcongr_y : ∀ {U₁ U₂ : Finset (Fin A.len)} (hU : U₁ = U₂)
          (h1 : U₁ ⊆ T.1.image (deleteEmb A i)) (h2 : U₂ ⊆ T.1.image (deleteEmb A i))
          (hc1 : U₁.card = j) (hv1 : Q.valid U₁) (hc2 : U₂.card = j) (hv2 : Q.valid U₂),
          faceTermRes A d k h1 (y ⟨U₁, hc1, hv1⟩) = faceTermRes A d k h2 (y ⟨U₂, hc2, hv2⟩) := by
        rintro _ _ rfl _ _ _ _ _ _; rfl
      dsimp only [v]
      exact hcongr_y herase.symm _ _ (by rw [himg_card, FaceSystem.card_erase_of_valid T r]) hQimg
        (FaceSystem.card_erase_of_valid T' ⟨deleteEmb A i r.1, Finset.mem_image_of_mem _ r.2⟩) hQ
    · have hQ : ¬ Q.valid ((T.1.image (deleteEmb A i)).erase (deleteEmb A i r.1)) := by
        intro hq
        have hf : IsFace A ((T.1.image (deleteEmb A i)).erase (deleteEmb A i r.1)) := hq.1
        rw [herase] at hf; exact hF ((isFace_delete_iff A i _).mpr hf)
      rw [dite_eq_right_of_eq_false (eq_false hF), dite_eq_right_of_eq_false (eq_false hQ)]
      exact (LinearEquiv.map_zero (deleteTermEquiv A i d k T.1).symm).symm

/-- A weighted list is simple if distinct indices generate distinct lines. -/
def WeightedList.Simple (A : WeightedList K L) : Prop :=
  ∀ i j : Fin A.len, i ≠ j → K ∙ A.vec i ≠ K ∙ A.vec j

/-- **Section 3.4 (Parallel labels)**:
If `i ≠ j` generate the same line with `A.wt i ≤ A.wt j`, then nonzero `H^ℓ(C_{d,k}(A; L))`
yields either free deletion of `i` or parallel contraction of `{i}`. -/
lemma pivot_parallel [Module.Finite K L] (A : WeightedList K L) (d k ℓ : ℕ)
    (i : Fin A.len)
    (hH : HasNonzeroCohom (faceComplex A d k) ℓ) :
    HasNonzeroCohom (faceComplex (A.delete i) d k) ℓ ∨
      (1 ≤ ℓ ∧ ∃ t ≤ d, HasNonzeroCohom (faceComplex (A.contract {i}) (d - t) k) (ℓ - 1)) := by
  obtain ⟨f, g, hses⟩ := FaceSystem.exists_ses_of_upward (faceSystem A d k)
    (fun S => i ∈ S) (fun hST hi => hST hi)
  rcases CochainComplex.hasNonzeroCohom_middle_of_ses hses hH with hsub | hquot
  · right
    have hI : IsFace A ({i} : Finset (Fin A.len)) := isFace_singleton A i
    have hsub' : HasNonzeroCohom
        ((faceSystem A d k).subOfUpward (fun S => {i} ⊆ S) (fun hST hIS => hIS.trans hST)).toCochainComplex ℓ := by
      have hpred : (fun S : Finset (Fin A.len) => i ∈ S) = (fun S => {i} ⊆ S) := by
        funext S; exact propext Finset.singleton_subset_iff.symm
      have hsys : ∀ (P₁ P₂ : Finset (Fin A.len) → Prop)
          (h₁ : ∀ {S T}, S ⊆ T → P₁ S → P₁ T) (h₂ : ∀ {S T}, S ⊆ T → P₂ S → P₂ T),
          P₁ = P₂ → (faceSystem A d k).subOfUpward P₁ h₁ = (faceSystem A d k).subOfUpward P₂ h₂ := by
        rintro P _ h₁ h₂ rfl; rfl
      exact hsys _ _ _ _ hpred ▸ hsub
    have hcon := hasNonzeroCohom_contract_of_subContains A {i} hI d k ℓ hsub'
    simpa using hcon
  · left
    exact (hasNonzeroCohom_delete_iff_quotNotMem A i d k ℓ).mpr hquot

end DeletionAndParallel

/-! ## Section 2: Tensor-Kernel Short Exact Sequence, Polynomial Multiplication, and Exterior Wedging -/

section TensorKernelAndExactness

variable {K : Type uK} [Field K]

/-- Left-tensoring a short exact sequence of `K`-vector spaces preserves short exactness. -/
lemma lTensor_shortExact
    {A B C : Type u} {E : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    [AddCommGroup E] [Module K E]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ x : B, g x = 0 ↔ ∃ a : A, f a = x) :
    Function.Injective (f.lTensor E) ∧
    Function.Surjective (g.lTensor E) ∧
    ∀ x : E ⊗[K] B, g.lTensor E x = 0 ↔ ∃ a : E ⊗[K] A, f.lTensor E a = x := by
  obtain ⟨hf', hg', hex'⟩ := rTensor_shortExact (E := E) f g hf hg hex
  have hfl : ∀ a : E ⊗[K] A, f.lTensor E a =
      TensorProduct.comm K B E (f.rTensor E (TensorProduct.comm K E A a)) := by
    intro a; induction a using TensorProduct.inductionOn with
    | tmul e a => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hgl : ∀ x : E ⊗[K] B, g.lTensor E x =
      TensorProduct.comm K C E (g.rTensor E (TensorProduct.comm K E B x)) := by
    intro x; induction x using TensorProduct.inductionOn with
    | tmul e b => simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ h
    rw [hfl, hfl] at h
    exact (TensorProduct.comm K E A).injective (hf' ((TensorProduct.comm K B E).injective h))
  · intro z
    obtain ⟨y, hy⟩ := hg' ((TensorProduct.comm K C E).symm z)
    refine ⟨(TensorProduct.comm K E B).symm y, ?_⟩
    rw [hgl, LinearEquiv.apply_symm_apply, hy, LinearEquiv.apply_symm_apply]
  · intro x
    rw [hgl]
    constructor
    · intro hx
      have h0 : g.rTensor E (TensorProduct.comm K E B x) = 0 :=
        (TensorProduct.comm K C E).injective (by rw [hx, map_zero])
      obtain ⟨a', ha'⟩ := (hex' _).mp h0
      refine ⟨(TensorProduct.comm K E A).symm a', ?_⟩
      rw [hfl, LinearEquiv.apply_symm_apply, ha', ← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      have hcommB : ∀ z : B ⊗[K] E, TensorProduct.comm K E B (TensorProduct.comm K B E z) = z := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul b e => rfl
        | add u v hu hv => rw [map_add, map_add, hu, hv]
      rw [hfl, hcommB]
      have h0 := (hex' (f.rTensor E (TensorProduct.comm K E A a))).mpr ⟨_, rfl⟩
      rw [h0, map_zero]

/-- Canonical equivalence `P₂ ⊗ ker q ≃ₗ[K] ker (q.lTensor P₂)`. -/
noncomputable def tensorKerEquiv
    {P₂ : Type*} {E₁ E₂ : Type u}
    [AddCommGroup P₂] [Module K P₂]
    [AddCommGroup E₁] [Module K E₁]
    [AddCommGroup E₂] [Module K E₂]
    (q : E₁ →ₗ[K] E₂) (hq : Function.Surjective q) :
    (P₂ ⊗[K] LinearMap.ker q) ≃ₗ[K] LinearMap.ker (q.lTensor P₂) := by
  have hses := lTensor_shortExact (E := P₂) (LinearMap.ker q).subtype q
    Subtype.val_injective hq (fun x => by
      simp only [Submodule.coe_subtype]
      constructor
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩; exact ha)
  let inc : (P₂ ⊗[K] LinearMap.ker q) →ₗ[K] LinearMap.ker (q.lTensor P₂) :=
    ((LinearMap.ker q).subtype.lTensor P₂).codRestrict (LinearMap.ker (q.lTensor P₂))
      (fun a => (hses.2.2 _).mpr ⟨a, rfl⟩)
  refine LinearEquiv.ofBijective inc ⟨?_, ?_⟩
  · intro a₁ a₂ h
    exact hses.1 (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := (hses.2.2 x).mp hx
    exact ⟨a, Subtype.ext ha⟩

/-- Canonical short exact sequence `0 → (ker p) ⊗ E₁ → ker (p ⊗ q) → P₂ ⊗ (ker q) → 0`
for surjective linear maps `p : P₁ →ₗ[K] P₂` and `q : E₁ →ₗ[K] E₂`. -/
noncomputable def kerTensorEmb
    {P₁ P₂ E₁ E₂ : Type*}
    [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    (p : P₁ →ₗ[K] P₂) (q : E₁ →ₗ[K] E₂) :
    (LinearMap.ker p ⊗[K] E₁) →ₗ[K] LinearMap.ker (TensorProduct.map p q) :=
  ((LinearMap.ker p).subtype.rTensor E₁).codRestrict (LinearMap.ker (TensorProduct.map p q))
    (fun a => by
      induction a using TensorProduct.inductionOn with
      | tmul x e =>
        change TensorProduct.map p q (x.1 ⊗ₜ[K] e) = 0
        rw [TensorProduct.map_tmul, LinearMap.mem_ker.mp x.2, TensorProduct.zero_tmul]
      | add u v hu hv =>
        rw [map_add]
        exact Submodule.add_mem _ hu hv)

noncomputable def kerTensorProj
    {P₁ : Type*} {P₂ : Type*} {E₁ E₂ : Type u}
    [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    (p : P₁ →ₗ[K] P₂) (q : E₁ →ₗ[K] E₂) (hq : Function.Surjective q) :
    LinearMap.ker (TensorProduct.map p q) →ₗ[K] (P₂ ⊗[K] LinearMap.ker q) :=
  (tensorKerEquiv q hq).symm.toLinearMap ∘ₗ
    ((p.rTensor E₁).comp (LinearMap.ker (TensorProduct.map p q)).subtype).codRestrict
      (LinearMap.ker (q.lTensor P₂))
      (fun x => by
        change q.lTensor P₂ (p.rTensor E₁ x.1) = 0
        have hcomp : q.lTensor P₂ ∘ₗ p.rTensor E₁ = TensorProduct.map p q := by
          ext u e; rfl
        rw [← LinearMap.comp_apply, hcomp]
        exact x.2)

lemma ker_tensorProduct_map_ses
    {P₁ P₂ E₁ E₂ : Type u}
    [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    (p : P₁ →ₗ[K] P₂) (q : E₁ →ₗ[K] E₂)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    Function.Injective (kerTensorEmb p q) ∧
    Function.Surjective (kerTensorProj p q hq) ∧
    ∀ x : LinearMap.ker (TensorProduct.map p q),
      kerTensorProj p q hq x = 0 ↔ ∃ a : LinearMap.ker p ⊗[K] E₁, kerTensorEmb p q a = x := by
  have hsesP := rTensor_shortExact (E := E₁) (LinearMap.ker p).subtype p
    Subtype.val_injective hp (fun x => by
      simp only [Submodule.coe_subtype]
      constructor
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩; exact ha)
  have hcomp : q.lTensor P₂ ∘ₗ p.rTensor E₁ = TensorProduct.map p q := by
    ext u e; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ h
    exact hsesP.1 (congrArg Subtype.val h)
  · intro z
    obtain ⟨y, hy⟩ := hsesP.2.1 (tensorKerEquiv q hq z).1
    have hy_ker : y ∈ LinearMap.ker (TensorProduct.map p q) := by
      change TensorProduct.map p q y = 0
      rw [← hcomp, LinearMap.comp_apply, hy]
      exact (tensorKerEquiv q hq z).2
    refine ⟨⟨y, hy_ker⟩, ?_⟩
    apply (tensorKerEquiv q hq).injective
    dsimp only [kerTensorProj, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext hy
  · intro x
    constructor
    · intro hx
      have h0 : p.rTensor E₁ x.1 = 0 := by
        have h1 := congrArg (fun z => (tensorKerEquiv q hq z).1) hx
        dsimp only [kerTensorProj, LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
        rw [LinearEquiv.apply_symm_apply, map_zero] at h1
        exact h1
      obtain ⟨a, ha⟩ := (hsesP.2.2 x.1).mp h0
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      apply (tensorKerEquiv q hq).injective
      dsimp only [kerTensorProj, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply, map_zero]
      apply Subtype.ext
      exact (hsesP.2.2 _).mpr ⟨a, rfl⟩

/-- Naturality of `kerTensorEmb` and `kerTensorProj`. -/
lemma kerTensor_natural
    {P₁ P₂ E₁ E₂ P₁' P₂' E₁' E₂' : Type u}
    [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
    [AddCommGroup E₁] [Module K E₁] [AddCommGroup E₂] [Module K E₂]
    [AddCommGroup P₁'] [Module K P₁'] [AddCommGroup P₂'] [Module K P₂']
    [AddCommGroup E₁'] [Module K E₁'] [AddCommGroup E₂'] [Module K E₂']
    (p : P₁ →ₗ[K] P₂) (q : E₁ →ₗ[K] E₂) (hq : Function.Surjective q)
    (p' : P₁' →ₗ[K] P₂') (q' : E₁' →ₗ[K] E₂') (hq' : Function.Surjective q')
    (α : P₁ →ₗ[K] P₁') (β : P₂ →ₗ[K] P₂') (γ : E₁ →ₗ[K] E₁') (δ : E₂ →ₗ[K] E₂')
    (hαβ : p' ∘ₗ α = β ∘ₗ p) (hγδ : q' ∘ₗ γ = δ ∘ₗ q) :
    let αK : LinearMap.ker p →ₗ[K] LinearMap.ker p' :=
      (α.comp (LinearMap.ker p).subtype).codRestrict _ (fun x => by
        change p' (α x.1) = 0
        rw [← LinearMap.comp_apply, hαβ, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero])
    let γK : LinearMap.ker q →ₗ[K] LinearMap.ker q' :=
      (γ.comp (LinearMap.ker q).subtype).codRestrict _ (fun x => by
        change q' (γ x.1) = 0
        rw [← LinearMap.comp_apply, hγδ, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero])
    let midMap : LinearMap.ker (TensorProduct.map p q) →ₗ[K] LinearMap.ker (TensorProduct.map p' q') :=
      ((TensorProduct.map α γ).comp (LinearMap.ker (TensorProduct.map p q)).subtype).codRestrict _
        (fun x => by
          change TensorProduct.map p' q' (TensorProduct.map α γ x.1) = 0
          have hsq : TensorProduct.map p' q' ∘ₗ TensorProduct.map α γ =
              TensorProduct.map β δ ∘ₗ TensorProduct.map p q := by
            ext u e
            change p' (α u) ⊗ₜ[K] q' (γ e) = β (p u) ⊗ₜ[K] δ (q e)
            have h1 : p' (α u) = β (p u) := LinearMap.congr_fun hαβ u
            have h2 : q' (γ e) = δ (q e) := LinearMap.congr_fun hγδ e
            rw [h1, h2]
          rw [← LinearMap.comp_apply, hsq, LinearMap.comp_apply, LinearMap.mem_ker.mp x.2, map_zero])
    (∀ a, midMap (kerTensorEmb p q a) = kerTensorEmb p' q' (TensorProduct.map αK γ a)) ∧
    (∀ x, TensorProduct.map β γK (kerTensorProj p q hq x) = kerTensorProj p' q' hq' (midMap x)) := by
  intro αK γK midMap
  constructor
  · intro a
    apply Subtype.ext
    induction a using TensorProduct.inductionOn with
    | tmul u e => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, hx, hy]
  · intro x
    apply (tensorKerEquiv q' hq').injective
    apply Subtype.ext
    have hproj' : (tensorKerEquiv q' hq' (kerTensorProj p' q' hq' (midMap x))).1 =
        p'.rTensor E₁' (TensorProduct.map α γ x.1) := by
      dsimp only [kerTensorProj, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hproj']
    have hlhs : (tensorKerEquiv q' hq' (TensorProduct.map β γK (kerTensorProj p q hq x))).1 =
        TensorProduct.map β γ (tensorKerEquiv q hq (kerTensorProj p q hq x)).1 := by
      set z := kerTensorProj p q hq x
      induction z using TensorProduct.inductionOn with
      | tmul u e => rfl
      | add a b ha hb =>
        rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, ha, hb]
    rw [hlhs]
    have hproj : (tensorKerEquiv q hq (kerTensorProj p q hq x)).1 = p.rTensor E₁ x.1 := by
      dsimp only [kerTensorProj, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [LinearEquiv.apply_symm_apply]; rfl
    rw [hproj]
    have hsq : TensorProduct.map β γ ∘ₗ p.rTensor E₁ =
        p'.rTensor E₁' ∘ₗ TensorProduct.map α γ := by
      ext u e
      change β (p u) ⊗ₜ[K] γ e = p' (α u) ⊗ₜ[K] γ e
      have h1 : p' (α u) = β (p u) := LinearMap.congr_fun hαβ u
      rw [h1]
    exact LinearMap.congr_fun hsq x.1

/-! ### Polynomial Multiplication Exactness on a Nonspanning Face -/

variable {L : Type u} [AddCommGroup L] [Module K L] [Module.Finite K L]

/-- Multiplication by `(ι (A.vec i₀))^{A.wt i₀}` mapping `facePolyDeg B (d - b₀) S →ₗ facePolyDeg B d S`. -/
noncomputable def mulPowFacePoly (A : WeightedList K L) (i₀ : Fin A.len) (d : ℕ) (hb : A.wt i₀ ≤ d)
    (S : Finset (Fin (A.delete i₀).len)) :
    facePolyDeg (A.delete i₀) (d - A.wt i₀) S →ₗ[K] facePolyDeg (A.delete i₀) d S :=
  let u₀ := (Ideal.Quotient.mk (faceIdeal (A.delete i₀) S)
    ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ (A.wt i₀)))
  (LinearMap.mulLeft K u₀).restrict
    (p := facePolyDeg (A.delete i₀) (d - A.wt i₀) S)
    (q := facePolyDeg (A.delete i₀) d S)
    (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨(SymmetricAlgebra.ι K L (A.vec i₀)) ^ (A.wt i₀) * y, ?_, ?_⟩
      · have h1 : (SymmetricAlgebra.ι K L (A.vec i₀)) ^ (A.wt i₀) ∈ symPow K L (A.wt i₀) := by
          simpa using pow_mem_symPow K L (ι_mem_symPow_one K L (A.vec i₀)) (A.wt i₀)
        have h2 := mul_mem_symPow K L h1 hy
        rwa [Nat.add_sub_cancel' hb] at h2
      · change Ideal.Quotient.mk (faceIdeal (A.delete i₀) S)
            ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀ * y) =
          Ideal.Quotient.mk (faceIdeal (A.delete i₀) S)
            ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) *
          Ideal.Quotient.mk (faceIdeal (A.delete i₀) S) y
        rw [map_mul])

omit [Module.Finite K L] in
lemma mulPowFacePoly_comm (A : WeightedList K L) (i₀ : Fin A.len) (d : ℕ) (hb : A.wt i₀ ≤ d)
    {S T : Finset (Fin (A.delete i₀).len)} (hST : S ⊆ T)
    (x : facePolyDeg (A.delete i₀) (d - A.wt i₀) S) :
    facePolyDegRes (A.delete i₀) d hST (mulPowFacePoly A i₀ d hb S x) =
      mulPowFacePoly A i₀ d hb T (facePolyDegRes (A.delete i₀) (d - A.wt i₀) hST x) := by
  apply Subtype.ext
  rcases x with ⟨q, y, hy, rfl⟩
  change facePolyQuotRes (A.delete i₀) hST
      (Ideal.Quotient.mk _ ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) * Ideal.Quotient.mk _ y) =
    Ideal.Quotient.mk _ ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) *
      facePolyQuotRes (A.delete i₀) hST (Ideal.Quotient.mk _ y)
  rw [map_mul, facePolyQuotRes_mk, facePolyQuotRes_mk]

/-- Exactness of polynomial restriction `(R_S)_d → (R_{S + i₀})_d` on a nonspanning face `S`
(when `insert i₀ (S.image (deleteEmb A i₀))` is independent). -/
lemma poly_nonspan_exact (A : WeightedList K L) (i₀ : Fin A.len) (d : ℕ)
    (S : Finset (Fin (A.delete i₀).len))
    (hS0 : IsFace A (insert i₀ (S.image (deleteEmb A i₀)))) :
    let polyRes : facePolyDeg (A.delete i₀) d S →ₗ[K]
        facePolyDeg A d (insert i₀ (S.image (deleteEmb A i₀))) :=
      facePolyDegRes A d (Finset.subset_insert i₀ _) ∘ₗ (deletePolyEquiv A i₀ d S).toLinearMap
    Function.Surjective polyRes ∧
    (d < A.wt i₀ → Function.Injective polyRes) ∧
    (∀ hb : A.wt i₀ ≤ d,
      Function.Injective (mulPowFacePoly A i₀ d hb S) ∧
      ∀ x : facePolyDeg (A.delete i₀) d S,
        polyRes x = 0 ↔ ∃ y : facePolyDeg (A.delete i₀) (d - A.wt i₀) S,
          mulPowFacePoly A i₀ d hb S y = x) := by
  classical
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  let T := insert i₀ (S.image emb)
  let polyRes : facePolyDeg B d S →ₗ[K] facePolyDeg A d T :=
    facePolyDegRes A d (Finset.subset_insert i₀ _) ∘ₗ (deletePolyEquiv A i₀ d S).toLinearMap
  have hpolyRes_mk : ∀ (x : SymmetricAlgebra K L) (hx : x ∈ symPow K L d),
      (polyRes ⟨Ideal.Quotient.mk (faceIdeal B S) x, ⟨x, hx, rfl⟩⟩).1 =
        Ideal.Quotient.mk (faceIdeal A T) x := by
    intro x hx
    change facePolyQuotRes A (Finset.subset_insert i₀ (S.image emb))
      (Ideal.Quotient.factor (le_of_eq (faceIdeal_delete A i₀ S))
        (Ideal.Quotient.mk (faceIdeal B S) x)) = _
    rw [Ideal.Quotient.factor_mk, facePolyQuotRes_mk]
  have hsurj : Function.Surjective polyRes := by
    rintro ⟨q, x, hx, rfl⟩
    exact ⟨⟨Ideal.Quotient.mk (faceIdeal B S) x, ⟨x, hx, rfl⟩⟩, Subtype.ext (hpolyRes_mk x hx)⟩
  -- Build adapted basis of L extending T = insert i₀ (S.image emb)
  obtain ⟨R_T, hR_T⟩ := Submodule.exists_isCompl (faceSpan A T)
  let r := Module.finrank K R_T
  let bT_span : Basis T K (faceSpan A T) := faceSpanBasis A T hS0
  let bL_raw : Basis (T ⊕ Fin r) K L :=
    (bT_span.prod (Module.finBasis K R_T)).map (Submodule.prodEquivOfIsCompl (faceSpan A T) R_T hR_T)
  -- Reindex T ≃ Unit ⊕ S
  have hi₀_not : i₀ ∉ S.image emb := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩; exact deleteEmb_ne A i₀ j hj
  let eT : Unit ⊕ S ≃ T :=
    { toFun := Sum.elim (fun _ => ⟨i₀, Finset.mem_insert_self i₀ _⟩)
        (fun j => ⟨emb j.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.2)⟩)
      invFun := fun x =>
        if hx : x.1 = i₀ then Sum.inl ()
        else
          have hmem : x.1 ∈ S.image emb := (Finset.mem_insert.mp x.2).resolve_left hx
          Sum.inr ⟨(Finset.mem_image.mp hmem).choose, (Finset.mem_image.mp hmem).choose_spec.1⟩
      left_inv := fun z => by
        cases z with
        | inl u => cases u; simp
        | inr j =>
          have hne : emb j.1 ≠ i₀ := deleteEmb_ne A i₀ j.1
          dsimp only [Sum.elim_inr]
          rw [dite_eq_right_of_eq_false (eq_false hne)]
          congr 1
          apply Subtype.ext
          exact emb.injective (Finset.mem_image.mp
            (Finset.mem_image_of_mem emb j.2)).choose_spec.2
      right_inv := fun x => by
        by_cases hx : x.1 = i₀
        · simp [hx]; exact Subtype.ext hx.symm
        · simp only [dite_eq_right_of_eq_false (eq_false hx), Sum.elim_inr]
          apply Subtype.ext
          exact (Finset.mem_image.mp ((Finset.mem_insert.mp x.2).resolve_left hx)).choose_spec.2 }
  let bL : Basis ((Unit ⊕ S) ⊕ Fin r) K L := bL_raw.reindex (Equiv.sumCongr eT.symm (Equiv.refl _))
  have hbL_0 : bL (Sum.inl (Sum.inl ())) = A.vec i₀ := by
    simp only [bL, bL_raw, Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.symm_symm, Sum.map_inl, eT, Equiv.coe_fn_mk, Sum.elim_inl,
      Basis.map_apply, Basis.prod_apply, bT_span]
    change ((faceSpanBasis A T hS0 ⟨i₀, Finset.mem_insert_self i₀ _⟩ : faceSpan A T) : L) + (0 : R_T) = A.vec i₀
    simp [faceSpanBasis_apply]
  have hbL_S : ∀ j : S, bL (Sum.inl (Sum.inr j)) = B.vec j.1 := by
    intro j
    simp only [bL, bL_raw, Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.symm_symm, Sum.map_inl, eT, Equiv.coe_fn_mk, Sum.elim_inr,
      Basis.map_apply, Basis.prod_apply, bT_span]
    change ((faceSpanBasis A T hS0 ⟨emb j.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.2)⟩ :
      faceSpan A T) : L) + (0 : R_T) = B.vec j.1
    simp [faceSpanBasis_apply, B, emb]
  let φ := SymmetricAlgebra.equivMvPolynomial bL
  let capS : ((Unit ⊕ S) ⊕ Fin r) → Option ℕ :=
    Sum.elim (Sum.elim (fun _ => none) (fun j => some (B.wt j.1))) (fun _ => none)
  let capT : ((Unit ⊕ S) ⊕ Fin r) → Option ℕ :=
    Sum.elim (Sum.elim (fun _ => some (A.wt i₀)) (fun j => some (B.wt j.1))) (fun _ => none)
  have hmapS : Ideal.map φ.toRingHom (faceIdeal B S) = truncIdeal K capS := by
    unfold faceIdeal truncIdeal
    rw [Ideal.map_span]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, capS]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨Sum.inl (Sum.inr ⟨j, hj⟩), B.wt j, rfl, ?_⟩
      change φ ((SymmetricAlgebra.ι K L (B.vec j)) ^ B.wt j) = _
      rw [map_pow, ← hbL_S ⟨j, hj⟩]
      exact congrArg (· ^ B.wt j) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
    · rintro ⟨z, b, hb, rfl⟩
      rcases z with (u | j) | k
      · simp at hb
      · simp only [Sum.elim_inl, Sum.elim_inr, Option.some.injEq] at hb; subst hb
        refine ⟨(SymmetricAlgebra.ι K L (B.vec j.1)) ^ B.wt j.1, ⟨j.1, j.2, rfl⟩, ?_⟩
        change φ ((SymmetricAlgebra.ι K L (B.vec j.1)) ^ B.wt j.1) = _
        rw [map_pow, ← hbL_S j]
        exact congrArg (· ^ B.wt j.1) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
      · simp at hb
  have hmapT : Ideal.map φ.toRingHom (faceIdeal A T) = truncIdeal K capT := by
    unfold faceIdeal truncIdeal
    rw [Ideal.map_span]
    congr 1; ext f
    simp only [Set.mem_image, Set.mem_ofPred_eq, capT]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rcases Finset.mem_insert.mp hx with hx0 | hxS
      · rw [hx0]
        refine ⟨Sum.inl (Sum.inl ()), A.wt i₀, rfl, ?_⟩
        change φ ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) = _
        rw [map_pow, ← hbL_0]
        exact congrArg (· ^ A.wt i₀) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
      · rcases Finset.mem_image.mp hxS with ⟨j, hj, rfl⟩
        refine ⟨Sum.inl (Sum.inr ⟨j, hj⟩), B.wt j, rfl, ?_⟩
        change φ ((SymmetricAlgebra.ι K L (B.vec j)) ^ B.wt j) = _
        rw [map_pow, ← hbL_S ⟨j, hj⟩]
        exact congrArg (· ^ B.wt j) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
    · rintro ⟨z, b, hb, rfl⟩
      rcases z with (u | j) | k
      · cases u
        simp only [Sum.elim_inl, Option.some.injEq] at hb; subst hb
        refine ⟨(SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀, ⟨i₀, Finset.mem_insert_self i₀ _, rfl⟩, ?_⟩
        change φ ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) = _
        rw [map_pow, ← hbL_0]
        exact congrArg (· ^ A.wt i₀) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
      · simp only [Sum.elim_inl, Sum.elim_inr, Option.some.injEq] at hb; subst hb
        refine ⟨(SymmetricAlgebra.ι K L (A.vec (emb j.1))) ^ A.wt (emb j.1),
          ⟨emb j.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.2), rfl⟩, ?_⟩
        change φ ((SymmetricAlgebra.ι K L (B.vec j.1)) ^ B.wt j.1) = _
        rw [map_pow, ← hbL_S j]
        exact congrArg (· ^ B.wt j.1) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
      · simp at hb
  have hmemS_iff : ∀ y, y ∈ faceIdeal B S ↔ φ y ∈ truncIdeal K capS := fun y => by
    rw [← hmapS, Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
    exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨w, hw, hwy⟩ => (φ.injective hwy) ▸ hw⟩
  have hmemT_iff : ∀ y, y ∈ faceIdeal A T ↔ φ y ∈ truncIdeal K capT := fun y => by
    rw [← hmapT, Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective]
    exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨w, hw, hwy⟩ => (φ.injective hwy) ▸ hw⟩
  refine ⟨hsurj, ?_, ?_⟩
  · -- Case d < A.wt i₀: polyRes is injective!
    intro hlt
    rw [injective_iff_map_eq_zero]
    rintro ⟨q, x, hx, rfl⟩ h0
    apply Subtype.ext
    change Ideal.Quotient.mk (faceIdeal B S) x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hmemS_iff, mem_truncIdeal_iff]
    have h0' : Ideal.Quotient.mk (faceIdeal A T) x = 0 := by
      have h0v : (polyRes ⟨Ideal.Quotient.mk (faceIdeal B S) x, ⟨x, hx, rfl⟩⟩).1 = 0 :=
        congrArg Subtype.val h0
      rwa [hpolyRes_mk x hx] at h0v
    rw [Ideal.Quotient.eq_zero_iff_mem, hmemT_iff, mem_truncIdeal_iff] at h0'
    intro m hmS
    by_contra hm_ne
    have hhom := (mem_symPow_iff_equivMvPolynomial K L bL d x).mp hx hm_ne
    have hsum : m.sum (fun _ k => k) = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using hhom
    have hle : m (Sum.inl (Sum.inl ())) ≤ d := by
      by_cases h0m : m (Sum.inl (Sum.inl ())) = 0
      · omega
      · rw [← hsum]
        exact Finset.single_le_sum (f := fun z => m z) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h0m)
    have hmT : BoundedMonomial capT m := by
      intro z b hz
      rcases z with (u | j) | k
      · cases u
        simp only [capT, Sum.elim_inl, Option.some.injEq] at hz; subst hz
        exact lt_of_le_of_lt hle hlt
      · exact hmS (Sum.inl (Sum.inr j)) b hz
      · simp [capT] at hz
    exact hm_ne (h0' m hmT)
  · -- Case A.wt i₀ ≤ d: mulPowFacePoly is injective with range = ker polyRes!
    intro hb
    have hφu : φ ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) =
        MvPolynomial.X (Sum.inl (Sum.inl ())) ^ A.wt i₀ := by
      rw [map_pow, ← hbL_0, SymmetricAlgebra.equivMvPolynomial_ι_apply]
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨q, y, hy, rfl⟩ h0
      apply Subtype.ext
      change Ideal.Quotient.mk (faceIdeal B S) y = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hmemS_iff, mem_truncIdeal_iff]
      have h0' : (SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀ * y ∈ faceIdeal B S := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact congrArg Subtype.val h0
      rw [hmemS_iff, map_mul, hφu, mem_truncIdeal_iff] at h0'
      intro m hmS
      let m' := m + Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀)
      have hm'S : BoundedMonomial capS m' := by
        intro z b hz
        rcases z with (u | j) | k
        · simp [capS] at hz
        · have hs0 : (Finsupp.single (Sum.inl (Sum.inl ()) : (Unit ⊕ S) ⊕ Fin r) (A.wt i₀))
              (Sum.inl (Sum.inr j)) = 0 := Finsupp.single_eq_of_ne (by simp)
          simp only [m', Finsupp.add_apply, hs0, add_zero]
          exact hmS (Sum.inl (Sum.inr j)) b hz
        · simp [capS] at hz
      have hc := h0' m' hm'S
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hc
      have hle : Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀) ≤ m' := by
        intro z; simp [m']
      have hsub : m' - Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀) = m := add_tsub_cancel_right _ _
      simpa [hle, hsub] using hc
    · rintro ⟨q, x, hx, rfl⟩
      constructor
      · intro h0
        have h0' : Ideal.Quotient.mk (faceIdeal A T) x = 0 := by
          have h0v : (polyRes ⟨Ideal.Quotient.mk (faceIdeal B S) x, ⟨x, hx, rfl⟩⟩).1 = 0 :=
            congrArg Subtype.val h0
          rwa [hpolyRes_mk x hx] at h0v
        rw [Ideal.Quotient.eq_zero_iff_mem, hmemT_iff] at h0'
        set g := truncReduce K capS (φ x)
        have hg_hom : g ∈ MvPolynomial.homogeneousSubmodule _ K d :=
          truncReduce_mem_homogeneousSubmodule capS d ((mem_symPow_iff_equivMvPolynomial K L bL d x).mp hx)
        have hg_T : g ∈ truncIdeal K capT := by
          rw [mem_truncIdeal_iff]
          intro m hmT
          rw [coeff_truncReduce]
          split_ifs with hmS
          · exact (mem_truncIdeal_iff capT (φ x)).mp h0' m hmT
          · rfl
        have hg_ge : ∀ m ∈ g.support, A.wt i₀ ≤ m (Sum.inl (Sum.inl ())) := by
          intro m hm
          have hne := Finsupp.mem_support_iff.mp hm
          have hmS : BoundedMonomial capS m := by
            rw [coeff_truncReduce] at hne
            split_ifs at hne with h
            · exact h
            · exact absurd rfl hne
          by_contra hlt
          push Not at hlt
          have hmT : BoundedMonomial capT m := by
            intro z b hz
            rcases z with (u | j) | k
            · cases u
              simp only [capT, Sum.elim_inl, Option.some.injEq] at hz; subst hz
              exact hlt
            · exact hmS (Sum.inl (Sum.inr j)) b hz
            · simp [capT] at hz
          exact hne ((mem_truncIdeal_iff capT g).mp hg_T m hmT)
        let h : MvPolynomial ((Unit ⊕ S) ⊕ Fin r) K :=
          ∑ m ∈ g.support, MvPolynomial.monomial
            (m - Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀)) (g.coeff m)
        have hh_hom : h ∈ MvPolynomial.homogeneousSubmodule _ K (d - A.wt i₀) := by
          refine Submodule.sum_mem _ fun m hm => ?_
          have hge := hg_ge m hm
          have hm_deg : m.sum (fun _ k => k) = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using hg_hom (Finsupp.mem_support_iff.mp hm)
          have hsplit : m = Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀) +
              (m - Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀)) := by
            ext z
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hz
            · subst hz; omega
            · omega
          have hsub_deg : (m - Finsupp.single (Sum.inl (Sum.inl ())) (A.wt i₀)).sum (fun _ k => k) =
              d - A.wt i₀ := by
            have h1 := congrArg (fun u : _ →₀ ℕ => u.sum (fun _ k => k)) hsplit
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl] at h1
            omega
          intro m' hm'
          rw [MvPolynomial.coeff_monomial] at hm'
          split_ifs at hm' with heq
          · subst heq; simpa [Finsupp.weight_apply, Finsupp.sum] using hsub_deg
          · exact absurd rfl hm'
        have hmul_eq : MvPolynomial.X (Sum.inl (Sum.inl ())) ^ A.wt i₀ * h = g := by
          dsimp only [h]
          rw [Finset.mul_sum, MvPolynomial.X_pow_eq_monomial]
          conv_rhs => rw [g.as_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hge := hg_ge m hm
          rw [MvPolynomial.monomial_mul_monomial, one_mul]
          refine congrArg (fun s => MvPolynomial.monomial s (g.coeff m)) ?_
          ext z
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hz
          · subst hz; omega
          · omega
        have hy_deg : φ.symm h ∈ symPow K L (d - A.wt i₀) := by
          rw [mem_symPow_iff_equivMvPolynomial K L bL]
          simpa [φ] using hh_hom
        refine ⟨⟨Ideal.Quotient.mk (faceIdeal B S) (φ.symm h), ⟨φ.symm h, hy_deg, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        change Ideal.Quotient.mk (faceIdeal B S) ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) *
            Ideal.Quotient.mk (faceIdeal B S) (φ.symm h) = Ideal.Quotient.mk (faceIdeal B S) x
        rw [← map_mul]
        apply sub_eq_zero.mp
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, hmemS_iff, map_sub, map_mul, hφu]
        simp only [φ, AlgEquiv.apply_symm_apply, hmul_eq]
        have hneg : g - φ x = -(φ x - g) := by ring
        rw [hneg]
        exact Submodule.neg_mem _ (truncReduce_sub_mem_truncIdeal capS (φ x))
      · rintro ⟨⟨_, y, hy, rfl⟩, hEq⟩
        apply Subtype.ext
        rw [← hEq]
        have hmul_val : (mulPowFacePoly A i₀ d hb S
            ⟨Ideal.Quotient.mk (faceIdeal B S) y, ⟨y, hy, rfl⟩⟩).1 =
            Ideal.Quotient.mk (faceIdeal B S) ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀ * y) := by
          change Ideal.Quotient.mk (faceIdeal B S) ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀) *
            Ideal.Quotient.mk (faceIdeal B S) y = _
          rw [← map_mul]
        have hprod_deg : (SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀ * y ∈ symPow K L d := by
          have h1 : (SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀ ∈ symPow K L (A.wt i₀) := by
            simpa using pow_mem_symPow K L (ι_mem_symPow_one K L (A.vec i₀)) (A.wt i₀)
          have h2 := mul_mem_symPow K L h1 hy
          rwa [Nat.add_sub_cancel' hb] at h2
        have hsub_eq : mulPowFacePoly A i₀ d hb S
            ⟨(Ideal.Quotient.mkₐ K (faceIdeal B S)).toLinearMap y, ⟨y, hy, rfl⟩⟩ =
            ⟨Ideal.Quotient.mk (faceIdeal B S) ((SymmetricAlgebra.ι K L (A.vec i₀)) ^ A.wt i₀ * y),
              ⟨_, hprod_deg, rfl⟩⟩ := Subtype.ext hmul_val
        change (polyRes (mulPowFacePoly A i₀ d hb S
          ⟨(Ideal.Quotient.mkₐ K (faceIdeal B S)).toLinearMap y, ⟨y, hy, rfl⟩⟩)).1 = 0
        rw [hsub_eq, hpolyRes_mk _ hprod_deg, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i₀, Finset.mem_insert_self i₀ _, rfl⟩)

/-! ### Exterior Wedge Exactness `0 → ⋀^{k'} (W / ⟨u⟩) → ⋀^{k'+1} W → ⋀^{k'+1} (W / ⟨u⟩) → 0` -/

/-- Linear section `(W ⧸ (K ∙ u)) →ₗ[K] W` for a line `K ∙ u`. -/
noncomputable def lineComplSection {W : Type*} [AddCommGroup W] [Module K W] (u : W) :
    (W ⧸ (K ∙ u)) →ₗ[K] W :=
  let H := Classical.choose (Submodule.exists_isCompl (K ∙ u))
  let hH := Classical.choose_spec (Submodule.exists_isCompl (K ∙ u))
  H.subtype ∘ₗ (Submodule.quotientEquivOfIsCompl (K ∙ u) H hH).toLinearMap

lemma lineComplSection_sec {W : Type*} [AddCommGroup W] [Module K W] (u : W) (w : W ⧸ (K ∙ u)) :
    Submodule.mkQ (K ∙ u) (lineComplSection u w) = w := by
  let H := Classical.choose (Submodule.exists_isCompl (K ∙ u))
  let hH := Classical.choose_spec (Submodule.exists_isCompl (K ∙ u))
  let eQ := (Submodule.quotientEquivOfIsCompl (K ∙ u) H hH).symm
  change Submodule.mkQ (K ∙ u) (eQ.symm w : W) = w
  have h1 : Submodule.mkQ (K ∙ u) (eQ.symm w : W) = eQ (eQ.symm w) := by
    apply eQ.symm.injective
    simp [eQ, Submodule.quotientEquivOfIsCompl]
  rw [h1, LinearEquiv.apply_symm_apply]

/-- Independence of lifts when wedging `u` with `k'` elements of `W ⧸ (K ∙ u)`. -/
lemma ιMulti_cons_eq_of_mkQ_eq {W : Type*} [AddCommGroup W] [Module K W] (u : W) (k' : ℕ)
    (g₁ g₂ : Fin k' → W) (h : ∀ r : Fin k', Submodule.mkQ (K ∙ u) (g₁ r) = Submodule.mkQ (K ∙ u) (g₂ r)) :
    exteriorPower.ιMulti K (k' + 1) (Fin.cons u g₁) =
      exteriorPower.ιMulti K (k' + 1) (Fin.cons u g₂) := by
  have hstep : ∀ m : ℕ, m ≤ k' →
      exteriorPower.ιMulti K (k' + 1)
        (Fin.cons u (fun r : Fin k' => if r.1 < m then g₁ r else g₂ r)) =
      exteriorPower.ιMulti K (k' + 1) (Fin.cons u g₂) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let r₀ : Fin k' := ⟨m, by omega⟩
      have hdiff : g₁ r₀ - g₂ r₀ ∈ K ∙ u := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.mkQ (K ∙ u) (g₁ r₀ - g₂ r₀) = 0
        rw [map_sub, h r₀, sub_self]
      rcases Submodule.mem_span_singleton.mp hdiff with ⟨c, hc⟩
      have hg₁ : g₁ r₀ = g₂ r₀ + c • u := by rw [hc]; abel
      let f_m : Fin k' → W := fun r => if r.1 < m then g₁ r else g₂ r
      let base : Fin (k' + 1) → W := Fin.cons u f_m
      have hupd : (Fin.cons u (fun r : Fin k' => if r.1 < m + 1 then g₁ r else g₂ r) : Fin (k' + 1) → W) =
          Function.update base r₀.succ (g₂ r₀ + c • u) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [base, Function.update_of_ne (Fin.succ_ne_zero r₀).symm]
        · intro r
          by_cases hr : r = r₀
          · subst hr
            simp only [Fin.cons_succ, Function.update_self, r₀, Nat.lt_add_one, ↓reduceIte]
            exact hg₁
          · have hne_val : r.1 ≠ m := fun h' => hr (Fin.ext h')
            have hlt_iff : r.1 < m + 1 ↔ r.1 < m := by omega
            simp only [Fin.cons_succ, Function.update_of_ne (Fin.succ_inj.ne.mpr hr), base, f_m, hlt_iff]
      rw [hupd, AlternatingMap.map_update_add, AlternatingMap.map_update_smul]
      have hzero : exteriorPower.ιMulti K (k' + 1) (Function.update base r₀.succ u) = 0 := by
        apply AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := r₀.succ)
        · simp [base, Function.update_of_ne (Fin.succ_ne_zero r₀).symm]
        · exact (Fin.succ_ne_zero r₀).symm
      rw [hzero, smul_zero, add_zero]
      have hupd2 : Function.update base r₀.succ (g₂ r₀) = base := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp [base, Function.update_of_ne (Fin.succ_ne_zero r₀).symm]
        · intro r
          by_cases hr : r = r₀
          · subst hr; simp only [Function.update_self, base, Fin.cons_succ, f_m, r₀, lt_self_iff_false, ↓reduceIte]
          · simp [Function.update_of_ne (Fin.succ_inj.ne.mpr hr)]
      rw [hupd2]
      exact ih (by omega)
  have hfull : (fun r : Fin k' => if r.1 < k' then g₁ r else g₂ r) = g₁ := by
    funext r; simp [r.2]
  rw [← hfull]
  exact hstep k' le_rfl

/-- Canonical wedge-with-`u` linear map `⋀^k' (W / ⟨u⟩) →ₗ[K] ⋀^{k'+1} W`. -/
noncomputable def wedgeMap {W : Type*} [AddCommGroup W] [Module K W] (u : W) (k' : ℕ) :
    ⋀[K]^k' (W ⧸ (K ∙ u)) →ₗ[K] ⋀[K]^(k' + 1) W :=
  exteriorPower.alternatingMapLinearEquiv (R := K) (M := W ⧸ (K ∙ u))
    (N := ⋀[K]^(k' + 1) W) (n := k')
    { toFun := fun v => exteriorPower.ιMulti K (k' + 1) (Fin.cons u (fun r => lineComplSection u (v r)))
      map_update_add' := fun v r x y => by
        let base : Fin (k' + 1) → W := Fin.cons u (fun j => lineComplSection u (v j))
        have hupd : (Fin.cons u (fun j => lineComplSection u (Function.update v r (x + y) j)) : Fin (k' + 1) → W) =
            Function.update base r.succ (lineComplSection u x + lineComplSection u y) := by
          funext j; refine Fin.cases ?_ ?_ j
          · simp [base, Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · intro s; by_cases hs : s = r
            · subst hs; simp [Function.update_self, map_add]
            · simp [base, Function.update_of_ne hs, Function.update_of_ne (Fin.succ_inj.ne.mpr hs)]
        have hupd_x : (Fin.cons u (fun j => lineComplSection u (Function.update v r x j)) : Fin (k' + 1) → W) =
            Function.update base r.succ (lineComplSection u x) := by
          funext j; refine Fin.cases ?_ ?_ j
          · simp [base, Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · intro s; by_cases hs : s = r
            · subst hs; simp [Function.update_self]
            · simp [base, Function.update_of_ne hs, Function.update_of_ne (Fin.succ_inj.ne.mpr hs)]
        have hupd_y : (Fin.cons u (fun j => lineComplSection u (Function.update v r y j)) : Fin (k' + 1) → W) =
            Function.update base r.succ (lineComplSection u y) := by
          funext j; refine Fin.cases ?_ ?_ j
          · simp [base, Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · intro s; by_cases hs : s = r
            · subst hs; simp [Function.update_self]
            · simp [base, Function.update_of_ne hs, Function.update_of_ne (Fin.succ_inj.ne.mpr hs)]
        rw [hupd, hupd_x, hupd_y, AlternatingMap.map_update_add]
      map_update_smul' := fun v r c x => by
        let base : Fin (k' + 1) → W := Fin.cons u (fun j => lineComplSection u (v j))
        have hupd : (Fin.cons u (fun j => lineComplSection u (Function.update v r (c • x) j)) : Fin (k' + 1) → W) =
            Function.update base r.succ (c • lineComplSection u x) := by
          funext j; refine Fin.cases ?_ ?_ j
          · simp [base, Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · intro s; by_cases hs : s = r
            · subst hs; simp [Function.update_self, map_smul]
            · simp [base, Function.update_of_ne hs, Function.update_of_ne (Fin.succ_inj.ne.mpr hs)]
        have hupd_x : (Fin.cons u (fun j => lineComplSection u (Function.update v r x j)) : Fin (k' + 1) → W) =
            Function.update base r.succ (lineComplSection u x) := by
          funext j; refine Fin.cases ?_ ?_ j
          · simp [base, Function.update_of_ne (Fin.succ_ne_zero r).symm]
          · intro s; by_cases hs : s = r
            · subst hs; simp [Function.update_self]
            · simp [base, Function.update_of_ne hs, Function.update_of_ne (Fin.succ_inj.ne.mpr hs)]
        rw [hupd, hupd_x, AlternatingMap.map_update_smul]
      map_eq_zero_of_eq' := fun v r s hrs hne => by
        apply AlternatingMap.map_eq_zero_of_eq _ _ (i := r.succ) (j := s.succ)
        · simp [hrs]
        · exact Fin.succ_inj.ne.mpr hne }

lemma wedgeMap_ιMulti {W : Type*} [AddCommGroup W] [Module K W] (u : W) (k' : ℕ)
    (v : Fin k' → W ⧸ (K ∙ u)) :
    wedgeMap (K := K) u k' (exteriorPower.ιMulti K k' v) =
      exteriorPower.ιMulti K (k' + 1) (Fin.cons u (fun r => lineComplSection u (v r))) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

lemma wedgeMap_ιMulti_of_lift {W : Type*} [AddCommGroup W] [Module K W] (u : W) (k' : ℕ)
    (lift : Fin k' → W) :
    wedgeMap (K := K) u k' (exteriorPower.ιMulti K k' (fun r => Submodule.mkQ (K ∙ u) (lift r))) =
      exteriorPower.ιMulti K (k' + 1) (Fin.cons u lift) := by
  rw [wedgeMap_ιMulti]
  exact ιMulti_cons_eq_of_mkQ_eq u k' _ lift (fun r => lineComplSection_sec u _)

/-- Naturality of `wedgeMap` with respect to any linear map `f : W₁ →ₗ[K] W₂` sending `u₁ ↦ u₂`. -/
lemma wedgeMap_natural {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂]
    (u₁ : W₁) (u₂ : W₂) (f : W₁ →ₗ[K] W₂) (hf : f u₁ = u₂) (k' : ℕ) :
    let fbar : (W₁ ⧸ (K ∙ u₁)) →ₗ[K] (W₂ ⧸ (K ∙ u₂)) :=
      Submodule.mapQ (K ∙ u₁) (K ∙ u₂) f
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (by
          change f u₁ ∈ K ∙ u₂
          rw [hf]
          exact Submodule.mem_span_singleton_self u₂))
    exteriorPower.map (k' + 1) f ∘ₗ wedgeMap (K := K) u₁ k' =
      wedgeMap (K := K) u₂ k' ∘ₗ exteriorPower.map k' fbar := by
  intro fbar
  apply (exteriorPower.alternatingMapLinearEquiv (R := K) (M := W₁ ⧸ (K ∙ u₁))
    (N := ⋀[K]^(k' + 1) W₂) (n := k')).symm.injective
  apply AlternatingMap.ext
  intro v
  change exteriorPower.map (k' + 1) f (wedgeMap (K := K) u₁ k' (exteriorPower.ιMulti K k' v)) =
    wedgeMap (K := K) u₂ k' (exteriorPower.map k' fbar (exteriorPower.ιMulti K k' v))
  rw [wedgeMap_ιMulti, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
  have hcomp : f ∘ Fin.cons u₁ (fun r => lineComplSection u₁ (v r)) =
      Fin.cons u₂ (fun r => f (lineComplSection u₁ (v r))) := by
    funext j; refine Fin.cases ?_ ?_ j
    · simp [hf]
    · intro r; simp
  rw [hcomp, ← wedgeMap_ιMulti_of_lift (K := K) u₂ k' (fun r => f (lineComplSection u₁ (v r)))]
  congr 2
  funext r
  change fbar (Submodule.mkQ (K ∙ u₁) (lineComplSection u₁ (v r))) = fbar (v r)
  rw [lineComplSection_sec]

/-- Exactness of `0 → ⋀^{k'} (W / ⟨u⟩) → ⋀^{k'+1} W → ⋀^{k'+1} (W / ⟨u⟩) → 0` for `u ≠ 0`
in a finite-dimensional `K`-vector space `W` (plus bijectivity for `k = 0`). -/
lemma ext_wedge_exact {W : Type*} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (u : W) (hu : u ≠ 0) :
    let q := Submodule.mkQ (K ∙ u)
    (∀ k : ℕ, Function.Surjective (exteriorPower.map k q)) ∧
    Function.Injective (exteriorPower.map 0 q) ∧
    (∀ k' : ℕ,
      Function.Injective (wedgeMap (K := K) u k') ∧
      ∀ x : ⋀[K]^(k' + 1) W,
        exteriorPower.map (k' + 1) q x = 0 ↔
          ∃ y : ⋀[K]^k' (W ⧸ (K ∙ u)), wedgeMap (K := K) u k' y = x) := by
  classical
  set q := Submodule.mkQ (K ∙ u)
  -- Build basis bQ : Fin r → W/⟨u⟩ and bW : Fin (r+1) → W with bW 0 = u, bW j.succ = σ (bQ j)
  set r := Module.finrank K (W ⧸ (K ∙ u))
  let bQ : Basis (Fin r) K (W ⧸ (K ∙ u)) := Module.finBasis K (W ⧸ (K ∙ u))
  let σ := lineComplSection (K := K) u
  let eSplit : ((K ∙ u) × (W ⧸ (K ∙ u))) ≃ₗ[K] W :=
    { toFun := fun p => (p.1 : W) + σ p.2
      invFun := fun x =>
        (⟨x - σ (q x), by
          rw [← Submodule.Quotient.mk_eq_zero]
          change q (x - σ (q x)) = 0
          rw [map_sub, lineComplSection_sec, sub_self]⟩, q x)
      left_inv := fun ⟨w, z⟩ => by
        have hq : q ((w : W) + σ z) = z := by
          rw [map_add, lineComplSection_sec]
          have hw0 : q (w : W) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr w.2
          rw [hw0, zero_add]
        ext
        · change ((w : W) + σ z) - σ (q ((w : W) + σ z)) = w
          rw [hq, add_sub_cancel_right]
        · exact hq
      right_inv := fun x => sub_add_cancel _ _
      map_add' := fun p₁ p₂ => by
        change ((p₁.1 : W) + (p₂.1 : W)) + σ (p₁.2 + p₂.2) =
          ((p₁.1 : W) + σ p₁.2) + ((p₂.1 : W) + σ p₂.2)
        rw [map_add]; abel
      map_smul' := fun c p => by
        change c • (p.1 : W) + σ (c • p.2) = c • ((p.1 : W) + σ p.2)
        rw [map_smul, smul_add] }
  let bLine : Basis Unit K (K ∙ u) :=
    (Basis.singleton Unit K).map (LinearEquiv.toSpanNonzeroSingleton K W u hu)
  let eIdx : Unit ⊕ Fin r ≃ Fin (r + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun z => by cases z with | inl a => cases a; rfl | inr j => simp
      right_inv := fun i => Fin.cases rfl (fun j => rfl) i }
  let bW : Basis (Fin (r + 1)) K W := ((bLine.prod bQ).map eSplit).reindex eIdx
  have hbW_0 : bW 0 = u := by
    simp [bW, bLine, eSplit, eIdx]
  have hbW_succ : ∀ j : Fin r, bW j.succ = σ (bQ j) := fun j => by
    simp [bW, bLine, eSplit, eIdx]
  have hq_bW_0 : q (bW 0) = 0 := by
    rw [hbW_0]; exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self u)
  have hq_bW_succ : ∀ j : Fin r, q (bW j.succ) = bQ j := fun j => by
    rw [hbW_succ]; exact lineComplSection_sec u (bQ j)
  -- Surjectivity of exteriorPower.map k q for all k
  have hsurj : ∀ k : ℕ, Function.Surjective (exteriorPower.map k q) := by
    intro k y
    refine ⟨exteriorPower.map k σ y, ?_⟩
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp]
    have hcomp : q ∘ₗ σ = LinearMap.id := by
      apply LinearMap.ext; intro z; exact lineComplSection_sec u z
    rw [hcomp, exteriorPower.map_id, LinearMap.id_apply]
  -- Injectivity for k = 0
  have hinj0 : Function.Injective (exteriorPower.map 0 q) := by
    intro x₁ x₂ h
    apply (exteriorPower.zeroEquiv K W).injective
    have hcomm : ∀ x : ⋀[K]^0 W,
        exteriorPower.zeroEquiv K (W ⧸ (K ∙ u)) (exteriorPower.map 0 q x) =
          exteriorPower.zeroEquiv K W x := by
      intro x
      have hlin : (exteriorPower.zeroEquiv K (W ⧸ (K ∙ u))).toLinearMap ∘ₗ exteriorPower.map 0 q =
          (exteriorPower.zeroEquiv K W).toLinearMap := by
        apply (exteriorPower.alternatingMapLinearEquiv (R := K) (M := W) (N := K) (n := 0)).symm.injective
        ext v
        have hv : v = Fin.elim0 := funext fun i => i.elim0
        subst hv
        change exteriorPower.zeroEquiv K (W ⧸ (K ∙ u))
            (exteriorPower.map 0 q (exteriorPower.ιMulti K 0 Fin.elim0)) =
          exteriorPower.zeroEquiv K W (exteriorPower.ιMulti K 0 Fin.elim0)
        rw [exteriorPower.map_apply_ιMulti]
        have hcomp0 : q ∘ Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
        rw [hcomp0]
        simp [exteriorPower.zeroEquiv]
      exact LinearMap.congr_fun hlin x
    rw [← hcomm x₁, ← hcomm x₂, h]
  refine ⟨hsurj, hinj0, ?_⟩
  intro k'
  have hcard : ∀ {m c : ℕ} (s : Set.powersetCard (Fin m) c), s.1.card = c := fun s => s.2
  -- Action of wedgeMap u k' and exteriorPower.map (k'+1) q on basis elements!
  let liftSet : Set.powersetCard (Fin r) k' → Set.powersetCard (Fin (r + 1)) (k' + 1) :=
    fun s => ⟨insert 0 (s.1.image Fin.succ), by
      have h0not : (0 : Fin (r + 1)) ∉ s.1.image Fin.succ := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
      change (insert 0 (s.1.image Fin.succ)).card = k' + 1
      rw [Finset.card_insert_of_notMem h0not,
        Finset.card_image_of_injective _ (Fin.succ_injective r), hcard s]⟩
  have hlift_emb : ∀ s : Set.powersetCard (Fin r) k',
      (Finset.orderEmbOfFin (liftSet s).1 (hcard (liftSet s)) : Fin (k' + 1) → Fin (r + 1)) =
        Fin.cons (0 : Fin (r + 1)) (fun j => (Finset.orderEmbOfFin s.1 (hcard s) j).succ) := by
    intro s
    have hsm : StrictMono (Fin.cons (0 : Fin (r + 1))
        (fun j : Fin k' => (Finset.orderEmbOfFin s.1 (hcard s) j).succ)) := by
      intro a b
      refine Fin.cases ?_ (fun a' => ?_) a
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun b' _ => ?_) b
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero _)
      · refine Fin.cases (fun h => absurd h (not_lt_of_ge (Fin.zero_le _))) (fun b' hab => ?_) b
        simp only [Fin.cons_succ]
        have ha'b' : a' < b' := Fin.succ_lt_succ_iff.mp hab
        exact Fin.succ_lt_succ_iff.mpr ((Finset.orderEmbOfFin s.1 (hcard s)).strictMono ha'b')
    have hrange : Set.range (Fin.cons (0 : Fin (r + 1))
        (fun j : Fin k' => (Finset.orderEmbOfFin s.1 (hcard s) j).succ)) =
        ((liftSet s).1 : Set (Fin (r + 1))) := by
      ext x
      simp only [Set.mem_range, liftSet, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image,
        Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨Finset.orderEmbOfFin s.1 (hcard s) j,
          Finset.orderEmbOfFin_mem s.1 (hcard s) j, rfl⟩) i
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨0, rfl⟩
        · have hmem : a ∈ Set.range (Finset.orderEmbOfFin s.1 (hcard s)) := by
            rw [Finset.range_orderEmbOfFin]; exact ha
          rcases hmem with ⟨j, rfl⟩
          exact ⟨j.succ, rfl⟩
    exact (Finset.orderEmbOfFin_unique (hcard (liftSet s)) (fun i => by
        rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self i) hsm).symm
  have hwedge_basis : ∀ s : Set.powersetCard (Fin r) k',
      wedgeMap (K := K) u k' (bQ.exteriorPower k' s) = bW.exteriorPower (k' + 1) (liftSet s) := by
    intro s
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
    change wedgeMap (K := K) u k' (exteriorPower.ιMulti K k' (bQ ∘ Finset.orderEmbOfFin s.1 (hcard s))) =
      exteriorPower.ιMulti K (k' + 1) (bW ∘ Finset.orderEmbOfFin (liftSet s).1 (hcard (liftSet s)))
    rw [wedgeMap_ιMulti, hlift_emb s]
    congr 1
    funext i; refine Fin.cases ?_ ?_ i
    · simp [hbW_0]
    · intro j; simp [hbW_succ, σ]
  have hlift_inj : Function.Injective liftSet := by
    intro s₁ s₂ h
    apply Subtype.ext
    ext j
    have hmem : j.succ ∈ (liftSet s₁).1 ↔ j.succ ∈ (liftSet s₂).1 := by rw [h]
    simpa [liftSet, Fin.succ_ne_zero] using hmem
  have hinj_wedge : Function.Injective (wedgeMap (K := K) u k') := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hrepr := ((bQ.exteriorPower k').sum_repr y).symm
    rw [hrepr, map_sum] at hy
    have hsum0 : ∑ s : Set.powersetCard (Fin r) k',
        ((bQ.exteriorPower k').repr y s) • bW.exteriorPower (k' + 1) (liftSet s) = 0 := by
      rw [← hy]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, hwedge_basis]
    apply (bQ.exteriorPower k').repr.injective
    ext s
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hcoord := congrArg (fun z => (bW.exteriorPower (k' + 1)).repr z (liftSet s)) hsum0
    rw [map_zero, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single s] at hcoord
    · rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
        mul_one] at hcoord
      exact hcoord
    · intro s' _ hne
      have hne' : liftSet s' ≠ liftSet s := fun h => hne (hlift_inj h)
      rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne'.symm,
        smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ s) hnot
  -- Action of map (k'+1) q on basis elements bW.exteriorPower (k'+1) t
  have hmap_basis_mem0 : ∀ t : Set.powersetCard (Fin (r + 1)) (k' + 1),
      (0 : Fin (r + 1)) ∈ t.1 → exteriorPower.map (k' + 1) q (bW.exteriorPower (k' + 1) t) = 0 := by
    intro t h0
    rw [exteriorPower.basis_apply]
    change exteriorPower.map (k' + 1) q
      (exteriorPower.ιMulti K (k' + 1) (bW ∘ Finset.orderEmbOfFin t.1 (hcard t))) = 0
    rw [exteriorPower.map_apply_ιMulti]
    have hmem : (0 : Fin (r + 1)) ∈ Set.range (Finset.orderEmbOfFin t.1 (hcard t)) := by
      rw [Finset.range_orderEmbOfFin]; exact h0
    rcases hmem with ⟨i, hi⟩
    exact (exteriorPower.ιMulti K (k' + 1)).map_coord_zero i (by simp [hi, hq_bW_0])
  have hmap_basis_not0 : ∀ t : Set.powersetCard (Fin (r + 1)) (k' + 1),
      (0 : Fin (r + 1)) ∉ t.1 →
      ∃ s : Set.powersetCard (Fin r) (k' + 1),
        t.1 = s.1.image Fin.succ ∧
        exteriorPower.map (k' + 1) q (bW.exteriorPower (k' + 1) t) = bQ.exteriorPower (k' + 1) s := by
    intro t h0
    let sFin : Finset (Fin r) := Finset.univ.filter (fun j => j.succ ∈ t.1)
    have ht_eq : t.1 = sFin.image Fin.succ := by
      ext x
      simp only [Finset.mem_image, sFin, Finset.mem_filter, Finset.mem_univ, true_and]
      refine Fin.cases ?_ ?_ x
      · simp [h0, Fin.succ_ne_zero]
      · intro j; simp
    have hs_card : sFin.card = k' + 1 := by
      have h1 : t.1.card = k' + 1 := hcard t
      rw [ht_eq, Finset.card_image_of_injective _ (Fin.succ_injective r)] at h1
      exact h1
    let s : Set.powersetCard (Fin r) (k' + 1) := ⟨sFin, hs_card⟩
    refine ⟨s, ht_eq, ?_⟩
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
    change exteriorPower.map (k' + 1) q
      (exteriorPower.ιMulti K (k' + 1) (bW ∘ Finset.orderEmbOfFin t.1 (hcard t))) =
      exteriorPower.ιMulti K (k' + 1) (bQ ∘ Finset.orderEmbOfFin s.1 (hcard s))
    rw [exteriorPower.map_apply_ιMulti]
    have hemb : (Finset.orderEmbOfFin t.1 (hcard t) : Fin (k' + 1) → Fin (r + 1)) =
        fun i => (Finset.orderEmbOfFin s.1 (hcard s) i).succ := by
      have hsm : StrictMono (fun i => (Finset.orderEmbOfFin s.1 (hcard s) i).succ) :=
        fun a b hab => Fin.succ_lt_succ_iff.mpr ((Finset.orderEmbOfFin s.1 (hcard s)).strictMono hab)
      exact (Finset.orderEmbOfFin_unique (hcard t) (fun i => by
          rw [ht_eq]
          exact Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem s.1 (hcard s) i)) hsm).symm
    congr 1
    funext i
    simp [hemb, hq_bW_succ]
  refine ⟨hinj_wedge, fun x => ⟨?_, ?_⟩⟩
  · intro hqx
    -- Show every coefficient of x on t with 0 ∉ t vanishes!
    have hcoeff0 : ∀ t : Set.powersetCard (Fin (r + 1)) (k' + 1),
        (0 : Fin (r + 1)) ∉ t.1 → (bW.exteriorPower (k' + 1)).repr x t = 0 := by
      intro t h0
      obtain ⟨s, ht_eq, hq_t⟩ := hmap_basis_not0 t h0
      have hrepr := ((bW.exteriorPower (k' + 1)).sum_repr x).symm
      rw [hrepr, map_sum] at hqx
      have hcoord := congrArg (fun z => (bQ.exteriorPower (k' + 1)).repr z s) hqx
      rw [map_zero, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single t] at hcoord
      · rw [map_smul, hq_t, map_smul, Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
        exact hcoord
      · intro t' _ hne
        rw [map_smul, map_smul, Finsupp.smul_apply]
        by_cases h0' : (0 : Fin (r + 1)) ∈ t'.1
        · rw [hmap_basis_mem0 t' h0', map_zero, Finsupp.coe_zero, Pi.zero_apply, smul_zero]
        · obtain ⟨s', ht'_eq, hq_t'⟩ := hmap_basis_not0 t' h0'
          have hs_ne : s' ≠ s := by
            intro hss; apply hne; apply Subtype.ext; rw [ht'_eq, ht_eq, hss]
          rw [hq_t', Basis.repr_self, Finsupp.single_eq_of_ne hs_ne.symm, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ t) hnot
    -- Construct preimage y from the t with 0 ∈ t!
    let y : ⋀[K]^k' (W ⧸ (K ∙ u)) :=
      ∑ s : Set.powersetCard (Fin r) k',
        ((bW.exteriorPower (k' + 1)).repr x (liftSet s)) • bQ.exteriorPower k' s
    refine ⟨y, ?_⟩
    rw [map_sum]
    have h1 : (∑ s : Set.powersetCard (Fin r) k',
        wedgeMap (K := K) u k' (((bW.exteriorPower (k' + 1)).repr x (liftSet s)) • bQ.exteriorPower k' s)) =
        ∑ s : Set.powersetCard (Fin r) k',
          ((bW.exteriorPower (k' + 1)).repr x (liftSet s)) • bW.exteriorPower (k' + 1) (liftSet s) := by
      refine Finset.sum_congr rfl fun s _ => by rw [map_smul, hwedge_basis]
    rw [h1]
    conv_rhs => rw [← (bW.exteriorPower (k' + 1)).sum_repr x]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Set.powersetCard (Fin (r + 1)) (k' + 1) => (0 : Fin (r + 1)) ∈ t.1)]
    have hpart2 : ∑ t ∈ Finset.univ.filter (fun t : Set.powersetCard (Fin (r + 1)) (k' + 1) =>
        ¬ (0 : Fin (r + 1)) ∈ t.1),
        ((bW.exteriorPower (k' + 1)).repr x t) • bW.exteriorPower (k' + 1) t = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [hcoeff0 t (Finset.mem_filter.mp ht).2, zero_smul]
    rw [hpart2, add_zero]
    refine Finset.sum_bij (fun s _ => liftSet s) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩
    · intro s₁ _ s₂ _ h; exact hlift_inj h
    · intro t ht
      have h0 : (0 : Fin (r + 1)) ∈ t.1 := (Finset.mem_filter.mp ht).2
      let sFin : Finset (Fin r) := Finset.univ.filter (fun j => j.succ ∈ t.1)
      have ht_eq : t.1 = insert 0 (sFin.image Fin.succ) := by
        ext a
        simp only [Finset.mem_insert, Finset.mem_image, sFin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine Fin.cases ?_ ?_ a
        · simp [h0]
        · intro j; simp [Fin.succ_ne_zero]
      have hs_card : sFin.card = k' := by
        have h0not : (0 : Fin (r + 1)) ∉ sFin.image Fin.succ := by
          intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
        have h1 : t.1.card = k' + 1 := hcard t
        rw [ht_eq, Finset.card_insert_of_notMem h0not,
          Finset.card_image_of_injective _ (Fin.succ_injective r)] at h1
        omega
      exact ⟨⟨sFin, hs_card⟩, Finset.mem_univ _, Subtype.ext ht_eq.symm⟩
    · intro s _; rfl
  · rintro ⟨y, rfl⟩
    have hrepr := ((bQ.exteriorPower k').sum_repr y).symm
    rw [hrepr, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul, map_smul, hwedge_basis, hmap_basis_mem0 (liftSet s) (Finset.mem_insert_self 0 _),
      smul_zero]

end TensorKernelAndExactness

/-! ## Section 3: Simple Pivot Theorem (`pivot_simple`, Section 3.4 of `main.tex`) -/

section SimplePivot

variable {K : Type uK} [Field K]

/-- Mapping cone of the identity on a cochain complex `Y`:
`obj 0 = Y.obj 0`, `obj (j+1) = Y.obj (j+1) × Y.obj j`,
`d 0 u = (Y.d 0 u, u)`, `d (j+1) (u, v) = (Y.d (j+1) u, u - Y.d j v)`. -/
abbrev coneIdObj (Y : CochainComplex.{uK, u} K) : ℕ → Type u
  | 0 => Y.obj 0
  | j + 1 => Y.obj (j + 1) × Y.obj j

abbrev coneIdAdd (Y : CochainComplex.{uK, u} K) : ∀ j, AddCommGroup (coneIdObj Y j)
  | 0 => Y.addCommGroup 0
  | j + 1 => @Prod.instAddCommGroup (Y.obj (j + 1)) (Y.obj j) (Y.addCommGroup (j + 1)) (Y.addCommGroup j)

abbrev coneIdMod (Y : CochainComplex.{uK, u} K) :
    ∀ j, @Module K (coneIdObj Y j) _ (coneIdAdd Y j).toAddCommMonoid
  | 0 => Y.module 0
  | j + 1 =>
    @Prod.instModule K (Y.obj (j + 1)) (Y.obj j) _
      (Y.addCommGroup (j + 1)).toAddCommMonoid (Y.addCommGroup j).toAddCommMonoid
      (Y.module (j + 1)) (Y.module j)

def coneId (Y : CochainComplex.{uK, u} K) : CochainComplex.{uK, u} K where
  obj := coneIdObj Y
  addCommGroup := coneIdAdd Y
  module := coneIdMod Y
  d := fun j =>
    match j with
    | 0 =>
      letI := Y.addCommGroup 0; letI := Y.addCommGroup 1
      letI := Y.module 0; letI := Y.module 1
      (Y.d 0).prod LinearMap.id
    | j' + 1 =>
      letI := Y.addCommGroup j'; letI := Y.addCommGroup (j' + 1); letI := Y.addCommGroup (j' + 2)
      letI := Y.module j'; letI := Y.module (j' + 1); letI := Y.module (j' + 2)
      ((Y.d (j' + 1)).comp (LinearMap.fst K (Y.obj (j' + 1)) (Y.obj j'))).prod
        (LinearMap.fst K (Y.obj (j' + 1)) (Y.obj j') -
          (Y.d j').comp (LinearMap.snd K (Y.obj (j' + 1)) (Y.obj j')))
  d_comp_d := fun j x => by
    cases j with
    | zero =>
      let _ := Y.addCommGroup 0; let _ := Y.addCommGroup 1; let _ := Y.addCommGroup 2
      let _ := Y.module 0; let _ := Y.module 1; let _ := Y.module 2
      change (Y.d 1 (Y.d 0 x), Y.d 0 x - Y.d 0 x) = (0, 0)
      rw [Y.d_comp_d, sub_self]
    | succ j' =>
      let _ := Y.addCommGroup j'; let _ := Y.addCommGroup (j' + 1)
      let _ := Y.addCommGroup (j' + 2); let _ := Y.addCommGroup (j' + 3)
      let _ := Y.module j'; let _ := Y.module (j' + 1)
      let _ := Y.module (j' + 2); let _ := Y.module (j' + 3)
      rcases x with ⟨u, v⟩
      change (Y.d (j' + 2) (Y.d (j' + 1) u),
        Y.d (j' + 1) u - Y.d (j' + 1) (u - Y.d j' v)) = (0, 0)
      rw [Y.d_comp_d, map_sub, Y.d_comp_d, sub_zero, sub_self]

/-- The identity mapping cone `coneId Y` is contractible, hence has zero cohomology in every degree. -/
lemma not_hasNonzeroCohom_coneId (Y : CochainComplex.{uK, u} K) (ℓ : ℕ) :
    ¬ HasNonzeroCohom (coneId Y) ℓ := by
  let s : ∀ j, (coneId Y).obj (j + 1) →ₗ[K] (coneId Y).obj j := fun j =>
    match j with
    | 0 =>
      letI := Y.addCommGroup 0; letI := Y.addCommGroup 1
      letI := Y.module 0; letI := Y.module 1
      LinearMap.snd K (Y.obj 1) (Y.obj 0)
    | j' + 1 =>
      letI := Y.addCommGroup j'; letI := Y.addCommGroup (j' + 1); letI := Y.addCommGroup (j' + 2)
      letI := Y.module j'; letI := Y.module (j' + 1); letI := Y.module (j' + 2)
      (LinearMap.snd K (Y.obj (j' + 2)) (Y.obj (j' + 1))).prod
        (0 : (Y.obj (j' + 2) × Y.obj (j' + 1)) →ₗ[K] Y.obj j')
  refine CochainComplex.not_hasNonzeroCohom_of_contractible (coneId Y) s ?_ ?_ ℓ
  · intro x; rfl
  · intro j x
    cases j with
    | zero =>
      let _ := Y.addCommGroup 0; let _ := Y.addCommGroup 1
      let _ := Y.module 0; let _ := Y.module 1
      rcases x with ⟨u, v⟩
      change (Y.d 0 v + (u - Y.d 0 v), v + 0) = (u, v)
      rw [add_sub_cancel, add_zero]
    | succ j' =>
      let _ := Y.addCommGroup j'; let _ := Y.addCommGroup (j' + 1); let _ := Y.addCommGroup (j' + 2)
      let _ := Y.module j'; let _ := Y.module (j' + 1); let _ := Y.module (j' + 2)
      rcases x with ⟨u, v⟩
      change (Y.d (j' + 1) v + (u - Y.d (j' + 1) v), (v - Y.d j' 0) + 0) = (u, v)
      rw [add_sub_cancel, map_zero, sub_zero, add_zero]

variable {L : Type u} [AddCommGroup L] [Module K L] [Module.Finite K L]

omit [Module.Finite K L] in
/-- Helper: when `i₀ = ⟨0, hpos⟩`, `i₀ < deleteEmb A i₀ j` for every `j`. -/
lemma zero_lt_deleteEmb (A : WeightedList K L) (hpos : 0 < A.len)
    (j : Fin (A.delete ⟨0, hpos⟩).len) :
    (⟨0, hpos⟩ : Fin A.len) < deleteEmb A ⟨0, hpos⟩ j := by
  have hne : deleteEmb A ⟨0, hpos⟩ j ≠ ⟨0, hpos⟩ := deleteEmb_ne A ⟨0, hpos⟩ j
  show (0 : ℕ) < (deleteEmb A ⟨0, hpos⟩ j).1
  exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))

omit [Module.Finite K L] in
lemma faceSign_insert_zero_self (A : WeightedList K L) (hpos : 0 < A.len)
    (S : Finset (Fin (A.delete ⟨0, hpos⟩).len)) :
    faceSign K (insert (⟨0, hpos⟩ : Fin A.len) (S.image (deleteEmb A ⟨0, hpos⟩))) ⟨0, hpos⟩ = 1 := by
  unfold faceSign
  have hemp : (insert (⟨0, hpos⟩ : Fin A.len) (S.image (deleteEmb A ⟨0, hpos⟩))).filter
      (· < (⟨0, hpos⟩ : Fin A.len)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hlt : x.1 < 0 := (Finset.mem_filter.mp hx).2
    omega
  rw [hemp, Finset.card_empty, pow_zero]

omit [Module.Finite K L] in
lemma faceSign_insert_zero_emb (A : WeightedList K L) (hpos : 0 < A.len)
    (S : Finset (Fin (A.delete ⟨0, hpos⟩).len)) (a : Fin (A.delete ⟨0, hpos⟩).len) :
    faceSign K (insert (⟨0, hpos⟩ : Fin A.len) (S.image (deleteEmb A ⟨0, hpos⟩)))
      (deleteEmb A ⟨0, hpos⟩ a) = - faceSign K S a := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let emb := deleteEmb A i₀
  have hlt0 : i₀ < emb a := zero_lt_deleteEmb A hpos a
  have hfilt : (insert i₀ (S.image emb)).filter (· < emb a) =
      insert i₀ ((S.filter (· < a)).image emb) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨rfl | ⟨b, hb, rfl⟩, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, ⟨hb, emb.lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro (rfl | ⟨b, ⟨hb, hlt⟩, rfl⟩)
      · exact ⟨Or.inl rfl, hlt0⟩
      · exact ⟨Or.inr ⟨b, hb, rfl⟩, emb.lt_iff_lt.mpr hlt⟩
  have hnot : i₀ ∉ (S.filter (· < a)).image emb := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩; exact deleteEmb_ne A i₀ b hb
  unfold faceSign
  change (-1 : K) ^ ((insert i₀ (S.image emb)).filter (· < emb a)).card = - (-1 : K) ^ (S.filter (· < a)).card
  rw [hfilt, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ emb.injective, pow_succ, mul_neg_one]

/-- FaceSystem `Y_{d, k}` for pivot `i₀ = ⟨0, hpos⟩` (Section 3.4 of `main.tex`). -/
noncomputable def pivotYSystem (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ) :
    FaceSystem K (A.delete ⟨0, hpos⟩).len where
  valid := fun S => IsFace A (insert ⟨0, hpos⟩ (S.image (deleteEmb A ⟨0, hpos⟩)))
  convex := fun _ hU _ hTU =>
    hU.subset (Finset.insert_subset_insert _ (Finset.image_subset_image hTU))
  term := fun S => faceTerm A d k (insert ⟨0, hpos⟩ (S.image (deleteEmb A ⟨0, hpos⟩)))
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => faceTermRes A d k (Finset.insert_subset_insert _ (Finset.image_subset_image hST))
  res_id := fun _ x => faceTermRes_id A d k _ x
  res_comp := fun _ _ x => faceTermRes_comp A d k _ _ x

set_option maxHeartbeats 400000 in
/-- When `A.Simple`, `pivotYSystem A hpos d k` is isomorphic to `fixedFaceSystem A {⟨0, hpos⟩} d k`,
so nonzero cohomology gives contraction of `{⟨0, hpos⟩}` without cochain-degree shift! -/
lemma hasNonzeroCohom_contract_of_pivotY (A : WeightedList K L) (hSimp : A.Simple)
    (hpos : 0 < A.len) (d k ℓ : ℕ)
    (hY : HasNonzeroCohom (pivotYSystem A hpos d k).toCochainComplex ℓ) :
    ∃ t ≤ d, HasNonzeroCohom (faceComplex (A.contract {⟨0, hpos⟩}) (d - t) k) ℓ := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  have hsurv : contractSurvSet A {i₀} = Finset.univ.erase i₀ := by
    ext x
    simp only [contractSurvSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have hspan1 : faceSpan A {i₀} = K ∙ A.vec i₀ := by
      unfold faceSpan; congr 1; ext v; simp
    rw [hspan1]
    constructor
    · intro hnot heq; subst heq; exact hnot (Submodule.mem_span_singleton_self _)
    · intro hne hmem
      exact hSimp x i₀ hne ((mem_span_singleton_iff_eq_span K (A.vec_ne x) (A.vec_ne i₀)).mp hmem)
  have hlen : (A.contract {i₀}).len = (A.delete i₀).len := by
    change (contractSurvSet A {i₀}).card = A.len - 1
    rw [hsurv, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  let eIdx : Fin (A.delete i₀).len ≃o Fin (A.contract {i₀}).len := Fin.castOrderIso hlen.symm
  have hemb_eq : ∀ j : Fin (A.delete i₀).len,
      contractEmb A {i₀} (eIdx j) = deleteEmb A i₀ j := by
    have hfun : (contractEmb A {i₀} ∘ eIdx) = deleteEmb A i₀ := by
      have hcard : (Finset.univ.erase i₀).card = (A.delete i₀).len := by
        change (Finset.univ.erase i₀).card = A.len - 1
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have h1 : ∀ j : Fin (A.delete i₀).len, contractEmb A {i₀} (eIdx j) ∈ Finset.univ.erase i₀ := by
        intro j
        rw [← hsurv]
        exact Finset.orderEmbOfFin_mem (contractSurvSet A {i₀}) rfl (eIdx j)
      have hsm : StrictMono (contractEmb A {i₀} ∘ eIdx) :=
        (contractEmb A {i₀}).strictMono.comp eIdx.strictMono
      exact Finset.orderEmbOfFin_unique hcard h1 hsm
    exact congrFun hfun
  have hfixed : HasNonzeroCohom (fixedFaceComplex A {i₀} d k) ℓ := by
    have hset_eq : ∀ S : Finset (Fin (A.delete i₀).len),
        insert i₀ (S.image (deleteEmb A i₀)) =
          {i₀} ∪ (S.image eIdx).image (contractEmb A {i₀}) := by
      intro S
      rw [Finset.image_image, Finset.singleton_union]
      congr 1
      ext x
      simp only [Finset.mem_image, Function.comp_apply, hemb_eq]
    have hvalid_iff : ∀ S : Finset (Fin (A.delete i₀).len),
        (pivotYSystem A hpos d k).valid S ↔
          (fixedFaceSystem A {i₀} d k).valid (S.image eIdx) := by
      intro S
      change IsFace A (insert i₀ (S.image (deleteEmb A i₀))) ↔ IsFace (A.contract {i₀}) (S.image eIdx)
      rw [isFace_contract_iff A (isFace_singleton A i₀), hset_eq]
    have hsign_eq : ∀ (S : Finset (Fin (A.delete i₀).len)) (a : Fin (A.delete i₀).len),
        faceSign K (S.image eIdx) (eIdx a) = faceSign K S a := by
      intro S a
      unfold faceSign
      have hf : (S.image eIdx).filter (· < eIdx a) = (S.filter (· < a)).image eIdx := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨b, hb, rfl⟩, hlt⟩; exact ⟨b, ⟨hb, eIdx.lt_iff_lt.mp hlt⟩, rfl⟩
        · rintro ⟨b, ⟨hb, hlt⟩, rfl⟩; exact ⟨⟨b, hb, rfl⟩, eIdx.lt_iff_lt.mpr hlt⟩
      rw [hf, Finset.card_image_of_injective _ eIdx.injective]
    let mkCastEquiv : ∀ {U₁ U₂ : Finset (Fin A.len)}, U₁ = U₂ → faceTerm A d k U₁ ≃ₗ[K] faceTerm A d k U₂ := by
      rintro U _ rfl; exact LinearEquiv.refl K _
    have hmkCast_apply : ∀ {U₁ U₂ : Finset (Fin A.len)} (h : U₁ = U₂) (v : faceTerm A d k U₁),
        mkCastEquiv h v = h ▸ v := by rintro _ _ rfl v; rfl
    let eTerm : ∀ S : Finset (Fin (A.delete i₀).len),
        (pivotYSystem A hpos d k).term S ≃ₗ[K] (fixedFaceSystem A {i₀} d k).term (S.image eIdx) :=
      fun S => mkCastEquiv (hset_eq S)
    -- Build direct CochainComplex equiv via eIdx!
    let E : ∀ j, (pivotYSystem A hpos d k).toCochainComplex.obj j ≃ₗ[K]
        (fixedFaceSystem A {i₀} d k).toCochainComplex.obj j := fun j =>
      { toFun := fun x T =>
          let S := T.1.image eIdx.symm
          have hST : S.image eIdx = T.1 := by
            ext z; simp [S, Finset.mem_image]
          have hScard : S.card = j := by
            rw [Finset.card_image_of_injective _ eIdx.symm.injective, T.2.1]
          have hSval : (pivotYSystem A hpos d k).valid S := (hvalid_iff S).mpr (hST.symm ▸ T.2.2)
          hST ▸ eTerm S (x ⟨S, hScard, hSval⟩)
        invFun := fun y S =>
          (eTerm S.1).symm (y ⟨S.1.image eIdx,
            by rw [Finset.card_image_of_injective _ eIdx.injective, S.2.1],
            (hvalid_iff S.1).mp S.2.2⟩)
        left_inv := fun x => by
          funext S
          dsimp only
          have hS : (S.1.image eIdx).image eIdx.symm = S.1 := by
            ext z; simp [Finset.mem_image]
          have hcongr_l : ∀ {α β : Type} (f : α → β) {P : α → Prop}
              {F : α → Type _} {G : β → Type _}
              (e : ∀ a, F a ≃ G (f a)) (v : ∀ a, P a → F a)
              {a₁ a₂ : α} (h : a₁ = a₂) (hf : f a₁ = f a₂) (h1 : P a₁) (h2 : P a₂),
              (e a₂).symm (hf ▸ e a₁ (v a₁ h1)) = v a₂ h2 := by
            rintro α β f P F G e v a _ rfl hf h1 h2
            exact (e a).symm_apply_apply (v a h1)
          exact hcongr_l (Finset.image eIdx) (fun U => (eTerm U).toEquiv)
            (fun U h => x ⟨U, h⟩) hS (by rw [hS])
            ⟨by rw [hS]; exact S.2.1, by rw [hS]; exact S.2.2⟩ S.2
        right_inv := fun y => by
          funext T
          dsimp only
          have hST : (T.1.image eIdx.symm).image eIdx = T.1 := by
            ext z; simp [Finset.mem_image]
          rw [LinearEquiv.apply_symm_apply (eTerm (T.1.image eIdx.symm))]
          have hcongr_r : ∀ {U₁ U₂ : Finset (Fin (A.contract {i₀}).len)} (hU : U₁ = U₂)
              (hc1 : U₁.card = j) (hv1 : (fixedFaceSystem A {i₀} d k).valid U₁)
              (hc2 : U₂.card = j) (hv2 : (fixedFaceSystem A {i₀} d k).valid U₂),
              (hU ▸ y ⟨U₁, hc1, hv1⟩ : (fixedFaceSystem A {i₀} d k).term U₂) = y ⟨U₂, hc2, hv2⟩ := by
            rintro _ _ rfl _ _ _ _; rfl
          exact hcongr_r hST (by rw [hST]; exact T.2.1) (by rw [hST]; exact T.2.2) T.2.1 T.2.2
        map_add' := fun x₁ x₂ => by
          funext T
          have hcast_add : ∀ {U V : Finset (Fin (A.contract {i₀}).len)} (h : U = V)
              (a b : (fixedFaceSystem A {i₀} d k).term U),
              h ▸ (a + b) = (h ▸ a) + (h ▸ b) := by rintro _ _ rfl a b; rfl
          let S := T.1.image eIdx.symm
          have hST : S.image eIdx = T.1 := by ext z; simp [S, Finset.mem_image]
          have hScard : S.card = j := by
            rw [Finset.card_image_of_injective _ eIdx.symm.injective, T.2.1]
          have hSval : (pivotYSystem A hpos d k).valid S := (hvalid_iff S).mpr (hST.symm ▸ T.2.2)
          change hST ▸ eTerm S (x₁ ⟨S, hScard, hSval⟩ + x₂ ⟨S, hScard, hSval⟩) =
            (hST ▸ eTerm S (x₁ ⟨S, hScard, hSval⟩)) + (hST ▸ eTerm S (x₂ ⟨S, hScard, hSval⟩))
          rw [LinearEquiv.map_add, hcast_add]
        map_smul' := fun c x => by
          funext T
          have hcast_smul : ∀ {U V : Finset (Fin (A.contract {i₀}).len)} (h : U = V)
              (a : (fixedFaceSystem A {i₀} d k).term U),
              h ▸ (c • a) = c • (h ▸ a) := by rintro _ _ rfl a; rfl
          let S := T.1.image eIdx.symm
          have hST : S.image eIdx = T.1 := by ext z; simp [S, Finset.mem_image]
          have hScard : S.card = j := by
            rw [Finset.card_image_of_injective _ eIdx.symm.injective, T.2.1]
          have hSval : (pivotYSystem A hpos d k).valid S := (hvalid_iff S).mpr (hST.symm ▸ T.2.2)
          change hST ▸ eTerm S (c • x ⟨S, hScard, hSval⟩) =
            c • (hST ▸ eTerm S (x ⟨S, hScard, hSval⟩))
          rw [LinearEquiv.map_smul, hcast_smul] }
    refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mp hY
    intro j x
    funext T
    -- Compare via E.symm!
    have hST : (T.1.image eIdx.symm).image eIdx = T.1 := by ext z; simp [Finset.mem_image]
    let S := T.1.image eIdx.symm
    have hScard : S.card = j + 1 := by rw [Finset.card_image_of_injective _ eIdx.symm.injective, T.2.1]
    have hSval : (pivotYSystem A hpos d k).valid S := (hvalid_iff S).mpr (hST.symm ▸ T.2.2)
    change ((fixedFaceSystem A {i₀} d k).toCochainComplex.d j (E j x)) T =
      hST ▸ eTerm S ((pivotYSystem A hpos d k).toCochainComplex.d j x ⟨S, hScard, hSval⟩)
    have hcast_sum : ∀ {U V : Finset (Fin (A.contract {i₀}).len)} (h : U = V) {α : Type} (s : Finset α)
        (f : α → (fixedFaceSystem A {i₀} d k).term U),
        h ▸ (∑ a ∈ s, f a) = ∑ a ∈ s, h ▸ f a := by rintro _ _ rfl _ _ _; rfl
    have hL := FaceSystem.toCochainComplex_d_apply (fixedFaceSystem A {i₀} d k) j (E j x) T
    have hR :=
      (congrArg (fun v => hST ▸ (eTerm S).toLinearMap v)
        (FaceSystem.toCochainComplex_d_apply (pivotYSystem A hpos d k) j x ⟨S, hScard, hSval⟩)).trans
        ((congrArg (fun v => hST ▸ v) (map_sum (eTerm S).toLinearMap _ S.attach)).trans
          (hcast_sum hST S.attach _))
    refine hL.trans ((Finset.sum_bij (fun i _ => ⟨eIdx.symm i.1, Finset.mem_image_of_mem _ i.2⟩)
      ?_ ?_ ?_ ?_).trans hR.symm)
    · intro i _; exact Finset.mem_attach _ _
    · intro i₁ _ i₂ _ h; exact Subtype.ext (eIdx.symm.injective (Subtype.mk.inj h))
    · intro a _
      have haT : eIdx a.1 ∈ T.1 := by
        rcases Finset.mem_image.mp a.2 with ⟨t, ht, hta⟩
        simpa [← hta] using ht
      exact ⟨⟨eIdx a.1, haT⟩, Finset.mem_attach _ _, Subtype.ext (by simp)⟩
    · intro i _
      have herase : (T.1.erase i.1).image eIdx.symm = S.erase (eIdx.symm i.1) := by
        ext z
        simp only [S, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨t, ⟨hti, ht⟩, rfl⟩
          exact ⟨eIdx.symm.injective.ne hti, t, ht, rfl⟩
        · rintro ⟨hz, t, ht, rfl⟩
          exact ⟨t, ⟨fun h => hz (congrArg eIdx.symm h), ht⟩, rfl⟩
      have herase_img : (S.erase (eIdx.symm i.1)).image eIdx = T.1.erase i.1 := by
        rw [← herase]; ext z; simp [Finset.mem_image]
      have hsign : faceSign K T.1 i.1 = faceSign K S (eIdx.symm i.1) := by
        have hST' : S.image eIdx = T.1 := hST
        have := hsign_eq S (eIdx.symm i.1)
        simpa [hST'] using this
      by_cases h : (fixedFaceSystem A {i₀} d k).valid (T.1.erase i.1)
      · have h' : (pivotYSystem A hpos d k).valid (S.erase (eIdx.symm i.1)) :=
          (hvalid_iff _).mpr (herase_img.symm ▸ h)
        refine (dite_eq_left_of_eq_true (eq_true h)).trans
          (Eq.trans ?_ (congrArg (fun z => hST ▸ (eTerm S).toLinearMap z)
            (dite_eq_left_of_eq_true (eq_true h'))).symm)
        have hcast_smul : ∀ {U V : Finset (Fin (A.contract {i₀}).len)} (h : U = V) (c : K)
            (v : (fixedFaceSystem A {i₀} d k).term U), h ▸ (c • v) = c • (h ▸ v) := by
          rintro _ _ rfl _ _; rfl
        have hstep : ∀ {S₁ S₂ : Finset (Fin (A.delete i₀).len)} (hS : S₁ = S₂)
            (hImg1 : S₁.image eIdx = T.1.erase i.1)
            (hsub2 : S₂ ⊆ S)
            (v₁ : faceTerm A d k (insert i₀ (S₁.image (deleteEmb A i₀))))
            (v₂ : faceTerm A d k (insert i₀ (S₂.image (deleteEmb A i₀))))
            (hv : (congrArg (fun W => insert i₀ (W.image (deleteEmb A i₀))) hS ▸ v₁) = v₂),
            faceTermRes A d k (Finset.union_subset_union_right (Finset.image_subset_image (Finset.erase_subset i.1 T.1)))
              (hImg1 ▸ mkCastEquiv (hset_eq S₁) v₁) =
            hST ▸ mkCastEquiv (hset_eq S)
              (faceTermRes A d k (Finset.insert_subset_insert i₀ (Finset.image_subset_image hsub2)) v₂) := by
          rintro S₁ _ rfl hImg1 hsub2 v₁ _ rfl
          have hLHS_cast : ∀ {α : Type} (g : α → Finset (Fin A.len)) {F : Finset (Fin A.len) → Type _}
              {U₁ U₂ : α} (hU : U₁ = U₂) (v : F (g U₁)),
              (@Eq.rec α U₁ (fun W _ => F (g W)) v U₂ hU) = (congrArg g hU) ▸ v := by
            rintro _ _ _ _ _ rfl _; rfl
          have hres_cast2 : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : Finset (Fin A.len)}
              (hA1 : A₁ = A₂) (hA2 : A₂ = A₃) (hB1 : B₁ = B₂) (hB2 : B₂ = B₃)
              (h1 : A₁ ⊆ B₁) (h2 : A₃ ⊆ B₃) (v : faceTerm A d k A₁),
              faceTermRes A d k h2 (hA2 ▸ (hA1 ▸ v)) = hB2 ▸ (hB1 ▸ faceTermRes A d k h1 v) := by
            rintro _ _ _ _ _ _ rfl rfl rfl rfl _ _ _; rfl
          rw [hmkCast_apply, hmkCast_apply]
          rw [hLHS_cast (fun W => {i₀} ∪ W.image (contractEmb A {i₀})) hImg1,
            hLHS_cast (fun W => {i₀} ∪ W.image (contractEmb A {i₀})) hST]
          exact hres_cast2 (hset_eq S₁) _ (hset_eq S) _ _ _ v₁
        have hv_eq : ∀ {S₁ S₂ : Finset (Fin (A.delete i₀).len)} (hS : S₁ = S₂)
            (hc1 : S₁.card = j) (hv1 : (pivotYSystem A hpos d k).valid S₁)
            (hc2 : S₂.card = j) (hv2 : (pivotYSystem A hpos d k).valid S₂),
            @Eq (faceTerm A d k (insert i₀ (S₂.image (deleteEmb A i₀))))
              (congrArg (fun W => insert i₀ (W.image (deleteEmb A i₀))) hS ▸
                (x ⟨S₁, hc1, hv1⟩ : faceTerm A d k (insert i₀ (S₁.image (deleteEmb A i₀)))))
              (x ⟨S₂, hc2, hv2⟩) := by
          rintro _ _ rfl _ _ _ _; rfl
        have hinner := hstep herase (by ext z; simp [Finset.mem_image])
          (Finset.erase_subset (eIdx.symm i.1) S) _ _
          (hv_eq herase
            (by rw [Finset.card_image_of_injective _ eIdx.symm.injective, FaceSystem.card_erase_of_valid T i])
            ((hvalid_iff _).mpr (by rw [herase, herase_img]; exact h))
            (FaceSystem.card_erase_of_valid ⟨S, hScard, hSval⟩ ⟨eIdx.symm i.1, Finset.mem_image_of_mem _ i.2⟩) h')
        have hEqR : hST ▸ (eTerm S).toLinearMap (faceSign K S (eIdx.symm i.1) •
            (pivotYSystem A hpos d k).res (Finset.erase_subset (eIdx.symm i.1) S)
              (x ⟨S.erase (eIdx.symm i.1),
                FaceSystem.card_erase_of_valid ⟨S, hScard, hSval⟩
                  ⟨eIdx.symm i.1, Finset.mem_image_of_mem _ i.2⟩, h'⟩)) =
            faceSign K S (eIdx.symm i.1) • (hST ▸ (eTerm S).toLinearMap
              ((pivotYSystem A hpos d k).res (Finset.erase_subset (eIdx.symm i.1) S)
                (x ⟨S.erase (eIdx.symm i.1),
                  FaceSystem.card_erase_of_valid ⟨S, hScard, hSval⟩
                    ⟨eIdx.symm i.1, Finset.mem_image_of_mem _ i.2⟩, h'⟩))) := by
          rw [map_smul, hcast_smul]
        exact (congrArg₂ (· • ·) hsign hinner).trans hEqR.symm
      · have h' : ¬ (pivotYSystem A hpos d k).valid (S.erase (eIdx.symm i.1)) :=
          fun hv => h (herase_img ▸ (hvalid_iff _).mp hv)
        have h0 : hST ▸ (eTerm S).toLinearMap 0 = (0 : (fixedFaceSystem A {i₀} d k).term T.1) := by
          rw [map_zero]
          have hcast0 : ∀ {U V : Finset (Fin (A.contract {i₀}).len)} (h : U = V),
              (h ▸ (0 : (fixedFaceSystem A {i₀} d k).term U)) = 0 := by rintro _ _ rfl; rfl
          exact hcast0 hST
        exact (dite_eq_right_of_eq_false (eq_false h)).trans
          (Eq.symm ((congrArg (fun z => hST ▸ (eTerm S).toLinearMap z)
            (dite_eq_right_of_eq_false (eq_false h'))).trans h0))
  exact hasNonzeroCohom_contract_of_fixedFace A {i₀} (isFace_singleton A i₀) d k ℓ hfixed

/-- Facewise restriction map `rS : faceTerm (A.delete i₀) d k S →ₗ[K] faceTerm A d k (insert i₀ (S.image emb))`. -/
noncomputable def pivotRes (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ)
    (S : Finset (Fin (A.delete ⟨0, hpos⟩).len)) :
    faceTerm (A.delete ⟨0, hpos⟩) d k S →ₗ[K]
      faceTerm A d k (insert ⟨0, hpos⟩ (S.image (deleteEmb A ⟨0, hpos⟩))) :=
  faceTermRes A d k (Finset.subset_insert ⟨0, hpos⟩ (S.image (deleteEmb A ⟨0, hpos⟩))) ∘ₗ
    (deleteTermEquiv A ⟨0, hpos⟩ d k S).toLinearMap

omit [Module.Finite K L] in
lemma pivotRes_comm (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ)
    {S T : Finset (Fin (A.delete ⟨0, hpos⟩).len)} (hST : S ⊆ T)
    (x : faceTerm (A.delete ⟨0, hpos⟩) d k S) :
    faceTermRes A d k (Finset.insert_subset_insert _ (Finset.image_subset_image hST))
        (pivotRes A hpos d k S x) =
      pivotRes A hpos d k T (faceTermRes (A.delete ⟨0, hpos⟩) d k hST x) := by
  simp only [pivotRes, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [faceTermRes_comp, ← deleteTermEquiv_comm, faceTermRes_comp]

omit [Module.Finite K L] in
/-- Equivalence between `IsFace B S ∧ A.vec i₀ ∉ faceSpan B S` and `IsFace A (insert i₀ (S.image emb))`. -/
lemma isFace_insert_iff (A : WeightedList K L) (hpos : 0 < A.len)
    (S : Finset (Fin (A.delete ⟨0, hpos⟩).len)) :
    IsFace A (insert ⟨0, hpos⟩ (S.image (deleteEmb A ⟨0, hpos⟩))) ↔
      IsFace (A.delete ⟨0, hpos⟩) S ∧ A.vec ⟨0, hpos⟩ ∉ faceSpan (A.delete ⟨0, hpos⟩) S := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  have hi₀_not : i₀ ∉ S.image emb := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact deleteEmb_ne A i₀ j hj
  constructor
  · intro hT
    refine ⟨(isFace_delete_iff A i₀ S).mpr (hT.subset (Finset.subset_insert i₀ _)), ?_⟩
    intro hmem
    rw [faceSpan_delete] at hmem
    have hspan_eq : faceSpan A (S.image emb) =
        Submodule.span K (Set.range (fun j : S.image emb => A.vec j.1)) := by
      unfold faceSpan; congr 1; ext v; simp
    have hmem' : A.vec i₀ ∈ Submodule.span K (Set.range (fun j : S.image emb => A.vec j.1)) :=
      hspan_eq ▸ hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem'
    rcases hmem' with ⟨c, hc⟩
    let g : ↥(insert i₀ (S.image emb)) → K := fun x =>
      if hx : x.1 = i₀ then -1
      else c ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    have hsum : ∑ x : ↥(insert i₀ (S.image emb)), g x • A.vec x.1 = 0 := by
      let f : Fin A.len → L := fun x =>
        if hx : x ∈ insert i₀ (S.image emb) then g ⟨x, hx⟩ • A.vec x else 0
      have hl : (∑ x : ↥(insert i₀ (S.image emb)), g x • A.vec x.1) =
          ∑ x ∈ insert i₀ (S.image emb), f x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach (insert i₀ (S.image emb)) f]
        refine Finset.sum_congr rfl fun x _ => by simp only [f, x.2, ↓reduceDIte]
      rw [hl, Finset.sum_insert hi₀_not]
      have h1 : f i₀ = - A.vec i₀ := by simp [f, g]
      have h2 : ∑ x ∈ S.image emb, f x = A.vec i₀ := by
        have hc' : (∑ j : S.image emb, c j • A.vec j.1) = A.vec i₀ := by
          simpa [Finsupp.sum_fintype] using hc
        rw [← hc', Finset.univ_eq_attach, ← Finset.sum_attach (S.image emb) f]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne : j.1 ≠ i₀ := fun h => hi₀_not (h ▸ j.2)
        have hj_ins : j.1 ∈ insert i₀ (S.image emb) := Finset.mem_insert_of_mem j.2
        simp only [f, hj_ins, ↓reduceDIte, g, hne]
      rw [h1, h2, neg_add_cancel]
    have g0 := (Fintype.linearIndependent_iff.mp hT) g hsum ⟨i₀, Finset.mem_insert_self i₀ _⟩
    simp [g] at g0
  · rintro ⟨hS, hnot⟩
    have hSimg : IsFace A (S.image emb) := (isFace_delete_iff A i₀ S).mp hS
    rw [IsFace, Fintype.linearIndependent_iff]
    intro g hg
    let f : Fin A.len → L := fun x =>
      if hx : x ∈ insert i₀ (S.image emb) then g ⟨x, hx⟩ • A.vec x else 0
    have hl : (∑ x : ↥(insert i₀ (S.image emb)), g x • A.vec x.1) =
        ∑ x ∈ insert i₀ (S.image emb), f x := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach (insert i₀ (S.image emb)) f]
      refine Finset.sum_congr rfl fun x _ => by simp only [f, x.2, ↓reduceDIte]; rfl
    rw [hl, Finset.sum_insert hi₀_not] at hg
    have hgi0 : g ⟨i₀, Finset.mem_insert_self i₀ _⟩ = 0 := by
      by_contra hc
      apply hnot
      rw [faceSpan_delete]
      have hEq : g ⟨i₀, Finset.mem_insert_self i₀ _⟩ • A.vec i₀ = - ∑ x ∈ S.image emb, f x := by
        have hfi0 : f i₀ = g ⟨i₀, Finset.mem_insert_self i₀ _⟩ • A.vec i₀ := by simp [f]
        rw [hfi0] at hg
        exact eq_neg_of_add_eq_zero_left hg
      have hvec : A.vec i₀ = (g ⟨i₀, Finset.mem_insert_self i₀ _⟩)⁻¹ • (- ∑ x ∈ S.image emb, f x) := by
        rw [← hEq, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hvec]
      refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx => ?_))
      simp only [f, Finset.mem_insert_of_mem hx, ↓reduceDIte]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    have hfi0_0 : f i₀ = 0 := by simp [f, hgi0]
    rw [hfi0_0, zero_add] at hg
    have hsumS : ∑ j : S.image emb, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • A.vec j.1 = 0 := by
      rw [Finset.univ_eq_attach]
      rw [← Finset.sum_attach (S.image emb) f] at hg
      convert hg using 2 with j _
      simp only [f, Finset.mem_insert_of_mem j.2, ↓reduceDIte]
    have hgS := (Fintype.linearIndependent_iff.mp hSimg) _ hsumS
    intro x
    rcases Finset.mem_insert.mp x.2 with hx0 | hxS
    · have : x = ⟨i₀, Finset.mem_insert_self i₀ _⟩ := Subtype.ext hx0
      rw [this]; exact hgi0
    · exact hgS ⟨x.1, hxS⟩

/-- Surjectivity of `pivotRes` on every nonspanning face `S`. -/
lemma pivotRes_surjective (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ)
    (S : Finset (Fin (A.delete ⟨0, hpos⟩).len))
    (hS0 : IsFace A (insert ⟨0, hpos⟩ (S.image (deleteEmb A ⟨0, hpos⟩)))) :
    Function.Surjective (pivotRes A hpos d k S) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  let T := insert i₀ (S.image emb)
  have hp_surj : Function.Surjective
      (facePolyDegRes A d (Finset.subset_insert i₀ (S.image emb)) ∘ₗ (deletePolyEquiv A i₀ d S).toLinearMap) :=
    (poly_nonspan_exact A i₀ d S hS0).1
  have hq_surj : Function.Surjective
      (faceExtRes A k (Finset.subset_insert i₀ (S.image emb)) ∘ₗ (deleteExtEquiv A i₀ k S).toLinearMap) := by
    have hfact : Function.Surjective (Submodule.factor (faceSpan_mono A (Finset.subset_insert i₀ (S.image emb)))) :=
      fun z => by
        rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
        exact ⟨Submodule.Quotient.mk v, rfl⟩
    have hmap_surj : Function.Surjective (faceExtRes A k (Finset.subset_insert i₀ (S.image emb))) := by
      -- Construct right inverse via any linear section of Submodule.factor
      have hex : ∃ σ : (L ⧸ faceSpan A T) →ₗ[K] (L ⧸ faceSpan A (S.image emb)),
          Submodule.factor (faceSpan_mono A (Finset.subset_insert i₀ (S.image emb))) ∘ₗ σ = LinearMap.id :=
        LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hfact)
      rcases hex with ⟨σ, hσ⟩
      intro y
      refine ⟨exteriorPower.map k σ y, ?_⟩
      change (exteriorPower.map k _ ∘ₗ exteriorPower.map k σ) y = y
      rw [← exteriorPower.map_comp, hσ, exteriorPower.map_id, LinearMap.id_apply]
    exact hmap_surj.comp (deleteExtEquiv A i₀ k S).surjective
  have hmap_eq : pivotRes A hpos d k S =
      TensorProduct.map
        (facePolyDegRes A d (Finset.subset_insert i₀ (S.image emb)) ∘ₗ (deletePolyEquiv A i₀ d S).toLinearMap)
        (faceExtRes A k (Finset.subset_insert i₀ (S.image emb)) ∘ₗ (deleteExtEquiv A i₀ k S).toLinearMap) := by
    apply TensorProduct.ext'; intro a b; rfl
  rw [hmap_eq]
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨a', rfl⟩ := hp_surj a
    obtain ⟨b', rfl⟩ := hq_surj b
    exact ⟨a' ⊗ₜ[K] b', rfl⟩
  | add y₁ y₂ h₁ h₂ =>
    rcases h₁ with ⟨x₁, rfl⟩
    rcases h₂ with ⟨x₂, rfl⟩
    exact ⟨x₁ + x₂, map_add _ _ _⟩

/-- Submodule `K_sub S ≤ faceTerm B d k S`: `⊤` if `A.vec i₀ ∈ faceSpan B S`, else `ker (pivotRes S)`. -/
noncomputable def pivotKSub (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ)
    (S : Finset (Fin (A.delete ⟨0, hpos⟩).len)) : Submodule K (faceTerm (A.delete ⟨0, hpos⟩) d k S) :=
  if A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) S then ⊤
  else LinearMap.ker (pivotRes A hpos d k S)

omit [Module.Finite K L] in
lemma pivotKSub_res (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ)
    {S T : Finset (Fin (A.delete ⟨0, hpos⟩).len)} (hST : S ⊆ T)
    {x : faceTerm (A.delete ⟨0, hpos⟩) d k S} (hx : x ∈ pivotKSub A hpos d k S) :
    faceTermRes (A.delete ⟨0, hpos⟩) d k hST x ∈ pivotKSub A hpos d k T := by
  unfold pivotKSub at hx ⊢
  by_cases hT : A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) T
  · simp [hT]
  · have hS : A.vec ⟨0, hpos⟩ ∉ faceSpan (A.delete ⟨0, hpos⟩) S :=
      fun h => hT (faceSpan_mono (A.delete ⟨0, hpos⟩) hST h)
    simp only [hT, hS, ↓reduceIte, LinearMap.mem_ker] at hx ⊢
    rw [← pivotRes_comm A hpos d k hST x, hx, map_zero]

/-- Kernel FaceSystem `K` on `B = A.delete ⟨0, hpos⟩`. -/
noncomputable def pivotKSystem (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ) :
    FaceSystem K (A.delete ⟨0, hpos⟩).len where
  valid := IsFace (A.delete ⟨0, hpos⟩)
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => ↥(pivotKSub A hpos d k S)
  addCommGroup := fun S =>
    @Submodule.addCommGroup K (faceTerm (A.delete ⟨0, hpos⟩) d k S) _
      (@TensorProduct.addCommGroup K _ (facePolyDeg (A.delete ⟨0, hpos⟩) d S)
        (faceExt (A.delete ⟨0, hpos⟩) k S)
        ((facePolyDeg (A.delete ⟨0, hpos⟩) d S).addCommGroup) _ _ _)
      TensorProduct.instModule (pivotKSub A hpos d k S)
  module := fun S => (pivotKSub A hpos d k S).module
  res := fun hST => (faceTermRes (A.delete ⟨0, hpos⟩) d k hST).restrict
    (fun _ hx => pivotKSub_res A hpos d k hST hx)
  res_id := fun S x => Subtype.ext (faceTermRes_id (A.delete ⟨0, hpos⟩) d k S x.1)
  res_comp := fun h₁ h₂ x => Subtype.ext (faceTermRes_comp (A.delete ⟨0, hpos⟩) d k h₁ h₂ x.1)

omit [Module.Finite K L] in
private lemma pivotPullNot (A : WeightedList K L) (hpos : 0 < A.len)
    {T : Finset (Fin A.len)} (hnot : (⟨0, hpos⟩ : Fin A.len) ∉ T) :
    ∃ S : Finset (Fin (A.delete ⟨0, hpos⟩).len),
      T = S.image (deleteEmb A ⟨0, hpos⟩) ∧ S.card = T.card := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let emb := deleteEmb A i₀
  let S : Finset (Fin (A.delete i₀).len) := Finset.univ.filter (fun j => emb j ∈ T)
  have hEq : T = S.image emb := by
    ext x
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hne : x ≠ i₀ := fun h => by
        have h' : x = ⟨0, hpos⟩ := h
        exact hnot (h' ▸ hx)
      have hr : x ∈ Set.range emb := by
        rw [range_deleteEmb]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
      rcases hr with ⟨j, rfl⟩
      exact ⟨j, hx, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  refine ⟨S, hEq, ?_⟩
  rw [hEq, Finset.card_image_of_injective _ emb.injective]

omit [Module.Finite K L] in
private noncomputable def pivotFVal (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ)
    (x : (pivotKSystem A hpos d k).toCochainComplex.obj j)
    (T : (faceSystem A d k).ValidFace j) : faceTerm A d k T.1 :=
  if h0 : (⟨0, hpos⟩ : Fin A.len) ∈ T.1 then 0
  else
    let S := (pivotPullNot A hpos h0).choose
    have hTeq : T.1 = S.image (deleteEmb A ⟨0, hpos⟩) := (pivotPullNot A hpos h0).choose_spec.1
    have hScard : S.card = j := by rw [(pivotPullNot A hpos h0).choose_spec.2, T.2.1]
    have hTface : IsFace A T.1 := T.2.2
    have hSface : (pivotKSystem A hpos d k).valid S :=
      (isFace_delete_iff A ⟨0, hpos⟩ S).mpr (hTeq ▸ hTface)
    hTeq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S (x ⟨S, hScard, hSface⟩).1

omit [Module.Finite K L] in
private lemma pivotFVal_eq_of_notMem (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ)
    (x : (pivotKSystem A hpos d k).toCochainComplex.obj j)
    (S : (pivotKSystem A hpos d k).ValidFace j) :
    pivotFVal A hpos d k j x ⟨S.1.image (deleteEmb A ⟨0, hpos⟩),
      by rw [Finset.card_image_of_injective _ (deleteEmb A ⟨0, hpos⟩).injective, S.2.1],
      (isFace_delete_iff A ⟨0, hpos⟩ S.1).mp S.2.2⟩ =
    deleteTermEquiv A ⟨0, hpos⟩ d k S.1 (x S).1 := by
  have h0 : (⟨0, hpos⟩ : Fin A.len) ∉ S.1.image (deleteEmb A ⟨0, hpos⟩) := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩; exact deleteEmb_ne A ⟨0, hpos⟩ b hb
  unfold pivotFVal
  rw [dite_eq_right_of_eq_false (eq_false h0)]
  have hch : (pivotPullNot A hpos h0).choose = S.1 := by
    ext b
    have h1 : deleteEmb A ⟨0, hpos⟩ b ∈ (pivotPullNot A hpos h0).choose.image (deleteEmb A ⟨0, hpos⟩) ↔
        deleteEmb A ⟨0, hpos⟩ b ∈ S.1.image (deleteEmb A ⟨0, hpos⟩) := by
      rw [← (pivotPullNot A hpos h0).choose_spec.1]
    simpa [Finset.mem_image, (deleteEmb A ⟨0, hpos⟩).injective.eq_iff] using h1
  have haux : ∀ {S₁ S₂ : Finset (Fin (A.delete ⟨0, hpos⟩).len)} (hS : S₁ = S₂)
      (hEq : S₂.image (deleteEmb A ⟨0, hpos⟩) = S₁.image (deleteEmb A ⟨0, hpos⟩))
      (hc1 : S₁.card = j) (hv1 : (pivotKSystem A hpos d k).valid S₁)
      (hc2 : S₂.card = j) (hv2 : (pivotKSystem A hpos d k).valid S₂),
      (hEq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S₁ (x ⟨S₁, hc1, hv1⟩).1 :
        faceTerm A d k (S₂.image (deleteEmb A ⟨0, hpos⟩))) =
      deleteTermEquiv A ⟨0, hpos⟩ d k S₂ (x ⟨S₂, hc2, hv2⟩).1 := by
    rintro _ _ rfl _ _ _ _ _; rfl
  dsimp only
  exact haux hch (pivotPullNot A hpos h0).choose_spec.1
    (by rw [(pivotPullNot A hpos h0).choose_spec.2,
      Finset.card_image_of_injective _ (deleteEmb A ⟨0, hpos⟩).injective, S.2.1])
    ((isFace_delete_iff A ⟨0, hpos⟩ _).mpr ((pivotPullNot A hpos h0).choose_spec.1 ▸
      ((isFace_delete_iff A ⟨0, hpos⟩ S.1).mp S.2.2)))
    S.2.1 S.2.2

omit [Module.Finite K L] in
private noncomputable def pivotFFun (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ) :
    (pivotKSystem A hpos d k).toCochainComplex.obj j →ₗ[K] (faceSystem A d k).toCochainComplex.obj j where
  toFun := pivotFVal A hpos d k j
  map_add' := fun x₁ x₂ => by
    funext T
    change pivotFVal A hpos d k j (x₁ + x₂) T = pivotFVal A hpos d k j x₁ T + pivotFVal A hpos d k j x₂ T
    dsimp only [pivotFVal]
    by_cases h0 : (⟨0, hpos⟩ : Fin A.len) ∈ T.1
    · simp only [h0, ↓reduceDIte, add_zero]
    · simp only [h0, ↓reduceDIte]
      have hcast_add : ∀ {T₁ T₂ : Finset (Fin A.len)} (h : T₁ = T₂) (a b : faceTerm A d k T₁),
          h ▸ (a + b) = (h ▸ a) + (h ▸ b) := by rintro _ _ rfl _ _; rfl
      let S := (pivotPullNot A hpos h0).choose
      have hTeq : T.1 = S.image (deleteEmb A ⟨0, hpos⟩) := (pivotPullNot A hpos h0).choose_spec.1
      have hScard : S.card = j := by rw [(pivotPullNot A hpos h0).choose_spec.2, T.2.1]
      have hTface : IsFace A T.1 := T.2.2
      have hSface : (pivotKSystem A hpos d k).valid S :=
        (isFace_delete_iff A ⟨0, hpos⟩ S).mpr (hTeq ▸ hTface)
      let v₁ : ↥(pivotKSub A hpos d k S) := x₁ ⟨S, hScard, hSface⟩
      let v₂ : ↥(pivotKSub A hpos d k S) := x₂ ⟨S, hScard, hSface⟩
      change hTeq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S (v₁ + v₂).1 =
        (hTeq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S v₁.1) +
        (hTeq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S v₂.1)
      rw [Submodule.coe_add, LinearEquiv.map_add, hcast_add]
  map_smul' := fun c x => by
    funext T
    change pivotFVal A hpos d k j (c • x) T = c • pivotFVal A hpos d k j x T
    dsimp only [pivotFVal]
    by_cases h0 : (⟨0, hpos⟩ : Fin A.len) ∈ T.1
    · simp only [h0, ↓reduceDIte, smul_zero]
    · simp only [h0, ↓reduceDIte]
      have hcast_smul : ∀ {T₁ T₂ : Finset (Fin A.len)} (h : T₁ = T₂) (a : faceTerm A d k T₁),
          h ▸ (c • a) = c • (h ▸ a) := by rintro _ _ rfl _; rfl
      let S := (pivotPullNot A hpos h0).choose
      have hTeq : T.1 = S.image (deleteEmb A ⟨0, hpos⟩) := (pivotPullNot A hpos h0).choose_spec.1
      have hScard : S.card = j := by rw [(pivotPullNot A hpos h0).choose_spec.2, T.2.1]
      have hTface : IsFace A T.1 := T.2.2
      have hSface : (pivotKSystem A hpos d k).valid S :=
        (isFace_delete_iff A ⟨0, hpos⟩ S).mpr (hTeq ▸ hTface)
      let v : ↥(pivotKSub A hpos d k S) := x ⟨S, hScard, hSface⟩
      change hTeq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S (c • v).1 =
        c • (hTeq.symm ▸ deleteTermEquiv A ⟨0, hpos⟩ d k S v.1)
      rw [Submodule.coe_smul, LinearEquiv.map_smul, hcast_smul]

set_option maxHeartbeats 400000 in
omit [Module.Finite K L] in
private lemma pivotF_comm (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ) :
    ∀ j x, (faceSystem A d k).toCochainComplex.d j (pivotFFun A hpos d k j x) =
      pivotFFun A hpos d k (j + 1) ((pivotKSystem A hpos d k).toCochainComplex.d j x) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  intro j x
  funext T
  rw [FaceSystem.toCochainComplex_d_apply]
  change (∑ a ∈ T.1.attach,
      if h : (faceSystem A d k).valid (T.1.erase a.1) then
        faceSign K T.1 a.1 • faceTermRes A d k (Finset.erase_subset a.1 T.1)
          (pivotFVal A hpos d k j x ⟨T.1.erase a.1, FaceSystem.card_erase_of_valid T a, h⟩)
      else 0) =
    pivotFVal A hpos d k (j + 1) ((pivotKSystem A hpos d k).toCochainComplex.d j x) T
  by_cases h0 : i₀ ∈ T.1
  · -- Face T contains i₀: RHS = 0; on LHS only erasing a = i₀ can give a non-i₀ face,
    -- where x is in ker(pivotRes) since T = insert i₀ (S.image emb) is a face!
    have hrhs0 : pivotFVal A hpos d k (j + 1)
        ((pivotKSystem A hpos d k).toCochainComplex.d j x) T = 0 := by
      unfold pivotFVal; exact dite_eq_left_of_eq_true (eq_true h0)
    rw [hrhs0]
    have hS_not : i₀ ∉ T.1.erase i₀ := Finset.notMem_erase i₀ T.1
    obtain ⟨S, hTer, hScard⟩ := pivotPullNot A hpos hS_not
    have hT_ins : T.1 = insert i₀ (S.image emb) := by
      rw [← hTer, Finset.insert_erase h0]
    rw [Finset.sum_eq_single ⟨i₀, h0⟩]
    · have hface_er : (faceSystem A d k).valid (T.1.erase i₀) :=
        T.2.2.subset (Finset.erase_subset i₀ T.1)
      rw [dite_eq_left_of_eq_true (eq_true hface_er)]
      dsimp only [pivotFVal]
      rw [dite_eq_right_of_eq_false (eq_false hS_not)]
      have hS_eq : (pivotPullNot A hpos hS_not).choose = S := by
        ext b
        have h1 : emb b ∈ (pivotPullNot A hpos hS_not).choose.image emb ↔ emb b ∈ S.image emb := by
          rw [← (pivotPullNot A hpos hS_not).choose_spec.1, ← hTer]
        simpa [Finset.mem_image, emb.injective.eq_iff] using h1
      have hTface : IsFace A T.1 := T.2.2
      have hS0 : IsFace A (insert i₀ (S.image emb)) := hT_ins ▸ hTface
      have hnot_span : A.vec ⟨0, hpos⟩ ∉ faceSpan (A.delete ⟨0, hpos⟩) S :=
        ((isFace_insert_iff A hpos S).mp hS0).2
      have hScard_j : S.card = j := by
        have := Finset.card_erase_of_mem h0
        rw [T.2.1] at this; omega
      have hSface : (pivotKSystem A hpos d k).valid S := ((isFace_insert_iff A hpos S).mp hS0).1
      have hker : pivotRes A hpos d k S (x ⟨S, hScard_j, hSface⟩).1 = 0 := by
        have hxmem := (x ⟨S, hScard_j, hSface⟩).2
        unfold pivotKSub at hxmem
        simpa [hnot_span] using hxmem
      have hres_cast : ∀ {U₁ U₂ V₁ V₂ : Finset (Fin A.len)} (hU : U₁ = U₂) (hV : V₁ = V₂)
          (h1 : U₁ ⊆ V₁) (h2 : U₂ ⊆ V₂) (v : faceTerm A d k U₁),
          faceTermRes A d k h2 (hU ▸ v) = hV ▸ faceTermRes A d k h1 v := by
        rintro _ _ _ _ rfl rfl _ _ _; rfl
      have hcast0 : ∀ {V₁ V₂ : Finset (Fin A.len)} (hV : V₁ = V₂),
          (hV ▸ (0 : faceTerm A d k V₁)) = 0 := by rintro _ _ rfl; rfl
      have hzero_term : ∀ {S₁ S₂ : Finset (Fin B.len)} (hS : S₁ = S₂)
          (hEq : T.1.erase i₀ = S₁.image emb)
          (hc1 : S₁.card = j) (hf1 : (pivotKSystem A hpos d k).valid S₁)
          (hc2 : S₂.card = j) (hf2 : (pivotKSystem A hpos d k).valid S₂)
          (hTins : T.1 = insert i₀ (S₂.image emb))
          (hker2 : pivotRes A hpos d k S₂ (x ⟨S₂, hc2, hf2⟩).1 = 0),
          faceSign K T.1 i₀ • faceTermRes A d k (Finset.erase_subset i₀ T.1)
            (hEq.symm ▸ deleteTermEquiv A i₀ d k S₁ (x ⟨S₁, hc1, hf1⟩).1) = 0 := by
        rintro S₁ _ rfl hEq hc1 hf1 hc2 hf2 hTins hker2
        have hval := hres_cast hEq.symm hTins.symm (Finset.subset_insert i₀ (S₁.image emb))
          (Finset.erase_subset i₀ T.1) (deleteTermEquiv A i₀ d k S₁ (x ⟨S₁, hc1, hf1⟩).1)
        rw [hval]
        have hpiv : faceTermRes A d k (Finset.subset_insert i₀ (S₁.image emb))
            (deleteTermEquiv A i₀ d k S₁ (x ⟨S₁, hc1, hf1⟩).1) =
            pivotRes A hpos d k S₁ (x ⟨S₁, hc1, hf1⟩).1 := rfl
        rw [hpiv, hker2, hcast0, smul_zero]
      exact hzero_term hS_eq (pivotPullNot A hpos hS_not).choose_spec.1
        (by rw [(pivotPullNot A hpos hS_not).choose_spec.2, FaceSystem.card_erase_of_valid T ⟨i₀, h0⟩])
        ((isFace_delete_iff A i₀ _).mpr ((pivotPullNot A hpos hS_not).choose_spec.1 ▸ hface_er))
        hScard_j hSface hT_ins hker
    · intro a _ hne
      have ha_ne : a.1 ≠ i₀ := fun h => hne (Subtype.ext h)
      have h0_er : i₀ ∈ T.1.erase a.1 := Finset.mem_erase.mpr ⟨ha_ne.symm, h0⟩
      by_cases hf : (faceSystem A d k).valid (T.1.erase a.1)
      · rw [dite_eq_left_of_eq_true (eq_true hf)]
        have hval0 : pivotFVal A hpos d k j x
            ⟨T.1.erase a.1, FaceSystem.card_erase_of_valid T a, hf⟩ = 0 := by
          unfold pivotFVal; exact dite_eq_left_of_eq_true (eq_true h0_er)
        rw [hval0, map_zero, smul_zero]
      · exact dite_eq_right_of_eq_false (eq_false hf)
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · -- Face T does not contain i₀: compare term-by-term with pivotKSystem.d!
    let S := (pivotPullNot A hpos h0).choose
    have hTeq : T.1 = S.image emb := (pivotPullNot A hpos h0).choose_spec.1
    have hScard : S.card = j + 1 := by rw [(pivotPullNot A hpos h0).choose_spec.2, T.2.1]
    have hTface : IsFace A T.1 := T.2.2
    have hSface : (pivotKSystem A hpos d k).valid S := (isFace_delete_iff A i₀ S).mpr (hTeq ▸ hTface)
    have hrhs_def : pivotFVal A hpos d k (j + 1)
        ((pivotKSystem A hpos d k).toCochainComplex.d j x) T =
        hTeq.symm ▸ (deleteTermEquiv A i₀ d k S)
          (((pivotKSystem A hpos d k).toCochainComplex.d j x ⟨S, hScard, hSface⟩)).1 := by
      unfold pivotFVal
      exact dite_eq_right_of_eq_false (eq_false h0)
    have hval_sum : (((pivotKSystem A hpos d k).toCochainComplex.d j x ⟨S, hScard, hSface⟩)).1 =
        ∑ b ∈ S.attach,
          if h : (pivotKSystem A hpos d k).valid (S.erase b.1) then
            faceSign K S b.1 • faceTermRes B d k (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h⟩).1
          else 0 := by
      rw [FaceSystem.toCochainComplex_d_apply]
      refine (AddSubmonoidClass.coe_finsetSum _ S.attach).trans
        (Finset.sum_congr rfl fun b _ => ?_)
      by_cases h : (pivotKSystem A hpos d k).valid (S.erase b.1)
      · have hl : (if h' : (pivotKSystem A hpos d k).valid (S.erase b.1) then
            faceSign K S b.1 • (pivotKSystem A hpos d k).res (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h'⟩)
          else 0 : ↥(pivotKSub A hpos d k S)) =
            faceSign K S b.1 • (pivotKSystem A hpos d k).res (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h⟩) :=
          dite_eq_left_of_eq_true (eq_true h)
        have hr : (if h' : (pivotKSystem A hpos d k).valid (S.erase b.1) then
            faceSign K S b.1 • faceTermRes B d k (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h'⟩).1
          else 0) =
            faceSign K S b.1 • faceTermRes B d k (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h⟩).1 :=
          dite_eq_left_of_eq_true (eq_true h)
        exact (congrArg Subtype.val hl).trans hr.symm
      · have hl : (if h' : (pivotKSystem A hpos d k).valid (S.erase b.1) then
            faceSign K S b.1 • (pivotKSystem A hpos d k).res (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h'⟩)
          else 0 : ↥(pivotKSub A hpos d k S)) = 0 := dite_eq_right_of_eq_false (eq_false h)
        have hr : (if h' : (pivotKSystem A hpos d k).valid (S.erase b.1) then
            faceSign K S b.1 • faceTermRes B d k (Finset.erase_subset b.1 S)
              (x ⟨S.erase b.1, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ b, h'⟩).1
          else 0) = 0 := dite_eq_right_of_eq_false (eq_false h)
        exact (congrArg Subtype.val hl).trans hr.symm
    have hcast_sum : ∀ {V₁ V₂ : Finset (Fin A.len)} (hV : V₁ = V₂) {α : Type} (s : Finset α)
        (g : α → faceTerm A d k V₁), hV ▸ (∑ a ∈ s, g a) = ∑ a ∈ s, hV ▸ g a := by
      rintro _ _ rfl _ _ _; rfl
    rw [hrhs_def, hval_sum]
    change _ = hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap (∑ b ∈ S.attach, _)
    rw [map_sum, hcast_sum hTeq.symm]
    refine Finset.sum_bij (fun a _ => ⟨(Finset.mem_image.mp (by rw [← hTeq]; exact a.2)).choose,
      (Finset.mem_image.mp (by rw [← hTeq]; exact a.2)).choose_spec.1⟩) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_attach _ _
    · intro a₁ _ a₂ _ h
      apply Subtype.ext
      have h1 := (Finset.mem_image.mp (by rw [← hTeq]; exact a₁.2)).choose_spec.2
      have h2 := (Finset.mem_image.mp (by rw [← hTeq]; exact a₂.2)).choose_spec.2
      rw [← h1, ← h2, Subtype.mk.inj h]
    · intro b _
      have hbT : emb b.1 ∈ T.1 := by rw [hTeq]; exact Finset.mem_image_of_mem emb b.2
      refine ⟨⟨emb b.1, hbT⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
      exact emb.injective (Finset.mem_image.mp (by rw [← hTeq]; exact hbT)).choose_spec.2
    · intro a _
      have ha_img : a.1 ∈ S.image emb := by rw [← hTeq]; exact a.2
      let b := (Finset.mem_image.mp ha_img).choose
      have hbS : b ∈ S := (Finset.mem_image.mp ha_img).choose_spec.1
      have hba : emb b = a.1 := (Finset.mem_image.mp ha_img).choose_spec.2
      have h0_er : i₀ ∉ T.1.erase a.1 := fun hm => h0 (Finset.mem_of_mem_erase hm)
      have herase : T.1.erase a.1 = (S.erase b).image emb := by
        let av : Fin A.len := a.1
        have hba' : emb b = av := hba
        change T.1.erase av = (S.erase b).image emb
        rw [hTeq, ← hba']
        ext z; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, c, hc, rfl⟩; exact ⟨c, ⟨fun h => hne (congrArg emb h), hc⟩, rfl⟩
        · rintro ⟨c, ⟨hne, hc⟩, rfl⟩; exact ⟨emb.injective.ne hne, c, hc, rfl⟩
      have hsign : faceSign K T.1 a.1 = faceSign K S b := by
        let av : Fin A.len := a.1
        have hba' : emb b = av := hba
        change faceSign K T.1 av = faceSign K S b
        rw [hTeq, ← hba']; unfold faceSign
        have hf : (S.image emb).filter (· < emb b) = (S.filter (· < b)).image emb := by
          ext z; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨c, hc, rfl⟩, hlt⟩; exact ⟨c, ⟨hc, emb.lt_iff_lt.mp hlt⟩, rfl⟩
          · rintro ⟨c, ⟨hc, hlt⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, emb.lt_iff_lt.mpr hlt⟩
        rw [hf, Finset.card_image_of_injective _ emb.injective]
      by_cases hf : (faceSystem A d k).valid (T.1.erase a.1)
      · have hf_face : IsFace A (T.1.erase a.1) := hf
        have hfB : (pivotKSystem A hpos d k).valid (S.erase b) :=
          (isFace_delete_iff A i₀ _).mpr (by rw [← herase]; exact hf_face)
        refine (dite_eq_left_of_eq_true (eq_true hf)).trans
          (Eq.trans ?_ (congrArg (fun v => hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap v)
            (dite_eq_left_of_eq_true (eq_true hfB))).symm)
        have hcast_smul : ∀ {V₁ V₂ : Finset (Fin A.len)} (hV : V₁ = V₂) (c : K) (v : faceTerm A d k V₁),
            hV ▸ (c • v) = c • (hV ▸ v) := by rintro _ _ rfl _ _; rfl
        have hres_cast2 : ∀ {V₁ V₂ : Finset (Fin A.len)} (hV : V₁ = V₂)
            (h1 : (S.erase b).image emb ⊆ V₁) (h2 : (S.erase b).image emb ⊆ V₂)
            (v : faceTerm A d k ((S.erase b).image emb)),
            faceTermRes A d k h2 v = hV ▸ faceTermRes A d k h1 v := by
          rintro _ _ rfl _ _ _; rfl
        have hinner_step : ∀ {U : Finset (Fin A.len)} (hU : U = (S.erase b).image emb)
            (hsub : U ⊆ T.1) (hcU : U.card = j) (hvU : (faceSystem A d k).valid U),
            faceTermRes A d k hsub (pivotFVal A hpos d k j x ⟨U, hcU, hvU⟩) =
              hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap
                (faceTermRes B d k (Finset.erase_subset b S)
                  (x ⟨S.erase b, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ ⟨b, hbS⟩, hfB⟩).1) := by
          rintro _ rfl hsub hcU hvU
          rw [pivotFVal_eq_of_notMem A hpos d k j x
            ⟨S.erase b, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ ⟨b, hbS⟩, hfB⟩]
          rw [hres_cast2 hTeq.symm (Finset.image_subset_image (Finset.erase_subset b S)) hsub,
            deleteTermEquiv_comm]
          rfl
        have hinner := hinner_step herase (Finset.erase_subset a.1 T.1)
          (FaceSystem.card_erase_of_valid T a) hf
        have hEqR : hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap
            (faceSign K S b • faceTermRes B d k (Finset.erase_subset b S)
              (x ⟨S.erase b, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ ⟨b, hbS⟩, hfB⟩).1) =
            faceSign K S b • (hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap
              (faceTermRes B d k (Finset.erase_subset b S)
                (x ⟨S.erase b, FaceSystem.card_erase_of_valid ⟨S, hScard, hSface⟩ ⟨b, hbS⟩, hfB⟩).1)) := by
          rw [map_smul, hcast_smul]
        exact (congrArg₂ (· • ·) hsign hinner).trans hEqR.symm
      · have hfB : ¬ (pivotKSystem A hpos d k).valid (S.erase b) :=
          fun hb => hf (herase.symm ▸ (isFace_delete_iff A i₀ _).mp hb)
        have h0R : hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap 0 =
            (0 : faceTerm A d k T.1) := by
          rw [map_zero]
          have hcast0 : ∀ {V₁ V₂ : Finset (Fin A.len)} (hV : V₁ = V₂),
              (hV ▸ (0 : faceTerm A d k V₁)) = 0 := by rintro _ _ rfl; rfl
          exact hcast0 hTeq.symm
        exact (dite_eq_right_of_eq_false (eq_false hf)).trans
          (Eq.symm ((congrArg (fun v => hTeq.symm ▸ (deleteTermEquiv A i₀ d k S).toLinearMap v)
            (dite_eq_right_of_eq_false (eq_false hfB))).trans h0R))

omit [Module.Finite K L] in
private noncomputable def pivotGFun (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ) :
    (faceSystem A d k).toCochainComplex.obj j →ₗ[K]
      (coneId (pivotYSystem A hpos d k).toCochainComplex).obj j :=
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let emb := deleteEmb A i₀
  let hY_sub : ∀ {U : Finset (Fin (A.delete i₀).len)},
      (pivotYSystem A hpos d k).valid U → (faceSystem A d k).valid (U.image emb) :=
    fun h => h.subset (Finset.subset_insert i₀ _)
  let hi₀_not : ∀ S : Finset (Fin (A.delete i₀).len), i₀ ∉ S.image emb := fun S hm => by
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact deleteEmb_ne A i₀ j hj
  match j with
  | 0 =>
    { toFun := fun x S =>
        faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
          (x ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
            hY_sub S.2.2⟩)
      map_add' := fun x₁ x₂ => by funext S; exact map_add _ _ _
      map_smul' := fun c x => by funext S; exact map_smul _ c _ }
  | j' + 1 =>
    let uMap : (faceSystem A d k).toCochainComplex.obj (j' + 1) →ₗ[K]
        (pivotYSystem A hpos d k).toCochainComplex.obj (j' + 1) :=
      { toFun := fun x S =>
          faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
            (x ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
              hY_sub S.2.2⟩)
        map_add' := fun x₁ x₂ => by funext S; exact map_add _ _ _
        map_smul' := fun c x => by funext S; exact map_smul _ c _ }
    let vMap : (faceSystem A d k).toCochainComplex.obj (j' + 1) →ₗ[K]
        (pivotYSystem A hpos d k).toCochainComplex.obj j' :=
      { toFun := fun x S =>
          x ⟨insert i₀ (S.1.image emb), by
            rw [Finset.card_insert_of_notMem (hi₀_not S.1),
              Finset.card_image_of_injective _ emb.injective, S.2.1],
            S.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    uMap.prod vMap

set_option maxHeartbeats 400000 in
omit [Module.Finite K L] in
private lemma pivotG_comm (A : WeightedList K L) (hpos : 0 < A.len) (d k : ℕ) :
    ∀ j x, (coneId (pivotYSystem A hpos d k).toCochainComplex).d j (pivotGFun A hpos d k j x) =
      pivotGFun A hpos d k (j + 1) ((faceSystem A d k).toCochainComplex.d j x) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  let Fsys := faceSystem A d k
  let Ysys := pivotYSystem A hpos d k
  have hi₀_not : ∀ S : Finset (Fin B.len), i₀ ∉ S.image emb := fun S hm => by
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact deleteEmb_ne A i₀ j hj
  have hY_sub : ∀ {U : Finset (Fin B.len)}, Ysys.valid U → Fsys.valid (U.image emb) :=
    fun h => h.subset (Finset.subset_insert i₀ _)
  have hY_ins : ∀ {U : Finset (Fin B.len)}, Ysys.valid U → Fsys.valid (insert i₀ (U.image emb)) :=
    fun h => h
  -- Helper proving the u-component commutes with d for EVERY j!
  have hg_u_comm : ∀ j (x : Fsys.toCochainComplex.obj j) (S : Ysys.ValidFace (j + 1)),
      faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
        (Fsys.toCochainComplex.d j x ⟨S.1.image emb,
          by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
          hY_sub S.2.2⟩) =
      Ysys.toCochainComplex.d j
        (fun T : Ysys.ValidFace j =>
          faceTermRes A d k (Finset.subset_insert i₀ (T.1.image emb))
            (x ⟨T.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, T.2.1],
              hY_sub T.2.2⟩)) S := by
    intro j x S
    have hL := congrArg (faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb)))
      (FaceSystem.toCochainComplex_d_apply Fsys j x ⟨S.1.image emb,
        by rw [Finset.card_image_of_injective _ emb.injective, S.2.1], hY_sub S.2.2⟩)
    have hR := FaceSystem.toCochainComplex_d_apply Ysys j
      (fun T : Ysys.ValidFace j => faceTermRes A d k (Finset.subset_insert i₀ (T.1.image emb))
        (x ⟨T.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, T.2.1],
          hY_sub T.2.2⟩)) S
    refine (hL.trans (map_sum _ _ _)).trans ((Finset.sum_bij (fun a _ => ⟨(Finset.mem_image.mp a.2).choose,
      (Finset.mem_image.mp a.2).choose_spec.1⟩) ?_ ?_ ?_ ?_).trans hR.symm)
    · intro a _; exact Finset.mem_attach _ _
    · intro a₁ _ a₂ _ h
      apply Subtype.ext
      have h1 := (Finset.mem_image.mp a₁.2).choose_spec.2
      have h2 := (Finset.mem_image.mp a₂.2).choose_spec.2
      rw [← h1, ← h2, Subtype.mk.inj h]
    · intro b _
      refine ⟨⟨emb b.1, Finset.mem_image_of_mem emb b.2⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
      exact emb.injective (Finset.mem_image.mp (Finset.mem_image_of_mem emb b.2)).choose_spec.2
    · intro a _
      let b := (Finset.mem_image.mp a.2).choose
      have hbS : b ∈ S.1 := (Finset.mem_image.mp a.2).choose_spec.1
      have hba : emb b = a.1 := (Finset.mem_image.mp a.2).choose_spec.2
      have herase : (S.1.image emb).erase a.1 = (S.1.erase b).image emb := by
        rw [← hba]; ext z; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, c, hc, rfl⟩; exact ⟨c, ⟨fun h => hne (congrArg emb h), hc⟩, rfl⟩
        · rintro ⟨c, ⟨hne, hc⟩, rfl⟩; exact ⟨emb.injective.ne hne, c, hc, rfl⟩
      have hsign : faceSign K (S.1.image emb) a.1 = faceSign K S.1 b := by
        rw [← hba]; unfold faceSign
        have hf : (S.1.image emb).filter (· < emb b) = (S.1.filter (· < b)).image emb := by
          ext z; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨c, hc, rfl⟩, hlt⟩; exact ⟨c, ⟨hc, emb.lt_iff_lt.mp hlt⟩, rfl⟩
          · rintro ⟨c, ⟨hc, hlt⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, emb.lt_iff_lt.mpr hlt⟩
        rw [hf, Finset.card_image_of_injective _ emb.injective]
      have hface_l : Fsys.valid ((S.1.image emb).erase a.1) :=
        S.2.2.subset ((Finset.erase_subset _ _).trans (Finset.subset_insert i₀ _))
      have hface_r : Ysys.valid (S.1.erase b) :=
        S.2.2.subset (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset b S.1)))
      refine (congrArg (faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb)))
          (dite_eq_left_of_eq_true (eq_true hface_l))).trans
        (Eq.trans ?_ (dite_eq_left_of_eq_true (eq_true hface_r)).symm)
      refine (map_smul (faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb)))
          (faceSign K (S.1.image emb) a.1) _).trans (congrArg₂ (· • ·) hsign ?_)
      have hcongr_u : ∀ {U₁ U₂ : Finset (Fin A.len)} (hU : U₁ = U₂)
          (h1 : U₁ ⊆ insert i₀ (S.1.image emb)) (h2 : U₂ ⊆ insert i₀ (S.1.image emb))
          (hc1 : U₁.card = j) (hv1 : Fsys.valid U₁) (hc2 : U₂.card = j) (hv2 : Fsys.valid U₂),
          faceTermRes A d k h1 (x ⟨U₁, hc1, hv1⟩) = faceTermRes A d k h2 (x ⟨U₂, hc2, hv2⟩) := by
        rintro _ _ rfl _ _ _ _ _ _; rfl
      have hcompL := faceTermRes_comp A d k (Finset.erase_subset a.1 (S.1.image emb))
        (Finset.subset_insert i₀ (S.1.image emb))
        (x ⟨(S.1.image emb).erase a.1,
          FaceSystem.card_erase_of_valid ⟨S.1.image emb,
            by rw [Finset.card_image_of_injective _ emb.injective, S.2.1], hY_sub S.2.2⟩ a, hface_l⟩)
      have hcompR := faceTermRes_comp A d k (Finset.subset_insert i₀ ((S.1.erase b).image emb))
        (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset b S.1)))
        (x ⟨(S.1.erase b).image emb,
          by rw [Finset.card_image_of_injective _ emb.injective,
            FaceSystem.card_erase_of_valid S ⟨b, hbS⟩], hY_sub hface_r⟩)
      exact hcompL.trans ((hcongr_u herase _ _
        (FaceSystem.card_erase_of_valid ⟨S.1.image emb,
          by rw [Finset.card_image_of_injective _ emb.injective, S.2.1], hY_sub S.2.2⟩ a)
        hface_l
        (by rw [Finset.card_image_of_injective _ emb.injective, FaceSystem.card_erase_of_valid S ⟨b, hbS⟩])
        (hY_sub hface_r)).trans hcompR.symm)
  -- Helper proving the v-component commutes with d for j = 0 and j = j' + 1!
  have hg_v_comm_zero : ∀ (x : Fsys.toCochainComplex.obj 0) (S : Ysys.ValidFace 0),
      Fsys.toCochainComplex.d 0 x ⟨insert i₀ (S.1.image emb), by
          rw [Finset.card_insert_of_notMem (hi₀_not S.1),
            Finset.card_image_of_injective _ emb.injective, S.2.1], hY_ins S.2.2⟩ =
      faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
          (x ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
            hY_sub S.2.2⟩) := by
    intro x S
    let T := insert i₀ (S.1.image emb)
    let Tface : Fsys.ValidFace 1 := ⟨T, by
      rw [Finset.card_insert_of_notMem (hi₀_not S.1),
        Finset.card_image_of_injective _ emb.injective, S.2.1], hY_ins S.2.2⟩
    have hL := (FaceSystem.toCochainComplex_d_apply Fsys 0 x Tface).trans
      (Finset.add_sum_erase _ _ (Finset.mem_attach T ⟨i₀, Finset.mem_insert_self i₀ _⟩)).symm
    have her0 : T.erase i₀ = S.1.image emb := Finset.erase_insert (hi₀_not S.1)
    have hf0 : Fsys.valid (T.erase i₀) := S.2.2.subset (Finset.erase_subset i₀ T)
    have hcongr_x : ∀ {U₁ U₂ : Finset (Fin A.len)} (hU : U₁ = U₂) (h1 : U₁ ⊆ T) (h2 : U₂ ⊆ T)
        (hc1 : U₁.card = 0) (hv1 : Fsys.valid U₁) (hc2 : U₂.card = 0) (hv2 : Fsys.valid U₂),
        faceTermRes A d k h1 (x ⟨U₁, hc1, hv1⟩) = faceTermRes A d k h2 (x ⟨U₂, hc2, hv2⟩) := by
      rintro _ _ rfl _ _ _ _ _ _; rfl
    have hSempty : S.1 = ∅ := Finset.card_eq_zero.mp S.2.1
    refine hL.trans ((congrArg₂ (· + ·) ?_ ?_).trans (add_zero _))
    · refine (dite_eq_left_of_eq_true (eq_true hf0)).trans ?_
      refine (congrArg₂ (· • ·) (faceSign_insert_zero_self A hpos S.1) rfl).trans
        ((one_smul K _).trans ?_)
      exact hcongr_x her0 (Finset.erase_subset i₀ T) (Finset.subset_insert i₀ (S.1.image emb))
        (FaceSystem.card_erase_of_valid Tface ⟨i₀, Finset.mem_insert_self i₀ _⟩) hf0
        (by rw [Finset.card_image_of_injective _ emb.injective, S.2.1]) (hY_sub S.2.2)
    · refine Finset.sum_eq_zero fun a ha => ?_
      exfalso
      have hne : a.1 ≠ i₀ := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
      have hmem := (Finset.mem_insert.mp a.2).resolve_left hne
      simp [hSempty] at hmem
  have hg_v_comm_succ : ∀ j' (x : Fsys.toCochainComplex.obj (j' + 1)) (S : Ysys.ValidFace (j' + 1)),
      let uVal : faceTerm A d k (insert i₀ (S.1.image emb)) :=
        faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
          (x ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
            hY_sub S.2.2⟩)
      let dY : faceTerm A d k (insert i₀ (S.1.image emb)) :=
        Ysys.toCochainComplex.d j'
          (fun T : Ysys.ValidFace j' =>
            x ⟨insert i₀ (T.1.image emb), by
              rw [Finset.card_insert_of_notMem (hi₀_not T.1),
                Finset.card_image_of_injective _ emb.injective, T.2.1], hY_ins T.2.2⟩) S
      Fsys.toCochainComplex.d (j' + 1) x ⟨insert i₀ (S.1.image emb), by
          rw [Finset.card_insert_of_notMem (hi₀_not S.1),
            Finset.card_image_of_injective _ emb.injective, S.2.1], hY_ins S.2.2⟩ = uVal - dY := by
    intro j' x S
    dsimp only
    let T := insert i₀ (S.1.image emb)
    let Tface : Fsys.ValidFace (j' + 2) := ⟨T, by
      rw [Finset.card_insert_of_notMem (hi₀_not S.1),
        Finset.card_image_of_injective _ emb.injective, S.2.1], hY_ins S.2.2⟩
    have hL := (FaceSystem.toCochainComplex_d_apply Fsys (j' + 1) x Tface).trans
      (Finset.add_sum_erase _ _ (Finset.mem_attach T ⟨i₀, Finset.mem_insert_self i₀ _⟩)).symm
    have hR := (congrArg Neg.neg (FaceSystem.toCochainComplex_d_apply Ysys j'
      (fun U : Ysys.ValidFace j' =>
        x ⟨insert i₀ (U.1.image emb), by
          rw [Finset.card_insert_of_notMem (hi₀_not U.1),
            Finset.card_image_of_injective _ emb.injective, U.2.1], hY_ins U.2.2⟩) S)).trans
      (Finset.sum_neg_distrib _).symm
    have hcongr_x : ∀ {U₁ U₂ : Finset (Fin A.len)} (hU : U₁ = U₂) (h1 : U₁ ⊆ T) (h2 : U₂ ⊆ T)
        (hc1 : U₁.card = j' + 1) (hv1 : Fsys.valid U₁) (hc2 : U₂.card = j' + 1) (hv2 : Fsys.valid U₂),
        faceTermRes A d k h1 (x ⟨U₁, hc1, hv1⟩) = faceTermRes A d k h2 (x ⟨U₂, hc2, hv2⟩) := by
      rintro _ _ rfl _ _ _ _ _ _; rfl
    refine hL.trans ((congrArg₂ (· + ·) ?_ ?_).trans (sub_eq_add_neg _ _).symm)
    · have her0 : T.erase i₀ = S.1.image emb := Finset.erase_insert (hi₀_not S.1)
      have hf0 : Fsys.valid (T.erase i₀) := S.2.2.subset (Finset.erase_subset i₀ T)
      refine (dite_eq_left_of_eq_true (eq_true hf0)).trans ?_
      refine (congrArg₂ (· • ·) (faceSign_insert_zero_self A hpos S.1) rfl).trans
        ((one_smul K _).trans ?_)
      exact hcongr_x her0 (Finset.erase_subset i₀ T) (Finset.subset_insert i₀ (S.1.image emb))
        (FaceSystem.card_erase_of_valid Tface ⟨i₀, Finset.mem_insert_self i₀ _⟩) hf0
        (by rw [Finset.card_image_of_injective _ emb.injective, S.2.1]) (hY_sub S.2.2)
    · refine (Finset.sum_bij (fun (a : ↥T) ha =>
        have hne : a.1 ≠ i₀ := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
        have hmem : a.1 ∈ S.1.image emb := (Finset.mem_insert.mp a.2).resolve_left hne
        ⟨(Finset.mem_image.mp hmem).choose, (Finset.mem_image.mp hmem).choose_spec.1⟩)
        ?_ ?_ ?_ ?_).trans hR.symm
      · intro a _; exact Finset.mem_attach _ _
      · intro a₁ ha₁ a₂ ha₂ h
        apply Subtype.ext
        have hne₁ : a₁.1 ≠ i₀ := fun h' => (Finset.mem_erase.mp ha₁).1 (Subtype.ext h')
        have hne₂ : a₂.1 ≠ i₀ := fun h' => (Finset.mem_erase.mp ha₂).1 (Subtype.ext h')
        have h1 := (Finset.mem_image.mp ((Finset.mem_insert.mp a₁.2).resolve_left hne₁)).choose_spec.2
        have h2 := (Finset.mem_image.mp ((Finset.mem_insert.mp a₂.2).resolve_left hne₂)).choose_spec.2
        rw [← h1, ← h2, Subtype.mk.inj h]
      · intro b _
        have hbT : emb b.1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_image_of_mem emb b.2)
        have hne : (⟨emb b.1, hbT⟩ : ↥T) ≠ ⟨i₀, Finset.mem_insert_self i₀ _⟩ :=
          fun h => deleteEmb_ne A i₀ b.1 (Subtype.mk.inj h)
        refine ⟨⟨emb b.1, hbT⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩, Subtype.ext ?_⟩
        exact emb.injective (Finset.mem_image.mp ((Finset.mem_insert.mp hbT).resolve_left
          (deleteEmb_ne A i₀ b.1))).choose_spec.2
      · intro a ha
        have hne : a.1 ≠ i₀ := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
        have hmem : a.1 ∈ S.1.image emb := (Finset.mem_insert.mp a.2).resolve_left hne
        let b := (Finset.mem_image.mp hmem).choose
        have hbS : b ∈ S.1 := (Finset.mem_image.mp hmem).choose_spec.1
        have hba : emb b = a.1 := (Finset.mem_image.mp hmem).choose_spec.2
        have herase : T.erase a.1 = insert i₀ ((S.1.erase b).image emb) := by
          let av : Fin A.len := a.1
          have hba' : emb b = av := hba
          change T.erase av = insert i₀ ((S.1.erase b).image emb)
          rw [← hba']; ext z
          simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨hz, rfl | ⟨c, hc, rfl⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨c, ⟨fun h => hz (congrArg emb h), hc⟩, rfl⟩
          · rintro (rfl | ⟨c, ⟨hcb, hc⟩, rfl⟩)
            · exact ⟨(deleteEmb_ne A i₀ b).symm, Or.inl rfl⟩
            · exact ⟨emb.injective.ne hcb, Or.inr ⟨c, hc, rfl⟩⟩
        have hfl : Fsys.valid (T.erase a.1) := S.2.2.subset (Finset.erase_subset a.1 T)
        have hfr : Ysys.valid (S.1.erase b) :=
          S.2.2.subset (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset b S.1)))
        have hsign : faceSign K T a.1 = -faceSign K S.1 b := by
          rw [← hba]; exact faceSign_insert_zero_emb A hpos S.1 b
        refine (dite_eq_left_of_eq_true (eq_true hfl)).trans
          (Eq.trans ?_ (congrArg Neg.neg (dite_eq_left_of_eq_true (eq_true hfr))).symm)
        refine (congrArg₂ (· • ·) hsign
          (hcongr_x herase (Finset.erase_subset a.1 T)
            (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset b S.1)))
            (FaceSystem.card_erase_of_valid Tface a) hfl
            (by rw [Finset.card_insert_of_notMem (hi₀_not _), Finset.card_image_of_injective _ emb.injective,
              FaceSystem.card_erase_of_valid S ⟨b, hbS⟩]) (hY_ins hfr))).trans (neg_smul _ _)
  intro j x
  cases j with
  | zero =>
    apply Prod.ext
    · funext S; exact (hg_u_comm 0 x S).symm
    · funext S; exact (hg_v_comm_zero x S).symm
  | succ j' =>
    apply Prod.ext
    · funext S; exact (hg_u_comm (j' + 1) x S).symm
    · funext S; exact (hg_v_comm_succ j' x S).symm

omit [Module.Finite K L] in
private lemma pivotF_injective (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ) :
    Function.Injective (pivotFFun A hpos d k j) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let emb := deleteEmb A i₀
  intro x₁ x₂ h
  funext S
  have hpt : pivotFVal A hpos d k j x₁ ⟨S.1.image emb,
        by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
        (isFace_delete_iff A i₀ S.1).mp S.2.2⟩ =
      pivotFVal A hpos d k j x₂ ⟨S.1.image emb,
        by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
        (isFace_delete_iff A i₀ S.1).mp S.2.2⟩ :=
    congrFun h ⟨S.1.image emb,
      by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
      (isFace_delete_iff A i₀ S.1).mp S.2.2⟩
  rw [pivotFVal_eq_of_notMem A hpos d k j x₁ S, pivotFVal_eq_of_notMem A hpos d k j x₂ S] at hpt
  exact Subtype.ext ((deleteTermEquiv A i₀ d k S.1).injective hpt)

private lemma pivotG_surjective (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ) :
    Function.Surjective (pivotGFun A hpos d k j) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  let Fsys := faceSystem A d k
  let Ysys := pivotYSystem A hpos d k
  have hi₀_not : ∀ S : Finset (Fin B.len), i₀ ∉ S.image emb := fun S hm => by
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact deleteEmb_ne A i₀ j hj
  have hY_sub : ∀ {U : Finset (Fin B.len)}, Ysys.valid U → Fsys.valid (U.image emb) :=
    fun h => h.subset (Finset.subset_insert i₀ _)
  cases j with
  | zero =>
    intro u
    let e0 : Finset (Fin B.len) := ∅
    have hY0 : IsFace A {i₀} := isFace_singleton A i₀
    have hY0_val : Ysys.valid e0 := by
      change IsFace A (insert i₀ (e0.image emb)); simpa [e0] using hY0
    let y0 := Classical.choose (pivotRes_surjective A hpos d k e0 hY0_val
      (u ⟨e0, Finset.card_empty, hY0_val⟩))
    let hlift : Fsys.toCochainComplex.obj 0 := fun T =>
      if hT : T.1 = e0.image emb then
        hT.symm ▸ (deleteTermEquiv A i₀ d k e0 y0 : faceTerm A d k (e0.image emb))
      else 0
    refine ⟨hlift, ?_⟩
    funext S
    have hS0 : S.1 = e0 := Finset.card_eq_zero.mp S.2.1
    have hSeq : S = ⟨e0, Finset.card_empty, hY0_val⟩ := Subtype.ext hS0
    rw [hSeq]
    have he0_card : (e0.image emb).card = 0 := by
      rw [Finset.card_image_of_injective _ emb.injective]; exact Finset.card_empty
    change faceTermRes A d k (Finset.subset_insert i₀ (e0.image emb))
        (hlift ⟨e0.image emb, he0_card, hY_sub hY0_val⟩) =
      u ⟨e0, Finset.card_empty, hY0_val⟩
    have hhl : hlift ⟨e0.image emb, he0_card, hY_sub hY0_val⟩ = deleteTermEquiv A i₀ d k e0 y0 :=
      dite_eq_left_of_eq_true (eq_true rfl)
    exact (congrArg (faceTermRes A d k (Finset.subset_insert i₀ (e0.image emb))) hhl).trans
      (Classical.choose_spec (pivotRes_surjective A hpos d k e0 hY0_val
        (u ⟨e0, Finset.card_empty, hY0_val⟩)))
  | succ j' =>
    rintro ⟨u, v⟩
    let hlift : Fsys.toCochainComplex.obj (j' + 1) := fun T =>
      if h0 : i₀ ∈ T.1 then
        let S := (pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose
        have hTer : T.1.erase i₀ = S.image emb :=
          (pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose_spec.1
        have hTins : T.1 = insert i₀ (S.image emb) := by rw [← hTer, Finset.insert_erase h0]
        have hScard : S.card = j' := by
          have hcard_er := Finset.card_erase_of_mem h0
          rw [T.2.1] at hcard_er
          rw [(pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose_spec.2, hcard_er]
          omega
        have hTface : IsFace A T.1 := T.2.2
        have hSval : Ysys.valid S := by
          change IsFace A (insert i₀ (S.image emb)); rw [← hTins]; exact hTface
        hTins.symm ▸ (v ⟨S, hScard, hSval⟩ : faceTerm A d k (insert i₀ (S.image emb)))
      else
        let S := (pivotPullNot A hpos h0).choose
        have hTeq : T.1 = S.image emb := (pivotPullNot A hpos h0).choose_spec.1
        have hScard : S.card = j' + 1 := by rw [(pivotPullNot A hpos h0).choose_spec.2, T.2.1]
        if hSval : Ysys.valid S then
          let y := Classical.choose (pivotRes_surjective A hpos d k S hSval (u ⟨S, hScard, hSval⟩))
          hTeq.symm ▸ (deleteTermEquiv A i₀ d k S y : faceTerm A d k (S.image emb))
        else 0
    refine ⟨hlift, ?_⟩
    apply Prod.ext
    · funext S
      have h0 : i₀ ∉ S.1.image emb := hi₀_not S.1
      have hScard_img : (S.1.image emb).card = j' + 1 := by
        rw [Finset.card_image_of_injective _ emb.injective, S.2.1]
      change faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
          (hlift ⟨S.1.image emb, hScard_img, hY_sub S.2.2⟩) = u S
      dsimp only [hlift]
      rw [dite_eq_right_of_eq_false (eq_false h0)]
      have hch : (pivotPullNot A hpos h0).choose = S.1 := by
        ext b
        have h1 : emb b ∈ (pivotPullNot A hpos h0).choose.image emb ↔ emb b ∈ S.1.image emb := by
          rw [← (pivotPullNot A hpos h0).choose_spec.1]
        simpa [Finset.mem_image, emb.injective.eq_iff] using h1
      have hcongr_u : ∀ {S₁ S₂ : Finset (Fin B.len)} (hS : S₁ = S₂)
          (hEq : S₂.image emb = S₁.image emb) (hc1 : S₁.card = j' + 1)
          (hc2 : S₂.card = j' + 1) (hv2 : Ysys.valid S₂),
          faceTermRes A d k (Finset.subset_insert i₀ (S₂.image emb))
            (if hSval : Ysys.valid S₁ then
              hEq.symm ▸ (deleteTermEquiv A i₀ d k S₁
                (Classical.choose (pivotRes_surjective A hpos d k S₁ hSval (u ⟨S₁, hc1, hSval⟩))) :
                faceTerm A d k (S₁.image emb))
            else 0) = u ⟨S₂, hc2, hv2⟩ := by
        rintro S₁ _ rfl hEq hc1 hc2 hv2
        have hcast_id : ∀ {U : Finset (Fin A.len)} {F : Finset (Fin A.len) → Type _}
            (h : U = U) (a : F U), (h ▸ a : F U) = a := fun _ _ => rfl
        refine (congrArg (faceTermRes A d k (Finset.subset_insert i₀ (S₁.image emb)))
          ((dite_eq_left_of_eq_true (eq_true hv2)).trans (hcast_id hEq.symm _))).trans ?_
        exact Classical.choose_spec (pivotRes_surjective A hpos d k S₁ hv2 (u ⟨S₁, hc1, hv2⟩))
      exact hcongr_u hch (pivotPullNot A hpos h0).choose_spec.1
        (by rw [(pivotPullNot A hpos h0).choose_spec.2, Finset.card_image_of_injective _ emb.injective, S.2.1])
        S.2.1 S.2.2
    · funext S
      rcases S with ⟨S_val, hS_card, hS_val⟩
      have h0 : i₀ ∈ insert i₀ (S_val.image emb) := Finset.mem_insert_self i₀ _
      have hTcard : (insert i₀ (S_val.image emb)).card = j' + 1 := by
        rw [Finset.card_insert_of_notMem (hi₀_not S_val),
          Finset.card_image_of_injective _ emb.injective, hS_card]
      have hstep_v : ∀ (T : Fsys.ValidFace (j' + 1)) (h0T : i₀ ∈ T.1)
          (hTeq : T.1 = insert i₀ (S_val.image emb)),
          hlift T = hTeq.symm ▸ (v ⟨S_val, hS_card, hS_val⟩ : faceTerm A d k (insert i₀ (S_val.image emb))) := by
        intro T h0T hTeq
        dsimp only [hlift]
        rw [dite_eq_left_of_eq_true (eq_true h0T)]
        have hch : (pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose = S_val := by
          ext b
          have h1 : emb b ∈ (pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose.image emb ↔
              emb b ∈ S_val.image emb := by
            rw [← (pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose_spec.1,
              hTeq, Finset.erase_insert (hi₀_not S_val)]
          simpa [Finset.mem_image, emb.injective.eq_iff] using h1
        have hcongr_v : ∀ {S₁ S₂ : Finset (Fin B.len)} (hS : S₁ = S₂)
            (h1 : T.1 = insert i₀ (S₁.image emb)) (h2 : T.1 = insert i₀ (S₂.image emb))
            (hc1 : S₁.card = j') (hv1 : Ysys.valid S₁)
            (hc2 : S₂.card = j') (hv2 : Ysys.valid S₂),
            (h1.symm ▸ (v ⟨S₁, hc1, hv1⟩ : faceTerm A d k (insert i₀ (S₁.image emb))) : faceTerm A d k T.1) =
              h2.symm ▸ (v ⟨S₂, hc2, hv2⟩ : faceTerm A d k (insert i₀ (S₂.image emb))) := by
          rintro _ _ rfl _ _ _ _ _ _; rfl
        exact hcongr_v hch
          (by rw [← (pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)).choose_spec.1, Finset.insert_erase h0T])
          hTeq (by rw [hch]; exact hS_card) (by rw [hch]; exact hS_val) hS_card hS_val
      exact hstep_v ⟨insert i₀ (S_val.image emb), hTcard, hS_val⟩ h0 rfl

omit [Module.Finite K L] in
private lemma pivotFG_exact (A : WeightedList K L) (hpos : 0 < A.len) (d k j : ℕ)
    (x : (faceSystem A d k).toCochainComplex.obj j) :
    pivotGFun A hpos d k j x = 0 ↔ x ∈ LinearMap.range (pivotFFun A hpos d k j) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  let Fsys := faceSystem A d k
  let Ksys := pivotKSystem A hpos d k
  let Ysys := pivotYSystem A hpos d k
  have hi₀_not : ∀ S : Finset (Fin B.len), i₀ ∉ S.image emb := fun S hm => by
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact deleteEmb_ne A i₀ j hj
  have hY_sub : ∀ {U : Finset (Fin B.len)}, Ysys.valid U → Fsys.valid (U.image emb) :=
    fun h => h.subset (Finset.subset_insert i₀ _)
  have hY_ins : ∀ {U : Finset (Fin B.len)}, Ysys.valid U → Fsys.valid (insert i₀ (U.image emb)) :=
    fun h => h
  constructor
  · intro hgx
    have hzero_i0 : ∀ T : Fsys.ValidFace j, i₀ ∈ T.1 → x T = 0 := by
      intro T h0
      cases j with
      | zero => exfalso; exact Finset.notMem_empty i₀ (Finset.card_eq_zero.mp T.2.1 ▸ h0)
      | succ j' =>
        have hv0 := congrFun (congrArg Prod.snd hgx)
        obtain ⟨S, hTer, hScard⟩ := pivotPullNot A hpos (Finset.notMem_erase i₀ T.1)
        have hTins : T.1 = insert i₀ (S.image emb) := by rw [← hTer, Finset.insert_erase h0]
        have hScard' : S.card = j' := by
          have := Finset.card_erase_of_mem h0; rw [T.2.1] at this; omega
        have hTface : IsFace A T.1 := T.2.2
        have hSval : Ysys.valid S := by
          change IsFace A (insert i₀ (S.image emb)); rw [← hTins]; exact hTface
        have hpt := hv0 ⟨S, hScard', hSval⟩
        have hTeq : (⟨insert i₀ (S.image emb), by
            rw [Finset.card_insert_of_notMem (hi₀_not S),
              Finset.card_image_of_injective _ emb.injective, hScard'], hSval⟩ :
            Fsys.ValidFace (j' + 1)) = T := Subtype.ext hTins.symm
        rw [← hTeq]; exact hpt
    have hu0 : ∀ S : Ysys.ValidFace j,
        faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
          (x ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
            S.2.2.subset (Finset.subset_insert i₀ _)⟩) = 0 := by
      intro S
      cases j with
      | zero => exact congrFun hgx S
      | succ j' => exact congrFun (congrArg Prod.fst hgx) S
    let a : Ksys.toCochainComplex.obj j := fun S =>
      let xS : faceTerm A d k (S.1.image (deleteEmb A ⟨0, hpos⟩)) :=
        x ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
          (isFace_delete_iff A i₀ S.1).mp S.2.2⟩
      ⟨(deleteTermEquiv A ⟨0, hpos⟩ d k S.1).symm xS, by
        unfold pivotKSub
        by_cases hsp : A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) S.1
        · simp only [hsp, ↓reduceIte]; trivial
        · simp only [hsp, ↓reduceIte, LinearMap.mem_ker, pivotRes, LinearMap.comp_apply,
            LinearEquiv.coe_coe]
          have hmap_eq : ∀ {u v : faceTerm A d k (S.1.image (deleteEmb A ⟨0, hpos⟩))}, u = v →
              faceTermRes A d k (Finset.subset_insert ⟨0, hpos⟩ (S.1.image (deleteEmb A ⟨0, hpos⟩))) u =
              faceTermRes A d k (Finset.subset_insert ⟨0, hpos⟩ (S.1.image (deleteEmb A ⟨0, hpos⟩))) v := by
            rintro _ _ rfl; rfl
          refine (hmap_eq ((deleteTermEquiv A ⟨0, hpos⟩ d k S.1).apply_symm_apply xS)).trans ?_
          have hSval : Ysys.valid S.1 := (isFace_insert_iff A hpos S.1).mpr ⟨S.2.2, hsp⟩
          exact hu0 ⟨S.1, S.2.1, hSval⟩⟩
    refine ⟨a, ?_⟩
    funext T
    change pivotFVal A hpos d k j a T = x T
    unfold pivotFVal
    by_cases h0 : (⟨0, hpos⟩ : Fin A.len) ∈ T.1
    · exact (dite_eq_left_of_eq_true (eq_true h0)).trans (hzero_i0 T h0).symm
    · refine (dite_eq_right_of_eq_false (eq_false h0)).trans ?_
      dsimp only [a]
      let S := (pivotPullNot A hpos h0).choose
      have hTeq : T.1 = S.image (deleteEmb A ⟨0, hpos⟩) := (pivotPullNot A hpos h0).choose_spec.1
      have hScard_img : (S.image (deleteEmb A ⟨0, hpos⟩)).card = j := by rw [← hTeq]; exact T.2.1
      have hSface_img : Fsys.valid (S.image (deleteEmb A ⟨0, hpos⟩)) := by rw [← hTeq]; exact T.2.2
      let xS : faceTerm A d k (S.image (deleteEmb A ⟨0, hpos⟩)) := x ⟨S.image (deleteEmb A ⟨0, hpos⟩), hScard_img, hSface_img⟩
      have hcongr_x : ∀ {U₁ U₂ : Finset (Fin A.len)} (hU : U₁ = U₂)
          (hc1 : U₁.card = j) (hv1 : Fsys.valid U₁) (hc2 : U₂.card = j) (hv2 : Fsys.valid U₂),
          (hU ▸ x ⟨U₁, hc1, hv1⟩ : faceTerm A d k U₂) = x ⟨U₂, hc2, hv2⟩ := by
        rintro _ _ rfl _ _ _ _; rfl
      have hcast_eq : ∀ {u v : faceTerm A d k (S.image (deleteEmb A ⟨0, hpos⟩))}, u = v →
          (hTeq.symm ▸ u : faceTerm A d k T.1) = (hTeq.symm ▸ v : faceTerm A d k T.1) := by
        rintro _ _ rfl; rfl
      refine (hcast_eq ((deleteTermEquiv A ⟨0, hpos⟩ d k S).apply_symm_apply xS)).trans ?_
      exact hcongr_x hTeq.symm hScard_img hSface_img T.2.1 T.2.2
  · rintro ⟨a, rfl⟩
    have hker_step : ∀ (j' : ℕ) (a' : Ksys.toCochainComplex.obj j') (S : Ysys.ValidFace j'),
        faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
          (pivotFFun A hpos d k j' a' ⟨S.1.image emb, by rw [Finset.card_image_of_injective _ emb.injective, S.2.1],
            hY_sub S.2.2⟩) = 0 := by
      intro j' a' S
      have hSface : Ksys.valid S.1 := ((isFace_insert_iff A hpos S.1).mp S.2.2).1
      change faceTermRes A d k (Finset.subset_insert i₀ (S.1.image emb))
        (pivotFVal A hpos d k j' a' ⟨S.1.image emb,
          by rw [Finset.card_image_of_injective _ emb.injective, S.2.1], hY_sub S.2.2⟩) = 0
      rw [pivotFVal_eq_of_notMem A hpos d k j' a' ⟨S.1, S.2.1, hSface⟩]
      have hnot : A.vec ⟨0, hpos⟩ ∉ faceSpan (A.delete ⟨0, hpos⟩) S.1 :=
        ((isFace_insert_iff A hpos S.1).mp S.2.2).2
      have ha := (a' ⟨S.1, S.2.1, hSface⟩).2
      unfold pivotKSub at ha
      simp only [hnot, ↓reduceIte, LinearMap.mem_ker, pivotRes, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at ha
      exact ha
    cases j with
    | zero =>
      funext S; exact hker_step 0 a S
    | succ j' =>
      apply Prod.ext
      · funext S; exact hker_step (j' + 1) a S
      · funext S
        have hScard_ins : (insert i₀ (S.1.image emb)).card = j' + 1 := by
          rw [Finset.card_insert_of_notMem (hi₀_not S.1),
            Finset.card_image_of_injective _ emb.injective, S.2.1]
        change pivotFVal A hpos d k (j' + 1) a ⟨insert i₀ (S.1.image emb), hScard_ins, hY_ins S.2.2⟩ = 0
        unfold pivotFVal
        exact dite_eq_left_of_eq_true (eq_true (Finset.mem_insert_self i₀ _))

/-- **Equation (3.6) of `main.tex`**: `0 → K → C(A) → ConeId Y → 0` yields `H^ℓ(K) ≠ 0` from `H^ℓ(C(A)) ≠ 0`. -/
lemma hasNonzeroCohom_pivotK_of_faceComplex (A : WeightedList K L) (hpos : 0 < A.len) (d k ℓ : ℕ)
    (hH : HasNonzeroCohom (faceComplex A d k) ℓ) :
    HasNonzeroCohom (pivotKSystem A hpos d k).toCochainComplex ℓ := by
  let fMap : CochainMap (pivotKSystem A hpos d k).toCochainComplex (faceSystem A d k).toCochainComplex :=
    ⟨pivotFFun A hpos d k, pivotF_comm A hpos d k⟩
  let gMap : CochainMap (faceSystem A d k).toCochainComplex (coneId (pivotYSystem A hpos d k).toCochainComplex) :=
    ⟨pivotGFun A hpos d k, pivotG_comm A hpos d k⟩
  have hses : IsShortExact fMap gMap := fun j =>
    ⟨pivotF_injective A hpos d k j, pivotG_surjective A hpos d k j, pivotFG_exact A hpos d k j⟩
  rcases CochainComplex.hasNonzeroCohom_middle_of_ses hses hH with hK | hCone
  · exact hK
  · exact absurd hCone (not_hasNonzeroCohom_coneId (pivotYSystem A hpos d k).toCochainComplex ℓ)

/-! ### Minimal Support Decomposition of `N_{d, k}` -/

/-- `I` is a minimal support of `v` in `B`: `IsFace B I`, `v ∈ faceSpan B I`, and no proper subset spans `v`. -/
def IsMinSupport (B : WeightedList K L) (v : L) (I : Finset (Fin B.len)) : Prop :=
  IsFace B I ∧ v ∈ faceSpan B I ∧ ∀ J : Finset (Fin B.len), J ⊂ I → v ∉ faceSpan B J

omit [Module.Finite K L] in
lemma exists_unique_minSupport (B : WeightedList K L) (v : L) {S : Finset (Fin B.len)}
    (hS : IsFace B S) (hv : v ∈ faceSpan B S) :
    ∃! I : Finset (Fin B.len), I ⊆ S ∧ IsMinSupport B v I := by
  let bS := faceSpanBasis B S hS
  let c : S → K := fun j => bS.repr ⟨v, hv⟩ j
  let I : Finset (Fin B.len) := S.attach.filter (fun j => c j ≠ 0) |>.image Subtype.val
  have hIS : I ⊆ S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact j.2
  have hv_repr : v = ∑ j : S, c j • B.vec j.1 := by
    have h1 := congrArg Subtype.val (bS.sum_repr ⟨v, hv⟩).symm
    simpa [c, bS, faceSpanBasis_apply] using h1
  have hvI : v ∈ faceSpan B I := by
    rw [hv_repr]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hcj : c j = 0
    · rw [hcj, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, ?_, rfl⟩)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcj⟩, rfl⟩
  have hsub_of_span : ∀ J : Finset (Fin B.len), J ⊆ S → v ∈ faceSpan B J → I ⊆ J := by
    intro J hJS hvJ
    have hspanJ : faceSpan B J = Submodule.span K (Set.range (fun j : J => B.vec j.1)) := by
      unfold faceSpan; congr 1; ext w; simp
    have hvJ' : v ∈ Submodule.span K (Set.range (fun j : J => B.vec j.1)) := hspanJ ▸ hvJ
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hvJ'
    rcases hvJ' with ⟨d, hd⟩
    have hd' : ∑ j : J, d j • B.vec j.1 = v := by simpa [Finsupp.sum_fintype] using hd
    let dS : S → K := fun j => if hj : j.1 ∈ J then d ⟨j.1, hj⟩ else 0
    have hsum_eq : ∑ j : S, (c j - dS j) • B.vec j.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hv_repr]
      suffices h : ∑ j : S, dS j • B.vec j.1 = v by rw [h, sub_self]
      rw [← hd']
      let f : Fin B.len → L := fun x => if hx : x ∈ J then d ⟨x, hx⟩ • B.vec x else 0
      have h1 : (∑ j : S, dS j • B.vec j.1) = ∑ x ∈ S, f x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach S f]
        refine Finset.sum_congr rfl fun j _ => by simp only [f, dS]; split_ifs <;> simp
      have h2 : (∑ j : J, d j • B.vec j.1) = ∑ x ∈ J, f x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach J f]
        refine Finset.sum_congr rfl fun j _ => by simp only [f, j.2, ↓reduceDIte]
      rw [h1, h2]
      symm
      refine Finset.sum_subset hJS fun x _ hxnot => by simp [f, hxnot]
    have hcd : ∀ j : S, c j = dS j := fun j =>
      sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hS) _ hsum_eq j)
    intro x hxI
    rcases Finset.mem_image.mp hxI with ⟨j, hj, rfl⟩
    have hne : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [hcd j] at hne
    by_contra hnotJ
    simp [dS, hnotJ] at hne
  refine ⟨I, ⟨hIS, hS.subset hIS, hvI, fun J hJI hvJ => ?_⟩, ?_⟩
  · exact hJI.not_subset (hsub_of_span J (hJI.subset.trans hIS) hvJ)
  · rintro I' ⟨hI'S, _, hvI', hmin'⟩
    have hII' : I ⊆ I' := hsub_of_span I' hI'S hvI'
    by_contra hne
    exact hmin' I (ssubset_iff_subset_ne.mpr ⟨hII', Ne.symm hne⟩) hvI

omit [Module.Finite K L] in
lemma card_ge_two_of_isMinSupport_simple (A : WeightedList K L) (hSimp : A.Simple)
    (hpos : 0 < A.len) {I : Finset (Fin (A.delete ⟨0, hpos⟩).len)}
    (hI : IsMinSupport (A.delete ⟨0, hpos⟩) (A.vec ⟨0, hpos⟩) I) :
    2 ≤ I.card := by
  by_contra hlt
  push Not at hlt
  have hcases : I.card = 0 ∨ I.card = 1 := by omega
  rcases hcases with h0 | h1
  · have hI0 : I = ∅ := Finset.card_eq_zero.mp h0
    have hv := hI.2.1
    rw [hI0] at hv
    have hbot : faceSpan (A.delete ⟨0, hpos⟩) ∅ = ⊥ := by unfold faceSpan; simp
    rw [hbot] at hv
    exact A.vec_ne ⟨0, hpos⟩ hv
  · rcases Finset.card_eq_one.mp h1 with ⟨j, rfl⟩
    have hv := hI.2.1
    have hsp : faceSpan (A.delete ⟨0, hpos⟩) {j} = K ∙ A.vec (deleteEmb A ⟨0, hpos⟩ j) := by
      unfold faceSpan; congr 1; ext w; simp [delete_vec]
    rw [hsp] at hv
    exact hSimp ⟨0, hpos⟩ (deleteEmb A ⟨0, hpos⟩ j) (deleteEmb_ne A ⟨0, hpos⟩ j).symm
      ((mem_span_singleton_iff_eq_span K (A.vec_ne ⟨0, hpos⟩) (A.vec_ne _)).mp hv)

set_option maxHeartbeats 600000 in
/-- Decomposition of the spanning subcomplex `N_{d, k}` into independent minimal-support components:
nonzero `H^ℓ(N_{d, k})` contracts some minimal support `I` of size `w ≥ 2`! -/
lemma hasNonzeroCohom_contract_of_spanSub (A : WeightedList K L) (hSimp : A.Simple)
    (hpos : 0 < A.len) (d k ℓ : ℕ)
    (hN : HasNonzeroCohom
      ((faceSystem (A.delete ⟨0, hpos⟩) d k).subOfUpward
        (fun S => A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) S)
        (fun hST hv => faceSpan_mono _ hST hv)).toCochainComplex ℓ) :
    ∃ I : Finset (Fin (A.delete ⟨0, hpos⟩).len),
      IsFace (A.delete ⟨0, hpos⟩) I ∧ 2 ≤ I.card ∧
      A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) I ∧
      I.card ≤ ℓ ∧ ∃ t ≤ d,
        HasNonzeroCohom (faceComplex ((A.delete ⟨0, hpos⟩).contract I) (d - t) k) (ℓ - I.card) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let Nsys := (faceSystem B d k).subOfUpward
    (fun S => A.vec i₀ ∈ faceSpan B S) (fun hST hv => faceSpan_mono B hST hv)
  let ι := { I : Finset (Fin B.len) // IsMinSupport B (A.vec i₀) I }
  let SubI : ι → FaceSystem K B.len := fun I =>
    (faceSystem B d k).subOfUpward (fun S => I.1 ⊆ S) (fun hST hIS => hIS.trans hST)
  let Cpi : CochainComplex K := CochainComplex.pi (fun I : ι => (SubI I).toCochainComplex)
  -- Key equivalence: Nsys.toCochainComplex ≃ Cpi!
  have hpi : HasNonzeroCohom Cpi ℓ := by
    let Φ : ∀ j, Nsys.toCochainComplex.obj j →ₗ[K] Cpi.obj j := fun j =>
      { toFun := fun x I S =>
          x ⟨S.1, S.2.1, S.2.2.1, faceSpan_mono B S.2.2.2 I.2.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hbij : ∀ j, Function.Bijective (Φ j) := by
      intro j
      constructor
      · intro x₁ x₂ h
        funext S
        obtain ⟨I, ⟨hIS, hImin⟩, _⟩ := exists_unique_minSupport B (A.vec i₀) S.2.2.1 S.2.2.2
        exact congrFun (congrFun h ⟨I, hImin⟩) ⟨S.1, S.2.1, S.2.2.1, hIS⟩
      · intro y
        let x : Nsys.toCochainComplex.obj j := fun S =>
          let huniq := exists_unique_minSupport B (A.vec i₀) S.2.2.1 S.2.2.2
          y ⟨huniq.choose, huniq.choose_spec.1.2⟩ ⟨S.1, S.2.1, S.2.2.1, huniq.choose_spec.1.1⟩
        refine ⟨x, ?_⟩
        funext I S
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, x]
        have huniq := exists_unique_minSupport B (A.vec i₀) S.2.2.1 (faceSpan_mono B S.2.2.2 I.2.2.1)
        have hIeq : (⟨huniq.choose, huniq.choose_spec.1.2⟩ : ι) = I :=
          Subtype.ext (huniq.choose_spec.2 I.1 ⟨S.2.2.2, I.2⟩).symm
        have hcongr : ∀ {I₁ I₂ : ι} (_hI : I₁ = I₂) (h1 : I₁.1 ⊆ S.1) (h2 : I₂.1 ⊆ S.1),
            y I₁ ⟨S.1, S.2.1, S.2.2.1, h1⟩ = y I₂ ⟨S.1, S.2.1, S.2.2.1, h2⟩ := by
          rintro _ _ rfl _ _; rfl
        exact hcongr hIeq huniq.choose_spec.1.1 S.2.2.2
    let E : ∀ j, Nsys.toCochainComplex.obj j ≃ₗ[K] Cpi.obj j :=
      fun j => LinearEquiv.ofBijective (Φ j) (hbij j)
    refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mp hN
    intro j x
    funext I T
    let xI : (SubI I).toCochainComplex.obj j := fun S =>
      x ⟨S.1, S.2.1, S.2.2.1, faceSpan_mono B S.2.2.2 I.2.2.1⟩
    change (SubI I).toCochainComplex.d j xI T =
      Nsys.toCochainComplex.d j x ⟨T.1, T.2.1, T.2.2.1, faceSpan_mono B T.2.2.2 I.2.2.1⟩
    rw [FaceSystem.toCochainComplex_d_apply, FaceSystem.toCochainComplex_d_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : (SubI I).valid (T.1.erase a.1) ↔ Nsys.valid (T.1.erase a.1) := by
      change (IsFace B (T.1.erase a.1) ∧ I.1 ⊆ T.1.erase a.1) ↔
        (IsFace B (T.1.erase a.1) ∧ A.vec i₀ ∈ faceSpan B (T.1.erase a.1))
      constructor
      · rintro ⟨hf, hsub⟩; exact ⟨hf, faceSpan_mono B hsub I.2.2.1⟩
      · rintro ⟨hf, hsp⟩
        refine ⟨hf, ?_⟩
        obtain ⟨J, ⟨hJsub, hJmin⟩, _⟩ := exists_unique_minSupport B (A.vec i₀) hf hsp
        have huniq := exists_unique_minSupport B (A.vec i₀) T.2.2.1 (faceSpan_mono B T.2.2.2 I.2.2.1)
        have hJI : J = I.1 := by
          have h1 := huniq.choose_spec.2 J ⟨hJsub.trans (Finset.erase_subset a.1 T.1), hJmin⟩
          have h2 := huniq.choose_spec.2 I.1 ⟨T.2.2.2, I.2⟩
          rw [h1, h2]
        exact hJI ▸ hJsub
    by_cases h1 : (SubI I).valid (T.1.erase a.1)
    · have h2 : Nsys.valid (T.1.erase a.1) := hiff.mp h1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      rfl
    · have h2 : ¬ Nsys.valid (T.1.erase a.1) := fun h => h1 (hiff.mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      rfl
  obtain ⟨⟨I, hImin⟩, hIH⟩ := CochainComplex.exists_hasNonzeroCohom_of_pi _ hpi
  obtain ⟨hle, t, ht, hcon⟩ := hasNonzeroCohom_contract_of_subContains B I hImin.1 d k ℓ hIH
  exact ⟨I, hImin.1, card_ge_two_of_isMinSupport_simple A hSimp hpos hImin, hImin.2.1, hle, t, ht, hcon⟩

set_option maxHeartbeats 1600000 in
/-- **Simple Pivot Theorem (Section 3.4 of `main.tex`)**:
For a simple nonempty weighted list `A` with `H^ℓ(C_{d, k}(A; L)) ≠ 0`, letting `i₀ = ⟨0, hpos⟩`
and `B = A.delete i₀`, one of the four reductions holds:
1. **Support contraction**: `∃ I` face of `B`, `2 ≤ I.card`, `A.vec i₀ ∈ faceSpan B I`, `I.card ≤ ℓ`,
   `∃ t ≤ d`, `H^{ℓ - |I|}(C_{d - t, k}(B / I)) ≠ 0`;
2. **Exterior contraction**: `1 ≤ k ∧ ∃ t ≤ d`, `H^ℓ(C_{d - t, k - 1}(A / {i₀})) ≠ 0`;
3. **Paid deletion**: `A.wt i₀ ≤ d ∧ H^ℓ(C_{d - A.wt i₀, k}(B)) ≠ 0`;
4. **Shifted contraction**: `A.wt i₀ ≤ d ∧ ∃ I` face of `B`, `2 ≤ I.card`, `A.vec i₀ ∈ faceSpan B I`,
   `I.card ≤ ℓ + 1`, `∃ t ≤ d - A.wt i₀`, `H^{ℓ + 1 - |I|}(C_{d - A.wt i₀ - t, k}(B / I)) ≠ 0`. -/
theorem pivot_simple (A : WeightedList K L) (hSimp : A.Simple) (hpos : 0 < A.len) (d k ℓ : ℕ)
    (hH : HasNonzeroCohom (faceComplex A d k) ℓ) :
    let i₀ : Fin A.len := ⟨0, hpos⟩
    let B := A.delete i₀
    (∃ I : Finset (Fin B.len), IsFace B I ∧ 2 ≤ I.card ∧ A.vec i₀ ∈ faceSpan B I ∧
        I.card ≤ ℓ ∧ ∃ t ≤ d, HasNonzeroCohom (faceComplex (B.contract I) (d - t) k) (ℓ - I.card)) ∨
    (1 ≤ k ∧ ∃ t ≤ d, HasNonzeroCohom (faceComplex (A.contract {i₀}) (d - t) (k - 1)) ℓ) ∨
    (A.wt i₀ ≤ d ∧ HasNonzeroCohom (faceComplex B (d - A.wt i₀) k) ℓ) ∨
    (A.wt i₀ ≤ d ∧ ∃ I : Finset (Fin B.len), IsFace B I ∧ 2 ≤ I.card ∧ A.vec i₀ ∈ faceSpan B I ∧
        I.card ≤ ℓ + 1 ∧ ∃ t ≤ d - A.wt i₀,
          HasNonzeroCohom (faceComplex (B.contract I) (d - A.wt i₀ - t) k) (ℓ + 1 - I.card)) := by
  let i₀ : Fin A.len := ⟨0, hpos⟩
  let B := A.delete i₀
  let emb := deleteEmb A i₀
  -- Step 1: Pass to K = pivotKSystem A hpos d k
  have hK : HasNonzeroCohom (pivotKSystem A hpos d k).toCochainComplex ℓ :=
    hasNonzeroCohom_pivotK_of_faceComplex A hpos d k ℓ hH
  -- Step 2: Split K by upward-closed property P_span S := A.vec i₀ ∈ faceSpan B S
  let P_span : Finset (Fin B.len) → Prop := fun S => A.vec i₀ ∈ faceSpan B S
  have hP_up : ∀ {S T : Finset (Fin B.len)}, S ⊆ T → P_span S → P_span T :=
    fun hST hv => faceSpan_mono B hST hv
  obtain ⟨fKN, gKN, hsesKN⟩ := FaceSystem.exists_ses_of_upward (pivotKSystem A hpos d k) P_span hP_up
  rcases CochainComplex.hasNonzeroCohom_middle_of_ses hsesKN hK with hSubK | hQuotK
  · -- Branch 1: SubK ≃ N_{d, k} -> Support contraction!
    left
    have hN : HasNonzeroCohom ((faceSystem B d k).subOfUpward P_span hP_up).toCochainComplex ℓ := by
      let SubK := (pivotKSystem A hpos d k).subOfUpward P_span hP_up
      let SubF := (faceSystem B d k).subOfUpward P_span hP_up
      let E : ∀ j, SubK.toCochainComplex.obj j ≃ₗ[K] SubF.toCochainComplex.obj j := fun j =>
        { toFun := fun x S => (x ⟨S.1, S.2.1, S.2.2⟩).1
          invFun := fun y S => ⟨y ⟨S.1, S.2.1, S.2.2⟩, by
            have hsp : A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) S.1 := S.2.2.2
            simp only [pivotKSub, hsp, ↓reduceIte]; trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mp hSubK
      intro j x
      funext T
      change SubF.toCochainComplex.d j (E j x) T =
        (SubK.toCochainComplex.d j x ⟨T.1, T.2.1, T.2.2⟩).1
      have hL : SubF.toCochainComplex.d j (E j x) T =
          ∑ i ∈ T.1.attach,
            if h : SubF.valid (T.1.erase i.1) then
              faceSign K T.1 i.1 • SubF.res (Finset.erase_subset i.1 T.1)
                (E j x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, h⟩)
            else 0 := FaceSystem.toCochainComplex_d_apply SubF j (E j x) T
      have hR : (SubK.toCochainComplex.d j x ⟨T.1, T.2.1, T.2.2⟩).1 =
          ∑ i ∈ T.1.attach,
            (if h : SubK.valid (T.1.erase i.1) then
              faceSign K T.1 i.1 • SubK.res (Finset.erase_subset i.1 T.1)
                (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid ⟨T.1, T.2.1, T.2.2⟩ i, h⟩)
            else 0 : ↥(pivotKSub A hpos d k T.1)).1 := by
        rw [FaceSystem.toCochainComplex_d_apply]
        exact AddSubmonoidClass.coe_finsetSum _ T.1.attach
      refine hL.trans ((Finset.sum_congr rfl fun i _ => ?_).trans hR.symm)
      by_cases h : SubF.valid (T.1.erase i.1)
      · have hK' : SubK.valid (T.1.erase i.1) := h
        have hl : (if h' : SubF.valid (T.1.erase i.1) then
            faceSign K T.1 i.1 • SubF.res (Finset.erase_subset i.1 T.1)
              (E j x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, h'⟩)
          else 0) = faceSign K T.1 i.1 • SubF.res (Finset.erase_subset i.1 T.1)
              (E j x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, h⟩) :=
          dite_eq_left_of_eq_true (eq_true h)
        have hr : (if h' : SubK.valid (T.1.erase i.1) then
            faceSign K T.1 i.1 • SubK.res (Finset.erase_subset i.1 T.1)
              (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid ⟨T.1, T.2.1, T.2.2⟩ i, h'⟩)
          else 0 : ↥(pivotKSub A hpos d k T.1)) =
            faceSign K T.1 i.1 • SubK.res (Finset.erase_subset i.1 T.1)
              (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid ⟨T.1, T.2.1, T.2.2⟩ i, hK'⟩) :=
          dite_eq_left_of_eq_true (eq_true hK')
        exact hl.trans (congrArg Subtype.val hr).symm
      · have hK' : ¬ SubK.valid (T.1.erase i.1) := h
        have hl : (if h' : SubF.valid (T.1.erase i.1) then
            faceSign K T.1 i.1 • SubF.res (Finset.erase_subset i.1 T.1)
              (E j x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, h'⟩)
          else 0) = 0 := dite_eq_right_of_eq_false (eq_false h)
        have hr : (if h' : SubK.valid (T.1.erase i.1) then
            faceSign K T.1 i.1 • SubK.res (Finset.erase_subset i.1 T.1)
              (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid ⟨T.1, T.2.1, T.2.2⟩ i, h'⟩)
          else 0 : ↥(pivotKSub A hpos d k T.1)) = 0 := dite_eq_right_of_eq_false (eq_false hK')
        exact hl.trans (congrArg Subtype.val hr).symm
    exact hasNonzeroCohom_contract_of_spanSub A hSimp hpos d k ℓ hN
  · -- Branch 2: Nonspanning quotient KN = (pivotKSystem).quotOfUpward P_span!
    -- Build the facewise tensor-kernel SES (eq. 3.7 of main.tex) on valid faces S (IsFace B S ∧ ¬ P_span S)!
    let pS : ∀ S : Finset (Fin B.len),
        facePolyDeg B d S →ₗ[K] facePolyDeg A d (insert i₀ (S.image emb)) :=
      fun S => facePolyDegRes A d (Finset.subset_insert i₀ (S.image emb)) ∘ₗ (deletePolyEquiv A i₀ d S).toLinearMap
    let qS : ∀ S : Finset (Fin B.len),
        faceExt B k S →ₗ[K] faceExt A k (insert i₀ (S.image emb)) :=
      fun S => faceExtRes A k (Finset.subset_insert i₀ (S.image emb)) ∘ₗ (deleteExtEquiv A i₀ k S).toLinearMap
    have hpS_comm : ∀ {S T : Finset (Fin B.len)} (hST : S ⊆ T),
        pS T ∘ₗ facePolyDegRes B d hST =
          facePolyDegRes A d (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)) ∘ₗ pS S := by
      intro S T hST; ext ⟨q, y, hy, rfl⟩
      change facePolyQuotRes A (Finset.subset_insert i₀ (T.image emb))
          (Ideal.Quotient.factor (le_of_eq (faceIdeal_delete A i₀ T))
            (facePolyQuotRes B hST (Ideal.Quotient.mk (faceIdeal B S) y))) =
        facePolyQuotRes A (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST))
          (facePolyQuotRes A (Finset.subset_insert i₀ (S.image emb))
            (Ideal.Quotient.factor (le_of_eq (faceIdeal_delete A i₀ S))
              (Ideal.Quotient.mk (faceIdeal B S) y)))
      rw [facePolyQuotRes_mk, Ideal.Quotient.factor_mk, facePolyQuotRes_mk,
        Ideal.Quotient.factor_mk, facePolyQuotRes_mk, facePolyQuotRes_mk]
    have hqS_comm : ∀ {S T : Finset (Fin B.len)} (hST : S ⊆ T),
        qS T ∘ₗ faceExtRes B k hST =
          faceExtRes A k (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)) ∘ₗ qS S := by
      intro S T hST
      dsimp only [qS, faceExtRes, deleteExtEquiv]
      change exteriorPower.map k _ ∘ₗ exteriorPower.map k _ ∘ₗ exteriorPower.map k _ =
        exteriorPower.map k _ ∘ₗ exteriorPower.map k _ ∘ₗ exteriorPower.map k _
      rw [← exteriorPower.map_comp, ← exteriorPower.map_comp, ← exteriorPower.map_comp,
        ← exteriorPower.map_comp]
      congr 1; ext v; rfl
    have hqS_surj : ∀ S : Finset (Fin B.len), Function.Surjective (qS S) := by
      intro S
      have hfact : Function.Surjective (Submodule.factor (faceSpan_mono A (Finset.subset_insert i₀ (S.image emb)))) :=
        fun z => by rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩; exact ⟨Submodule.Quotient.mk v, rfl⟩
      obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hfact)
      have hmap_surj : Function.Surjective (faceExtRes A k (Finset.subset_insert i₀ (S.image emb))) := by
        intro y; refine ⟨exteriorPower.map k σ y, ?_⟩
        change (exteriorPower.map k _ ∘ₗ exteriorPower.map k σ) y = y
        rw [← exteriorPower.map_comp, hσ, exteriorPower.map_id, LinearMap.id_apply]
      exact hmap_surj.comp (deleteExtEquiv A i₀ k S).surjective
    have hpq_eq : ∀ S : Finset (Fin B.len), TensorProduct.map (pS S) (qS S) = pivotRes A hpos d k S := by
      intro S; apply TensorProduct.ext'; intro a b; rfl
    -- Build the 3 FaceSystems on `valid S := IsFace B S ∧ ¬ P_span S`!
    let MidSys : FaceSystem K B.len :=
      { valid := fun S => IsFace B S ∧ ¬ P_span S
        convex := fun _ hU _ hTU => ⟨hU.1.subset hTU, fun h => hU.2 (hP_up hTU h)⟩
        term := fun S => ↥(LinearMap.ker (TensorProduct.map (pS S) (qS S)))
        addCommGroup := fun S =>
          @Submodule.addCommGroup K (faceTerm B d k S) _
            (@TensorProduct.addCommGroup K _ (facePolyDeg B d S) (faceExt B k S)
              ((facePolyDeg B d S).addCommGroup) _ _ _)
            TensorProduct.instModule (LinearMap.ker (TensorProduct.map (pS S) (qS S)))
        module := fun S => (LinearMap.ker (TensorProduct.map (pS S) (qS S))).module
        res := fun hST => (faceTermRes B d k hST).restrict (fun x hx => by
          rw [LinearMap.mem_ker, hpq_eq] at hx ⊢
          rw [← pivotRes_comm A hpos d k hST x, hx, map_zero])
        res_id := fun S x => Subtype.ext (faceTermRes_id B d k S x.1)
        res_comp := fun h₁ h₂ x => Subtype.ext (faceTermRes_comp B d k h₁ h₂ x.1) }
    let pRes : ∀ {S T : Finset (Fin B.len)} (hST : S ⊆ T),
        LinearMap.ker (pS S) →ₗ[K] LinearMap.ker (pS T) := fun hST =>
      (facePolyDegRes B d hST).restrict (fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := LinearMap.congr_fun (hpS_comm hST) x
        simp only [LinearMap.comp_apply, hx, map_zero] at h
        exact h)
    let qRes : ∀ {S T : Finset (Fin B.len)} (hST : S ⊆ T),
        LinearMap.ker (qS S) →ₗ[K] LinearMap.ker (qS T) := fun hST =>
      (faceExtRes B k hST).restrict (fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        have h := LinearMap.congr_fun (hqS_comm hST) x
        simp only [LinearMap.comp_apply, hx, map_zero] at h
        exact h)
    let LeftSys : FaceSystem K B.len :=
      { valid := fun S => IsFace B S ∧ ¬ P_span S
        convex := fun _ hU _ hTU => ⟨hU.1.subset hTU, fun h => hU.2 (hP_up hTU h)⟩
        term := fun S => ↥(LinearMap.ker (pS S)) ⊗[K] faceExt B k S
        addCommGroup := fun S =>
          @TensorProduct.addCommGroup K _ ↥(LinearMap.ker (pS S)) (faceExt B k S)
            ((LinearMap.ker (pS S)).addCommGroup) _ _ _
        module := fun S =>
          @TensorProduct.instModule K _ ↥(LinearMap.ker (pS S)) (faceExt B k S)
            ((LinearMap.ker (pS S)).addCommGroup.toAddCommMonoid) _ _ _
        res := fun hST => TensorProduct.map (pRes hST) (faceExtRes B k hST)
        res_id := fun S x => by
          have h : TensorProduct.map (pRes (Finset.Subset.refl S))
              (faceExtRes B k (Finset.Subset.refl S)) = LinearMap.id := by
            apply TensorProduct.ext'
            intro a b
            simp only [TensorProduct.map_tmul, LinearMap.id_apply]
            congr 1
            · apply Subtype.ext; exact facePolyDegRes_id B d S a.1
            · exact faceExtRes_id B k S b
          exact LinearMap.congr_fun h x
        res_comp := fun h₁ h₂ x => by
          have h : (TensorProduct.map (pRes h₂) (faceExtRes B k h₂)).comp
              (TensorProduct.map (pRes h₁) (faceExtRes B k h₁)) =
              TensorProduct.map (pRes (Finset.Subset.trans h₁ h₂))
                (faceExtRes B k (Finset.Subset.trans h₁ h₂)) := by
            apply TensorProduct.ext'
            intro a b
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
            congr 1
            · apply Subtype.ext; exact facePolyDegRes_comp B d h₁ h₂ a.1
            · exact faceExtRes_comp B k h₁ h₂ b
          exact LinearMap.congr_fun h x }
    let RightSys : FaceSystem K B.len :=
      { valid := fun S => IsFace B S ∧ ¬ P_span S
        convex := fun _ hU _ hTU => ⟨hU.1.subset hTU, fun h => hU.2 (hP_up hTU h)⟩
        term := fun S => facePolyDeg A d (insert i₀ (S.image emb)) ⊗[K] ↥(LinearMap.ker (qS S))
        addCommGroup := fun S =>
          @TensorProduct.addCommGroup K _ (facePolyDeg A d (insert i₀ (S.image emb)))
            ↥(LinearMap.ker (qS S))
            ((facePolyDeg A d (insert i₀ (S.image emb))).addCommGroup) _ _ _
        module := fun S =>
          @TensorProduct.instModule K _ (facePolyDeg A d (insert i₀ (S.image emb)))
            ↥(LinearMap.ker (qS S))
            ((facePolyDeg A d (insert i₀ (S.image emb))).addCommGroup.toAddCommMonoid) _ _ _
        res := fun hST => TensorProduct.map
          (facePolyDegRes A d (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)))
          (qRes hST)
        res_id := fun S x => by
          induction x using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul]
            congr 1
            · exact facePolyDegRes_id A d (insert i₀ (S.image emb)) a
            · apply Subtype.ext; exact faceExtRes_id B k S b.1
          | add x₁ x₂ hx₁ hx₂ => rw [map_add, hx₁, hx₂]
        res_comp := fun h₁ h₂ x => by
          induction x using TensorProduct.inductionOn with
          | tmul a b =>
            simp only [TensorProduct.map_tmul]
            congr 1
            · exact facePolyDegRes_comp A d
                (Finset.insert_subset_insert i₀ (Finset.image_subset_image h₁))
                (Finset.insert_subset_insert i₀ (Finset.image_subset_image h₂)) a
            · apply Subtype.ext; exact faceExtRes_comp B k h₁ h₂ b.1
          | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, hx₁, hx₂] }
    -- Transfer hQuotK to MidSys!
    have hMid : HasNonzeroCohom MidSys.toCochainComplex ℓ := by
      let Qsys := (pivotKSystem A hpos d k).quotOfUpward P_span hP_up
      let E : ∀ j, Qsys.toCochainComplex.obj j ≃ₗ[K] MidSys.toCochainComplex.obj j := fun j =>
        { toFun := fun x S =>
            have hSv : Qsys.valid S.1 := S.2.2
            let v : faceTerm B d k S.1 := (x ⟨S.1, S.2.1, hSv⟩).1
            ⟨v, by
              have hx : v ∈ pivotKSub A hpos d k S.1 := (x ⟨S.1, S.2.1, hSv⟩).2
              have hsub : pivotKSub A hpos d k S.1 = LinearMap.ker (pivotRes A hpos d k S.1) := by
                simp only [pivotKSub, show ¬ (A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) S.1) from S.2.2.2,
                  ↓reduceIte]
              rw [hsub, LinearMap.mem_ker] at hx
              rw [LinearMap.mem_ker, hpq_eq]
              exact hx⟩
          invFun := fun y S =>
            have hSv : MidSys.valid S.1 := S.2.2
            let v : faceTerm B d k S.1 := (y ⟨S.1, S.2.1, hSv⟩).1
            ⟨v, by
              have hsub : pivotKSub A hpos d k S.1 = LinearMap.ker (pivotRes A hpos d k S.1) := by
                simp only [pivotKSub, show ¬ (A.vec ⟨0, hpos⟩ ∈ faceSpan (A.delete ⟨0, hpos⟩) S.1) from S.2.2.2,
                  ↓reduceIte]
              have hy : v ∈ LinearMap.ker (TensorProduct.map (pS S.1) (qS S.1)) := (y ⟨S.1, S.2.1, hSv⟩).2
              rw [LinearMap.mem_ker, hpq_eq] at hy
              change v ∈ pivotKSub A hpos d k S.1
              rw [hsub, LinearMap.mem_ker]
              exact hy⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mp hQuotK
      intro j x
      funext T
      apply Subtype.ext
      have hTv : Qsys.valid T.1 := T.2.2
      change (MidSys.toCochainComplex.d j (E j x) T).1 =
        (Qsys.toCochainComplex.d j x ⟨T.1, T.2.1, hTv⟩).1
      have hL := (congrArg Subtype.val (FaceSystem.toCochainComplex_d_apply MidSys j (E j x) T)).trans
        (map_sum (LinearMap.ker (TensorProduct.map (pS T.1) (qS T.1))).subtype _ T.1.attach)
      have hR := (congrArg Subtype.val (FaceSystem.toCochainComplex_d_apply Qsys j x ⟨T.1, T.2.1, hTv⟩)).trans
        (map_sum (pivotKSub A hpos d k T.1).subtype _ T.1.attach)
      refine hL.trans ((Finset.sum_congr rfl fun i _ => ?_).trans hR.symm)
      by_cases h : MidSys.valid (T.1.erase i.1)
      · have hQ' : Qsys.valid (T.1.erase i.1) := h
        refine (congrArg (LinearMap.ker (TensorProduct.map (pS T.1) (qS T.1))).subtype
            (dite_eq_left_of_eq_true (eq_true h))).trans ?_
        symm
        exact (congrArg (pivotKSub A hpos d k T.1).subtype
          (dite_eq_left_of_eq_true (eq_true hQ'))).trans rfl
      · have hQ' : ¬ Qsys.valid (T.1.erase i.1) := h
        refine (congrArg (LinearMap.ker (TensorProduct.map (pS T.1) (qS T.1))).subtype
            (dite_eq_right_of_eq_false (eq_false h))).trans ?_
        symm
        exact (congrArg (pivotKSub A hpos d k T.1).subtype
          (dite_eq_right_of_eq_false (eq_false hQ'))).trans rfl
    -- Build the facewise SES 0 → LeftSys → MidSys → RightSys → 0 using ker_tensorProduct_map_ses!
    have hnat_all : ∀ {S T : Finset (Fin B.len)} (hST : S ⊆ T),
        (∀ a, MidSys.res hST (kerTensorEmb (pS S) (qS S) a) =
          kerTensorEmb (pS T) (qS T) (LeftSys.res hST a)) ∧
        (∀ x, RightSys.res hST (kerTensorProj (pS S) (qS S) (hqS_surj S) x) =
          kerTensorProj (pS T) (qS T) (hqS_surj T) (MidSys.res hST x)) := fun {S T} hST =>
      kerTensor_natural (pS S) (qS S) (hqS_surj S) (pS T) (qS T) (hqS_surj T)
        (facePolyDegRes B d hST)
        (facePolyDegRes A d (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)))
        (faceExtRes B k hST)
        (faceExtRes A k (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)))
        (hpS_comm hST) (hqS_comm hST)
    let fLM : CochainMap LeftSys.toCochainComplex MidSys.toCochainComplex :=
      FaceSystem.mapOfFacewise rfl (fun S => kerTensorEmb (pS S) (qS S))
        (fun hST a => (hnat_all hST).1 a)
    let gMR : CochainMap MidSys.toCochainComplex RightSys.toCochainComplex :=
      FaceSystem.mapOfFacewise rfl (fun S => kerTensorProj (pS S) (qS S) (hqS_surj S))
        (fun hST x => (hnat_all hST).2 x)
    have hsesLMR : IsShortExact fLM gMR :=
      FaceSystem.shortExact_of_facewise (F := LeftSys) (G := MidSys) (H := RightSys) rfl rfl
        (fun S => kerTensorEmb (pS S) (qS S))
        (fun S => kerTensorProj (pS S) (qS S) (hqS_surj S))
        (fun hST a => (hnat_all hST).1 a)
        (fun hST x => (hnat_all hST).2 x)
        (fun S hS =>
          ker_tensorProduct_map_ses (pS S) (qS S)
            (poly_nonspan_exact A i₀ d S ((isFace_insert_iff A hpos S).mpr hS)).1 (hqS_surj S))
    rcases CochainComplex.hasNonzeroCohom_middle_of_ses hsesLMR hMid with hLeft | hRight
    · -- LeftSys has nonzero H^ℓ!
      by_cases hbd : A.wt i₀ ≤ d
      · -- Identify LeftSys ≃ (faceSystem B (d - A.wt i₀) k).quotOfUpward P_span via mulPowFacePoly!
        let Qshift := (faceSystem B (d - A.wt i₀) k).quotOfUpward P_span hP_up
        have hQshift : HasNonzeroCohom Qshift.toCochainComplex ℓ := by
          have hker_bij : ∀ (S : Finset (Fin B.len)) (hS : IsFace B S ∧ ¬ P_span S),
              Function.Bijective
                ((mulPowFacePoly A i₀ d hbd S).codRestrict (LinearMap.ker (pS S)) (fun y => by
                  rw [LinearMap.mem_ker]
                  exact ((poly_nonspan_exact A i₀ d S ((isFace_insert_iff A hpos S).mpr hS)).2.2 hbd).2 _ |>.mpr
                    ⟨y, rfl⟩)) := by
            intro S hS
            have hex := (poly_nonspan_exact A i₀ d S ((isFace_insert_iff A hpos S).mpr hS)).2.2 hbd
            constructor
            · intro y₁ y₂ h; exact hex.1 (congrArg Subtype.val h)
            · rintro ⟨x, hx⟩
              obtain ⟨y, hy⟩ := (hex.2 x).mp hx
              exact ⟨y, Subtype.ext hy⟩
          let ePoly : ∀ (S : Finset (Fin B.len)) (hS : IsFace B S ∧ ¬ P_span S),
              facePolyDeg B (d - A.wt i₀) S ≃ₗ[K] ↥(LinearMap.ker (pS S)) := fun S hS =>
            LinearEquiv.ofBijective _ (hker_bij S hS)
          let eFace : ∀ (S : Finset (Fin B.len)) (hS : IsFace B S ∧ ¬ P_span S),
              Qshift.term S ≃ₗ[K] LeftSys.term S := fun S hS =>
            TensorProduct.congr (ePoly S hS) (LinearEquiv.refl K (faceExt B k S))
          let E : ∀ j, Qshift.toCochainComplex.obj j ≃ₗ[K] LeftSys.toCochainComplex.obj j := fun j =>
            { toFun := fun x S => eFace S.1 S.2.2 (x S)
              invFun := fun y S => (eFace S.1 S.2.2).symm (y S)
              left_inv := fun x => by funext S; exact LinearEquiv.symm_apply_apply _ _
              right_inv := fun y => by funext S; exact LinearEquiv.apply_symm_apply _ _
              map_add' := fun x₁ x₂ => by funext S; exact LinearEquiv.map_add (eFace S.1 S.2.2) _ _
              map_smul' := fun c x => by funext S; exact LinearEquiv.map_smul (eFace S.1 S.2.2) c _ }
          refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mpr hLeft
          intro j x
          funext T
          have hL := FaceSystem.toCochainComplex_d_apply LeftSys j (E j x) T
          have hR :=
            (congrArg (eFace T.1 T.2.2).toLinearMap
              (FaceSystem.toCochainComplex_d_apply Qshift j x T)).trans
              (map_sum (eFace T.1 T.2.2).toLinearMap _ T.1.attach)
          refine hL.trans ((Finset.sum_congr rfl fun a _ => ?_).trans hR.symm)
          by_cases h : LeftSys.valid (T.1.erase a.1)
          · have hQ : Qshift.valid (T.1.erase a.1) := h
            refine (dite_eq_left_of_eq_true (eq_true h)).trans
              (Eq.trans ?_ (congrArg (eFace T.1 T.2.2).toLinearMap
                (dite_eq_left_of_eq_true (eq_true hQ))).symm)
            rw [map_smul]
            congr 1
            let z : facePolyDeg B (d - A.wt i₀) (T.1.erase a.1) ⊗[K] faceExt B k (T.1.erase a.1) :=
              x ⟨T.1.erase a.1, FaceSystem.card_erase_of_valid T a, hQ⟩
            change LeftSys.res (Finset.erase_subset a.1 T.1) (eFace _ h z) =
              eFace T.1 T.2.2 (faceTermRes B (d - A.wt i₀) k (Finset.erase_subset a.1 T.1) z)
            induction z using TensorProduct.inductionOn with
            | tmul r e =>
              change TensorProduct.map (pRes (Finset.erase_subset a.1 T.1))
                  (faceExtRes B k (Finset.erase_subset a.1 T.1))
                  (ePoly (T.1.erase a.1) h r ⊗ₜ[K] e) =
                ePoly T.1 T.2.2 (facePolyDegRes B (d - A.wt i₀) (Finset.erase_subset a.1 T.1) r) ⊗ₜ[K]
                  faceExtRes B k (Finset.erase_subset a.1 T.1) e
              rw [TensorProduct.map_tmul]
              congr 1
              apply Subtype.ext
              exact mulPowFacePoly_comm A i₀ d hbd (Finset.erase_subset a.1 T.1) r
            | add u v hu hv =>
              exact (congrArg (LeftSys.res _) (map_add (eFace _ h).toLinearMap u v)).trans
                ((map_add (LeftSys.res _) _ _).trans
                  ((congrArg₂ (· + ·) hu hv).trans
                    ((map_add (eFace T.1 T.2.2).toLinearMap _ _).symm.trans
                      (congrArg (eFace T.1 T.2.2).toLinearMap
                        (map_add (faceTermRes B (d - A.wt i₀) k _) u v).symm))))
          · have hQ : ¬ Qshift.valid (T.1.erase a.1) := h
            exact (dite_eq_right_of_eq_false (eq_false h)).trans
              (Eq.symm ((congrArg (eFace T.1 T.2.2).toLinearMap
                (dite_eq_right_of_eq_false (eq_false hQ))).trans
                (map_zero (eFace T.1 T.2.2).toLinearMap)))
        -- Long exact sequence of 0 → N_{d-b₀, k} → C_{d-b₀, k}(B) → Qshift → 0!
        obtain ⟨fQ, gQ, hsesQ⟩ := FaceSystem.exists_ses_of_upward (faceSystem B (d - A.wt i₀) k) P_span hP_up
        rcases CochainComplex.hasNonzeroCohom_connecting_of_ses hsesQ hQshift with hDel | hShiftN
        · -- Case 3: Paid deletion!
          right; right; left
          exact ⟨hbd, hDel⟩
        · -- Case 4: Shifted contraction!
          right; right; right
          exact ⟨hbd, hasNonzeroCohom_contract_of_spanSub A hSimp hpos (d - A.wt i₀) k (ℓ + 1) hShiftN⟩
      · -- d < A.wt i₀: ker (pS S) = ⊥ on every valid face S, so LeftSys is subsingleton!
        exfalso
        have hlt : d < A.wt i₀ := Nat.lt_of_not_le hbd
        refine CochainComplex.not_hasNonzeroCohom_of_subsingleton LeftSys.toCochainComplex ?_ ℓ hLeft
        intro j
        refine ⟨fun x₁ x₂ => ?_⟩
        funext S
        have hinj := (poly_nonspan_exact A i₀ d S.1 ((isFace_insert_iff A hpos S.1).mpr S.2.2)).2.1 hlt
        have h0 : ∀ z : LeftSys.term S.1, z = 0 := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul r e =>
            have hr0 : r = 0 := Subtype.ext (hinj (by rw [LinearMap.mem_ker.mp r.2, Submodule.coe_zero, map_zero]))
            rw [hr0, TensorProduct.zero_tmul]
          | add u v hu hv => rw [hu, hv, add_zero]
        rw [h0 (x₁ S), h0 (x₂ S)]
    · -- RightSys has nonzero H^ℓ -> Case 2: Exterior contraction!
      cases k with
      | zero =>
        -- k = 0: qS S is injective on every valid face S, so RightSys is subsingleton!
        exfalso
        refine CochainComplex.not_hasNonzeroCohom_of_subsingleton RightSys.toCochainComplex ?_ ℓ hRight
        intro j
        refine ⟨fun x₁ x₂ => ?_⟩
        funext S
        have h0 : ∀ z : RightSys.term S.1, z = 0 := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul r e =>
            have he0 : e = 0 := by
              apply Subtype.ext
              have hq0 : qS S.1 e.1 = 0 := e.2
              have hcomm0 : ∀ w : faceExt B 0 S.1,
                  exteriorPower.zeroEquiv K (L ⧸ faceSpan A (insert i₀ (S.1.image emb))) (qS S.1 w) =
                    exteriorPower.zeroEquiv K (L ⧸ faceSpan B S.1) w := by
                intro w
                have hlin : (exteriorPower.zeroEquiv K (L ⧸ faceSpan A (insert i₀ (S.1.image emb)))).toLinearMap ∘ₗ
                    qS S.1 = (exteriorPower.zeroEquiv K (L ⧸ faceSpan B S.1)).toLinearMap := by
                  apply (exteriorPower.alternatingMapLinearEquiv (R := K) (M := L ⧸ faceSpan B S.1)
                    (N := K) (n := 0)).symm.injective
                  ext v
                  have hv : v = Fin.elim0 := funext fun a => a.elim0
                  subst hv
                  change exteriorPower.zeroEquiv K _ (exteriorPower.map 0 _ (exteriorPower.map 0 _
                    (exteriorPower.ιMulti K 0 Fin.elim0))) =
                    exteriorPower.zeroEquiv K _ (exteriorPower.ιMulti K 0 Fin.elim0)
                  rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
                  have h1 : (Submodule.quotEquivOfEq _ _ (faceSpan_delete A i₀ S.1)).toLinearMap ∘ Fin.elim0 =
                      Fin.elim0 := funext fun a => a.elim0
                  have h2 : Submodule.factor (faceSpan_mono A (Finset.subset_insert i₀ (S.1.image emb))) ∘
                      Fin.elim0 = Fin.elim0 := funext fun a => a.elim0
                  rw [h1, h2]
                  simp [exteriorPower.zeroEquiv_ιMulti]
                exact LinearMap.congr_fun hlin w
              apply (exteriorPower.zeroEquiv K (L ⧸ faceSpan B S.1)).injective
              rw [← hcomm0 e.1, hq0, map_zero, Submodule.coe_zero, map_zero]
            rw [he0, TensorProduct.tmul_zero]
          | add u v hu hv => rw [hu, hv, add_zero]
        rw [h0 (x₁ S), h0 (x₂ S)]
      | succ k' =>
        -- k = k' + 1: identify pivotYSystem A hpos d k' ≃ RightSys via wedgeMap!
        right; left
        refine ⟨Nat.succ_pos k', ?_⟩
        apply hasNonzeroCohom_contract_of_pivotY A hSimp hpos d k' ℓ
        -- For each S, let u_S := mkQ (faceSpan B S) (A.vec i₀) in W_S := L ⧸ faceSpan B S.
        -- Third isomorphism: eQ S : (L ⧸ faceSpan B S) ⧸ (K ∙ u_S) ≃ₗ[K] L ⧸ faceSpan A (insert i₀ (S.image emb))!
        have hmap_span : ∀ S : Finset (Fin B.len),
            (faceSpan A (insert i₀ (S.image emb))).map (Submodule.mkQ (faceSpan B S)) =
              K ∙ Submodule.mkQ (faceSpan B S) (A.vec i₀) := by
          intro S
          apply le_antisymm
          · rw [Submodule.map_le_iff_le_comap, faceSpan, Submodule.span_le]
            rintro _ ⟨x, hx, rfl⟩
            rcases Finset.mem_insert.mp hx with hx0 | hxS
            · subst hx0; exact Submodule.mem_span_singleton_self _
            · have h0 : Submodule.mkQ (faceSpan B S) (A.vec x) = 0 := by
                rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, faceSpan_delete]
                exact Submodule.subset_span ⟨x, hxS, rfl⟩
              simp [h0]
          · rw [Submodule.span_singleton_le_iff_mem]
            exact ⟨A.vec i₀, Submodule.subset_span ⟨i₀, Finset.mem_insert_self i₀ _, rfl⟩, rfl⟩
        let eQ : ∀ S : Finset (Fin B.len),
            ((L ⧸ faceSpan B S) ⧸ (K ∙ Submodule.mkQ (faceSpan B S) (A.vec i₀))) ≃ₗ[K]
              (L ⧸ faceSpan A (insert i₀ (S.image emb))) := fun S =>
          (Submodule.quotEquivOfEq _ _ (hmap_span S).symm).trans
            (Submodule.quotientQuotientEquivQuotient (faceSpan B S)
              (faceSpan A (insert i₀ (S.image emb)))
              (by rw [faceSpan_delete]; exact faceSpan_mono A (Finset.subset_insert i₀ _)))
        have hqS_factor : ∀ S : Finset (Fin B.len),
            qS S = exteriorPower.map (k' + 1) (eQ S).toLinearMap ∘ₗ
              exteriorPower.map (k' + 1) (Submodule.mkQ (K ∙ Submodule.mkQ (faceSpan B S) (A.vec i₀))) := by
          intro S
          dsimp only [qS, faceExtRes, deleteExtEquiv]
          change exteriorPower.map (k' + 1) _ ∘ₗ exteriorPower.map (k' + 1) _ =
            exteriorPower.map (k' + 1) _ ∘ₗ exteriorPower.map (k' + 1) _
          rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
          congr 1; ext v; rfl
        -- Facewise wedge isomorphism: faceExt A k' (insert i₀ (S.image emb)) ≃ₗ[K] ker (qS S)
        let wMap : ∀ S : Finset (Fin B.len),
            faceExt A k' (insert i₀ (S.image emb)) →ₗ[K] ↥(LinearMap.ker (qS S)) := fun S =>
          (wedgeMap (K := K) (Submodule.mkQ (faceSpan B S) (A.vec i₀)) k' ∘ₗ
              exteriorPower.map k' (eQ S).symm.toLinearMap).codRestrict (LinearMap.ker (qS S))
            (fun y => by
              rw [LinearMap.mem_ker, hqS_factor S, LinearMap.comp_apply, LinearMap.comp_apply]
              by_cases hu : Submodule.mkQ (faceSpan B S) (A.vec i₀) = 0
              · -- Actually on valid faces hu is false; handle generally by checking ext_wedge_exact or direct!
                have hzero : wedgeMap (K := K) (Submodule.mkQ (faceSpan B S) (A.vec i₀)) k' = 0 := by
                  apply (exteriorPower.alternatingMapLinearEquiv (R := K)
                    (M := (L ⧸ faceSpan B S) ⧸ (K ∙ Submodule.mkQ (faceSpan B S) (A.vec i₀)))
                    (N := ⋀[K]^(k' + 1) (L ⧸ faceSpan B S)) (n := k')).symm.injective
                  apply AlternatingMap.ext
                  intro v
                  change wedgeMap (K := K) _ k' (exteriorPower.ιMulti K k' v) = 0
                  rw [wedgeMap_ιMulti]
                  exact (exteriorPower.ιMulti K (k' + 1)).map_coord_zero 0 (by simpa using hu)
                rw [hzero, LinearMap.zero_apply, map_zero, map_zero]
              · have hex := (ext_wedge_exact (K := K) (Submodule.mkQ (faceSpan B S) (A.vec i₀)) hu).2.2 k'
                have h0 := (hex.2 _).mpr ⟨exteriorPower.map k' (eQ S).symm.toLinearMap y, rfl⟩
                rw [h0, map_zero])
        have hwMap_bij : ∀ (S : Finset (Fin B.len)) (hS : IsFace B S ∧ ¬ P_span S),
            Function.Bijective (wMap S) := by
          intro S hS
          have hu : Submodule.mkQ (faceSpan B S) (A.vec i₀) ≠ 0 := by
            intro h0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
            exact hS.2 h0
          have hex := (ext_wedge_exact (K := K) (Submodule.mkQ (faceSpan B S) (A.vec i₀)) hu).2.2 k'
          have heQ_bij : Function.Bijective (exteriorPower.map k' (eQ S).symm.toLinearMap) := by
            refine ⟨?_, ?_⟩
            · intro a₁ a₂ h
              have h' := congrArg (exteriorPower.map k' (eQ S).toLinearMap) h
              change (exteriorPower.map k' (eQ S).toLinearMap ∘ₗ exteriorPower.map k' (eQ S).symm.toLinearMap) a₁ =
                (exteriorPower.map k' (eQ S).toLinearMap ∘ₗ exteriorPower.map k' (eQ S).symm.toLinearMap) a₂ at h'
              rw [← exteriorPower.map_comp] at h'
              have hid : (eQ S).toLinearMap ∘ₗ (eQ S).symm.toLinearMap = LinearMap.id :=
                LinearMap.ext fun x => (eQ S).apply_symm_apply x
              rw [hid, exteriorPower.map_id] at h'
              exact h'
            · intro b
              refine ⟨exteriorPower.map k' (eQ S).toLinearMap b, ?_⟩
              change (exteriorPower.map k' (eQ S).symm.toLinearMap ∘ₗ exteriorPower.map k' (eQ S).toLinearMap) b = b
              rw [← exteriorPower.map_comp]
              have hid : (eQ S).symm.toLinearMap ∘ₗ (eQ S).toLinearMap = LinearMap.id :=
                LinearMap.ext fun x => (eQ S).symm_apply_apply x
              rw [hid, exteriorPower.map_id]
              rfl
          constructor
          · intro y₁ y₂ h
            exact heQ_bij.1 (hex.1 (congrArg Subtype.val h))
          · rintro ⟨x, hx⟩
            rw [LinearMap.mem_ker, hqS_factor S, LinearMap.comp_apply] at hx
            have hmk_x : exteriorPower.map (k' + 1)
                (Submodule.mkQ (K ∙ Submodule.mkQ (faceSpan B S) (A.vec i₀))) x = 0 := by
              have h' := congrArg (exteriorPower.map (k' + 1) (eQ S).symm.toLinearMap) hx
              rw [map_zero] at h'
              change (exteriorPower.map (k' + 1) (eQ S).symm.toLinearMap ∘ₗ
                exteriorPower.map (k' + 1) (eQ S).toLinearMap) _ = 0 at h'
              rw [← exteriorPower.map_comp] at h'
              have hid : (eQ S).symm.toLinearMap ∘ₗ (eQ S).toLinearMap = LinearMap.id :=
                LinearMap.ext fun z => (eQ S).symm_apply_apply z
              rw [hid, exteriorPower.map_id] at h'
              exact h'
            obtain ⟨z, hz⟩ := (hex.2 x).mp hmk_x
            obtain ⟨y, hy⟩ := heQ_bij.2 z
            refine ⟨y, Subtype.ext ?_⟩
            change wedgeMap (K := K) _ k' (exteriorPower.map k' (eQ S).symm.toLinearMap y) = x
            rw [hy, hz]
        have hwMap_comm : ∀ {S T : Finset (Fin B.len)} (hST : S ⊆ T)
            (y : faceExt A k' (insert i₀ (S.image emb))),
            qRes hST (wMap S y) =
            wMap T (faceExtRes A k' (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)) y) := by
          intro S T hST y
          apply Subtype.ext
          change exteriorPower.map (k' + 1) (Submodule.factor (faceSpan_mono B hST))
              (wedgeMap (K := K) (Submodule.mkQ (faceSpan B S) (A.vec i₀)) k'
                (exteriorPower.map k' (eQ S).symm.toLinearMap y)) =
            wedgeMap (K := K) (Submodule.mkQ (faceSpan B T) (A.vec i₀)) k'
              (exteriorPower.map k' (eQ T).symm.toLinearMap
                (exteriorPower.map k' (Submodule.factor (faceSpan_mono A
                  (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST)))) y))
          have hnat := wedgeMap_natural (K := K)
            (Submodule.mkQ (faceSpan B S) (A.vec i₀))
            (Submodule.mkQ (faceSpan B T) (A.vec i₀))
            (Submodule.factor (faceSpan_mono B hST)) rfl k'
          have h1 := LinearMap.congr_fun hnat (exteriorPower.map k' (eQ S).symm.toLinearMap y)
          simp only [LinearMap.comp_apply] at h1
          rw [h1]
          congr 1
          have hlin :
              (Submodule.mapQ (K ∙ (faceSpan B S).mkQ (A.vec i₀))
                (K ∙ (faceSpan B T).mkQ (A.vec i₀)) (Submodule.factor (faceSpan_mono B hST))
                ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_span_singleton_self _))) ∘ₗ
                (eQ S).symm.toLinearMap =
              (eQ T).symm.toLinearMap ∘ₗ
                Submodule.factor (faceSpan_mono A
                  (Finset.insert_subset_insert i₀ (Finset.image_subset_image hST))) := by
            apply LinearMap.ext
            intro z
            apply (eQ T).injective
            obtain ⟨w, rfl⟩ := (eQ S).surjective z
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
              LinearEquiv.apply_symm_apply]
            rcases Submodule.Quotient.mk_surjective _ w with ⟨w', rfl⟩
            rcases Submodule.Quotient.mk_surjective _ w' with ⟨v, rfl⟩
            rfl
          have hmap_eq := congrArg (fun f => exteriorPower.map k' f y) hlin
          rw [exteriorPower.map_comp, exteriorPower.map_comp] at hmap_eq
          exact hmap_eq
        let eFace : ∀ (S : Finset (Fin B.len)) (hS : IsFace B S ∧ ¬ P_span S),
            (pivotYSystem A hpos d k').term S ≃ₗ[K] RightSys.term S := fun S hS =>
          TensorProduct.congr (LinearEquiv.refl K _) (LinearEquiv.ofBijective (wMap S) (hwMap_bij S hS))
        let E : ∀ j, (pivotYSystem A hpos d k').toCochainComplex.obj j ≃ₗ[K]
            RightSys.toCochainComplex.obj j := fun j =>
          { toFun := fun x S => eFace S.1 S.2.2 (x ⟨S.1, S.2.1, (isFace_insert_iff A hpos S.1).mpr S.2.2⟩)
            invFun := fun y S => (eFace S.1 ((isFace_insert_iff A hpos S.1).mp S.2.2)).symm
              (y ⟨S.1, S.2.1, (isFace_insert_iff A hpos S.1).mp S.2.2⟩)
            left_inv := fun x => by funext S; exact LinearEquiv.symm_apply_apply _ _
            right_inv := fun y => by funext S; exact LinearEquiv.apply_symm_apply _ _
            map_add' := fun x₁ x₂ => by funext S; exact LinearEquiv.map_add (eFace S.1 S.2.2) _ _
            map_smul' := fun c x => by funext S; exact LinearEquiv.map_smul (eFace S.1 S.2.2) c _ }
        refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mpr hRight
        intro j x
        funext T
        have hYT : (pivotYSystem A hpos d k').valid T.1 := (isFace_insert_iff A hpos T.1).mpr T.2.2
        have hL := FaceSystem.toCochainComplex_d_apply RightSys j (E j x) T
        have hR :=
          (congrArg (eFace T.1 T.2.2).toLinearMap
            (FaceSystem.toCochainComplex_d_apply (pivotYSystem A hpos d k') j x ⟨T.1, T.2.1, hYT⟩)).trans
            (map_sum (eFace T.1 T.2.2).toLinearMap _ T.1.attach)
        refine hL.trans ((Finset.sum_congr rfl fun a _ => ?_).trans hR.symm)
        by_cases h : RightSys.valid (T.1.erase a.1)
        · have hY : (pivotYSystem A hpos d k').valid (T.1.erase a.1) :=
            (isFace_insert_iff A hpos _).mpr h
          refine (dite_eq_left_of_eq_true (eq_true h)).trans
            (Eq.trans ?_ (congrArg (eFace T.1 T.2.2).toLinearMap
              (dite_eq_left_of_eq_true (eq_true hY))).symm)
          rw [map_smul]
          congr 1
          let z : facePolyDeg A d (insert i₀ ((T.1.erase a.1).image emb)) ⊗[K]
              faceExt A k' (insert i₀ ((T.1.erase a.1).image emb)) :=
            x ⟨T.1.erase a.1, FaceSystem.card_erase_of_valid ⟨T.1, T.2.1, hYT⟩ a, hY⟩
          change RightSys.res (Finset.erase_subset a.1 T.1) (eFace _ h z) =
            eFace T.1 T.2.2 ((pivotYSystem A hpos d k').res (Finset.erase_subset a.1 T.1) z)
          induction z using TensorProduct.inductionOn with
          | tmul r e =>
            change TensorProduct.map
                (facePolyDegRes A d (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset a.1 T.1))))
                (qRes (Finset.erase_subset a.1 T.1))
                (r ⊗ₜ[K] wMap (T.1.erase a.1) e) =
              facePolyDegRes A d (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset a.1 T.1))) r ⊗ₜ[K]
                wMap T.1 (faceExtRes A k' (Finset.insert_subset_insert i₀ (Finset.image_subset_image (Finset.erase_subset a.1 T.1))) e)
            rw [TensorProduct.map_tmul]
            congr 1
            exact hwMap_comm (Finset.erase_subset a.1 T.1) e
          | add u v hu hv =>
            exact (congrArg (RightSys.res _) (map_add (eFace _ h).toLinearMap u v)).trans
              ((map_add (RightSys.res _) _ _).trans
                ((congrArg₂ (· + ·) hu hv).trans
                  ((map_add (eFace T.1 T.2.2).toLinearMap _ _).symm.trans
                    (congrArg (eFace T.1 T.2.2).toLinearMap
                      (map_add ((pivotYSystem A hpos d k').res _) u v).symm))))
        · have hY : ¬ (pivotYSystem A hpos d k').valid (T.1.erase a.1) :=
            fun hv => h ((isFace_insert_iff A hpos _).mp hv)
          exact (dite_eq_right_of_eq_false (eq_false h)).trans
            (Eq.symm ((congrArg (eFace T.1 T.2.2).toLinearMap
              (dite_eq_right_of_eq_false (eq_false hY))).trans
              (map_zero (eFace T.1 T.2.2).toLinearMap)))

end SimplePivot

/-! ## Section 4: Strong Induction Accounting and Weighted Root Lemma (Section 3.4 & Lemma B) -/

section StrongInduction

variable {K : Type uK} [Field K] {L : Type u} [AddCommGroup L] [Module K L]

/-- Distinct directions (`1`-dimensional subspaces) appearing in a weighted list `A`. -/
noncomputable def dirsWt (A : WeightedList K L) : Finset (Submodule K L) :=
  Finset.univ.image (fun i : Fin A.len => K ∙ A.vec i)

/-- Number of distinct directions of `A` lying inside subspace `W`. -/
noncomputable def sInWt (A : WeightedList K L) (W : Submodule K L) : ℕ :=
  ((dirsWt A).filter (fun D => D ≤ W)).card

/-- Distinct nonzero projected directions of `A` in `L ⧸ W`. -/
noncomputable def projDirsWt (A : WeightedList K L) (W : Submodule K L) :
    Finset (Submodule K (L ⧸ W)) :=
  (Finset.univ.filter (fun i : Fin A.len => A.vec i ∉ W)).image
    (fun i => K ∙ Submodule.mkQ W (A.vec i))

/-- Sum over nonzero projected directions `D'` of `A` in `L ⧸ W` of the maximum weight mapping to `D'`. -/
noncomputable def BCountWt (A : WeightedList K L) (W : Submodule K L) : ℕ :=
  ∑ D' ∈ projDirsWt A W,
    (Finset.univ.filter (fun i : Fin A.len =>
      A.vec i ∉ W ∧ K ∙ Submodule.mkQ W (A.vec i) = D')).sup A.wt

lemma span_range_delete_le (A : WeightedList K L) (i₀ : Fin A.len) :
    Submodule.span K (Set.range (A.delete i₀).vec) ≤ Submodule.span K (Set.range A.vec) := by
  rw [Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact Submodule.subset_span ⟨deleteEmb A i₀ r, rfl⟩

lemma eq_span_in_of_delete (A : WeightedList K L) (i₀ : Fin A.len) (W : Submodule K L)
    (hW : W = Submodule.span K {v : L | v ∈ Set.range (A.delete i₀).vec ∧ v ∈ W}) :
    W = Submodule.span K {v : L | v ∈ Set.range A.vec ∧ v ∈ W} := by
  apply le_antisymm
  · conv_lhs => rw [hW]
    refine Submodule.span_mono ?_
    rintro v ⟨⟨r, rfl⟩, hvW⟩
    exact ⟨⟨deleteEmb A i₀ r, rfl⟩, hvW⟩
  · exact Submodule.span_le.mpr fun _ h => h.2

lemma sInWt_delete_le (A : WeightedList K L) (i₀ : Fin A.len) (W : Submodule K L) :
    sInWt (A.delete i₀) W ≤ sInWt A W := by
  unfold sInWt dirsWt
  apply Finset.card_le_card
  refine Finset.filter_subset_filter _ ?_
  intro D hD
  rcases Finset.mem_image.mp hD with ⟨r, _, rfl⟩
  exact Finset.mem_image.mpr ⟨deleteEmb A i₀ r, Finset.mem_univ _, rfl⟩

lemma BCountWt_delete_eq_of_mem (A : WeightedList K L) (i₀ : Fin A.len) (W : Submodule K L)
    (hi₀ : A.vec i₀ ∈ W) :
    BCountWt A W = BCountWt (A.delete i₀) W := by
  set B := A.delete i₀
  set emb := deleteEmb A i₀
  have hproj : projDirsWt A W = projDirsWt B W := by
    ext D'
    simp only [projDirsWt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiW, rfl⟩
      have hne : i ≠ i₀ := fun h => hiW (h ▸ hi₀)
      obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hne
      exact ⟨r, hiW, rfl⟩
    · rintro ⟨r, hrW, rfl⟩
      exact ⟨emb r, hrW, rfl⟩
  unfold BCountWt
  rw [hproj]
  refine Finset.sum_congr rfl fun D' _ => ?_
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
    have hne : i ≠ i₀ := fun h => hiW (h ▸ hi₀)
    obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hne
    exact Finset.le_sup (f := B.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiW, hiD⟩)
  · refine Finset.sup_le fun r hr => ?_
    rcases Finset.mem_filter.mp hr with ⟨_, hrW, hrD⟩
    exact Finset.le_sup (f := A.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ (emb r), hrW, hrD⟩)

lemma BCountWt_delete_eq_of_parallel (A : WeightedList K L) (i₀ j : Fin A.len)
    (hne : j ≠ i₀) (hpar : K ∙ A.vec i₀ = K ∙ A.vec j) (hwt : A.wt i₀ ≤ A.wt j)
    (W : Submodule K L) :
    BCountWt A W = BCountWt (A.delete i₀) W := by
  set B := A.delete i₀
  set emb := deleteEmb A i₀
  obtain ⟨r₀, hr₀⟩ := exists_deleteEmb_of_ne A i₀ hne
  have hmem_iff : A.vec i₀ ∈ W ↔ A.vec j ∈ W := by
    rw [← Submodule.span_singleton_le_iff_mem, hpar, Submodule.span_singleton_le_iff_mem]
  have hproj_eq : K ∙ Submodule.mkQ W (A.vec i₀) = K ∙ Submodule.mkQ W (A.vec j) := by
    rw [← map_span_singleton' K (Submodule.mkQ W), hpar, map_span_singleton']
  have hproj : projDirsWt A W = projDirsWt B W := by
    ext D'
    simp only [projDirsWt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiW, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        exact ⟨r₀, by rw [delete_vec, hr₀]; exact fun h => hiW (hmem_iff.mpr h),
          by rw [delete_vec, hr₀, hproj_eq]⟩
      · obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hi
        exact ⟨r, hiW, rfl⟩
    · rintro ⟨r, hrW, rfl⟩
      exact ⟨emb r, hrW, rfl⟩
  unfold BCountWt
  rw [hproj]
  refine Finset.sum_congr rfl fun D' _ => ?_
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
    by_cases hi0 : i = i₀
    · subst hi0
      have hr0_mem : r₀ ∈ Finset.univ.filter (fun r : Fin B.len =>
          B.vec r ∉ W ∧ K ∙ Submodule.mkQ W (B.vec r) = D') := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, ?_, ?_⟩
        · rw [delete_vec, hr₀]; exact fun h => hiW (hmem_iff.mpr h)
        · rw [delete_vec, hr₀, ← hproj_eq, hiD]
      exact le_trans (by rw [← hr₀] at hwt; exact hwt) (Finset.le_sup (f := B.wt) hr0_mem)
    · obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hi0
      exact Finset.le_sup (f := B.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiW, hiD⟩)
  · refine Finset.sup_le fun r hr => ?_
    rcases Finset.mem_filter.mp hr with ⟨_, hrW, hrD⟩
    exact Finset.le_sup (f := A.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ (emb r), hrW, hrD⟩)

lemma BCountWt_delete_le_add (A : WeightedList K L) (i₀ : Fin A.len) (W : Submodule K L) :
    BCountWt A W ≤ BCountWt (A.delete i₀) W + A.wt i₀ := by
  by_cases hi₀ : A.vec i₀ ∈ W
  · rw [BCountWt_delete_eq_of_mem A i₀ W hi₀]; omega
  set B := A.delete i₀
  set emb := deleteEmb A i₀
  set D₀ : Submodule K (L ⧸ W) := K ∙ Submodule.mkQ W (A.vec i₀)
  have hproj_ins : projDirsWt A W = insert D₀ (projDirsWt B W) := by
    ext D'
    simp only [projDirsWt, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiW, rfl⟩
      by_cases hi : i = i₀
      · left; subst hi; rfl
      · right
        obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hi
        exact ⟨r, hiW, rfl⟩
    · rintro (rfl | ⟨r, hrW, rfl⟩)
      · exact ⟨i₀, hi₀, rfl⟩
      · exact ⟨emb r, hrW, rfl⟩
  have hsup_ne : ∀ D' ∈ projDirsWt B W, D' ≠ D₀ →
      (Finset.univ.filter (fun i : Fin A.len =>
          A.vec i ∉ W ∧ K ∙ Submodule.mkQ W (A.vec i) = D')).sup A.wt =
        (Finset.univ.filter (fun r : Fin B.len =>
          B.vec r ∉ W ∧ K ∙ Submodule.mkQ W (B.vec r) = D')).sup B.wt := by
    intro D' _ hne
    apply le_antisymm
    · refine Finset.sup_le fun i hi => ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
      have hi_ne : i ≠ i₀ := fun h => hne (by subst h; exact hiD.symm)
      obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hi_ne
      exact Finset.le_sup (f := B.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiW, hiD⟩)
    · refine Finset.sup_le fun r hr => ?_
      rcases Finset.mem_filter.mp hr with ⟨_, hrW, hrD⟩
      exact Finset.le_sup (f := A.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ (emb r), hrW, hrD⟩)
  by_cases hD₀ : D₀ ∈ projDirsWt B W
  · have hproj_eq : projDirsWt A W = projDirsWt B W := by
      rw [hproj_ins, Finset.insert_eq_of_mem hD₀]
    unfold BCountWt
    rw [hproj_eq, ← Finset.add_sum_erase _ _ hD₀, ← Finset.add_sum_erase _ _ hD₀]
    have hrest : ∑ D' ∈ (projDirsWt B W).erase D₀,
        (Finset.univ.filter (fun i : Fin A.len =>
          A.vec i ∉ W ∧ K ∙ Submodule.mkQ W (A.vec i) = D')).sup A.wt =
        ∑ D' ∈ (projDirsWt B W).erase D₀,
          (Finset.univ.filter (fun r : Fin B.len =>
            B.vec r ∉ W ∧ K ∙ Submodule.mkQ W (B.vec r) = D')).sup B.wt := by
      refine Finset.sum_congr rfl fun D' hD' =>
        hsup_ne D' (Finset.mem_of_mem_erase hD') (Finset.ne_of_mem_erase hD')
    have hD0_le : (Finset.univ.filter (fun i : Fin A.len =>
          A.vec i ∉ W ∧ K ∙ Submodule.mkQ W (A.vec i) = D₀)).sup A.wt ≤
        (Finset.univ.filter (fun r : Fin B.len =>
          B.vec r ∉ W ∧ K ∙ Submodule.mkQ W (B.vec r) = D₀)).sup B.wt + A.wt i₀ := by
      refine Finset.sup_le fun i hi => ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
      by_cases hi : i = i₀
      · subst hi; exact Nat.le_add_left _ _
      · obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hi
        exact le_trans (Finset.le_sup (f := B.wt)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiW, hiD⟩)) (Nat.le_add_right _ _)
    rw [hrest]; omega
  · unfold BCountWt
    rw [hproj_ins, Finset.sum_insert hD₀]
    have hrest : ∑ D' ∈ projDirsWt B W,
        (Finset.univ.filter (fun i : Fin A.len =>
          A.vec i ∉ W ∧ K ∙ Submodule.mkQ W (A.vec i) = D')).sup A.wt =
        ∑ D' ∈ projDirsWt B W,
          (Finset.univ.filter (fun r : Fin B.len =>
            B.vec r ∉ W ∧ K ∙ Submodule.mkQ W (B.vec r) = D')).sup B.wt := by
      refine Finset.sum_congr rfl fun D' hD' =>
        hsup_ne D' hD' (fun h => hD₀ (h ▸ hD'))
    have hD0_le : (Finset.univ.filter (fun i : Fin A.len =>
          A.vec i ∉ W ∧ K ∙ Submodule.mkQ W (A.vec i) = D₀)).sup A.wt ≤ A.wt i₀ := by
      refine Finset.sup_le fun i hi => ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
      by_cases hi : i = i₀
      · subst hi; exact le_rfl
      · exfalso
        obtain ⟨r, rfl⟩ := exists_deleteEmb_of_ne A i₀ hi
        exact hD₀ (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiW⟩, hiD⟩)
    rw [hrest]; omega

/-- Third Isomorphism equivalence `(L ⧸ U) ⧸ W' ≃ₗ[K] L ⧸ W'.comap (mkQ U)`. -/
noncomputable def quotComapEquiv (U : Submodule K L) (W' : Submodule K (L ⧸ U)) :
    ((L ⧸ U) ⧸ W') ≃ₗ[K] (L ⧸ W'.comap (Submodule.mkQ U)) :=
  let W := W'.comap (Submodule.mkQ U)
  have hUW : U ≤ W := fun v hv => by
    change Submodule.mkQ U v ∈ W'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hv]
    exact W'.zero_mem
  let f1 : (L ⧸ U) →ₗ[K] (L ⧸ W) := Submodule.factor hUW
  let f : ((L ⧸ U) ⧸ W') →ₗ[K] (L ⧸ W) := Submodule.liftQ W' f1 (by
    intro q hq
    rcases Submodule.Quotient.mk_surjective U q with ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk v = (0 : L ⧸ W)
    rw [Submodule.Quotient.mk_eq_zero]
    exact hq)
  let g : (L ⧸ W) →ₗ[K] ((L ⧸ U) ⧸ W') := Submodule.liftQ W ((Submodule.mkQ W').comp (Submodule.mkQ U)) (by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv)
  LinearEquiv.ofLinearMap f g
    (by ext x; rfl)
    (by ext x; rfl)

lemma quotComapEquiv_mk (U : Submodule K L) (W' : Submodule K (L ⧸ U)) (v : L) :
    quotComapEquiv U W' (Submodule.mkQ W' (Submodule.mkQ U v)) =
      Submodule.mkQ (W'.comap (Submodule.mkQ U)) v := rfl

lemma finrank_comap_mkQ [Module.Finite K L] (U : Submodule K L) (W' : Submodule K (L ⧸ U)) :
    Module.finrank K (W'.comap (Submodule.mkQ U)) =
      Module.finrank K W' + Module.finrank K U := by
  set W := W'.comap (Submodule.mkQ U)
  let f : W →ₗ[K] W' :=
    { toFun := fun x => ⟨Submodule.mkQ U x.1, x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (Submodule.mkQ U) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (Submodule.mkQ U) c x.1) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    rcases Submodule.Quotient.mk_surjective U q with ⟨v, rfl⟩
    exact ⟨⟨v, hq⟩, rfl⟩
  have hrange : Module.finrank K (LinearMap.range f) = Module.finrank K W' := by
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top]
  have hUW : U ≤ W := fun v hv => by
    change Submodule.mkQ U v ∈ W'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hv]
    exact W'.zero_mem
  let eKer : LinearMap.ker f ≃ₗ[K] U :=
    { toFun := fun x => ⟨x.1.1, by
        have hx : Submodule.mkQ U x.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
        exact (Submodule.Quotient.mk_eq_zero U).mp hx⟩
      invFun := fun u => ⟨⟨u.1, hUW u.2⟩, by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        exact (Submodule.Quotient.mk_eq_zero U).mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K U := eKer.finrank_eq
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker] at hdim
  exact hdim.symm

lemma finrank_faceSpan [Module.Finite K L] (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) :
    Module.finrank K (faceSpan A I) = I.card := by
  rw [Module.finrank_eq_card_basis (faceSpanBasis A I hI), Fintype.card_coe]

lemma span_comap_contract_le (A : WeightedList K L) (I : Finset (Fin A.len))
    (W' : Submodule K (L ⧸ faceSpan A I))
    (hW' : W' ≤ Submodule.span K (Set.range (A.contract I).vec)) :
    W'.comap (Submodule.mkQ (faceSpan A I)) ≤ Submodule.span K (Set.range A.vec) := by
  intro x hx
  have hπx : Submodule.mkQ (faceSpan A I) x ∈ Submodule.span K (Set.range (A.contract I).vec) := hW' hx
  have hspan_le : Submodule.span K (Set.range (A.contract I).vec) ≤
      (Submodule.span K (Set.range A.vec)).map (Submodule.mkQ (faceSpan A I)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨contractEmb A I j, rfl⟩)
  rcases Submodule.mem_map.mp (hspan_le hπx) with ⟨y, hy, hyx⟩
  have hdiff : x - y ∈ faceSpan A I := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hyx, sub_self]
  have hface_le : faceSpan A I ≤ Submodule.span K (Set.range A.vec) := by
    rw [faceSpan, Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  have hxy : x = y + (x - y) := by abel
  rw [hxy]
  exact Submodule.add_mem _ hy (hface_le hdiff)

lemma eq_span_in_comap_contract (A : WeightedList K L) (I : Finset (Fin A.len))
    (W' : Submodule K (L ⧸ faceSpan A I))
    (hW' : W' = Submodule.span K {q : L ⧸ faceSpan A I |
      q ∈ Set.range (A.contract I).vec ∧ q ∈ W'}) :
    W'.comap (Submodule.mkQ (faceSpan A I)) =
      Submodule.span K {v : L | v ∈ Set.range A.vec ∧ v ∈ W'.comap (Submodule.mkQ (faceSpan A I))} := by
  set W := W'.comap (Submodule.mkQ (faceSpan A I))
  apply le_antisymm
  · intro x hx
    have hπx : Submodule.mkQ (faceSpan A I) x ∈
        Submodule.span K {q : L ⧸ faceSpan A I | q ∈ Set.range (A.contract I).vec ∧ q ∈ W'} :=
      hW' ▸ hx
    have hspan_le : Submodule.span K {q : L ⧸ faceSpan A I |
          q ∈ Set.range (A.contract I).vec ∧ q ∈ W'} ≤
        (Submodule.span K {v : L | v ∈ Set.range A.vec ∧ v ∈ W}).map (Submodule.mkQ (faceSpan A I)) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨j, rfl⟩, hjW'⟩
      exact ⟨A.vec (contractEmb A I j),
        Submodule.subset_span ⟨⟨contractEmb A I j, rfl⟩, hjW'⟩, rfl⟩
    rcases Submodule.mem_map.mp (hspan_le hπx) with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ faceSpan A I := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hyx, sub_self]
    have hface_le : faceSpan A I ≤ Submodule.span K {v : L | v ∈ Set.range A.vec ∧ v ∈ W} := by
      rw [faceSpan, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine Submodule.subset_span ⟨⟨i, rfl⟩, ?_⟩
      change Submodule.mkQ (faceSpan A I) (A.vec i) ∈ W'
      have hiF : A.vec i ∈ faceSpan A I := Submodule.subset_span ⟨i, hi, rfl⟩
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (faceSpan A I)).mpr hiF]
      exact W'.zero_mem
    have hxy : x = y + (x - y) := by abel
    rw [hxy]
    exact Submodule.add_mem _ hy (hface_le hdiff)
  · exact Submodule.span_le.mpr fun _ h => h.2

lemma exists_contractEmb_of_notMem (A : WeightedList K L) (I : Finset (Fin A.len))
    {i : Fin A.len} (hi : A.vec i ∉ faceSpan A I) :
    ∃ j : Fin (A.contract I).len, contractEmb A I j = i := by
  have hmem : i ∈ Set.range (contractEmb A I) := by
    change i ∈ Set.range (contractEmbRaw A I)
    unfold contractEmbRaw
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact hmem

lemma BCountWt_comap_contract_eq (A : WeightedList K L) (I : Finset (Fin A.len))
    (W' : Submodule K (L ⧸ faceSpan A I)) :
    BCountWt A (W'.comap (Submodule.mkQ (faceSpan A I))) = BCountWt (A.contract I) W' := by
  set W := W'.comap (Submodule.mkQ (faceSpan A I))
  set eQ := quotComapEquiv (faceSpan A I) W'
  have hface_le : faceSpan A I ≤ W := fun v hv => by
    change Submodule.mkQ (faceSpan A I) v ∈ W'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv]
    exact W'.zero_mem
  have hmap_line : ∀ v : L,
      (K ∙ Submodule.mkQ W' (Submodule.mkQ (faceSpan A I) v)).map eQ.toLinearMap =
        K ∙ Submodule.mkQ W v := fun v => by
    rw [map_span_singleton' K eQ.toLinearMap, LinearEquiv.coe_toLinearMap, quotComapEquiv_mk]
  have hmap_inj : Function.Injective (fun D' : Submodule K ((L ⧸ faceSpan A I) ⧸ W') =>
      D'.map eQ.toLinearMap) := by
    intro D₁ D₂ h
    dsimp only at h
    ext q
    have h1 : eQ q ∈ D₁.map eQ.toLinearMap ↔ eQ q ∈ D₂.map eQ.toLinearMap := by rw [h]
    simpa [Submodule.mem_map, eQ.injective.eq_iff] using h1
  unfold BCountWt
  symm
  refine Finset.sum_bij (fun D' _ => D'.map eQ.toLinearMap) ?_ ?_ ?_ ?_
  · intro D' hD'
    rcases Finset.mem_image.mp hD' with ⟨j, hj, rfl⟩
    have hjW' : (A.contract I).vec j ∉ W' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_image.mpr ⟨contractEmb A I j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjW'⟩, ?_⟩
    exact (hmap_line (A.vec (contractEmb A I j))).symm
  · intro D₁ _ D₂ _ h; exact hmap_inj h
  · intro D hD
    rcases Finset.mem_image.mp hD with ⟨i, hi, rfl⟩
    have hiW : A.vec i ∉ W := (Finset.mem_filter.mp hi).2
    have hi_notF : A.vec i ∉ faceSpan A I := fun h => hiW (hface_le h)
    obtain ⟨j, hj⟩ := exists_contractEmb_of_notMem A I hi_notF
    refine ⟨K ∙ Submodule.mkQ W' ((A.contract I).vec j), ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
      rw [contract_vec, hj]; exact hiW
    · rw [contract_vec, hj]; exact hmap_line (A.vec i)
  · intro D' _
    apply le_antisymm
    · refine Finset.sup_le fun j hj => ?_
      rcases Finset.mem_filter.mp hj with ⟨_, hjW', hjD⟩
      refine Finset.le_sup (f := A.wt) (Finset.mem_filter.mpr ⟨Finset.mem_univ (contractEmb A I j), hjW', ?_⟩)
      rw [← hmap_line]
      change (K ∙ Submodule.mkQ W' ((A.contract I).vec j)).map eQ.toLinearMap = D'.map eQ.toLinearMap
      rw [hjD]
    · refine Finset.sup_le fun i hi => ?_
      rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
      have hi_notF : A.vec i ∉ faceSpan A I := fun h => hiW (hface_le h)
      obtain ⟨j, hj⟩ := exists_contractEmb_of_notMem A I hi_notF
      have hj_eq : K ∙ Submodule.mkQ W' ((A.contract I).vec j) = D' := by
        apply hmap_inj
        dsimp only
        rw [contract_vec, hj, hmap_line, hiD]
      have hmem : j ∈ Finset.univ.filter (fun j : Fin (A.contract I).len =>
          (A.contract I).vec j ∉ W' ∧ K ∙ Submodule.mkQ W' ((A.contract I).vec j) = D') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [contract_vec, hj]; exact hiW, hj_eq⟩
      have hwt_eq : A.wt i = (A.contract I).wt j := by rw [contract_wt, hj]
      rw [hwt_eq]
      exact Finset.le_sup (f := (A.contract I).wt) hmem

lemma sInWt_comap_contract_ge (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (W' : Submodule K (L ⧸ faceSpan A I)) :
    sInWt (A.contract I) W' + I.card ≤ sInWt A (W'.comap (Submodule.mkQ (faceSpan A I))) := by
  set W := W'.comap (Submodule.mkQ (faceSpan A I))
  have hface_le : faceSpan A I ≤ W := fun v hv => by
    change Submodule.mkQ (faceSpan A I) v ∈ W'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv]
    exact W'.zero_mem
  set S₁ : Finset (Submodule K L) := I.image (fun i => K ∙ A.vec i)
  have hS₁_card : S₁.card = I.card := by
    rw [Finset.card_image_of_injOn]
    intro i₁ hi₁ i₂ hi₂ hEq
    dsimp only at hEq
    have hmem : A.vec i₁ ∈ K ∙ A.vec i₂ := hEq ▸ Submodule.mem_span_singleton_self (A.vec i₁)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    by_contra hne
    have h0 := Fintype.linearIndependent_iff.mp hI
      (fun x : I => if x.1 = i₁ then (1 : K) else if x.1 = i₂ then -c else 0)
      (by
        have h1 : (⟨i₁, hi₁⟩ : I) ≠ ⟨i₂, hi₂⟩ := fun h => hne (congrArg Subtype.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨i₁, hi₁⟩ : I))]
        have h2mem : (⟨i₂, hi₂⟩ : I) ∈ (Finset.univ : Finset I).erase ⟨i₁, hi₁⟩ :=
          Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h2mem]
        have hrest : ∑ x ∈ ((Finset.univ : Finset I).erase ⟨i₁, hi₁⟩).erase ⟨i₂, hi₂⟩,
            (if x.1 = i₁ then (1 : K) else if x.1 = i₂ then -c else 0) • A.vec x.1 = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx2 : x.1 ≠ i₂ := fun h => Finset.ne_of_mem_erase hx (Subtype.ext h)
          have hx1 : x.1 ≠ i₁ := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx) (Subtype.ext h)
          simp [hx1, hx2]
        rw [hrest, add_zero]
        simp [Ne.symm hne, neg_smul, hc])
      ⟨i₁, hi₁⟩
    simp at h0
  set D'set := (dirsWt (A.contract I)).filter (fun D' => D' ≤ W')
  have hex_rep : ∀ D' ∈ D'set, ∃ j : Fin (A.contract I).len, K ∙ (A.contract I).vec j = D' := by
    intro D' hD'
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hD').1 with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  let pick : D'set → Submodule K L := fun D' => K ∙ A.vec (contractEmb A I (hex_rep D'.1 D'.2).choose)
  have hpick_inj : Function.Injective pick := by
    intro D₁ D₂ h
    apply Subtype.ext
    have hmap := congrArg (Submodule.map (Submodule.mkQ (faceSpan A I))) h
    dsimp only [pick] at hmap
    rw [map_span_singleton' K, map_span_singleton' K, ← contract_vec, ← contract_vec,
      (hex_rep D₁.1 D₁.2).choose_spec, (hex_rep D₂.1 D₂.2).choose_spec] at hmap
    exact hmap
  set S₂ : Finset (Submodule K L) := D'set.attach.image pick
  have hS₂_card : S₂.card = sInWt (A.contract I) W' := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach]
    rfl
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    rcases Finset.mem_image.mp hD₁ with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hD₂ with ⟨D', _, hEq⟩
    have hleF : K ∙ A.vec i ≤ faceSpan A I :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i, hi, rfl⟩)
    rw [← hEq] at hleF
    exact contractEmb_notMem_faceSpan A I (hex_rep D'.1 D'.2).choose
      ((Submodule.span_singleton_le_iff_mem _ _).mp hleF)
  have hsub : S₁ ∪ S₂ ⊆ (dirsWt A).filter (fun D => D ≤ W) := by
    intro D hD
    rcases Finset.mem_union.mp hD with hD₁ | hD₂
    · rcases Finset.mem_image.mp hD₁ with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        (Submodule.span_singleton_le_iff_mem _ _).mpr (hface_le (Submodule.subset_span ⟨i, hi, rfl⟩))⟩
    · rcases Finset.mem_image.mp hD₂ with ⟨D', _, rfl⟩
      set j := (hex_rep D'.1 D'.2).choose
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨contractEmb A I j, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [Submodule.span_singleton_le_iff_mem]
      have hjW' : (A.contract I).vec j ∈ W' := by
        have hle := (Finset.mem_filter.mp D'.2).2
        rw [← (hex_rep D'.1 D'.2).choose_spec, Submodule.span_singleton_le_iff_mem] at hle
        exact hle
      exact hjW'
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card] at hle
  unfold sInWt
  change sInWt (A.contract I) W' + I.card ≤ ((dirsWt A).filter (fun D => D ≤ W)).card
  omega

lemma sInWt_comap_contract_simple_ge (A : WeightedList K L) (hSimp : A.Simple)
    (i₀ : Fin A.len) (I : Finset (Fin (A.delete i₀).len)) (hI : IsFace (A.delete i₀) I)
    (hspan : A.vec i₀ ∈ faceSpan (A.delete i₀) I)
    (W' : Submodule K (L ⧸ faceSpan (A.delete i₀) I)) :
    sInWt ((A.delete i₀).contract I) W' + I.card + 1 ≤
      sInWt A (W'.comap (Submodule.mkQ (faceSpan (A.delete i₀) I))) := by
  let B := A.delete i₀
  let W := W'.comap (Submodule.mkQ (faceSpan B I))
  have hface_le : faceSpan B I ≤ W := fun v hv => by
    change Submodule.mkQ (faceSpan B I) v ∈ W'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv]
    exact W'.zero_mem
  have hsubB : (dirsWt B).filter (fun D => D ≤ W) ⊆ (dirsWt A).filter (fun D => D ≤ W) := by
    refine Finset.filter_subset_filter _ ?_
    intro D hD
    rcases Finset.mem_image.mp hD with ⟨r, _, rfl⟩
    exact Finset.mem_image.mpr ⟨deleteEmb A i₀ r, Finset.mem_univ _, rfl⟩
  have hnotB : (K ∙ A.vec i₀) ∉ (dirsWt B).filter (fun D => D ≤ W) := by
    intro hmem
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hmem).1 with ⟨r, _, hEq⟩
    exact hSimp (deleteEmb A i₀ r) i₀ (deleteEmb_ne A i₀ r) hEq
  have hmemA : (K ∙ A.vec i₀) ∈ (dirsWt A).filter (fun D => D ≤ W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩,
      (Submodule.span_singleton_le_iff_mem _ _).mpr (hface_le hspan)⟩
  have hins : insert (K ∙ A.vec i₀) ((dirsWt B).filter (fun D => D ≤ W)) ⊆
      (dirsWt A).filter (fun D => D ≤ W) := Finset.insert_subset hmemA hsubB
  have hcard := Finset.card_le_card hins
  rw [Finset.card_insert_of_notMem hnotB] at hcard
  have hB := sInWt_comap_contract_ge B I hI W'
  change sInWt (B.contract I) W' + I.card + 1 ≤ ((dirsWt A).filter (fun D => D ≤ W)).card
  change sInWt (B.contract I) W' + I.card ≤ ((dirsWt B).filter (fun D => D ≤ W)).card at hB
  omega

lemma contract_len_lt_of_nonempty (A : WeightedList K L) (I : Finset (Fin A.len))
    (hIne : I.Nonempty) :
    (A.contract I).len < A.len := by
  rcases hIne with ⟨i, hi⟩
  have hmem : i ∈ (Finset.univ : Finset (Fin A.len)) := Finset.mem_univ i
  have hnot : i ∉ Finset.univ.filter (fun j : Fin A.len => A.vec j ∉ faceSpan A I) := by
    intro hf
    exact (Finset.mem_filter.mp hf).2 (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hss : Finset.univ.filter (fun j : Fin A.len => A.vec j ∉ faceSpan A I) ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => hnot (h.symm ▸ hmem)⟩
  have hlt := Finset.card_lt_card hss
  simpa [WeightedList.contract, contractSurvSet] using hlt

lemma contract_len_le (A : WeightedList K L) (I : Finset (Fin A.len)) :
    (A.contract I).len ≤ A.len := by
  simpa [WeightedList.contract, contractSurvSet] using
    Finset.card_le_card (Finset.filter_subset (fun j : Fin A.len => A.vec j ∉ faceSpan A I) Finset.univ)

/-- **Strong Induction Accounting Theorem (Section 3.4 of `main.tex`)**:
If `H^ℓ(C_{d, k}(A; L)) ≠ 0`, then there exist a subspace `W ≤ L` generated by labels of `A` lying in `W`
(`W = span {v ∈ range A.vec | v ∈ W}`) and an integer `h ≥ 0`
such that `h ≤ ℓ`, `dim W ≤ ℓ + k + h`, `dim W + h ≤ s_{in, A}(W)`, and `B_A(W) + h ≤ d`. -/
theorem cohom_contraction_accounting [Module.Finite K L]
    (A : WeightedList K L) (d k ℓ : ℕ)
    (hH : HasNonzeroCohom (faceComplex A d k) ℓ) :
    ∃ (W : Submodule K L) (h : ℕ),
      W = Submodule.span K {v : L | v ∈ Set.range A.vec ∧ v ∈ W} ∧
      h ≤ ℓ ∧
      Module.finrank K W ≤ ℓ + k + h ∧
      Module.finrank K W + h ≤ sInWt A W ∧
      BCountWt A W + h ≤ d := by
  suffices hmain : ∀ (n : ℕ) {M : Type u} [AddCommGroup M] [Module K M] [Module.Finite K M]
      (A : WeightedList K M) (_hlen : A.len = n) (d k ℓ : ℕ),
      HasNonzeroCohom (faceComplex A d k) ℓ →
      ∃ (W : Submodule K M) (h : ℕ),
        W = Submodule.span K {v : M | v ∈ Set.range A.vec ∧ v ∈ W} ∧
        h ≤ ℓ ∧
        Module.finrank K W ≤ ℓ + k + h ∧
        Module.finrank K W + h ≤ sInWt A W ∧
        BCountWt A W + h ≤ d by
    exact hmain A.len A rfl d k ℓ hH
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ _ A hlen d k ℓ hH
    by_cases hn0 : n = 0
    · refine ⟨⊥, 0, le_antisymm bot_le (Submodule.span_le.mpr fun _ h => h.2), Nat.zero_le ℓ, ?_, ?_, ?_⟩
      · simp
      · simp
      · have hproj : projDirsWt A ⊥ = ∅ := by
          ext D'
          simp only [projDirsWt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.notMem_empty, iff_false, not_exists]
          intro i
          exact Fin.elim0 (by rw [hlen, hn0] at i; exact i)
        simp [BCountWt, hproj]
    · have hpos : 0 < A.len := by omega
      by_cases hSimp : A.Simple
      · -- Simple case: pivot on i₀ = ⟨0, hpos⟩
        let i₀ : Fin A.len := ⟨0, hpos⟩
        let B := A.delete i₀
        have hBlen : B.len < n := by change A.len - 1 < n; omega
        rcases pivot_simple A hSimp hpos d k ℓ hH with
          ⟨I, hI, _, hspan_i0, hIle, t, ht, hcon⟩ |
          ⟨hk1, t, ht, hcon⟩ |
          ⟨hwt_le, hdel⟩ |
          ⟨hwt_le, I, hI, hI2, hspan_i0, hIle, t, ht, hcon⟩
        · -- Case 1: Support contraction of I in B (h unchanged)
          have hclen : (B.contract I).len < n := lt_of_le_of_lt (contract_len_le B I) hBlen
          obtain ⟨W', h', hW'span, hh', hdim', hs', hB'⟩ :=
            ih (B.contract I).len hclen (B.contract I) rfl (d - t) k (ℓ - I.card) hcon
          set W := W'.comap (Submodule.mkQ (faceSpan B I))
          have hface_le : faceSpan B I ≤ W := fun v hv => by
            change Submodule.mkQ (faceSpan B I) v ∈ W'
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv]; exact W'.zero_mem
          have hdimW : Module.finrank K W = Module.finrank K W' + I.card := by
            rw [finrank_comap_mkQ, finrank_faceSpan B I hI]
          have hsW : sInWt (B.contract I) W' + I.card ≤ sInWt A W :=
            le_trans (sInWt_comap_contract_ge B I hI W') (sInWt_delete_le A i₀ W)
          have hBW : BCountWt A W = BCountWt (B.contract I) W' := by
            rw [BCountWt_delete_eq_of_mem A i₀ W (hface_le hspan_i0),
              BCountWt_comap_contract_eq B I W']
          refine ⟨W, h', eq_span_in_of_delete A i₀ W (eq_span_in_comap_contract B I W' hW'span),
            by omega, by omega, by omega, by omega⟩
        · -- Case 2: Exterior contraction of {i₀} in A (h unchanged)
          have hI : IsFace A ({i₀} : Finset (Fin A.len)) := isFace_singleton A i₀
          have hclen : (A.contract {i₀}).len < n := by
            rw [← hlen]; exact contract_len_lt_of_nonempty A {i₀} ⟨i₀, Finset.mem_singleton_self i₀⟩
          obtain ⟨W', h', hW'span, hh', hdim', hs', hB'⟩ :=
            ih (A.contract {i₀}).len hclen (A.contract {i₀}) rfl (d - t) (k - 1) ℓ hcon
          set W := W'.comap (Submodule.mkQ (faceSpan A {i₀}))
          have hdimW : Module.finrank K W = Module.finrank K W' + 1 := by
            rw [finrank_comap_mkQ, finrank_faceSpan A {i₀} hI, Finset.card_singleton]
          have hsW : sInWt (A.contract {i₀}) W' + 1 ≤ sInWt A W := by
            simpa using sInWt_comap_contract_ge A {i₀} hI W'
          have hBW : BCountWt A W = BCountWt (A.contract {i₀}) W' :=
            BCountWt_comap_contract_eq A {i₀} W'
          refine ⟨W, h', eq_span_in_comap_contract A {i₀} W' hW'span,
            hh', by omega, by omega, by omega⟩
        · -- Case 3: Paid deletion of i₀ (B = A.delete i₀)
          obtain ⟨W, h, hWspan, hh, hdim, hs, hB'⟩ :=
            ih B.len hBlen B rfl (d - A.wt i₀) k ℓ hdel
          have hsW := sInWt_delete_le A i₀ W
          have hBW := BCountWt_delete_le_add A i₀ W
          dsimp only [B, i₀] at *
          refine ⟨W, h, eq_span_in_of_delete A ⟨0, hpos⟩ W hWspan,
            hh, hdim, by omega, by omega⟩
        · -- Case 4: Shifted contraction of I in B (h := h' + 1!)
          have hclen : (B.contract I).len < n := lt_of_le_of_lt (contract_len_le B I) hBlen
          obtain ⟨W', h', hW'span, hh', hdim', hs', hB'⟩ :=
            ih (B.contract I).len hclen (B.contract I) rfl (d - A.wt i₀ - t) k (ℓ + 1 - I.card) hcon
          set W := W'.comap (Submodule.mkQ (faceSpan B I))
          have hface_le : faceSpan B I ≤ W := fun v hv => by
            change Submodule.mkQ (faceSpan B I) v ∈ W'
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hv]; exact W'.zero_mem
          have hdimW : Module.finrank K W = Module.finrank K W' + I.card := by
            rw [finrank_comap_mkQ, finrank_faceSpan B I hI]
          have hsW : sInWt (B.contract I) W' + I.card + 1 ≤ sInWt A W :=
            sInWt_comap_contract_simple_ge A hSimp i₀ I hI hspan_i0 W'
          have hBW : BCountWt A W = BCountWt (B.contract I) W' := by
            rw [BCountWt_delete_eq_of_mem A i₀ W (hface_le hspan_i0),
              BCountWt_comap_contract_eq B I W']
          have hwt_pos : 1 ≤ A.wt ⟨0, hpos⟩ := A.wt_pos ⟨0, hpos⟩
          dsimp only [B, i₀] at *
          refine ⟨W, h' + 1,
            eq_span_in_of_delete A ⟨0, hpos⟩ W (eq_span_in_comap_contract (A.delete ⟨0, hpos⟩) I W' hW'span),
            by omega, by omega, by omega, by omega⟩
      · -- Non-simple case: two parallel labels i₁ ≠ i₂ with A.wt i₁ ≤ A.wt i₂
        unfold WeightedList.Simple at hSimp
        push Not at hSimp
        rcases hSimp with ⟨a, b, hab, hpar_ab⟩
        obtain ⟨i₁, i₂, hne, hpar, hwt_le⟩ :
            ∃ i₁ i₂ : Fin A.len, i₂ ≠ i₁ ∧ K ∙ A.vec i₁ = K ∙ A.vec i₂ ∧ A.wt i₁ ≤ A.wt i₂ := by
          rcases le_total (A.wt a) (A.wt b) with h | h
          · exact ⟨a, b, hab.symm, hpar_ab, h⟩
          · exact ⟨b, a, hab, hpar_ab.symm, h⟩
        rcases pivot_parallel A d k ℓ i₁ hH with hdel | ⟨hℓ1, t, ht, hcon⟩
        · -- Free deletion of i₁
          have hBlen : (A.delete i₁).len < n := by change A.len - 1 < n; omega
          obtain ⟨W, h, hWspan, hh, hdim, hs, hB'⟩ :=
            ih (A.delete i₁).len hBlen (A.delete i₁) rfl d k ℓ hdel
          have hsW := sInWt_delete_le A i₁ W
          have hBW := BCountWt_delete_eq_of_parallel A i₁ i₂ hne hpar hwt_le W
          refine ⟨W, h, eq_span_in_of_delete A i₁ W hWspan,
            hh, hdim, by omega, by omega⟩
        · -- Parallel contraction of {i₁}
          have hI : IsFace A ({i₁} : Finset (Fin A.len)) := isFace_singleton A i₁
          have hclen : (A.contract {i₁}).len < n := by
            rw [← hlen]; exact contract_len_lt_of_nonempty A {i₁} ⟨i₁, Finset.mem_singleton_self i₁⟩
          obtain ⟨W', h', hW'span, hh', hdim', hs', hB'⟩ :=
            ih (A.contract {i₁}).len hclen (A.contract {i₁}) rfl (d - t) k (ℓ - 1) hcon
          set W := W'.comap (Submodule.mkQ (faceSpan A {i₁}))
          have hdimW : Module.finrank K W = Module.finrank K W' + 1 := by
            rw [finrank_comap_mkQ, finrank_faceSpan A {i₁} hI, Finset.card_singleton]
          have hsW : sInWt (A.contract {i₁}) W' + 1 ≤ sInWt A W := by
            simpa using sInWt_comap_contract_ge A {i₁} hI W'
          have hBW : BCountWt A W = BCountWt (A.contract {i₁}) W' :=
            BCountWt_comap_contract_eq A {i₁} W'
          refine ⟨W, h', eq_span_in_comap_contract A {i₁} W' hW'span,
            by omega, by omega, by omega, by omega⟩

end StrongInduction

section WeightedRootLemma

variable (p : ℕ) [Fact p.Prime]

/-- **Lemma B (Weighted Root Lemma, eq. 2.1 of `main.tex`)**:
Suppose `P_E = 0` in `T(V)`, every proper subproduct is nonzero, and `dirMult E D < p` for every
direction `D` of `E`. Then for every `v ∈ E`, there exist a subspace `U ≤ V` spanned by labels of `E`
(`U = Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U}`) and containing `v`, and integers `q, h ≥ 0`,
such that with `a = finrank U`:
- `h ≤ q`,
- `a ≤ 1 + 2 * q + h`,
- `a + h ≤ sIn (ZMod p) E U`, and
- `p + p * q + h ≤ FCount (ZMod p) E U`. -/
theorem weighted_root_lemma
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List V)
    (h_nz : ∀ u ∈ E, u ≠ 0)
    (h_zero : prodForms p E = 0)
    (h_min : ∀ E' : List V, E'.Sublist E → E'.length < E.length → prodForms p E' ≠ 0)
    (h_lt : ∀ D ∈ dirs (ZMod p) E, dirMult (ZMod p) E D < p)
    (v : V) (hv : v ∈ E) :
    ∃ (U : Submodule (ZMod p) V) (q h : ℕ),
      v ∈ U ∧
      U = Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U} ∧
      h ≤ q ∧
      Module.finrank (ZMod p) U ≤ 1 + 2 * q + h ∧
      Module.finrank (ZMod p) U + h ≤ sIn (ZMod p) E U ∧
      p + p * q + h ≤ FCount (ZMod p) E U := by
  have hv0 : v ≠ 0 := h_nz v hv
  set L := V ⧸ (ZMod p ∙ v)
  set πv : V →ₗ[ZMod p] L := Submodule.mkQ (ZMod p ∙ v)
  -- Step 1: Extract nonzero root coefficient Q ∈ symPow L (E.length - p)
  obtain ⟨hp_le, Q, hQ_hom, hQ_ne, hQ_div⟩ :=
    extract_root_coefficient p E h_nz h_zero h_min h_lt v hv
  -- Step 2: Build weighted list A in L from all non-v directions of E
  set Drest : Finset (Submodule (ZMod p) V) := (dirs (ZMod p) E).filter (fun D => D ≠ ZMod p ∙ v)
  let eD : Fin Drest.card ≃ Drest := (Fintype.equivFinOfCardEq (Fintype.card_coe Drest)).symm
  have hrep : ∀ D ∈ Drest, ∃ u ∈ E, u ≠ 0 ∧ ZMod p ∙ u = D := fun D hD =>
    (mem_dirs_iff (ZMod p) E D).mp (Finset.mem_filter.mp hD).1
  let repU : Fin Drest.card → V := fun i => (hrep (eD i).1 (eD i).2).choose
  have hrepU_mem : ∀ i, repU i ∈ E := fun i => (hrep (eD i).1 (eD i).2).choose_spec.1
  have hrepU_ne : ∀ i, repU i ≠ 0 := fun i => (hrep (eD i).1 (eD i).2).choose_spec.2.1
  have hrepU_span : ∀ i, ZMod p ∙ repU i = (eD i).1 := fun i =>
    (hrep (eD i).1 (eD i).2).choose_spec.2.2
  have hrepU_notv : ∀ i, repU i ∉ ZMod p ∙ v := by
    intro i hmem
    have hEq := (mem_span_singleton_iff_eq_span (ZMod p) (hrepU_ne i) hv0).mp hmem
    rw [hrepU_span i] at hEq
    exact (Finset.mem_filter.mp (eD i).2).2 hEq
  let A : WeightedList (ZMod p) L :=
    { len := Drest.card
      vec := fun i => πv (repU i)
      wt := fun i => dirMult (ZMod p) E (eD i).1
      vec_ne := fun i h0 => hrepU_notv i ((Submodule.Quotient.mk_eq_zero _).mp h0)
      wt_pos := fun i => dirMult_pos_of_mem_dirs (ZMod p) (Finset.mem_filter.mp (eD i).2).1 }
  have hA_wt_le : ∀ i : Fin A.len, A.wt i ≤ p := fun i =>
    le_of_lt (h_lt (eD i).1 (Finset.mem_filter.mp (eD i).2).1)
  -- Step 3: H^0(\overline{C}_{E.length - p}(A; L)) ≠ 0
  have hH0 : HasNonzeroCohom (truncFaceComplex p A (E.length - p)) 0 := by
    refine hasNonzeroCohom_truncFaceComplex_zero p A (E.length - p) Q hQ_hom hQ_ne ?_
    intro i
    have hdiv := hQ_div (repU i) (hrepU_mem i) (hrepU_notv i)
    rwa [hrepU_span i] at hdiv
  -- Step 4: Koszul diagonal cohomology -> ∃ q, H^q(C_{E.length - p - p*q, q}(A; L)) ≠ 0
  obtain ⟨q, hpq_le, _, hHq⟩ := exists_diagonal_cohom p A hA_wt_le (E.length - p) hH0
  -- Step 5: Strong induction contraction accounting on (A, E.length - p - p*q, q, q)
  obtain ⟨W, h, hWspan, hh_le, hdimW, hsW, hBW⟩ :=
    cohom_contraction_accounting A (E.length - p - p * q) q q hHq
  -- Step 6: Lift W ≤ L to U = W.comap πv ≤ V!
  set U : Submodule (ZMod p) V := W.comap πv
  have hvU : v ∈ U := by
    change πv v ∈ W
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self v)]
    exact W.zero_mem
  have hU_span : U = Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U} := by
    apply le_antisymm
    · intro x hx
      have hπx : πv x ∈ Submodule.span (ZMod p) {q : L | q ∈ Set.range A.vec ∧ q ∈ W} :=
        hWspan ▸ hx
      have hspan_le : Submodule.span (ZMod p) {q : L | q ∈ Set.range A.vec ∧ q ∈ W} ≤
          (Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U}).map πv := by
        rw [Submodule.span_le]
        rintro _ ⟨⟨i, rfl⟩, hiW⟩
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨hrepU_mem i, hiW⟩)
      rcases Submodule.mem_map.mp (hspan_le hπx) with ⟨y, hy, hyx⟩
      have hdiff : x - y ∈ ZMod p ∙ v := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hyx, sub_self]
      have hv_le : ZMod p ∙ v ≤ Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U} :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨hv, hvU⟩)
      have hxy : x = y + (x - y) := by abel
      rw [hxy]
      exact Submodule.add_mem _ hy (hv_le hdiff)
    · exact Submodule.span_le.mpr fun _ h => h.2
  have hdimU : Module.finrank (ZMod p) U = Module.finrank (ZMod p) W + 1 := by
    rw [finrank_comap_mkQ, finrank_span_singleton hv0]
  have hsU : sInWt A W + 1 ≤ sIn (ZMod p) E U := by
    set D'set := (dirsWt A).filter (fun D' => D' ≤ W)
    have hex_i : ∀ D' ∈ D'set, ∃ i : Fin A.len, ZMod p ∙ A.vec i = D' := fun D' hD' => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hD').1 with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    let liftD : D'set → Submodule (ZMod p) V := fun D' => (eD (hex_i D'.1 D'.2).choose).1
    have hlift_inj : Function.Injective liftD := by
      intro D₁ D₂ h
      apply Subtype.ext
      have hmap := congrArg (Submodule.map πv) h
      dsimp only [liftD] at hmap
      rw [← hrepU_span, ← hrepU_span, map_span_singleton' (ZMod p), map_span_singleton' (ZMod p)] at hmap
      change (ZMod p ∙ A.vec (hex_i D₁.1 D₁.2).choose) = ZMod p ∙ A.vec (hex_i D₂.1 D₂.2).choose at hmap
      rw [(hex_i D₁.1 D₁.2).choose_spec, (hex_i D₂.1 D₂.2).choose_spec] at hmap
      exact hmap
    set S₂ : Finset (Submodule (ZMod p) V) := D'set.attach.image liftD
    have hS₂_card : S₂.card = sInWt A W := by
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_attach]; rfl
    have hv_not : (ZMod p ∙ v) ∉ S₂ := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨D', _, hEq⟩
      exact (Finset.mem_filter.mp (eD (hex_i D'.1 D'.2).choose).2).2 hEq
    have hsub : insert (ZMod p ∙ v) S₂ ⊆ (dirs (ZMod p) E).filter (fun D => D ≤ U) := by
      refine Finset.insert_subset ?_ ?_
      · exact Finset.mem_filter.mpr
          ⟨(mem_dirs_iff (ZMod p) E _).mpr ⟨v, hv, hv0, rfl⟩,
           (Submodule.span_singleton_le_iff_mem _ _).mpr hvU⟩
      · intro D hD
        rcases Finset.mem_image.mp hD with ⟨D', _, rfl⟩
        let i := (hex_i D'.1 D'.2).choose
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eD i).2).1, ?_⟩
        dsimp only [liftD]
        rw [← hrepU_span i, Submodule.span_singleton_le_iff_mem]
        have hiW : A.vec i ∈ W := by
          have hle := (Finset.mem_filter.mp D'.2).2
          rw [← (hex_i D'.1 D'.2).choose_spec, Submodule.span_singleton_le_iff_mem] at hle
          exact hle
        exact hiW
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, hS₂_card] at hcard
    unfold sIn
    omega
  -- Prove BCountWt A W = BCount (ZMod p) E U via quotComapEquiv!
  have hBU : BCountWt A W = BCount (ZMod p) E U := by
    set eQU := quotComapEquiv (ZMod p ∙ v) W
    have hmap_line : ∀ x : V,
        (ZMod p ∙ Submodule.mkQ W (πv x)).map eQU.toLinearMap = ZMod p ∙ Submodule.mkQ U x := fun x => by
      rw [map_span_singleton' (ZMod p) eQU.toLinearMap, LinearEquiv.coe_toLinearMap, quotComapEquiv_mk]
    have hmap_inj : Function.Injective (fun D' : Submodule (ZMod p) (L ⧸ W) =>
        D'.map eQU.toLinearMap) := by
      intro D₁ D₂ h
      dsimp only at h
      ext q
      have h1 : eQU q ∈ D₁.map eQU.toLinearMap ↔ eQU q ∈ D₂.map eQU.toLinearMap := by rw [h]
      simpa [Submodule.mem_map, eQU.injective.eq_iff] using h1
    unfold BCountWt BCount
    refine Finset.sum_bij (fun D' _ => D'.map eQU.toLinearMap) ?_ ?_ ?_ ?_
    · intro D' hD'
      rcases Finset.mem_image.mp hD' with ⟨i, hi, rfl⟩
      have hiW : repU i ∉ U := (Finset.mem_filter.mp hi).2
      have hneU : Submodule.mkQ U (repU i) ≠ 0 := fun h0 => hiW ((Submodule.Quotient.mk_eq_zero U).mp h0)
      rw [hmap_line (repU i)]
      exact (mem_dirs_iff (ZMod p) (E.map (Submodule.mkQ U)) _).mpr
        ⟨Submodule.mkQ U (repU i), List.mem_map_of_mem (hrepU_mem i), hneU, rfl⟩
    · intro D₁ _ D₂ _ h; exact hmap_inj h
    · intro D'' hD''
      rcases (mem_dirs_iff (ZMod p) (E.map (Submodule.mkQ U)) D'').mp hD'' with ⟨q, hq_mem, hq_ne, rfl⟩
      rcases List.mem_map.mp hq_mem with ⟨u, huE, rfl⟩
      have huU : u ∉ U := fun h => hq_ne ((Submodule.Quotient.mk_eq_zero U).mpr h)
      have hu0 : u ≠ 0 := h_nz u huE
      have huD_mem : (ZMod p ∙ u) ∈ Drest := by
        refine Finset.mem_filter.mpr ⟨(mem_dirs_iff (ZMod p) E _).mpr ⟨u, huE, hu0, rfl⟩, ?_⟩
        intro hEq
        have hv_mem : u ∈ ZMod p ∙ v := hEq ▸ Submodule.mem_span_singleton_self u
        have hleU : ZMod p ∙ v ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr hvU
        exact huU (hleU hv_mem)
      set i := eD.symm ⟨ZMod p ∙ u, huD_mem⟩
      have hspan_eq : ZMod p ∙ repU i = ZMod p ∙ u := by
        rw [hrepU_span i]
        simp [i]
      have hrep_notU : repU i ∉ U := by
        rw [← Submodule.span_singleton_le_iff_mem, hspan_eq, Submodule.span_singleton_le_iff_mem]
        exact huU
      refine ⟨ZMod p ∙ Submodule.mkQ W (A.vec i), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrep_notU⟩, rfl⟩
      · change (ZMod p ∙ Submodule.mkQ W (πv (repU i))).map eQU.toLinearMap = ZMod p ∙ Submodule.mkQ U u
        rw [hmap_line (repU i), ← map_span_singleton' (ZMod p) (Submodule.mkQ U), hspan_eq,
          map_span_singleton']
    · intro D' hD'
      apply le_antisymm
      · refine Finset.sup_le fun i hi => ?_
        rcases Finset.mem_filter.mp hi with ⟨_, hiW, hiD⟩
        refine Finset.le_sup (f := dirMult (ZMod p) E)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (eD i).2).1, ?_⟩)
        rw [← hrepU_span i, map_span_singleton' (ZMod p), ← hmap_line (repU i), hiD]
      · refine Finset.sup_le fun D hD => ?_
        rcases Finset.mem_filter.mp hD with ⟨hD_dirs, hD_map⟩
        have hD_notU : ¬ D ≤ U := by
          intro hle
          have hbot : D.map (Submodule.mkQ U) = ⊥ := by
            rw [eq_bot_iff]
            rintro _ ⟨x, hx, rfl⟩
            exact (Submodule.Quotient.mk_eq_zero U).mpr (hle hx)
          rw [hD_map] at hbot
          rcases Finset.mem_image.mp hD' with ⟨i, hi, hDi⟩
          have hiW : repU i ∉ U := (Finset.mem_filter.mp hi).2
          rw [← hDi, hmap_line (repU i)] at hbot
          have h0 : Submodule.mkQ U (repU i) = 0 := by
            have hself : Submodule.mkQ U (repU i) ∈ ZMod p ∙ Submodule.mkQ U (repU i) :=
              Submodule.mem_span_singleton_self _
            rw [hbot, Submodule.mem_bot] at hself
            exact hself
          exact hiW ((Submodule.Quotient.mk_eq_zero U).mp h0)
        have hD_rest : D ∈ Drest := by
          refine Finset.mem_filter.mpr ⟨hD_dirs, fun hEq => hD_notU ?_⟩
          rw [hEq]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hvU
        set i := eD.symm ⟨D, hD_rest⟩
        have heDi : (eD i).1 = D := congrArg Subtype.val (eD.apply_symm_apply ⟨D, hD_rest⟩)
        have hrep_notU : repU i ∉ U := fun hmem =>
          hD_notU (by rw [← heDi, ← hrepU_span i]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
        have hiD' : ZMod p ∙ Submodule.mkQ W (A.vec i) = D' := by
          apply hmap_inj
          change (ZMod p ∙ Submodule.mkQ W (πv (repU i))).map eQU.toLinearMap = D'.map eQU.toLinearMap
          rw [hmap_line (repU i), ← map_span_singleton' (ZMod p) (Submodule.mkQ U),
            hrepU_span i, heDi, hD_map]
        have hmem : i ∈ Finset.univ.filter (fun j : Fin A.len =>
            A.vec j ∉ W ∧ ZMod p ∙ Submodule.mkQ W (A.vec j) = D') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrep_notU, hiD'⟩
        have hwt_eq : dirMult (ZMod p) E D = A.wt i := by change dirMult (ZMod p) E D = dirMult (ZMod p) E (eD i).1; rw [heDi]
        rw [hwt_eq]
        exact Finset.le_sup (f := A.wt) hmem
  have hFU : p + p * q + h ≤ FCount (ZMod p) E U := by
    unfold FCount
    omega
  exact ⟨U, q, h, hvU, hU_span, hh_le, by omega, by omega, hFU⟩

end WeightedRootLemma

end AJTF7

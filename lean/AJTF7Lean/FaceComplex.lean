module

public import AJTF7Lean.Cochain
public import AJTF7Lean.TruncSym
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace AJTF7

open Module
open scoped TensorProduct Classical

universe uK u v w

/-! ## Section 1: Abstract Convex `FaceSystem` and Universal Cochain Complex Engine -/

/-- Sign `(-1)^|{j ∈ T : j < i}|` for adding `i` to `T \ {i}`. -/
def faceSign (K : Type uK) [Ring K] {n : ℕ} (T : Finset (Fin n)) (i : Fin n) : K :=
  (-1 : K) ^ (T.filter (· < i)).card

lemma faceSign_ne_zero {K : Type uK} [Field K] {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    faceSign K T i ≠ 0 := by
  unfold faceSign
  exact pow_ne_zero _ (by norm_num)

lemma faceSign_mul_self {K : Type uK} [Ring K] {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    faceSign K T i * faceSign K T i = 1 := by
  unfold faceSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Opposite-sign cancellation for erasing two distinct elements in either order. -/
lemma faceSign_double_add_eq_zero (K : Type uK) [CommRing K] {n : ℕ}
    (U : Finset (Fin n)) {i r : Fin n} (hi : i ∈ U) (hr : r ∈ U) (hne : i ≠ r) :
    faceSign K U i * faceSign K (U.erase i) r +
      faceSign K U r * faceSign K (U.erase r) i = 0 := by
  have hlt_case : ∀ {a b : Fin n}, a ∈ U → b ∈ U → a < b →
      faceSign K U a * faceSign K (U.erase a) b +
        faceSign K U b * faceSign K (U.erase b) a = 0 := by
    intro a b ha hb hab
    have h1 : (U.erase a).filter (· < b) = (U.filter (· < b)).erase a := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have ha_in : a ∈ U.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    have hcard1 : ((U.erase a).filter (· < b)).card + 1 = (U.filter (· < b)).card := by
      rw [h1, Finset.card_erase_add_one ha_in]
    have h2 : (U.erase b).filter (· < a) = U.filter (· < a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxU⟩, hxa⟩; exact ⟨hxU, hxa⟩
      · rintro ⟨hxU, hxa⟩
        refine ⟨⟨fun hxb => ?_, hxU⟩, hxa⟩
        subst hxb
        exact lt_asymm hab hxa
    unfold faceSign
    rw [h2, ← hcard1, pow_succ]
    set p1 := (U.filter (· < a)).card
    set p2 := ((U.erase a).filter (· < b)).card
    calc (-1 : K) ^ p1 * (-1 : K) ^ p2 + (-1 : K) ^ p2 * (-1 : K) * (-1 : K) ^ p1
        = (-1 : K) ^ p1 * (-1 : K) ^ p2 - (-1 : K) ^ p1 * (-1 : K) ^ p2 := by ring
      _ = 0 := sub_self _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case hi hr hlt
  · rw [add_comm]
    exact hlt_case hr hi hgt

/-- A convex family of faces in `Finset (Fin n)` equipped with a covariant system of `K`-vector spaces
and commuting restriction maps. -/
structure FaceSystem (K : Type uK) [Field K] (n : ℕ) where
  valid : Finset (Fin n) → Prop
  convex : ∀ {S T U}, valid S → valid U → S ⊆ T → T ⊆ U → valid T
  term : Finset (Fin n) → Type u
  [addCommGroup : ∀ S, AddCommGroup (term S)]
  [module : ∀ S, Module K (term S)]
  res : ∀ {S T : Finset (Fin n)}, S ⊆ T → term S →ₗ[K] term T
  res_id : ∀ S (x : term S), res (Finset.Subset.refl S) x = x
  res_comp : ∀ {S T U : Finset (Fin n)} (h₁ : S ⊆ T) (h₂ : T ⊆ U) x,
    res h₂ (res h₁ x) = res (Finset.Subset.trans h₁ h₂) x

attribute [instance] FaceSystem.addCommGroup FaceSystem.module

namespace FaceSystem

variable {K : Type uK} [Field K] {n : ℕ}

/-- The subtype of valid faces of size `j`. -/
abbrev ValidFace (F : FaceSystem.{uK, u} K n) (j : ℕ) :=
  { S : Finset (Fin n) // S.card = j ∧ F.valid S }

lemma card_erase_of_valid {F : FaceSystem.{uK, u} K n} {j : ℕ}
    (T : F.ValidFace (j + 1)) (i : T.1) : (T.1.erase i.1).card = j := by
  have := Finset.card_erase_of_mem i.2
  rw [T.2.1] at this
  exact this

/-- The cochain differential of a `FaceSystem`. -/
noncomputable def diff (F : FaceSystem.{uK, u} K n) (j : ℕ) :
    (∀ S : F.ValidFace j, F.term S.1) →ₗ[K] (∀ T : F.ValidFace (j + 1), F.term T.1) :=
  { toFun := fun x T =>
      ∑ i ∈ T.1.attach,
        if h : F.valid (T.1.erase i.1) then
          faceSign K T.1 i.1 •
            F.res (Finset.erase_subset i.1 T.1)
              (x ⟨T.1.erase i.1, by
                have := Finset.card_erase_of_mem i.2
                rw [T.2.1] at this
                exact this, h⟩)
        else 0
    map_add' := fun x y => by
      funext T
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [map_add, smul_add]
      · simp
    map_smul' := fun c x => by
      funext T
      simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [map_smul, smul_comm]
      · simp }

/-- `d ∘ d = 0` for any convex `FaceSystem`, over any field `K` (including char 2). -/
lemma diff_comp_diff (F : FaceSystem.{uK, u} K n) (j : ℕ)
    (x : ∀ S : F.ValidFace j, F.term S.1) :
    F.diff (j + 1) (F.diff j x) = 0 := by
  classical
  funext U
  let g : Fin n × Fin n → F.term U.1 := fun p =>
    if hmem : p.1 ∈ U.1 ∧ p.2 ∈ U.1 ∧ p.1 ≠ p.2 then
      if hS : F.valid ((U.1.erase p.1).erase p.2) then
        (faceSign K U.1 p.1 * faceSign K (U.1.erase p.1) p.2) •
          F.res (Finset.Subset.trans (Finset.erase_subset p.2 (U.1.erase p.1))
            (Finset.erase_subset p.1 U.1))
            (x ⟨(U.1.erase p.1).erase p.2, by
              have h1 := Finset.card_erase_of_mem hmem.1
              have h2 := Finset.card_erase_of_mem
                (Finset.mem_erase.mpr ⟨hmem.2.2.symm, hmem.2.1⟩)
              rw [U.2.1] at h1
              omega, hS⟩)
      else 0
    else 0
  have hstep1 : F.diff (j + 1) (F.diff j x) U = ∑ p ∈ U.1.offDiag, g p := by
    have hbiU : U.1.offDiag = U.1.biUnion (fun i => (U.1.erase i).image (fun r => (i, r))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
        Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb, hne⟩; exact ⟨a, ha, b, ⟨hne.symm, hb⟩, rfl, rfl⟩
      · rintro ⟨i, hi, r, ⟨hne, hr⟩, rfl, rfl⟩; exact ⟨hi, hr, hne.symm⟩
    have hdisjU : (U.1 : Set (Fin n)).PairwiseDisjoint
        (fun i => (U.1.erase i).image (fun r => (i, r))) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨r2, _, h2⟩
      exact hij (congrArg Prod.fst h2).symm
    have hoff : ∑ p ∈ U.1.offDiag, g p = ∑ i ∈ U.1, ∑ r ∈ U.1.erase i, g (i, r) := by
      rw [hbiU, Finset.sum_biUnion hdisjU]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)
    rw [hoff, ← Finset.sum_attach U.1]
    change (∑ i ∈ U.1.attach,
      if h : F.valid (U.1.erase i.1) then
        faceSign K U.1 i.1 • F.res (Finset.erase_subset i.1 U.1)
          (F.diff j x ⟨U.1.erase i.1, card_erase_of_valid U i, h⟩)
      else 0) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_attach (U.1.erase i.1)]
    by_cases hi : F.valid (U.1.erase i.1)
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      change faceSign K U.1 i.1 • F.res (Finset.erase_subset i.1 U.1)
        (∑ r ∈ (U.1.erase i.1).attach,
          if h : F.valid ((U.1.erase i.1).erase r.1) then
            faceSign K (U.1.erase i.1) r.1 • F.res (Finset.erase_subset r.1 (U.1.erase i.1))
              (x ⟨(U.1.erase i.1).erase r.1,
                card_erase_of_valid ⟨U.1.erase i.1, card_erase_of_valid U i, hi⟩ r, h⟩)
          else 0) = _
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hr_ne : i.1 ≠ r.1 := (Finset.mem_erase.mp r.2).1.symm
      have hr_U : r.1 ∈ U.1 := (Finset.mem_erase.mp r.2).2
      have hmem : i.1 ∈ U.1 ∧ r.1 ∈ U.1 ∧ i.1 ≠ r.1 := ⟨i.2, hr_U, hr_ne⟩
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hmem)]
      by_cases hr : F.valid ((U.1.erase i.1).erase r.1)
      · rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr),
          map_smul, F.res_comp, smul_smul]
      · rw [dite_eq_right_of_eq_false (eq_false hr), dite_eq_right_of_eq_false (eq_false hr),
          map_zero, smul_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      have hr_ne : i.1 ≠ r.1 := (Finset.mem_erase.mp r.2).1.symm
      have hr_U : r.1 ∈ U.1 := (Finset.mem_erase.mp r.2).2
      have hmem : i.1 ∈ U.1 ∧ r.1 ∈ U.1 ∧ i.1 ≠ r.1 := ⟨i.2, hr_U, hr_ne⟩
      dsimp only [g]
      rw [dite_eq_left_of_eq_true (eq_true hmem)]
      by_cases hr : F.valid ((U.1.erase i.1).erase r.1)
      · exfalso
        exact hi (F.convex hr U.2.2 (Finset.erase_subset r.1 (U.1.erase i.1))
          (Finset.erase_subset i.1 U.1))
      · rw [dite_eq_right_of_eq_false (eq_false hr)]
  rw [hstep1]
  change ∑ p ∈ U.1.offDiag, g p = 0
  have hpart : U.1.offDiag =
      (U.1.offDiag.filter (fun p => p.1 < p.2)) ∪ (U.1.offDiag.filter (fun p => p.2 < p.1)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2, hne⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (U.1.offDiag.filter (fun p => p.1 < p.2))
      (U.1.offDiag.filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj]
  have hswap : ∑ p ∈ U.1.offDiag.filter (fun p => p.2 < p.1), g p =
      ∑ p ∈ U.1.offDiag.filter (fun p => p.1 < p.2), g (p.2, p.1) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_off, hlt⟩
      rcases Finset.mem_offDiag.mp hp_off with ⟨h1, h2, hne⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hlt⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_off, hlt⟩
      rcases Finset.mem_offDiag.mp hq_off with ⟨h1, h2, hne⟩
      exact ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, hlt⟩, rfl⟩
    · intro p _; rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_off, _⟩
  rcases Finset.mem_offDiag.mp hp_off with ⟨h1, h2, hne⟩
  have hm1 : p.1 ∈ U.1 ∧ p.2 ∈ U.1 ∧ p.1 ≠ p.2 := ⟨h1, h2, hne⟩
  have hm2 : p.2 ∈ U.1 ∧ p.1 ∈ U.1 ∧ p.2 ≠ p.1 := ⟨h2, h1, hne.symm⟩
  dsimp only [g]
  rw [dite_eq_left_of_eq_true (eq_true hm1), dite_eq_left_of_eq_true (eq_true hm2)]
  have herase : (U.1.erase p.2).erase p.1 = (U.1.erase p.1).erase p.2 := Finset.erase_right_comm
  by_cases hS : F.valid ((U.1.erase p.1).erase p.2)
  · have hS' : F.valid ((U.1.erase p.2).erase p.1) := herase ▸ hS
    rw [dite_eq_left_of_eq_true (eq_true hS), dite_eq_left_of_eq_true (eq_true hS')]
    have hc12 : ((U.1.erase p.1).erase p.2).card = j := by
      have ha := Finset.card_erase_of_mem h1
      have hb := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h2⟩)
      rw [U.2.1] at ha; omega
    have hc21 : ((U.1.erase p.2).erase p.1).card = j := by rw [herase]; exact hc12
    have hval_eq :
        F.res (Finset.Subset.trans (Finset.erase_subset p.1 (U.1.erase p.2))
          (Finset.erase_subset p.2 U.1))
          (x ⟨(U.1.erase p.2).erase p.1, hc21, hS'⟩) =
        F.res (Finset.Subset.trans (Finset.erase_subset p.2 (U.1.erase p.1))
          (Finset.erase_subset p.1 U.1))
          (x ⟨(U.1.erase p.1).erase p.2, hc12, hS⟩) := by
      generalize_proofs hp1 hp2 hp3 hp4
      revert hp1 hp2 hp3 hp4
      rw [herase]
      intros
      rfl
    rw [hval_eq, ← add_smul, faceSign_double_add_eq_zero K U.1 h1 h2 hne, zero_smul]
  · have hS' : ¬ F.valid ((U.1.erase p.2).erase p.1) := by rwa [herase]
    simp [hS, hS']

/-- Convert any convex `FaceSystem` into a `CochainComplex`. -/
noncomputable def toCochainComplex (F : FaceSystem.{uK, u} K n) : CochainComplex.{uK, u} K where
  obj := fun j => ∀ S : F.ValidFace j, F.term S.1
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  d := F.diff
  d_comp_d := F.diff_comp_diff

lemma toCochainComplex_d_apply (F : FaceSystem.{uK, u} K n) (j : ℕ)
    (x : F.toCochainComplex.obj j) (T : F.ValidFace (j + 1)) :
    F.toCochainComplex.d j x T =
      ∑ i ∈ T.1.attach,
        if h : F.valid (T.1.erase i.1) then
          faceSign K T.1 i.1 • F.res (Finset.erase_subset i.1 T.1)
            (x ⟨T.1.erase i.1, card_erase_of_valid T i, h⟩)
        else 0 := rfl

/-- Upward-closed sub-`FaceSystem` restricting to faces satisfying `P`. -/
def subOfUpward (F : FaceSystem.{uK, u} K n) (P : Finset (Fin n) → Prop)
    (hup : ∀ {S T}, S ⊆ T → P S → P T) : FaceSystem.{uK, u} K n where
  valid := fun S => F.valid S ∧ P S
  convex := fun hS hU hST hTU => ⟨F.convex hS.1 hU.1 hST hTU, hup hST hS.2⟩
  term := F.term
  addCommGroup := F.addCommGroup
  module := F.module
  res := F.res
  res_id := F.res_id
  res_comp := F.res_comp

/-- Complementary downward-closed quotient `FaceSystem` restricting to faces satisfying `¬ P`. -/
def quotOfUpward (F : FaceSystem.{uK, u} K n) (P : Finset (Fin n) → Prop)
    (hup : ∀ {S T}, S ⊆ T → P S → P T) : FaceSystem.{uK, u} K n where
  valid := fun S => F.valid S ∧ ¬ P S
  convex := fun hS hU hST hTU => ⟨F.convex hS.1 hU.1 hST hTU, fun hPT => hU.2 (hup hTU hPT)⟩
  term := F.term
  addCommGroup := F.addCommGroup
  module := F.module
  res := F.res
  res_id := F.res_id
  res_comp := F.res_comp

/-- Short exact sequence `0 → subOfUpward F P → F → quotOfUpward F P → 0` for any upward-closed `P`. -/
lemma exists_ses_of_upward (F : FaceSystem.{uK, u} K n) (P : Finset (Fin n) → Prop)
    (hup : ∀ {S T}, S ⊆ T → P S → P T) :
    ∃ (f : CochainMap (F.subOfUpward P hup).toCochainComplex F.toCochainComplex)
      (g : CochainMap F.toCochainComplex (F.quotOfUpward P hup).toCochainComplex),
      IsShortExact f g := by
  classical
  let fj : ∀ j, (F.subOfUpward P hup).toCochainComplex.obj j →ₗ[K] F.toCochainComplex.obj j :=
    fun j =>
      { toFun := fun x S => if hP : P S.1 then x ⟨S.1, S.2.1, S.2.2, hP⟩ else (0 : F.term S.1)
        map_add' := fun x y => by
          funext S
          change (if hP : P S.1 then x ⟨S.1, S.2.1, S.2.2, hP⟩ + y ⟨S.1, S.2.1, S.2.2, hP⟩
              else (0 : F.term S.1)) =
            (if hP : P S.1 then x ⟨S.1, S.2.1, S.2.2, hP⟩ else (0 : F.term S.1)) +
            (if hP : P S.1 then y ⟨S.1, S.2.1, S.2.2, hP⟩ else (0 : F.term S.1))
          by_cases hP : P S.1
          · simp only [hP, ↓reduceDIte]; rfl
          · simp only [hP, ↓reduceDIte, add_zero]
        map_smul' := fun c x => by
          funext S
          change (if hP : P S.1 then c • x ⟨S.1, S.2.1, S.2.2, hP⟩ else (0 : F.term S.1)) =
            c • (if hP : P S.1 then x ⟨S.1, S.2.1, S.2.2, hP⟩ else (0 : F.term S.1))
          by_cases hP : P S.1
          · simp only [hP, ↓reduceDIte]; rfl
          · simp only [hP, ↓reduceDIte, smul_zero] }
  have hfj : ∀ j x S, fj j x S =
      if hP : P S.1 then x ⟨S.1, S.2.1, S.2.2, hP⟩ else (0 : F.term S.1) := fun _ _ _ => rfl
  let f : CochainMap (F.subOfUpward P hup).toCochainComplex F.toCochainComplex :=
    { f := fj
      comm := fun j x => by
        funext T
        rw [hfj, toCochainComplex_d_apply]
        by_cases hPT : P T.1
        · simp only [hPT, ↓reduceDIte]
          rw [toCochainComplex_d_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hV : F.valid (T.1.erase i.1) <;> by_cases hP : P (T.1.erase i.1)
          · have hVP : (F.subOfUpward P hup).valid (T.1.erase i.1) := ⟨hV, hP⟩
            simp only [hV, hVP, ↓reduceDIte]
            rw [hfj]
            simp only [hP, ↓reduceDIte]
            rfl
          · have hVP : ¬ (F.subOfUpward P hup).valid (T.1.erase i.1) := fun h => hP h.2
            simp only [hV, hVP, ↓reduceDIte]
            rw [hfj]
            simp only [hP, ↓reduceDIte, map_zero, smul_zero]
            rfl
          · have hVP : ¬ (F.subOfUpward P hup).valid (T.1.erase i.1) := fun h => hV h.1
            simp only [hV, hVP, ↓reduceDIte]
            rfl
          · have hVP : ¬ (F.subOfUpward P hup).valid (T.1.erase i.1) := fun h => hV h.1
            simp only [hV, hVP, ↓reduceDIte]
            rfl
        · simp only [hPT, ↓reduceDIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnotP : ¬ P (T.1.erase i.1) := fun h => hPT (hup (Finset.erase_subset i.1 T.1) h)
          by_cases hV : F.valid (T.1.erase i.1)
          · simp only [hV, ↓reduceDIte]
            rw [hfj]
            simp only [hnotP, ↓reduceDIte, map_zero, smul_zero]
          · simp only [hV, ↓reduceDIte] }
  let g : CochainMap F.toCochainComplex (F.quotOfUpward P hup).toCochainComplex :=
    { f := fun j =>
        { toFun := fun x S => x ⟨S.1, S.2.1, S.2.2.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      comm := fun j x => by
        funext T
        dsimp only [toCochainComplex, diff, quotOfUpward]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnotP : ¬ P (T.1.erase i.1) := fun h => T.2.2.2 (hup (Finset.erase_subset i.1 T.1) h)
        by_cases hV : F.valid (T.1.erase i.1)
        · simp only [hV, hnotP, and_self, not_false_eq_true, ↓reduceDIte]
          rfl
        · simp only [hV, false_and, ↓reduceDIte] }
  refine ⟨f, g, fun j => ⟨?_, ?_, ?_⟩⟩
  · intro x y hxy
    funext ⟨S_val, hS_card, hS_val, hS_P⟩
    have hS := congr_fun hxy ⟨S_val, hS_card, hS_val⟩
    change fj j x ⟨S_val, hS_card, hS_val⟩ = fj j y ⟨S_val, hS_card, hS_val⟩ at hS
    rw [hfj, hfj] at hS
    simp only [hS_P, ↓reduceDIte] at hS
    exact hS
  · intro y
    refine ⟨fun S => if hP : P S.1 then 0 else y ⟨S.1, S.2.1, S.2.2, hP⟩, ?_⟩
    funext S
    change (if hP : P S.1 then 0 else y ⟨S.1, S.2.1, S.2.2.1, hP⟩) = y S
    simp [S.2.2.2]
  · intro x
    constructor
    · intro hgx
      refine ⟨fun S => x ⟨S.1, S.2.1, S.2.2.1⟩, ?_⟩
      funext S
      change (if hP : P S.1 then x ⟨S.1, S.2.1, S.2.2⟩ else 0) = x S
      split_ifs with hP
      · rfl
      · exact (congr_fun hgx ⟨S.1, S.2.1, S.2.2, hP⟩).symm
    · rintro ⟨a, rfl⟩
      funext S
      change (if hP : P S.1 then _ else 0) = 0
      simp [S.2.2.2]

/-- Cochain map induced by facewise linear maps on `FaceSystem`s with the same `valid` set. -/
noncomputable def mapOfFacewise {F : FaceSystem.{uK, u} K n} {G : FaceSystem.{uK, v} K n}
    (hval : F.valid = G.valid)
    (φ : ∀ S, F.term S →ₗ[K] G.term S)
    (hcomm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) (x : F.term S),
      G.res hST (φ S x) = φ T (F.res hST x)) :
    CochainMap F.toCochainComplex G.toCochainComplex where
  f := fun j =>
    { toFun := fun x S => φ S.1 (x ⟨S.1, S.2.1, Eq.mpr (congrFun hval S.1) S.2.2⟩)
      map_add' := fun x y => by funext S; exact map_add (φ S.1) _ _
      map_smul' := fun c x => by funext S; exact map_smul (φ S.1) c _ }
  comm := fun j x => by
    classical
    funext T
    change (∑ i ∈ T.1.attach,
      if h : G.valid (T.1.erase i.1) then
        faceSign K T.1 i.1 • G.res (Finset.erase_subset i.1 T.1)
          (φ (T.1.erase i.1) (x ⟨T.1.erase i.1, card_erase_of_valid T i, Eq.mpr (congrFun hval _) h⟩))
      else 0) =
      φ T.1 (∑ i ∈ T.1.attach,
        if h : F.valid (T.1.erase i.1) then
          faceSign K T.1 i.1 • F.res (Finset.erase_subset i.1 T.1)
            (x ⟨T.1.erase i.1, card_erase_of_valid T i, h⟩)
        else 0)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : F.valid (T.1.erase i.1)
    · have hG : G.valid (T.1.erase i.1) := Eq.mp (congrFun hval _) h
      simp only [h, hG, ↓reduceDIte, map_smul, hcomm]
    · have hG : ¬ G.valid (T.1.erase i.1) := fun hg => h (Eq.mpr (congrFun hval _) hg)
      simp only [h, hG, ↓reduceDIte, map_zero]

/-- Facewise short exact sequence induces a short exact sequence of `FaceSystem` cochain complexes. -/
lemma shortExact_of_facewise
    {F : FaceSystem.{uK, u} K n} {G : FaceSystem.{uK, v} K n} {H : FaceSystem.{uK, w} K n}
    (hFG : F.valid = G.valid) (hGH : G.valid = H.valid)
    (φ : ∀ S, F.term S →ₗ[K] G.term S)
    (ψ : ∀ S, G.term S →ₗ[K] H.term S)
    (hφ_comm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) x, G.res hST (φ S x) = φ T (F.res hST x))
    (hψ_comm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) x, H.res hST (ψ S x) = ψ T (G.res hST x))
    (hses : ∀ S, G.valid S →
      Function.Injective (φ S) ∧ Function.Surjective (ψ S) ∧
        ∀ x : G.term S, ψ S x = 0 ↔ ∃ a : F.term S, φ S a = x) :
    IsShortExact (mapOfFacewise hFG φ hφ_comm) (mapOfFacewise hGH ψ hψ_comm) := by
  intro j
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    funext S
    apply (hses S.1 (Eq.mp (congrFun hFG S.1) S.2.2)).1
    exact congr_fun hxy ⟨S.1, S.2.1, Eq.mp (congrFun hFG S.1) S.2.2⟩
  · intro z
    have hex : ∀ S : G.ValidFace j,
        ∃ y : G.term S.1, ψ S.1 y = z ⟨S.1, S.2.1, Eq.mp (congrFun hGH S.1) S.2.2⟩ :=
      fun S => (hses S.1 S.2.2).2.1 _
    choose y hy using hex
    refine ⟨y, ?_⟩
    funext S
    exact hy ⟨S.1, S.2.1, Eq.mpr (congrFun hGH S.1) S.2.2⟩
  · intro x
    constructor
    · intro hgx
      have hex : ∀ S : F.ValidFace j,
          ∃ a : F.term S.1, φ S.1 a = x ⟨S.1, S.2.1, Eq.mp (congrFun hFG S.1) S.2.2⟩ :=
        fun S => ((hses S.1 (Eq.mp (congrFun hFG S.1) S.2.2)).2.2 _).mp
          (congr_fun hgx ⟨S.1, S.2.1, Eq.mp (congrFun hGH S.1) (Eq.mp (congrFun hFG S.1) S.2.2)⟩)
      choose a ha using hex
      refine ⟨a, ?_⟩
      funext S
      exact ha ⟨S.1, S.2.1, Eq.mpr (congrFun hFG S.1) S.2.2⟩
    · rintro ⟨a, rfl⟩
      funext S
      exact ((hses S.1 (Eq.mpr (congrFun hGH S.1) S.2.2)).2.2 _).mpr
        ⟨a ⟨S.1, S.2.1, Eq.mpr (congrFun hFG S.1) (Eq.mpr (congrFun hGH S.1) S.2.2)⟩, rfl⟩

/-- Facewise linear equivalences induce equivalence of `FaceSystem` cochain complexes. -/
lemma hasNonzeroCohom_iff_of_facewise
    {F : FaceSystem.{uK, u} K n} {G : FaceSystem.{uK, v} K n}
    (hval : F.valid = G.valid)
    (e : ∀ S, F.term S ≃ₗ[K] G.term S)
    (hcomm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) (x : F.term S),
      G.res hST (e S x) = e T (F.res hST x))
    (ℓ : ℕ) :
    HasNonzeroCohom F.toCochainComplex ℓ ↔ HasNonzeroCohom G.toCochainComplex ℓ := by
  let E : ∀ j, F.toCochainComplex.obj j ≃ₗ[K] G.toCochainComplex.obj j := fun j =>
    { toFun := fun x S => e S.1 (x ⟨S.1, S.2.1, Eq.mpr (congrFun hval S.1) S.2.2⟩)
      invFun := fun y S => (e S.1).symm (y ⟨S.1, S.2.1, Eq.mp (congrFun hval S.1) S.2.2⟩)
      left_inv := fun x => by funext S; simp
      right_inv := fun y => by funext S; simp
      map_add' := fun x y => by funext S; exact map_add (e S.1) _ _
      map_smul' := fun c x => by funext S; exact map_smul (e S.1) c _ }
  refine CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ
  intro j x
  exact (mapOfFacewise hval (fun S => (e S).toLinearMap) hcomm).comm j x

/-- Number of order inversions of a permutation `σ` restricted to `S`. -/
def invCount (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)).card

/-- Orientation sign `(-1)^{invCount σ S}` for reindexing faces by `σ`. -/
def permSign (K : Type uK) [Ring K] (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) : K :=
  (-1 : K) ^ invCount σ S

lemma permSign_mul_self (K : Type uK) [Ring K] (σ : Fin n ≃ Fin n) (S : Finset (Fin n)) :
    permSign K σ S * permSign K σ S = 1 := by
  unfold permSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Key sign identity for permuting labels by `σ`:
`permSign K σ T * faceSign K (T.image σ) (σ i) = faceSign K T i * permSign K σ (T.erase i)`. -/
lemma permSign_faceSign (K : Type uK) [CommRing K] (σ : Fin n ≃ Fin n)
    (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) :
    permSign K σ T * faceSign K (T.image σ) (σ i) =
      faceSign K T i * permSign K σ (T.erase i) := by
  set S := T.erase i
  have hiS : i ∉ S := Finset.notMem_erase i T
  let A := S.filter (fun s => s < i ∧ σ i < σ s)
  let B := S.filter (fun s => i < s ∧ σ s < σ i)
  let C := S.filter (fun s => s < i ∧ σ s < σ i)
  have hinv : invCount σ T = invCount σ S + A.card + B.card := by
    unfold invCount
    set P := (T ×ˢ T).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)
    set P_S := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)
    set P_A := A.image (fun s => (s, i))
    set P_B := B.image (fun s => (i, s))
    have hP_eq : P = P_S ∪ (P_A ∪ P_B) := by
      ext ⟨a, b⟩
      simp only [P, P_S, P_A, P_B, A, B, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_image, S, Finset.mem_erase]
      constructor
      · rintro ⟨⟨haT, hbT⟩, hab, hσ⟩
        by_cases hai : a = i
        · subst hai
          have hbi : b ≠ a := ne_of_gt hab
          exact Or.inr (Or.inr ⟨b, ⟨⟨hbi, hbT⟩, hab, hσ⟩, rfl⟩)
        · by_cases hbi : b = i
          · subst hbi
            exact Or.inr (Or.inl ⟨a, ⟨⟨hai, haT⟩, hab, hσ⟩, rfl⟩)
          · exact Or.inl ⟨⟨⟨hai, haT⟩, ⟨hbi, hbT⟩⟩, hab, hσ⟩
      · rintro (⟨⟨⟨_, haT⟩, ⟨_, hbT⟩⟩, hab, hσ⟩ |
          (⟨s, ⟨⟨_, hsT⟩, hsi, hσ⟩, hEq⟩ | ⟨s, ⟨⟨_, hsT⟩, his, hσ⟩, hEq⟩))
        · exact ⟨⟨haT, hbT⟩, hab, hσ⟩
        · cases hEq; exact ⟨⟨hsT, hi⟩, hsi, hσ⟩
        · cases hEq; exact ⟨⟨hi, hsT⟩, his, hσ⟩
    have hd1 : Disjoint P_S (P_A ∪ P_B) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1)
      rcases Finset.mem_union.mp h2 with hA | hB
      · rcases Finset.mem_image.mp hA with ⟨s, _, hEq⟩
        cases hEq; exact hiS h1'.2
      · rcases Finset.mem_image.mp hB with ⟨s, _, hEq⟩
        cases hEq; exact hiS h1'.1
    have hd2 : Disjoint P_A P_B := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hA hB
      rcases Finset.mem_image.mp hA with ⟨s₁, hs₁, hEq₁⟩
      rcases Finset.mem_image.mp hB with ⟨s₂, _, hEq₂⟩
      have hs₁' : s₁ = i := congrArg Prod.fst (hEq₁.trans hEq₂.symm)
      exact hiS (hs₁' ▸ (Finset.mem_filter.mp hs₁).1)
    have hcA : P_A.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    have hcB : P_B.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    rw [hP_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, hcA, hcB]
    omega
  have hposT : (T.filter (· < i)).card = C.card + A.card := by
    have hEq : T.filter (· < i) = C ∪ A := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, C, A, S, Finset.mem_erase]
      constructor
      · rintro ⟨hsT, hsi⟩
        have hne : s ≠ i := ne_of_lt hsi
        have hσne : σ s ≠ σ i := fun h => hne (σ.injective h)
        rcases lt_or_gt_of_ne hσne with hlt | hgt
        · exact Or.inl ⟨⟨hne, hsT⟩, hsi, hlt⟩
        · exact Or.inr ⟨⟨hne, hsT⟩, hsi, hgt⟩
      · rintro (⟨⟨_, hsT⟩, hsi, _⟩ | ⟨⟨_, hsT⟩, hsi, _⟩) <;> exact ⟨hsT, hsi⟩
    have hd : Disjoint C A := by
      rw [Finset.disjoint_left]
      intro s hC hA
      exact lt_asymm (Finset.mem_filter.mp hC).2.2 (Finset.mem_filter.mp hA).2.2
    rw [hEq, Finset.card_union_of_disjoint hd]
  have hposσ : ((T.image σ).filter (· < σ i)).card = C.card + B.card := by
    have himg : (T.image σ).filter (· < σ i) = (C ∪ B).image σ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union, C, B, S, Finset.mem_erase]
      constructor
      · rintro ⟨⟨s, hsT, rfl⟩, hσ⟩
        have hne : s ≠ i := fun h => lt_irrefl (σ i) (h ▸ hσ)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨s, Or.inl ⟨⟨hne, hsT⟩, hlt, hσ⟩, rfl⟩
        · exact ⟨s, Or.inr ⟨⟨hne, hsT⟩, hgt, hσ⟩, rfl⟩
      · rintro ⟨s, ⟨⟨_, hsT⟩, _, hσ⟩ | ⟨⟨_, hsT⟩, _, hσ⟩, rfl⟩ <;>
          exact ⟨⟨s, hsT, rfl⟩, hσ⟩
    have hd : Disjoint C B := by
      rw [Finset.disjoint_left]
      intro s hC hB
      exact lt_asymm (Finset.mem_filter.mp hC).2.1 (Finset.mem_filter.mp hB).2.1
    rw [himg, Finset.card_image_of_injective _ σ.injective, Finset.card_union_of_disjoint hd]
  unfold permSign faceSign
  rw [← pow_add, ← pow_add, hinv, hposT, hposσ]
  have hexp : invCount σ S + A.card + B.card + (C.card + B.card) =
      (C.card + A.card + invCount σ S) + 2 * B.card := by omega
  rw [hexp, pow_add, pow_mul]
  norm_num

/-- Cast-free reindexing of a `FaceSystem` along a permutation `σ : Fin n ≃ Fin n`! -/
lemma hasNonzeroCohom_iff_of_perm
    {F : FaceSystem.{uK, u} K n} {G : FaceSystem.{uK, v} K n}
    (σ : Fin n ≃ Fin n)
    (hval : ∀ S, F.valid S ↔ G.valid (S.image σ))
    (e : ∀ S, F.term S ≃ₗ[K] G.term (S.image σ))
    (hcomm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) (x : F.term S),
      G.res (Finset.image_subset_image hST) (e S x) = e T (F.res hST x))
    (ℓ : ℕ) :
    HasNonzeroCohom F.toCochainComplex ℓ ↔ HasNonzeroCohom G.toCochainComplex ℓ := by
  have himg_card : ∀ S : Finset (Fin n), (S.image σ).card = S.card :=
    fun S => Finset.card_image_of_injective S σ.injective
  -- Build the CAST-FREE linear map `Φ j : G.obj j →ₗ[K] F.obj j`!
  let Φ : ∀ j, G.toCochainComplex.obj j →ₗ[K] F.toCochainComplex.obj j := fun j =>
    { toFun := fun y S =>
        permSign K σ S.1 • (e S.1).symm (y ⟨S.1.image σ, by rw [himg_card, S.2.1], (hval S.1).mp S.2.2⟩)
      map_add' := fun y₁ y₂ => by
        funext S
        let S' : G.ValidFace j := ⟨S.1.image σ, by rw [himg_card, S.2.1], (hval S.1).mp S.2.2⟩
        change permSign K σ S.1 • (e S.1).symm (y₁ S' + y₂ S') =
          permSign K σ S.1 • (e S.1).symm (y₁ S') + permSign K σ S.1 • (e S.1).symm (y₂ S')
        rw [map_add, smul_add]
      map_smul' := fun c y => by
        funext S
        let S' : G.ValidFace j := ⟨S.1.image σ, by rw [himg_card, S.2.1], (hval S.1).mp S.2.2⟩
        change permSign K σ S.1 • (e S.1).symm (c • y S') =
          c • (permSign K σ S.1 • (e S.1).symm (y S'))
        rw [map_smul, smul_comm] }
  -- Prove Φ j is bijective (hence a LinearEquiv via LinearEquiv.ofBijective)!
  have hbij : ∀ j, Function.Bijective (Φ j) := by
    intro j
    constructor
    · intro y₁ y₂ hy
      funext S'
      set S := S'.1.image σ.symm
      have hEq : S.image σ = S'.1 := by ext z; simp [S]
      have hScard : S.card = j := by rw [← himg_card S, hEq, S'.2.1]
      have hSval : F.valid S := (hval S).mpr (hEq.symm ▸ S'.2.2)
      have hpt := congr_fun hy ⟨S, hScard, hSval⟩
      change permSign K σ S • (e S).symm (y₁ ⟨S.image σ, by rw [himg_card, hScard], (hval S).mp hSval⟩) =
        permSign K σ S • (e S).symm (y₂ ⟨S.image σ, by rw [himg_card, hScard], (hval S).mp hSval⟩) at hpt
      have hpt2 := congrArg (fun z => e S (permSign K σ S • z)) hpt
      simp only [smul_smul, permSign_mul_self, one_smul, LinearEquiv.apply_symm_apply] at hpt2
      have hS'_eq : (⟨S.image σ, by rw [himg_card, hScard], (hval S).mp hSval⟩ : G.ValidFace j) = S' :=
        Subtype.ext hEq
      exact hS'_eq ▸ hpt2
    · intro x
      -- Construct preimage y : G.obj j cleanly using cast on S'.1 = (S'.1.image σ.symm).image σ
      have hex : ∀ S' : G.ValidFace j, ∃ v : G.term S'.1,
          ∀ (S : Finset (Fin n)) (hScard : S.card = j) (hSval : F.valid S) (hEq : S.image σ = S'.1),
            permSign K σ S • (e S).symm (hEq.symm ▸ v) = x ⟨S, hScard, hSval⟩ := by
        intro S'
        set S0 := S'.1.image σ.symm
        have hEq0 : S0.image σ = S'.1 := by ext z; simp [S0]
        have hS0card : S0.card = j := by rw [← himg_card S0, hEq0, S'.2.1]
        have hS0val : F.valid S0 := (hval S0).mpr (hEq0.symm ▸ S'.2.2)
        refine ⟨hEq0 ▸ (permSign K σ S0 • e S0 (x ⟨S0, hS0card, hS0val⟩)), ?_⟩
        intro S hScard hSval hEq
        have hSS0 : S = S0 := by
          ext a
          have : σ a ∈ S.image σ ↔ σ a ∈ S0.image σ := by rw [hEq, hEq0]
          simpa [Finset.mem_image] using this
        subst hSS0
        simp only [eqRec_eq_cast, cast_cast, cast_eq, map_smul, LinearEquiv.symm_apply_apply,
          smul_smul, permSign_mul_self, one_smul]
      choose y hy using hex
      refine ⟨y, ?_⟩
      funext S
      exact hy ⟨S.1.image σ, by rw [himg_card, S.2.1], (hval S.1).mp S.2.2⟩ S.1 S.2.1 S.2.2 rfl
  let E : ∀ j, G.toCochainComplex.obj j ≃ₗ[K] F.toCochainComplex.obj j :=
    fun j => LinearEquiv.ofBijective (Φ j) (hbij j)
  symm
  refine CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ
  classical
  intro j y
  funext T
  change (∑ i ∈ T.1.attach,
    if h : F.valid (T.1.erase i.1) then
      faceSign K T.1 i.1 • F.res (Finset.erase_subset i.1 T.1)
        (permSign K σ (T.1.erase i.1) • (e (T.1.erase i.1)).symm
          (y ⟨(T.1.erase i.1).image σ, by rw [himg_card]; exact card_erase_of_valid T i, (hval _).mp h⟩))
    else 0) =
    permSign K σ T.1 • (e T.1).symm
      (∑ z ∈ (T.1.image σ).attach,
        if h : G.valid ((T.1.image σ).erase z.1) then
          faceSign K (T.1.image σ) z.1 • G.res (Finset.erase_subset z.1 (T.1.image σ))
            (y ⟨(T.1.image σ).erase z.1, by
              have := Finset.card_erase_of_mem z.2
              rw [himg_card, T.2.1] at this
              exact this, h⟩)
        else 0)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_bij (fun i _ => ⟨σ i.1, Finset.mem_image_of_mem σ i.2⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_attach _ _
  · intro i₁ _ i₂ _ h; exact Subtype.ext (σ.injective (congrArg Subtype.val h))
  · intro z _
    rcases Finset.mem_image.mp z.2 with ⟨i, hi, hzi⟩
    exact ⟨⟨i, hi⟩, Finset.mem_attach _ _, Subtype.ext hzi⟩
  · intro i _
    have herase_img : (T.1.image σ).erase (σ i.1) = (T.1.erase i.1).image σ := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩; exact ⟨a, ⟨fun h => hne (congrArg σ h), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h => hne (σ.injective h), a, ha, rfl⟩
    by_cases hF : F.valid (T.1.erase i.1)
    · have hG : G.valid ((T.1.image σ).erase (σ i.1)) := herase_img.symm ▸ (hval _).mp hF
      simp only [hF, hG, ↓reduceDIte]
      -- Pull e T.1 across using hcomm!
      have hcard1 : ((T.1.erase i.1).image σ).card = j := by
        rw [himg_card]; exact card_erase_of_valid T i
      have hcard2 : ((T.1.image σ).erase (σ i.1)).card = j := by
        rw [herase_img]; exact hcard1
      have hres_symm : F.res (Finset.erase_subset i.1 T.1) ((e (T.1.erase i.1)).symm
          (y ⟨(T.1.erase i.1).image σ, hcard1, (hval _).mp hF⟩)) =
          (e T.1).symm (G.res (Finset.image_subset_image (Finset.erase_subset i.1 T.1))
            (y ⟨(T.1.erase i.1).image σ, hcard1, (hval _).mp hF⟩)) := by
        apply (e T.1).injective
        rw [← hcomm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have hGres_eq : G.res (Finset.image_subset_image (Finset.erase_subset i.1 T.1))
            (y ⟨(T.1.erase i.1).image σ, hcard1, (hval _).mp hF⟩) =
          G.res (Finset.erase_subset (σ i.1) (T.1.image σ))
            (y ⟨(T.1.image σ).erase (σ i.1), hcard2, hG⟩) := by
        generalize_proofs hp1 hp2 hp3 hp4
        revert hp1 hp2 hp3 hp4
        rw [herase_img]
        intros; rfl
      rw [map_smul, map_smul, hres_symm, hGres_eq, smul_smul, smul_smul,
        permSign_faceSign K σ T.1 i.2]
    · have hG : ¬ G.valid ((T.1.image σ).erase (σ i.1)) := by
        rw [herase_img]; exact fun h => hF ((hval _).mpr h)
      simp [hF, hG]

end FaceSystem

/-! ## Section 2: Concrete Independent-Face Complexes `C_{d,k}(A; L)` and `\overline{C}_D(A; L)` -/

section ConcreteFaceComplex

/-- A finite ordered weighted list of nonzero vectors in `L` over `K`. -/
structure WeightedList (K : Type uK) [Field K] (L : Type u) [AddCommGroup L] [Module K L] where
  len : ℕ
  vec : Fin len → L
  wt : Fin len → ℕ
  vec_ne : ∀ i, vec i ≠ 0
  wt_pos : ∀ i, 1 ≤ wt i

variable {K : Type uK} [Field K] {L : Type u} [AddCommGroup L] [Module K L]

/-- A weighted list is simple if distinct labels have distinct directions. -/
def WeightedList.IsSimple (A : WeightedList K L) : Prop :=
  ∀ i j : Fin A.len, i ≠ j → K ∙ A.vec i ≠ K ∙ A.vec j

/-- A set of labels is a face if its vectors are linearly independent. -/
def IsFace (A : WeightedList K L) (S : Finset (Fin A.len)) : Prop :=
  LinearIndependent K (fun i : S => A.vec i.1)

lemma IsFace.subset {A : WeightedList K L} {S T : Finset (Fin A.len)}
    (hT : IsFace A T) (hST : S ⊆ T) : IsFace A S :=
  hT.comp (fun i : S => ⟨i.1, hST i.2⟩) (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))

lemma isFace_empty (A : WeightedList K L) : IsFace A ∅ :=
  linearIndependent_empty_type

lemma isFace_singleton (A : WeightedList K L) (i : Fin A.len) : IsFace A {i} := by
  rw [IsFace, Fintype.linearIndependent_iff]
  intro g hg j
  have hj : j = ⟨i, Finset.mem_singleton_self i⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
  subst hj
  have hsum : (∑ x : ({i} : Finset (Fin A.len)), g x • A.vec x.1) =
      g ⟨i, Finset.mem_singleton_self i⟩ • A.vec i := by
    rw [Finset.sum_eq_single ⟨i, Finset.mem_singleton_self i⟩]
    · intro x _ hne
      exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp x.2))
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at hg
  exact (smul_eq_zero.mp hg).resolve_right (A.vec_ne i)

/-- Subspace `W_S = span {u_i : i ∈ S}` spanned by a face. -/
def faceSpan (A : WeightedList K L) (S : Finset (Fin A.len)) : Submodule K L :=
  Submodule.span K (A.vec '' (S : Set (Fin A.len)))

lemma faceSpan_mono (A : WeightedList K L) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    faceSpan A S ≤ faceSpan A T :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))

/-- Ideal `(u_i^{b_i} : i ∈ S)` inside `SymmetricAlgebra K L`. -/
def faceIdeal (A : WeightedList K L) (S : Finset (Fin A.len)) :
    Ideal (SymmetricAlgebra K L) :=
  Ideal.span { x : SymmetricAlgebra K L |
    ∃ i ∈ S, x = (SymmetricAlgebra.ι K L (A.vec i)) ^ (A.wt i) }

lemma faceIdeal_mono (A : WeightedList K L) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    faceIdeal A S ≤ faceIdeal A T := by
  refine Ideal.span_mono ?_
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, hST hi, rfl⟩

lemma faceIdeal_empty (A : WeightedList K L) : faceIdeal A ∅ = ⊥ := by
  simp [faceIdeal]

/-- Quotient ring `R_S = Sym(L) / (u_i^{b_i} : i ∈ S)`. -/
abbrev facePolyQuot (A : WeightedList K L) (S : Finset (Fin A.len)) :=
  SymmetricAlgebra K L ⧸ faceIdeal A S

/-- Degree-`d` homogeneous piece `(R_S)_d`. -/
def facePolyDeg (A : WeightedList K L) (d : ℕ) (S : Finset (Fin A.len)) :
    Submodule K (facePolyQuot A S) :=
  Submodule.map (Ideal.Quotient.mkₐ K (faceIdeal A S)).toLinearMap (symPow K L d)

/-- Canonical algebra restriction `R_S →ₐ[K] R_T` for `S ⊆ T`. -/
def facePolyQuotRes (A : WeightedList K L) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    facePolyQuot A S →ₐ[K] facePolyQuot A T :=
  Ideal.Quotient.factorₐ K (faceIdeal_mono A hST)

lemma facePolyQuotRes_mk (A : WeightedList K L) {S T : Finset (Fin A.len)} (hST : S ⊆ T)
    (y : SymmetricAlgebra K L) :
    facePolyQuotRes A hST (Ideal.Quotient.mk (faceIdeal A S) y) =
      Ideal.Quotient.mk (faceIdeal A T) y :=
  Ideal.Quotient.factor_mk (faceIdeal_mono A hST) y

/-- Restriction `(R_S)_d →ₗ[K] (R_T)_d` on degree-`d` pieces. -/
def facePolyDegRes (A : WeightedList K L) (d : ℕ) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    facePolyDeg A d S →ₗ[K] facePolyDeg A d T :=
  (facePolyQuotRes A hST).toLinearMap.restrict (p := facePolyDeg A d S) (q := facePolyDeg A d T)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, facePolyQuotRes_mk A hST x⟩)

lemma facePolyDegRes_id (A : WeightedList K L) (d : ℕ) (S : Finset (Fin A.len))
    (x : facePolyDeg A d S) :
    facePolyDegRes A d (Finset.Subset.refl S) x = x := by
  apply Subtype.ext
  rcases x with ⟨q, hq⟩
  rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
  exact facePolyQuotRes_mk A (Finset.Subset.refl S) y

lemma facePolyDegRes_comp (A : WeightedList K L) (d : ℕ) {S T U : Finset (Fin A.len)}
    (h₁ : S ⊆ T) (h₂ : T ⊆ U) (x : facePolyDeg A d S) :
    facePolyDegRes A d h₂ (facePolyDegRes A d h₁ x) =
      facePolyDegRes A d (Finset.Subset.trans h₁ h₂) x := by
  apply Subtype.ext
  rcases x with ⟨q, hq⟩
  rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
  change facePolyQuotRes A h₂ (facePolyQuotRes A h₁ (Ideal.Quotient.mk (faceIdeal A S) y)) =
    facePolyQuotRes A (Finset.Subset.trans h₁ h₂) (Ideal.Quotient.mk (faceIdeal A S) y)
  rw [facePolyQuotRes_mk, facePolyQuotRes_mk, facePolyQuotRes_mk]

/-- Exterior factor `⋀^k (L ⧸ W_S)`. -/
abbrev faceExt (A : WeightedList K L) (k : ℕ) (S : Finset (Fin A.len)) :=
  ⋀[K]^k (L ⧸ faceSpan A S)

/-- Restriction `⋀^k (L ⧸ W_S) →ₗ[K] ⋀^k (L ⧸ W_T)` for `S ⊆ T`. -/
noncomputable def faceExtRes (A : WeightedList K L) (k : ℕ) {S T : Finset (Fin A.len)}
    (hST : S ⊆ T) :
    faceExt A k S →ₗ[K] faceExt A k T :=
  exteriorPower.map k (Submodule.factor (faceSpan_mono A hST))

lemma faceExtRes_id (A : WeightedList K L) (k : ℕ) (S : Finset (Fin A.len))
    (x : faceExt A k S) :
    faceExtRes A k (Finset.Subset.refl S) x = x := by
  have hfac : Submodule.factor (faceSpan_mono A (Finset.Subset.refl S)) = LinearMap.id := by
    ext v; rfl
  simp [faceExtRes, hfac, exteriorPower.map_id]

lemma faceExtRes_comp (A : WeightedList K L) (k : ℕ) {S T U : Finset (Fin A.len)}
    (h₁ : S ⊆ T) (h₂ : T ⊆ U) (x : faceExt A k S) :
    faceExtRes A k h₂ (faceExtRes A k h₁ x) =
      faceExtRes A k (Finset.Subset.trans h₁ h₂) x := by
  unfold faceExtRes
  have hcomp := exteriorPower.map_comp (R := K) (n := k) (Submodule.factor (faceSpan_mono A h₁))
    (Submodule.factor (faceSpan_mono A h₂))
  have hfac : Submodule.factor (faceSpan_mono A h₂) ∘ₗ Submodule.factor (faceSpan_mono A h₁) =
      Submodule.factor (faceSpan_mono A (Finset.Subset.trans h₁ h₂)) := by
    ext v; rfl
  rw [← LinearMap.comp_apply, ← hcomp, hfac]

/-- Full face term `(R_S)_d ⊗[K] ⋀^k (L ⧸ W_S)`. -/
abbrev faceTerm (A : WeightedList K L) (d k : ℕ) (S : Finset (Fin A.len)) :=
  facePolyDeg A d S ⊗[K] faceExt A k S

/-- Restriction map on `faceTerm A d k`. -/
noncomputable def faceTermRes (A : WeightedList K L) (d k : ℕ) {S T : Finset (Fin A.len)}
    (hST : S ⊆ T) :
    faceTerm A d k S →ₗ[K] faceTerm A d k T :=
  TensorProduct.map (facePolyDegRes A d hST) (faceExtRes A k hST)

lemma faceTermRes_id (A : WeightedList K L) (d k : ℕ) (S : Finset (Fin A.len))
    (x : faceTerm A d k S) :
    faceTermRes A d k (Finset.Subset.refl S) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp [faceTermRes, facePolyDegRes_id, faceExtRes_id]
  | add x y hx hy => rw [map_add, hx, hy]

lemma faceTermRes_comp (A : WeightedList K L) (d k : ℕ) {S T U : Finset (Fin A.len)}
    (h₁ : S ⊆ T) (h₂ : T ⊆ U) (x : faceTerm A d k S) :
    faceTermRes A d k h₂ (faceTermRes A d k h₁ x) =
      faceTermRes A d k (Finset.Subset.trans h₁ h₂) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    simp [faceTermRes, facePolyDegRes_comp, faceExtRes_comp]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The independent-face `FaceSystem` for `C_{d, k}(A; L)`. -/
noncomputable def faceSystem (A : WeightedList K L) (d k : ℕ) : FaceSystem K A.len where
  valid := IsFace A
  convex := fun _ hU _ hTU => hU.subset hTU
  term := faceTerm A d k
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => faceTermRes A d k hST
  res_id := faceTermRes_id A d k
  res_comp := faceTermRes_comp A d k

/-- The independent-face cochain complex `C_{d, k}(A; L)` (eq. 3.1 of `main.tex`). -/
noncomputable def faceComplex (A : WeightedList K L) (d k : ℕ) : CochainComplex K :=
  (faceSystem A d k).toCochainComplex

end ConcreteFaceComplex

/-! ## Section 3: The Frobenius-Truncated Complex `\overline{C}_D(A; L)` -/

section TruncFaceComplex

variable (p : ℕ) [Fact p.Prime] {L : Type u} [AddCommGroup L] [Module (ZMod p) L]

/-- Ideal `frobIdeal p L ⊔ faceIdeal A S` in `SymmetricAlgebra (ZMod p) L`. -/
def truncFaceIdeal (A : WeightedList (ZMod p) L) (S : Finset (Fin A.len)) :
    Ideal (SymmetricAlgebra (ZMod p) L) :=
  frobIdeal p L ⊔ faceIdeal A S

lemma truncFaceIdeal_mono (A : WeightedList (ZMod p) L) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    truncFaceIdeal p A S ≤ truncFaceIdeal p A T :=
  sup_le_sup_left (faceIdeal_mono A hST) _

abbrev truncFacePolyQuot (A : WeightedList (ZMod p) L) (S : Finset (Fin A.len)) :=
  SymmetricAlgebra (ZMod p) L ⧸ truncFaceIdeal p A S

def truncFacePolyDeg (A : WeightedList (ZMod p) L) (D : ℕ) (S : Finset (Fin A.len)) :
    Submodule (ZMod p) (truncFacePolyQuot p A S) :=
  Submodule.map (Ideal.Quotient.mkₐ (ZMod p) (truncFaceIdeal p A S)).toLinearMap
    (symPow (ZMod p) L D)

def truncFacePolyQuotRes (A : WeightedList (ZMod p) L) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    truncFacePolyQuot p A S →ₐ[ZMod p] truncFacePolyQuot p A T :=
  Ideal.Quotient.factorₐ (ZMod p) (truncFaceIdeal_mono p A hST)

lemma truncFacePolyQuotRes_mk (A : WeightedList (ZMod p) L) {S T : Finset (Fin A.len)}
    (hST : S ⊆ T) (y : SymmetricAlgebra (ZMod p) L) :
    truncFacePolyQuotRes p A hST (Ideal.Quotient.mk (truncFaceIdeal p A S) y) =
      Ideal.Quotient.mk (truncFaceIdeal p A T) y :=
  Ideal.Quotient.factor_mk (truncFaceIdeal_mono p A hST) y

def truncFacePolyDegRes (A : WeightedList (ZMod p) L) (D : ℕ)
    {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    truncFacePolyDeg p A D S →ₗ[ZMod p] truncFacePolyDeg p A D T :=
  (truncFacePolyQuotRes p A hST).toLinearMap.restrict
    (p := truncFacePolyDeg p A D S) (q := truncFacePolyDeg p A D T)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, truncFacePolyQuotRes_mk p A hST x⟩)

lemma truncFacePolyDegRes_id (A : WeightedList (ZMod p) L) (D : ℕ) (S : Finset (Fin A.len))
    (x : truncFacePolyDeg p A D S) :
    truncFacePolyDegRes p A D (Finset.Subset.refl S) x = x := by
  apply Subtype.ext
  rcases x with ⟨q, hq⟩
  rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
  exact truncFacePolyQuotRes_mk p A (Finset.Subset.refl S) y

lemma truncFacePolyDegRes_comp (A : WeightedList (ZMod p) L) (D : ℕ)
    {S T U : Finset (Fin A.len)} (h₁ : S ⊆ T) (h₂ : T ⊆ U) (x : truncFacePolyDeg p A D S) :
    truncFacePolyDegRes p A D h₂ (truncFacePolyDegRes p A D h₁ x) =
      truncFacePolyDegRes p A D (Finset.Subset.trans h₁ h₂) x := by
  apply Subtype.ext
  rcases x with ⟨q, hq⟩
  rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
  change truncFacePolyQuotRes p A h₂ (truncFacePolyQuotRes p A h₁ (Ideal.Quotient.mk _ y)) =
    truncFacePolyQuotRes p A (Finset.Subset.trans h₁ h₂) (Ideal.Quotient.mk _ y)
  rw [truncFacePolyQuotRes_mk, truncFacePolyQuotRes_mk, truncFacePolyQuotRes_mk]

/-- `FaceSystem` for `\overline{C}_D(A; L)`. -/
def truncFaceSystem (A : WeightedList (ZMod p) L) (D : ℕ) : FaceSystem (ZMod p) A.len where
  valid := IsFace A
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => ↥(truncFacePolyDeg p A D S)
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => truncFacePolyDegRes p A D hST
  res_id := truncFacePolyDegRes_id p A D
  res_comp := truncFacePolyDegRes_comp p A D

/-- The Frobenius-truncated complex `\overline{C}_D(A; L)`. -/
noncomputable def truncFaceComplex (A : WeightedList (ZMod p) L) (D : ℕ) : CochainComplex (ZMod p) :=
  (truncFaceSystem p A D).toCochainComplex

/-- Connection from Section 2.2 to Section 3.1:
A nonzero degree-`D` element `Q ∈ T(L)` divisible separately by each `(A.vec i)^(A.wt i)`
produces a nonzero `0`-cocycle, hence `H^0(\overline{C}_D(A; L)) ≠ 0`. -/
theorem hasNonzeroCohom_truncFaceComplex_zero
    (A : WeightedList (ZMod p) L) (D : ℕ)
    (Q : SymmetricAlgebra (ZMod p) L)
    (hQ_hom : Q ∈ symPow (ZMod p) L D)
    (hQ_ne : Ideal.Quotient.mk (frobIdeal p L) Q ≠ 0)
    (hQ_div : ∀ i : Fin A.len,
      Ideal.Quotient.mk (frobIdeal p L) Q ∈ Ideal.span { (truncMk p (A.vec i)) ^ (A.wt i) }) :
    HasNonzeroCohom (truncFaceComplex p A D) 0 := by
  classical
  let z : (truncFaceComplex p A D).obj 0 := fun S =>
    ⟨Ideal.Quotient.mk (truncFaceIdeal p A S.1) Q, ⟨Q, hQ_hom, rfl⟩⟩
  refine ⟨z, ?_, ?_⟩
  · funext T
    rcases Finset.card_eq_one.mp T.2.1 with ⟨i, hiT⟩
    dsimp only [truncFaceComplex, FaceSystem.toCochainComplex, FaceSystem.diff, truncFaceSystem,
      LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : a.1 = i := by
      have hmem : a.1 ∈ ({i} : Finset (Fin A.len)) := hiT ▸ a.2
      exact Finset.mem_singleton.mp hmem
    split_ifs with h
    · apply Subtype.ext
      change faceSign (ZMod p) T.1 a.1 •
          truncFacePolyQuotRes p A (Finset.erase_subset a.1 T.1)
            (Ideal.Quotient.mk (truncFaceIdeal p A (T.1.erase a.1)) Q) = 0
      rw [truncFacePolyQuotRes_mk]
      have hmem : Q ∈ truncFaceIdeal p A T.1 := by
        rcases Ideal.mem_span_singleton.mp (hQ_div i) with ⟨q, hq⟩
        rcases Ideal.Quotient.mk_surjective q with ⟨q_sym, rfl⟩
        have hdiff : Q - (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ (A.wt i) * q_sym ∈
            frobIdeal p L := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow]
          change Ideal.Quotient.mk (frobIdeal p L) Q -
            (truncMk p (A.vec i)) ^ (A.wt i) * Ideal.Quotient.mk (frobIdeal p L) q_sym = 0
          rw [hq, sub_self]
        have hgen : (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ (A.wt i) * q_sym ∈
            faceIdeal A T.1 := by
          refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, ?_, rfl⟩)
          rw [hiT]; exact Finset.mem_singleton_self i
        have hsum : Q = (Q - (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ (A.wt i) * q_sym) +
            (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ (A.wt i) * q_sym := by ring
        rw [hsum]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff) (Ideal.mem_sup_right hgen)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, smul_zero]
    · rfl
  · intro hz0
    change z = 0 at hz0
    have h0 := congr_fun hz0 ⟨∅, Finset.card_empty, isFace_empty A⟩
    have hval : Ideal.Quotient.mk (truncFaceIdeal p A ∅) Q = 0 := congrArg Subtype.val h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at hval
    have hid : truncFaceIdeal p A ∅ = frobIdeal p L := by
      simp [truncFaceIdeal, faceIdeal_empty]
    rw [hid] at hval
    exact hQ_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hval)

end TruncFaceComplex

end AJTF7

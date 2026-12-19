module

public import AJTF7Lean.FaceComplex
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.CharP.Frobenius

@[expose] public section

namespace AJTF7

open Module Set Set.powersetCard
open scoped TensorProduct

universe uK u v w

/-! ## Section 1: Alternating-Map Cyclic Shift and Frobenius Map -/

section AlternatingHelpers

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Move position `a` to position `b` (shifting `(a, b]` down by 1) inside `Fin k`. -/
def moveDown {k : ℕ} (a b : Fin k) : Fin k → Fin k := fun x =>
  if x.1 < a.1 then x
  else if x.1 = a.1 then b
  else if x.1 ≤ b.1 then ⟨x.1 - 1, by omega⟩
  else x

lemma moveDown_self {k : ℕ} (a : Fin k) : moveDown a a = id := by
  funext x
  unfold moveDown
  split_ifs with h1 h2 h3
  · rfl
  · exact Fin.ext h2.symm
  · omega
  · rfl

lemma moveDown_succ_eq {k : ℕ} (a b' b : Fin k) (hab' : a.1 ≤ b'.1) (hb : b.1 = b'.1 + 1) :
    moveDown a b = Equiv.swap b' b ∘ moveDown a b' := by
  funext x
  simp only [Function.comp_apply]
  unfold moveDown
  by_cases h1 : x.1 < a.1
  · simp only [h1, ↓reduceIte]
    have hne1 : x ≠ b' := fun h => by subst h; omega
    have hne2 : x ≠ b := fun h => by subst h; omega
    exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
  · by_cases h2 : x.1 = a.1
    · simp only [h2, lt_irrefl, ↓reduceIte, Equiv.swap_apply_left]
    · by_cases h3 : x.1 ≤ b'.1
      · have h3b : x.1 ≤ b.1 := by omega
        simp only [h1, h2, h3, h3b, ↓reduceIte]
        have hne1 : (⟨x.1 - 1, by omega⟩ : Fin k) ≠ b' := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨x.1 - 1, by omega⟩ : Fin k) ≠ b := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
      · by_cases h4 : x.1 = b.1
        · have h4le : x.1 ≤ b.1 := by omega
          simp only [h1, h2, h3, h4le, ↓reduceIte]
          have hxb : x = b := Fin.ext h4
          rw [hxb, Equiv.swap_apply_right]
          exact Fin.ext (by dsimp; omega)
        · have h4gt : ¬ x.1 ≤ b.1 := by omega
          simp only [h1, h2, h3, h4gt, ↓reduceIte]
          have hne1 : x ≠ b' := fun h => by subst h; omega
          have hne2 : x ≠ b := fun h => by subst h; omega
          exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm

lemma alternatingMap_comp_moveDown {k : ℕ} (f : M [⋀^Fin k]→ₗ[R] N)
    (v : Fin k → M) (a b : Fin k) (hab : a ≤ b) :
    f (v ∘ moveDown a b) = (-1 : R) ^ (b.1 - a.1) • f v := by
  suffices h : ∀ (d : ℕ) (a b : Fin k), a.1 ≤ b.1 → b.1 - a.1 = d → ∀ v : Fin k → M,
      f (v ∘ moveDown a b) = (-1 : R) ^ d • f v by
    exact h (b.1 - a.1) a b hab rfl v
  intro d
  induction d with
  | zero =>
    intro a b hab hd v
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [moveDown_self, Function.comp_id, pow_zero, one_smul]
  | succ d ih =>
    intro a b hab hd v
    let b' : Fin k := ⟨b.1 - 1, by omega⟩
    have hab' : a.1 ≤ b'.1 := by dsimp [b']; omega
    have hb : b.1 = b'.1 + 1 := by dsimp [b']; omega
    have hne : b' ≠ b := by intro h; have := congrArg Fin.val h; dsimp [b'] at this; omega
    rw [moveDown_succ_eq a b' b hab' hb, ← Function.comp_assoc,
      ih a b' hab' (by dsimp [b']; omega) (v ∘ Equiv.swap b' b)]
    have hswap : f (v ∘ Equiv.swap b' b) = - f v := by
      have := f.map_swap v hne
      simpa [Function.comp_def] using this
    rw [hswap, smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- Key cancellation for the Koszul alternating map:
if `i < j` and `w i = w j`, then `(-1)^i • f (w ∘ i.succAbove) + (-1)^j • f (w ∘ j.succAbove) = 0`. -/
lemma alternatingMap_succAbove_cancel {k : ℕ} (f : M [⋀^Fin k]→ₗ[R] N)
    (w : Fin (k + 1) → M) {i j : Fin (k + 1)} (hij : i < j) (hw : w i = w j) :
    (-1 : R) ^ (i : ℕ) • f (w ∘ i.succAbove) +
      (-1 : R) ^ (j : ℕ) • f (w ∘ j.succAbove) = 0 := by
  let a : Fin k := ⟨i.1, by omega⟩
  let b : Fin k := ⟨j.1 - 1, by omega⟩
  have hab : a ≤ b := by change a.1 ≤ b.1; dsimp [a, b]; omega
  have hcomp : w ∘ j.succAbove = (w ∘ i.succAbove) ∘ moveDown a b := by
    funext x
    simp only [Function.comp_apply]
    unfold moveDown
    by_cases h1 : x.1 < a.1
    · simp only [h1, ↓reduceIte]
      have hx_lt_j : x.castSucc < j := by change x.1 < j.1; dsimp [a] at h1; omega
      have hx_lt_i : x.castSucc < i := by change x.1 < i.1; dsimp [a] at h1; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ hx_lt_j, Fin.succAbove_of_castSucc_lt _ _ hx_lt_i]
    · by_cases h2 : x.1 = a.1
      · simp only [h2, lt_irrefl, ↓reduceIte]
        have hx_lt_j : x.castSucc < j := by change x.1 < j.1; dsimp [a] at h2; omega
        have hb_ge_i : i ≤ b.castSucc := by change i.1 ≤ b.1; dsimp [b]; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hx_lt_j, Fin.succAbove_of_le_castSucc _ _ hb_ge_i]
        have hxi : x.castSucc = i := Fin.ext (by dsimp [a] at h2; exact h2)
        have hbj : b.succ = j := Fin.ext (by dsimp [b]; omega)
        rw [hxi, hbj, hw]
      · by_cases h3 : x.1 ≤ b.1
        · simp only [h1, h2, h3, ↓reduceIte]
          have hx_lt_j : x.castSucc < j := by change x.1 < j.1; dsimp [b] at h3; omega
          have hxm_ge_i : i ≤ (⟨x.1 - 1, by omega⟩ : Fin k).castSucc := by
            change i.1 ≤ x.1 - 1; dsimp [a] at h1 h2; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hx_lt_j, Fin.succAbove_of_le_castSucc _ _ hxm_ge_i]
          congr 1
          exact Fin.ext (by dsimp [a] at h1 h2 ⊢; omega)
        · simp only [h1, h2, h3, ↓reduceIte]
          have hx_ge_j : j ≤ x.castSucc := by change j.1 ≤ x.1; dsimp [b] at h3; omega
          have hx_ge_i : i ≤ x.castSucc := le_trans (le_of_lt hij) hx_ge_j
          rw [Fin.succAbove_of_le_castSucc _ _ hx_ge_j, Fin.succAbove_of_le_castSucc _ _ hx_ge_i]
  rw [hcomp, alternatingMap_comp_moveDown f (w ∘ i.succAbove) a b hab, smul_smul,
    ← pow_add, ← add_smul]
  have hexp : (j : ℕ) + (b.1 - a.1) = (i : ℕ) + 2 * (j.1 - i.1 - 1) + 1 := by
    dsimp [a, b]; omega
  rw [hexp, pow_succ, pow_add, pow_mul]
  norm_num

end AlternatingHelpers

/-! ## Section 2: Frobenius Map and Koszul Differential on `faceComplex` -/

section KoszulDiff

variable (p : ℕ) [Fact p.Prime] {L : Type u} [AddCommGroup L] [Module (ZMod p) L]

def frobQuotMapRaw (A : WeightedList (ZMod p) L) (S : Finset (Fin A.len)) :
    L →ₗ[ZMod p] facePolyDeg A p S where
  toFun := fun w =>
    ⟨(Ideal.Quotient.mkₐ (ZMod p) (faceIdeal A S)).toLinearMap
        ((SymmetricAlgebra.ι (ZMod p) L w) ^ p),
      Submodule.mem_map_of_mem (by
        simpa using pow_mem_symPow (ZMod p) L (ι_mem_symPow_one (ZMod p) L w) p)⟩
  map_add' := fun u v => by
    apply Subtype.ext
    change Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L (u + v)) ^ p) =
      Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L u) ^ p) +
      Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L v) ^ p)
    have : CharP (SymmetricAlgebra (ZMod p) L) p :=
      charP_of_injective_algebraMap (SymmetricAlgebra.algebraMap_leftInverse L).injective p
    rw [map_add, add_pow_char, map_add]
  map_smul' := fun c w => by
    apply Subtype.ext
    change Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L (c • w)) ^ p) =
      c • Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L w) ^ p)
    rw [map_smul, smul_pow]
    have hcp : c ^ p = c := by simp
    rw [hcp]
    rfl

/-- The `ZMod p`-linear Frobenius map `L ⧸ W_S →ₗ[ZMod p] (R_S)_p`, `w̄ ↦ w^p`. -/
def frobQuotMap (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (S : Finset (Fin A.len)) :
    (L ⧸ faceSpan A S) →ₗ[ZMod p] facePolyDeg A p S :=
  Submodule.liftQ (faceSpan A S) (frobQuotMapRaw p A S)
    (by
      rw [faceSpan, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      change A.vec i ∈ LinearMap.ker (frobQuotMapRaw p A S)
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hwt i)
      have hpow : (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ p =
          (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ (A.wt i) *
          (SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ k := by
        rw [← pow_add, ← hk]
      rw [hpow]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩))

@[simp]
lemma frobQuotMap_mk (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (S : Finset (Fin A.len)) (w : L) :
    (frobQuotMap p A hwt S (Submodule.Quotient.mk w)).1 =
      Ideal.Quotient.mk (faceIdeal A S) ((SymmetricAlgebra.ι (ZMod p) L w) ^ p) :=
  congrFun (Ideal.Quotient.mkₐ_eq_mk (ZMod p) (faceIdeal A S)) _

lemma frobQuotMap_natural (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    {S T : Finset (Fin A.len)} (hST : S ⊆ T) (q : L ⧸ faceSpan A S) :
    facePolyDegRes A p hST (frobQuotMap p A hwt S q) =
      frobQuotMap p A hwt T (Submodule.factor (faceSpan_mono A hST) q) := by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
  apply Subtype.ext
  exact facePolyQuotRes_mk A hST _

/-- Multiplication map `(R_S)_d ⊗ (R_S)_p →ₗ[ZMod p] (R_S)_{d + p}`. -/
noncomputable def facePolyMul (A : WeightedList (ZMod p) L) (d : ℕ) (S : Finset (Fin A.len)) :
    facePolyDeg A d S ⊗[ZMod p] facePolyDeg A p S →ₗ[ZMod p] facePolyDeg A (d + p) S :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            ⟨a.1 * b.1, by
              rcases a.2 with ⟨x, hx, hxa⟩
              rcases b.2 with ⟨y, hy, hyb⟩
              refine ⟨x * y, mul_mem_symPow (ZMod p) L hx hy, ?_⟩
              rw [← hxa, ← hyb]
              rfl⟩
          map_add' := fun b₁ b₂ => Subtype.ext (mul_add a.1 b₁.1 b₂.1)
          map_smul' := fun c b => Subtype.ext (mul_smul_comm c a.1 b.1) }
      map_add' := fun a₁ a₂ => by ext b; exact add_mul a₁.1 a₂.1 b.1
      map_smul' := fun c a => by ext b; exact smul_mul_assoc c a.1 b.1 }

lemma facePolyMul_natural (A : WeightedList (ZMod p) L) (d : ℕ)
    {S T : Finset (Fin A.len)} (hST : S ⊆ T)
    (a : facePolyDeg A d S) (b : facePolyDeg A p S) :
    facePolyDegRes A (d + p) hST (facePolyMul p A d S (a ⊗ₜ[ZMod p] b)) =
      facePolyMul p A d T (facePolyDegRes A d hST a ⊗ₜ[ZMod p] facePolyDegRes A p hST b) := by
  apply Subtype.ext
  change facePolyQuotRes A hST (a.1 * b.1) = facePolyQuotRes A hST a.1 * facePolyQuotRes A hST b.1
  exact map_mul (facePolyQuotRes A hST) a.1 b.1

set_option maxHeartbeats 600000 in
/-- The alternating map `⋀^{k+1} (L/W_S) → (R_S)_p ⊗ ⋀^k (L/W_S)` defining the Koszul step. -/
noncomputable def koszulAlt (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (k : ℕ) (S : Finset (Fin A.len)) :
    (L ⧸ faceSpan A S) [⋀^Fin (k + 1)]→ₗ[ZMod p]
      (facePolyDeg A p S ⊗[ZMod p] faceExt A k S) :=
  AlternatingMap.mk
    { toFun := fun w =>
        ∑ t : Fin (k + 1), (-1 : ZMod p) ^ (t : ℕ) •
          (frobQuotMap p A hwt S (w t) ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove))
      map_update_add' := fun w i x y => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hti : t = i
        · subst hti
          have hcomp1 : Function.update w t (x + y) ∘ t.succAbove = w ∘ t.succAbove := by
            funext u; simp [Fin.succAbove_ne]
          have hcomp2 : Function.update w t x ∘ t.succAbove = w ∘ t.succAbove := by
            funext u; simp [Fin.succAbove_ne]
          have hcomp3 : Function.update w t y ∘ t.succAbove = w ∘ t.succAbove := by
            funext u; simp [Fin.succAbove_ne]
          rw [hcomp1, hcomp2, hcomp3, Function.update_self, Function.update_self,
            Function.update_self, map_add, TensorProduct.add_tmul, smul_add]
        · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (Ne.symm hti)
          have hw_t : Function.update w i (x + y) t = w t := Function.update_of_ne hti _ _
          have hw_tx : Function.update w i x t = w t := Function.update_of_ne hti _ _
          have hw_ty : Function.update w i y t = w t := Function.update_of_ne hti _ _
          have hup : ∀ z : L ⧸ faceSpan A S,
              Function.update w i z ∘ t.succAbove = Function.update (w ∘ t.succAbove) u z := by
            intro z; funext v
            simp only [Function.comp_apply, Function.update]
            by_cases hv : v = u
            · subst hv; simp [hu]
            · have hne : t.succAbove v ≠ i := by rw [← hu]; exact (Fin.succAbove_right_injective).ne hv
              simp [hv, hne]
          rw [hw_t, hw_tx, hw_ty, hup, hup, hup, AlternatingMap.map_update_add,
            TensorProduct.tmul_add, smul_add]
      map_update_smul' := fun w i c x => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hti : t = i
        · subst hti
          have hcomp1 : Function.update w t (c • x) ∘ t.succAbove = w ∘ t.succAbove := by
            funext u; simp [Fin.succAbove_ne]
          have hcomp2 : Function.update w t x ∘ t.succAbove = w ∘ t.succAbove := by
            funext u; simp [Fin.succAbove_ne]
          rw [hcomp1, hcomp2, Function.update_self, Function.update_self,
            map_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm, ← smul_smul]
        · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (Ne.symm hti)
          have hw_tc : Function.update w i (c • x) t = w t := Function.update_of_ne hti _ _
          have hw_tx : Function.update w i x t = w t := Function.update_of_ne hti _ _
          have hup : ∀ z : L ⧸ faceSpan A S,
              Function.update w i z ∘ t.succAbove = Function.update (w ∘ t.succAbove) u z := by
            intro z; funext v
            simp only [Function.comp_apply, Function.update]
            by_cases hv : v = u
            · subst hv; simp [hu]
            · have hne : t.succAbove v ≠ i := by rw [← hu]; exact (Fin.succAbove_right_injective).ne hv
              simp [hv, hne]
          rw [hw_tc, hw_tx, hup (c • x), hup x, AlternatingMap.map_update_smul,
            TensorProduct.tmul_smul, smul_smul, mul_comm, ← smul_smul] }
    (by
      intro w i j hw hij
      have hcase : ∀ {a b : Fin (k + 1)}, a < b → w a = w b →
          ∑ t : Fin (k + 1), (-1 : ZMod p) ^ (t : ℕ) •
            (frobQuotMap p A hwt S (w t) ⊗ₜ[ZMod p]
              exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove)) = 0 := by
        intro a b hab hwab
        have hne : a ≠ b := ne_of_lt hab
        have hzero_other : ∀ t : Fin (k + 1), t ≠ a → t ≠ b →
            frobQuotMap p A hwt S (w t) ⊗ₜ[ZMod p]
              exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove) = 0 := by
          intro t hta htb
          obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hta.symm
          obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq htb.symm
          have hne' : a' ≠ b' := fun h => hne (by rw [← ha', ← hb', h])
          have heq' : (w ∘ t.succAbove) a' = (w ∘ t.succAbove) b' := by
            simp [Function.comp_apply, ha', hb', hwab]
          rw [(exteriorPower.ιMulti (ZMod p) k).map_eq_zero_of_eq _ heq' hne', TensorProduct.tmul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ (Finset.univ : Finset (Fin (k + 1))).erase a :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have hrest : ∑ t ∈ ((Finset.univ : Finset (Fin (k + 1))).erase a).erase b,
            (-1 : ZMod p) ^ (t : ℕ) •
              (frobQuotMap p A hwt S (w t) ⊗ₜ[ZMod p]
                exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove)) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have htb : t ≠ b := Finset.ne_of_mem_erase ht
          have hta : t ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
          rw [hzero_other t hta htb, smul_zero]
        rw [hrest, add_zero, hwab]
        rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]
        rw [alternatingMap_succAbove_cancel (exteriorPower.ιMulti (ZMod p) k) w hab hwab,
          TensorProduct.tmul_zero]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hcase hlt hw
      · exact hcase hgt hw.symm)

/-- Koszul differential on a single face `S`:
`(R_S)_d ⊗ ⋀^{k+1}(L/W_S) →ₗ[ZMod p] (R_S)_{d+p} ⊗ ⋀^k(L/W_S)`. -/
noncomputable def koszulDiff (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (d k : ℕ) (S : Finset (Fin A.len)) :
    faceTerm A d (k + 1) S →ₗ[ZMod p] faceTerm A (d + p) k S :=
  let step : faceExt A (k + 1) S →ₗ[ZMod p] (facePolyDeg A p S ⊗[ZMod p] faceExt A k S) :=
    exteriorPower.alternatingMapLinearEquiv (R := ZMod p) (M := L ⧸ faceSpan A S)
      (N := facePolyDeg A p S ⊗[ZMod p] faceExt A k S) (n := k + 1) (koszulAlt p A hwt k S)
  (TensorProduct.map (facePolyMul p A d S) LinearMap.id) ∘ₗ
    (TensorProduct.assoc (ZMod p) (facePolyDeg A d S) (facePolyDeg A p S) (faceExt A k S)).symm.toLinearMap ∘ₗ
    step.lTensor (facePolyDeg A d S)

lemma koszulDiff_tmul_ιMulti (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (d k : ℕ) (S : Finset (Fin A.len))
    (r : facePolyDeg A d S) (w : Fin (k + 1) → L ⧸ faceSpan A S) :
    koszulDiff p A hwt d k S (r ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) (k + 1) w) =
      ∑ t : Fin (k + 1), (-1 : ZMod p) ^ (t : ℕ) •
        (facePolyMul p A d S (r ⊗ₜ[ZMod p] frobQuotMap p A hwt S (w t)) ⊗ₜ[ZMod p]
          exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove)) := by
  unfold koszulDiff
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
  have hstep :
      (exteriorPower.alternatingMapLinearEquiv (R := ZMod p) (M := L ⧸ faceSpan A S)
        (N := facePolyDeg A p S ⊗[ZMod p] faceExt A k S) (n := k + 1)
          (koszulAlt p A hwt k S)) (exteriorPower.ιMulti (ZMod p) (k + 1) w) =
      koszulAlt p A hwt k S w :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  rw [hstep]
  change (TensorProduct.map (facePolyMul p A d S) LinearMap.id)
      ((TensorProduct.assoc (ZMod p) (facePolyDeg A d S) (facePolyDeg A p S) (faceExt A k S)).symm.toLinearMap
        (r ⊗ₜ[ZMod p] ∑ t : Fin (k + 1), (-1 : ZMod p) ^ (t : ℕ) •
          (frobQuotMap p A hwt S (w t) ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove)))) = _
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [TensorProduct.tmul_smul, map_smul, map_smul]
  rfl

lemma koszulDiff_natural (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (d k : ℕ) {S T : Finset (Fin A.len)} (hST : S ⊆ T) (x : faceTerm A d (k + 1) S) :
    faceTermRes A (d + p) k hST (koszulDiff p A hwt d k S x) =
      koszulDiff p A hwt d k T (faceTermRes A d (k + 1) hST x) := by
  have hlin : (faceTermRes A (d + p) k hST ∘ₗ koszulDiff p A hwt d k S) =
      (koszulDiff p A hwt d k T ∘ₗ faceTermRes A d (k + 1) hST) := by
    apply TensorProduct.ext'
    intro r e
    -- Reduce to e = ιMulti w using exteriorPower.linearMap_ext
    let f₁ : faceExt A (k + 1) S →ₗ[ZMod p] faceTerm A (d + p) k T :=
      (faceTermRes A (d + p) k hST ∘ₗ koszulDiff p A hwt d k S).comp
        (TensorProduct.mk (ZMod p) (facePolyDeg A d S) (faceExt A (k + 1) S) r)
    let f₂ : faceExt A (k + 1) S →ₗ[ZMod p] faceTerm A (d + p) k T :=
      (koszulDiff p A hwt d k T ∘ₗ faceTermRes A d (k + 1) hST).comp
        (TensorProduct.mk (ZMod p) (facePolyDeg A d S) (faceExt A (k + 1) S) r)
    change f₁ e = f₂ e
    have hEq : f₁ = f₂ := by
      apply (exteriorPower.alternatingMapLinearEquiv (R := ZMod p) (M := L ⧸ faceSpan A S)
        (N := faceTerm A (d + p) k T) (n := k + 1)).symm.injective
      ext w
      change faceTermRes A (d + p) k hST
          (koszulDiff p A hwt d k S (r ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) (k + 1) w)) =
        koszulDiff p A hwt d k T
          (faceTermRes A d (k + 1) hST (r ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) (k + 1) w))
      rw [koszulDiff_tmul_ιMulti]
      have hres_ext : faceExtRes A (k + 1) hST (exteriorPower.ιMulti (ZMod p) (k + 1) w) =
          exteriorPower.ιMulti (ZMod p) (k + 1) (Submodule.factor (faceSpan_mono A hST) ∘ w) :=
        exteriorPower.map_apply_ιMulti (Submodule.factor (faceSpan_mono A hST)) w
      change faceTermRes A (d + p) k hST _ =
        koszulDiff p A hwt d k T
          (facePolyDegRes A d hST r ⊗ₜ[ZMod p] faceExtRes A (k + 1) hST (exteriorPower.ιMulti (ZMod p) (k + 1) w))
      rw [hres_ext, koszulDiff_tmul_ιMulti, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul]
      congr 1
      change facePolyDegRes A (d + p) hST (facePolyMul p A d S (r ⊗ₜ[ZMod p] frobQuotMap p A hwt S (w t))) ⊗ₜ[ZMod p]
          faceExtRes A k hST (exteriorPower.ιMulti (ZMod p) k (w ∘ t.succAbove)) = _
      rw [facePolyMul_natural, frobQuotMap_natural]
      unfold faceExtRes
      rw [exteriorPower.map_apply_ιMulti]
      rfl
    exact LinearMap.congr_fun hEq e
  exact LinearMap.congr_fun hlin x

/-- `∂ ∘ ∂ = 0` on every face `S`. -/
lemma koszulDiff_comp_koszulDiff (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (d k : ℕ) (S : Finset (Fin A.len)) (x : faceTerm A d (k + 2) S) :
    koszulDiff p A hwt (d + p) k S (koszulDiff p A hwt d (k + 1) S x) = 0 := by
  have hlin : koszulDiff p A hwt (d + p) k S ∘ₗ koszulDiff p A hwt d (k + 1) S = 0 := by
    apply TensorProduct.ext'
    intro r e
    let f : faceExt A (k + 2) S →ₗ[ZMod p] faceTerm A (d + p + p) k S :=
      (koszulDiff p A hwt (d + p) k S ∘ₗ koszulDiff p A hwt d (k + 1) S).comp
        (TensorProduct.mk (ZMod p) (facePolyDeg A d S) (faceExt A (k + 2) S) r)
    change f e = 0
    have hEq : f = 0 := by
      apply (exteriorPower.alternatingMapLinearEquiv (R := ZMod p) (M := L ⧸ faceSpan A S)
        (N := faceTerm A (d + p + p) k S) (n := k + 2)).symm.injective
      ext w
      change koszulDiff p A hwt (d + p) k S
        (koszulDiff p A hwt d (k + 1) S (r ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) (k + 2) w)) = 0
      rw [koszulDiff_tmul_ιMulti, map_sum]
      simp_rw [map_smul, koszulDiff_tmul_ιMulti, Finset.smul_sum, smul_smul]
      -- Split double sum into (t, u) with t.1 ≤ u.1 vs u.1 < t.1 using Fin.succAbove_succAbove!
      let g : Fin (k + 2) → Fin (k + 1) → faceTerm A (d + p + p) k S := fun t u =>
        ((-1 : ZMod p) ^ (t : ℕ) * (-1 : ZMod p) ^ (u : ℕ)) •
          (facePolyMul p A (d + p) S
            (facePolyMul p A d S (r ⊗ₜ[ZMod p] frobQuotMap p A hwt S (w t)) ⊗ₜ[ZMod p]
              frobQuotMap p A hwt S ((w ∘ t.succAbove) u)) ⊗ₜ[ZMod p]
            exteriorPower.ιMulti (ZMod p) k ((w ∘ t.succAbove) ∘ u.succAbove))
      change ∑ t : Fin (k + 2), ∑ u : Fin (k + 1), g t u = 0
      rw [← Fintype.sum_prod_type']
      -- Split Fin (k+2) × Fin (k+1) into {p | p.1.1 ≤ p.2.1} and {p | p.2.1 < p.1.1}
      let S₁ : Finset (Fin (k + 2) × Fin (k + 1)) := Finset.univ.filter (fun q => q.1.1 ≤ q.2.1)
      let S₂ : Finset (Fin (k + 2) × Fin (k + 1)) := Finset.univ.filter (fun q => q.2.1 < q.1.1)
      have hpart : (Finset.univ : Finset (Fin (k + 2) × Fin (k + 1))) = S₁ ∪ S₂ := by
        ext q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (true_iff _).mpr (le_or_gt q.1.1 q.2.1)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hbij' : ∑ q ∈ S₂, g q.1 q.2 =
          ∑ q ∈ S₁, (-1 : ZMod p) • g q.1 q.2 := by
        refine Finset.sum_bij (fun q hq =>
          (⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by
            have := (Finset.mem_filter.mp hq).2; have := q.1.2; omega⟩)) ?_ ?_ ?_ ?_
        · intro q hq
          have hlt := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro q₁ hq₁ q₂ hq₂ h
          have hlt₁ := (Finset.mem_filter.mp hq₁).2
          have hlt₂ := (Finset.mem_filter.mp hq₂).2
          have h1 := congrArg (fun z : Fin (k + 2) × Fin (k + 1) => z.1.1) h
          have h2 := congrArg (fun z : Fin (k + 2) × Fin (k + 1) => z.2.1) h
          dsimp at h1 h2
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext h1)
        · intro q hq
          have hle := (Finset.mem_filter.mp hq).2
          refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
          apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext rfl
        · intro q hq
          have hlt := (Finset.mem_filter.mp hq).2
          set t' : Fin (k + 2) := ⟨q.2.1, by omega⟩
          set u' : Fin (k + 1) := ⟨q.1.1 - 1, by have := q.1.2; omega⟩
          have htu' : t'.1 ≤ u'.1 := by dsimp [t', u']; omega
          have hq1_eq : q.1 = t'.succAbove u' := by
            have hle_cast : t' ≤ u'.castSucc := htu'
            rw [Fin.succAbove_of_le_castSucc _ _ hle_cast]
            exact Fin.ext (by dsimp [u']; omega)
          have hq2_eq : q.1.succAbove q.2 = t' := by
            have hlt_cast : q.2.castSucc < q.1 := hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt_cast]
            exact Fin.ext rfl
          have hcomp_eq : q.1.succAbove ∘ q.2.succAbove = t'.succAbove ∘ u'.succAbove := by
            funext v
            simp only [Function.comp_apply]
            by_cases hv1 : v.1 < t'.1
            · have hv_lt_q2 : v.castSucc < q.2 := hv1
              have hv_lt_u' : v.castSucc < u' := lt_of_lt_of_le hv1 htu'
              rw [Fin.succAbove_of_castSucc_lt _ _ hv_lt_q2,
                Fin.succAbove_of_castSucc_lt _ _ hv_lt_u']
              have hv_lt_q1 : v.castSucc.castSucc < q.1 := lt_trans hv1 hlt
              have hv_lt_t' : v.castSucc.castSucc < t' := hv1
              rw [Fin.succAbove_of_castSucc_lt _ _ hv_lt_q1,
                Fin.succAbove_of_castSucc_lt _ _ hv_lt_t']
            · by_cases hv2 : v.1 < u'.1
              · have hq2_le : q.2 ≤ v.castSucc := by change q.2.1 ≤ v.1; dsimp [t'] at hv1; omega
                have hv_lt_u' : v.castSucc < u' := hv2
                rw [Fin.succAbove_of_le_castSucc _ _ hq2_le,
                  Fin.succAbove_of_castSucc_lt _ _ hv_lt_u']
                have hv1_lt_q1 : v.succ.castSucc < q.1 := by
                  change v.1 + 1 < q.1.1; dsimp [u'] at hv2; omega
                have ht'_le : t' ≤ v.castSucc.castSucc := by
                  change t'.1 ≤ v.1; omega
                rw [Fin.succAbove_of_castSucc_lt _ _ hv1_lt_q1,
                  Fin.succAbove_of_le_castSucc _ _ ht'_le]
                exact Fin.ext rfl
              · have hq2_le : q.2 ≤ v.castSucc := by
                  change q.2.1 ≤ v.1; dsimp [t'] at hv1; omega
                have hu'_le : u' ≤ v.castSucc := by change u'.1 ≤ v.1; omega
                rw [Fin.succAbove_of_le_castSucc _ _ hq2_le,
                  Fin.succAbove_of_le_castSucc _ _ hu'_le]
                have hq1_le : q.1 ≤ v.succ.castSucc := by
                  change q.1.1 ≤ v.1 + 1; dsimp [u'] at hv2; omega
                have ht'_le : t' ≤ v.succ.castSucc := by
                  change t'.1 ≤ v.1 + 1; dsimp [t'] at hv1; omega
                rw [Fin.succAbove_of_le_castSucc _ _ hq1_le,
                  Fin.succAbove_of_le_castSucc _ _ ht'_le]
          dsimp only [g]
          rw [smul_smul]
          have hsign : (-1 : ZMod p) ^ (q.1 : ℕ) * (-1 : ZMod p) ^ (q.2 : ℕ) =
              (-1 : ZMod p) * ((-1 : ZMod p) ^ (t' : ℕ) * (-1 : ZMod p) ^ (u' : ℕ)) := by
            rw [← pow_add, ← pow_add]
            have hexp : (q.1 : ℕ) + (q.2 : ℕ) = (t' : ℕ) + (u' : ℕ) + 1 := by
              dsimp [t', u']; omega
            rw [hexp, pow_succ]
            ring
          have hpoly :
              facePolyMul p A (d + p) S
                (facePolyMul p A d S (r ⊗ₜ[ZMod p] frobQuotMap p A hwt S (w q.1)) ⊗ₜ[ZMod p]
                  frobQuotMap p A hwt S ((w ∘ q.1.succAbove) q.2)) =
              facePolyMul p A (d + p) S
                (facePolyMul p A d S (r ⊗ₜ[ZMod p] frobQuotMap p A hwt S (w t')) ⊗ₜ[ZMod p]
                  frobQuotMap p A hwt S ((w ∘ t'.succAbove) u')) := by
            apply Subtype.ext
            simp only [Function.comp_apply]
            rw [hq2_eq, hq1_eq]
            change r.1 * (frobQuotMap p A hwt S (w (t'.succAbove u'))).1 * (frobQuotMap p A hwt S (w t')).1 =
              r.1 * (frobQuotMap p A hwt S (w t')).1 * (frobQuotMap p A hwt S (w (t'.succAbove u'))).1
            ring
          have hext : (w ∘ q.1.succAbove) ∘ q.2.succAbove = (w ∘ t'.succAbove) ∘ u'.succAbove := by
            rw [Function.comp_assoc, Function.comp_assoc, hcomp_eq]
          rw [hsign, hpoly, hext]
      rw [hbij', ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ => ?_
      have h1 : g q.1 q.2 = (1 : ZMod p) • g q.1 q.2 := (one_smul _ _).symm
      conv_lhs => arg 1; rw [h1]
      rw [← add_smul]
      norm_num
    exact LinearMap.congr_fun hEq e
  exact LinearMap.congr_fun hlin x

/-- Canonical projection `facePolyDeg A D S →ₗ[ZMod p] truncFacePolyDeg p A D S`. -/
def facePolyDegToTrunc (A : WeightedList (ZMod p) L) (D : ℕ) (S : Finset (Fin A.len)) :
    facePolyDeg A D S →ₗ[ZMod p] truncFacePolyDeg p A D S where
  toFun r :=
    ⟨Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) r.1, by
      rcases r.2 with ⟨x, hx, hxr⟩
      refine ⟨x, hx, ?_⟩
      have hxr' : Ideal.Quotient.mk (faceIdeal A S) x = r.1 := hxr
      rw [← hxr']
      exact Ideal.Quotient.factor_mk (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) x⟩
  map_add' r₁ r₂ := Subtype.ext (map_add (Ideal.Quotient.factor _) r₁.1 r₂.1)
  map_smul' c r := by
    apply Subtype.ext
    rcases Ideal.Quotient.mk_surjective r.1 with ⟨x, hx⟩
    change Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) (c • r.1) =
      c • Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) r.1
    rw [← hx]
    change Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S)
        (Ideal.Quotient.mk (faceIdeal A S) (c • x)) =
      c • Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S)
        (Ideal.Quotient.mk (faceIdeal A S) x)
    rw [Ideal.Quotient.factor_mk (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) (c • x),
      Ideal.Quotient.factor_mk (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) x]
    rfl

/-- Augmentation map `faceTerm A D 0 S →ₗ[ZMod p] truncFacePolyDeg p A D S`. -/
noncomputable def koszulAug (A : WeightedList (ZMod p) L) (D : ℕ) (S : Finset (Fin A.len)) :
    faceTerm A D 0 S →ₗ[ZMod p] truncFacePolyDeg p A D S :=
  facePolyDegToTrunc p A D S ∘ₗ (TensorProduct.rid (ZMod p) (facePolyDeg A D S)).toLinearMap ∘ₗ
    (exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S)).toLinearMap.lTensor (facePolyDeg A D S)

lemma koszulAug_tmul (A : WeightedList (ZMod p) L) (D : ℕ) (S : Finset (Fin A.len))
    (r : facePolyDeg A D S) (e : faceExt A 0 S) :
    (koszulAug p A D S (r ⊗ₜ[ZMod p] e)).1 =
      Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S)
        (exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S) e • r.1) := by
  simp only [koszulAug, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

lemma koszulAug_natural (A : WeightedList (ZMod p) L) (D : ℕ)
    {S T : Finset (Fin A.len)} (hST : S ⊆ T) (x : faceTerm A D 0 S) :
    truncFacePolyDegRes p A D hST (koszulAug p A D S x) =
      koszulAug p A D T (faceTermRes A D 0 hST x) := by
  have hlin : (truncFacePolyDegRes p A D hST).comp (koszulAug p A D S) =
      (koszulAug p A D T).comp (faceTermRes A D 0 hST) := by
    apply TensorProduct.ext'
    intro r e
    simp only [LinearMap.comp_apply, faceTermRes, TensorProduct.map_tmul]
    have hnat := exteriorPower.zeroEquiv_naturality (R := ZMod p)
      (Submodule.factor (faceSpan_mono A hST))
    have he : exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A T) (faceExtRes A 0 hST e) =
        exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S) e :=
      LinearMap.congr_fun hnat e
    rcases r with ⟨q, hq⟩
    rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
    apply Subtype.ext
    change truncFacePolyQuotRes p A hST
        (koszulAug p A D S (⟨Ideal.Quotient.mk (faceIdeal A S) y, hq⟩ ⊗ₜ[ZMod p] e)).1 =
      (koszulAug p A D T
        (facePolyDegRes A D hST ⟨Ideal.Quotient.mk (faceIdeal A S) y, hq⟩ ⊗ₜ[ZMod p]
          faceExtRes A 0 hST e)).1
    rw [koszulAug_tmul, koszulAug_tmul, he]
    set c := exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S) e
    have hres_y : (facePolyDegRes A D hST ⟨Ideal.Quotient.mk (faceIdeal A S) y, hq⟩).1 =
        Ideal.Quotient.mk (faceIdeal A T) y := facePolyQuotRes_mk A hST y
    rw [hres_y]
    have hlhs : Ideal.Quotient.factor (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S)
        (c • Ideal.Quotient.mk (faceIdeal A S) y) =
        Ideal.Quotient.mk (truncFaceIdeal p A S) (c • y) :=
      Ideal.Quotient.factor_mk (le_sup_right : faceIdeal A S ≤ truncFaceIdeal p A S) (c • y)
    have hrhs : Ideal.Quotient.factor (le_sup_right : faceIdeal A T ≤ truncFaceIdeal p A T)
        (c • Ideal.Quotient.mk (faceIdeal A T) y) =
        Ideal.Quotient.mk (truncFaceIdeal p A T) (c • y) :=
      Ideal.Quotient.factor_mk (le_sup_right : faceIdeal A T ≤ truncFaceIdeal p A T) (c • y)
    rw [hlhs, hrhs, truncFacePolyQuotRes_mk]
  exact LinearMap.congr_fun hlin x

lemma koszulAug_comp_koszulDiff (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (d : ℕ) (S : Finset (Fin A.len)) (x : faceTerm A d 1 S) :
    koszulAug p A (d + p) S (koszulDiff p A hwt d 0 S x) = 0 := by
  have hlin : koszulAug p A (d + p) S ∘ₗ koszulDiff p A hwt d 0 S = 0 := by
    apply TensorProduct.ext'
    intro r e
    let f : faceExt A 1 S →ₗ[ZMod p] truncFacePolyDeg p A (d + p) S :=
      (koszulAug p A (d + p) S ∘ₗ koszulDiff p A hwt d 0 S).comp
        (TensorProduct.mk (ZMod p) (facePolyDeg A d S) (faceExt A 1 S) r)
    change f e = 0
    have hEq : f = 0 := by
      apply (exteriorPower.alternatingMapLinearEquiv (R := ZMod p) (M := L ⧸ faceSpan A S)
        (N := truncFacePolyDeg p A (d + p) S) (n := 1)).symm.injective
      ext w
      change (koszulAug p A (d + p) S
        (koszulDiff p A hwt d 0 S (r ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) 1 w))).1 = 0
      rw [koszulDiff_tmul_ιMulti, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul]
      rcases Submodule.Quotient.mk_surjective _ (w 0) with ⟨v, hv⟩
      rcases r with ⟨q, hq⟩
      rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
      have hzero : exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S)
          (exteriorPower.ιMulti (ZMod p) 0 (w ∘ (0 : Fin 1).succAbove)) = 1 :=
        exteriorPower.zeroEquiv_ιMulti _
      rw [koszulAug_tmul, hzero, one_smul, ← hv]
      have hmul_val : (facePolyMul p A d S
          (⟨Ideal.Quotient.mk (faceIdeal A S) y, hq⟩ ⊗ₜ[ZMod p]
            frobQuotMap p A hwt S (Submodule.Quotient.mk v))).1 =
          Ideal.Quotient.mk (faceIdeal A S) (y * (SymmetricAlgebra.ι (ZMod p) L v) ^ p) := by
        change Ideal.Quotient.mk (faceIdeal A S) y *
          (frobQuotMap p A hwt S (Submodule.Quotient.mk v)).1 = _
        rw [frobQuotMap_mk, map_mul]
      rw [hmul_val, Ideal.Quotient.factor_mk]
      have hmem : y * (SymmetricAlgebra.ι (ZMod p) L v) ^ p ∈ truncFaceIdeal p A S :=
        Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.subset_span ⟨v, rfl⟩))
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact LinearMap.congr_fun hEq e
  exact LinearMap.congr_fun hlin x

end KoszulDiff

/-! ## Section 3: Face-by-Face Exactness via Explicit Contracting Homotopy `h` -/

section FaceExactness

variable (p : ℕ) [Fact p.Prime] {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
  [Module.Finite (ZMod p) L]

/-- Helper for `orderEmbOfFin` when inserting a strict minimum `j₀`. -/
lemma orderEmbOfFin_insert_min {t k : ℕ} {I : Finset (Fin t)} {j₀ : Fin t}
    (hmin : ∀ j ∈ I, j₀ < j) (hI : I.card = k) :
    have hnot : j₀ ∉ I := fun h => lt_irrefl j₀ (hmin j₀ h)
    have hcard : (insert j₀ I).card = k + 1 := by rw [Finset.card_insert_of_notMem hnot, hI]
    Finset.orderEmbOfFin (insert j₀ I) hcard =
      OrderEmbedding.ofStrictMono (Fin.cons j₀ (fun i => Finset.orderEmbOfFin I hI i)) (by
        intro a b hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => exact absurd hab (lt_irrefl _)
          | succ b' =>
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact hmin _ (Finset.orderEmbOfFin_mem I hI b')
        | succ a' =>
          induction b using Fin.cases with
          | zero => exact absurd hab (not_lt.mpr (Fin.zero_le _))
          | succ b' =>
            simp only [Fin.cons_succ]
            exact (Finset.orderEmbOfFin I hI).strictMono (Fin.succ_lt_succ_iff.mp hab)) := by
  intro hnot hcard
  symm
  apply RelEmbedding.ext
  exact congrFun (Finset.orderEmbOfFin_unique hcard (fun x => by
    induction x using Fin.cases with
    | zero => exact Finset.mem_insert_self j₀ I
    | succ x' => exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem I hI x'))
    (OrderEmbedding.ofStrictMono (Fin.cons j₀ (fun i => Finset.orderEmbOfFin I hI i)) _).strictMono)

/-- Helper for `orderEmbOfFin` when erasing the `t`-th element. -/
lemma orderEmbOfFin_erase {m k : ℕ} {I : Finset (Fin m)} (hI : I.card = k + 1)
    (t : Fin (k + 1)) :
    let e := Finset.orderEmbOfFin I hI
    have hcard : (I.erase (e t)).card = k := by
      have := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hI t)
      rw [hI] at this; exact this
    Finset.orderEmbOfFin (I.erase (e t)) hcard =
      OrderEmbedding.ofStrictMono (e ∘ t.succAbove)
        (e.strictMono.comp (Fin.strictMono_succAbove t)) := by
  intro e hcard
  symm
  apply RelEmbedding.ext
  exact congrFun (Finset.orderEmbOfFin_unique hcard (fun u =>
    Finset.mem_erase.mpr
      ⟨e.injective.ne (Fin.succAbove_ne t u), Finset.orderEmbOfFin_mem I hI (t.succAbove u)⟩)
    (e.strictMono.comp (Fin.strictMono_succAbove t)))

set_option maxHeartbeats 1000000 in
/-- **Face-by-Face Exactness Theorem** (Section 3.2 of `main.tex`):
On any independent face `S`, let `N = min (finrank L) (D / p)`.
1. `koszulAug` is surjective, and its kernel equals `range (koszulDiff (D - p) 0)` when `1 ≤ N`
   (and equals `0` when `N = 0`).
2. For `1 ≤ k < N`: `ker (koszulDiff (D - p * k) (k - 1)) = range (koszulDiff (D - p * (k + 1)) k)`.
3. When `1 ≤ N`: `koszulDiff (D - p * N) (N - 1)` is injective. -/
theorem face_koszul_exact
    (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (D : ℕ) (S : Finset (Fin A.len)) (hS : IsFace A S) :
    let N := min (Module.finrank (ZMod p) L) (D / p)
    (Function.Surjective (koszulAug p A D S)) ∧
    (∀ x : faceTerm A D 0 S, koszulAug p A D S x = 0 →
      if hN : 1 ≤ N then
        ∃ y : faceTerm A (D - p) 1 S,
          koszulDiff p A hwt (D - p) 0 S y =
            (show D = D - p + p by
              have hdiv : 1 ≤ D / p := le_trans hN (min_le_right _ _)
              have hp_le : p ≤ D := by
                have := (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mp hdiv
                linarith
              omega) ▸ x
      else x = 0) ∧
    (∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ N →
      ∀ x : faceTerm A (D - p * k) k S,
        koszulDiff p A hwt (D - p * k) (k - 1) S
          ((show k = k - 1 + 1 by omega) ▸ x) = 0 →
        if hk : k < N then
          ∃ y : faceTerm A (D - p * (k + 1)) (k + 1) S,
            koszulDiff p A hwt (D - p * (k + 1)) k S y =
              (show D - p * k = D - p * (k + 1) + p by
                have hdiv : k + 1 ≤ D / p := le_trans hk (min_le_right _ _)
                have hpk : p * (k + 1) ≤ D := by
                  have := (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mp hdiv
                  linarith
                have hmul : p * (k + 1) = p * k + p := by ring
                omega) ▸ x
        else x = 0) := by
  classical
  intro N
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  -- Build adapted basis bL : Basis (Fin s ⊕ Fin t) (ZMod p) L extending S!
  set s := S.card
  let eS : Fin s ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hS_ind : LinearIndependent (ZMod p) (fun a : Fin s => A.vec (eS a).1) :=
    hS.comp eS eS.injective
  have hspan_eq : Submodule.span (ZMod p) (Set.range (fun a : Fin s => A.vec (eS a).1)) =
      faceSpan A S := by
    unfold faceSpan
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨(eS a).1, (eS a).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨eS.symm ⟨i, hi⟩, by simp⟩
  let bS : Basis (Fin s) (ZMod p) (faceSpan A S) :=
    (Basis.span hS_ind).map (LinearEquiv.ofEq _ _ hspan_eq)
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl (faceSpan A S)
  let eQ : H ≃ₗ[ZMod p] (L ⧸ faceSpan A S) :=
    (Submodule.quotientEquivOfIsCompl (faceSpan A S) H hH).symm
  set t := Module.finrank (ZMod p) H
  let bH : Basis (Fin t) (ZMod p) H := Module.finBasis (ZMod p) H
  let bQ : Basis (Fin t) (ZMod p) (L ⧸ faceSpan A S) := bH.map eQ
  let eSplit : (faceSpan A S × H) ≃ₗ[ZMod p] L :=
    Submodule.prodEquivOfIsCompl (faceSpan A S) H hH
  let bL : Basis (Fin s ⊕ Fin t) (ZMod p) L := (bS.prod bH).map eSplit
  have ht_le : t ≤ Module.finrank (ZMod p) L := Submodule.finrank_le H
  have hbL_inl : ∀ a : Fin s, bL (Sum.inl a) = A.vec (eS a).1 := fun a => by
    simp [bL, eSplit, bS, Basis.map_apply, Basis.prod_apply, Basis.span_apply]
  have hbL_inr_mk : ∀ j : Fin t, Submodule.mkQ (faceSpan A S) (bL (Sum.inr j)) = bQ j := fun j => by
    have hval : bL (Sum.inr j) = (bH j : L) := by
      simp [bL, eSplit, Basis.map_apply, Basis.prod_apply]
    rw [hval]
    change Submodule.mkQ (faceSpan A S) (bH j : L) = eQ (bH j)
    apply eQ.symm.injective
    simp [eQ, Submodule.quotientEquivOfIsCompl]
  set φ := SymmetricAlgebra.equivMvPolynomial bL
  -- Define caps capS (truncating Fin s at A.wt) and capT (truncating Fin s at A.wt, Fin t at p)
  let capS : (Fin s ⊕ Fin t) → Option ℕ := fun idx =>
    match idx with
    | Sum.inl a => some (A.wt (eS a).1)
    | Sum.inr _ => none
  let capT : (Fin s ⊕ Fin t) → Option ℕ := fun idx =>
    match idx with
    | Sum.inl a => some (A.wt (eS a).1)
    | Sum.inr _ => some p
  have hmap_faceIdeal : Ideal.map φ.toRingHom (faceIdeal A S) = truncIdeal (ZMod p) capS := by
    apply le_antisymm
    · rw [faceIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      set a := eS.symm ⟨i, hi⟩
      have ha_eq : (eS a).1 = i := by simp [a]
      have hcast : φ.toRingHom ((SymmetricAlgebra.ι (ZMod p) L (A.vec i)) ^ (A.wt i)) =
          MvPolynomial.X (Sum.inl a) ^ (A.wt (eS a).1) := by
        rw [map_pow, ← ha_eq, ← hbL_inl a]
        exact congrArg (· ^ _) (SymmetricAlgebra.equivMvPolynomial_ι_apply bL (Sum.inl a))
      rw [hcast]
      exact Ideal.subset_span ⟨Sum.inl a, A.wt (eS a).1, rfl, rfl⟩
    · rw [truncIdeal, Ideal.span_le]
      rintro _ ⟨idx, b, hb, rfl⟩
      cases idx with
      | inl a =>
        injection hb with hba
        subst hba
        have hmem : (SymmetricAlgebra.ι (ZMod p) L (A.vec (eS a).1)) ^ (A.wt (eS a).1) ∈
            faceIdeal A S := Ideal.subset_span ⟨(eS a).1, (eS a).2, rfl⟩
        have himg := Ideal.mem_map_of_mem φ.toRingHom hmem
        have hcast : φ.toRingHom ((SymmetricAlgebra.ι (ZMod p) L (A.vec (eS a).1)) ^ (A.wt (eS a).1)) =
            MvPolynomial.X (Sum.inl a) ^ (A.wt (eS a).1) := by
          rw [map_pow, ← hbL_inl a]
          exact congrArg (· ^ _) (SymmetricAlgebra.equivMvPolynomial_ι_apply bL (Sum.inl a))
        rwa [hcast] at himg
      | inr j => cases hb
  have hmap_truncIdeal : Ideal.map φ.toRingHom (truncFaceIdeal p A S) = truncIdeal (ZMod p) capT := by
    rw [truncFaceIdeal, Ideal.map_sup, map_frobIdeal_equivMvPolynomial p bL, hmap_faceIdeal]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [truncIdeal, Ideal.span_le]
        rintro _ ⟨idx, q, hq, rfl⟩
        injection hq with hqp; subst hqp
        cases idx with
        | inl a =>
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (hwt (eS a).1)
          rw [hr, pow_add]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Sum.inl a, A.wt (eS a).1, rfl, rfl⟩)
        | inr j => exact Ideal.subset_span ⟨Sum.inr j, p, rfl, rfl⟩
      · rw [truncIdeal, Ideal.span_le]
        rintro _ ⟨idx, q, hq, rfl⟩
        cases idx with
        | inl a => exact Ideal.subset_span ⟨Sum.inl a, q, hq, rfl⟩
        | inr j => cases hq
    · rw [truncIdeal, Ideal.span_le]
      rintro _ ⟨idx, q, hq, rfl⟩
      cases idx with
      | inl a => exact Ideal.mem_sup_right (Ideal.subset_span ⟨Sum.inl a, q, hq, rfl⟩)
      | inr j =>
        injection hq with hqp; subst hqp
        exact Ideal.mem_sup_left (Ideal.subset_span ⟨Sum.inr j, p, rfl, rfl⟩)
  -- Canonical polynomial lift from facePolyDeg A d S to reduced MvPolynomial
  have hmem_faceIdeal_iff : ∀ y : SymmetricAlgebra (ZMod p) L,
      y ∈ faceIdeal A S ↔ truncReduce (ZMod p) capS (φ y) = 0 := by
    intro y
    rw [truncReduce_eq_zero_iff, ← hmap_faceIdeal]
    constructor
    · exact Ideal.mem_map_of_mem φ.toRingHom
    · intro h
      have h1 := Ideal.mem_map_of_mem φ.symm.toRingHom h
      rw [Ideal.map_map] at h1
      have hcomp : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id _ := by
        ext z; exact φ.symm_apply_apply z
      rw [hcomp, Ideal.map_id] at h1
      simpa [φ.symm_apply_apply] using h1
  let polyLift : ∀ d, facePolyDeg A d S →ₗ[ZMod p] MvPolynomial (Fin s ⊕ Fin t) (ZMod p) :=
    fun d =>
        { toFun := fun r =>
            Quotient.liftOn' r.1 (fun y => truncReduce (ZMod p) capS (φ y))
              (by
                intro y₁ y₂ hrel
                have hsub : y₁ - y₂ ∈ faceIdeal A S := (Submodule.quotientRel_def _).mp hrel
                have h0 := (hmem_faceIdeal_iff (y₁ - y₂)).mp hsub
                rw [map_sub, map_sub, sub_eq_zero] at h0
                exact h0)
          map_add' := fun r₁ r₂ => by
            rcases r₁ with ⟨q₁, hq₁⟩; rcases r₂ with ⟨q₂, hq₂⟩
            rcases Ideal.Quotient.mk_surjective q₁ with ⟨y₁, rfl⟩
            rcases Ideal.Quotient.mk_surjective q₂ with ⟨y₂, rfl⟩
            change truncReduce (ZMod p) capS (φ (y₁ + y₂)) =
              truncReduce (ZMod p) capS (φ y₁) + truncReduce (ZMod p) capS (φ y₂)
            rw [map_add, map_add]
          map_smul' := fun c r => by
            rcases r with ⟨q, hq⟩
            rcases Ideal.Quotient.mk_surjective q with ⟨y, rfl⟩
            change truncReduce (ZMod p) capS (φ (c • y)) =
              c • truncReduce (ZMod p) capS (φ y)
            rw [map_smul, map_smul] }
  have hpolyLift_mk : ∀ d (y : SymmetricAlgebra (ZMod p) L) (hy : y ∈ symPow (ZMod p) L d),
      polyLift d ⟨Ideal.Quotient.mk (faceIdeal A S) y,
        ⟨y, hy, congrFun (Ideal.Quotient.mkₐ_eq_mk (ZMod p) (faceIdeal A S)) y⟩⟩ =
        truncReduce (ZMod p) capS (φ y) := fun _ _ _ => rfl
  have hpolyLift_hom : ∀ d (r : facePolyDeg A d S),
      (polyLift d r).IsHomogeneous d := by
    intro d ⟨q, y, hy, hq⟩
    have hq' : Ideal.Quotient.mk (faceIdeal A S) y = q := hq
    subst hq'
    rw [hpolyLift_mk d y hy]
    exact truncReduce_mem_homogeneousSubmodule capS d
      ((mem_symPow_iff_equivMvPolynomial (ZMod p) L bL d y).mp hy)
  have hpolyLift_bounded : ∀ d (r : facePolyDeg A d S) m, m ∈ (polyLift d r).support →
      BoundedMonomial capS m := by
    intro d ⟨q, y, hy, hq⟩ m hm
    have hq' : Ideal.Quotient.mk (faceIdeal A S) y = q := hq
    subst hq'
    rw [hpolyLift_mk d y hy] at hm
    have hne : (truncReduce (ZMod p) capS (φ y)).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    rw [coeff_truncReduce] at hne
    by_contra hnb
    simp [hnb] at hne
  -- Basis element in facePolyDeg A d S for a monomial m of degree d
  let mkMon : ∀ (d : ℕ) (m : (Fin s ⊕ Fin t) →₀ ℕ), m.sum (fun _ e => e) = d →
      facePolyDeg A d S := fun d m hm =>
    ⟨Ideal.Quotient.mk (faceIdeal A S) (φ.symm (MvPolynomial.monomial m 1)),
      ⟨φ.symm (MvPolynomial.monomial m 1), by
        change φ.symm (MvPolynomial.monomial m 1) ∈ symPow (ZMod p) L d
        rw [mem_symPow_iff_equivMvPolynomial (ZMod p) L bL d, φ.apply_symm_apply]
        intro a ha
        have hEq : a = m := by
          rw [MvPolynomial.coeff_monomial] at ha
          split_ifs at ha with h
          · exact h.symm
          · exact absurd rfl ha
        subst hEq
        simpa [Finsupp.weight_apply, Finsupp.sum] using hm,
        congrFun (Ideal.Quotient.mkₐ_eq_mk (ZMod p) (faceIdeal A S)) _⟩⟩
  have hpolyLift_deg : ∀ d (r : facePolyDeg A d S) m, m ∈ (polyLift d r).support →
      m.sum (fun _ e => e) = d := by
    intro d r m hm
    have hw := hpolyLift_hom d r (Finsupp.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  have hpoly_expand : ∀ (d : ℕ) (r : facePolyDeg A d S),
      r = ∑ m ∈ (polyLift d r).support.attach,
        (polyLift d r).coeff m.1 • mkMon d m.1 (hpolyLift_deg d r m.1 m.2) := by
    intro d ⟨q, y, hy, hq⟩
    have hq' : Ideal.Quotient.mk (faceIdeal A S) y = q := hq
    subst hq'
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    set f := truncReduce (ZMod p) capS (φ y)
    have hmk_eq : Ideal.Quotient.mk (faceIdeal A S) y =
        Ideal.Quotient.mk (faceIdeal A S) (φ.symm f) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hmem_faceIdeal_iff,
        map_sub, φ.apply_symm_apply]
      have : truncReduce (ZMod p) capS f = f := truncReduce_idem capS (φ y)
      rw [map_sub, this, sub_self]
    change Ideal.Quotient.mk (faceIdeal A S) y =
      ∑ m ∈ f.support.attach, f.coeff m.1 •
        Ideal.Quotient.mk (faceIdeal A S) (φ.symm (MvPolynomial.monomial m.1 1))
    rw [hmk_eq]
    conv_lhs => rw [f.as_sum, map_sum, map_sum]
    rw [← Finset.sum_attach f.support]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsmul : MvPolynomial.monomial m.1 (f.coeff m.1) = f.coeff m.1 • MvPolynomial.monomial m.1 1 := by
      ext a; simp [MvPolynomial.coeff_monomial]
    rw [hsmul, map_smul]
    change Ideal.Quotient.mkₐ (ZMod p) (faceIdeal A S) (f.coeff m.1 • _) =
      f.coeff m.1 • Ideal.Quotient.mkₐ (ZMod p) (faceIdeal A S) _
    rw [map_smul]
  -- Basis element in faceTerm A d k S: mkMon d m ⊗ₜ bQ.exteriorPower k I
  let basisTerm : ∀ (d k : ℕ) (m : (Fin s ⊕ Fin t) →₀ ℕ), m.sum (fun _ e => e) = d →
      powersetCard (Fin t) k → faceTerm A d k S :=
    fun d k m hm I => mkMon d m hm ⊗ₜ[ZMod p] bQ.exteriorPower k I
  -- Action of koszulDiff on basisTerm!
  have hkoszul_basis : ∀ (d k : ℕ) (m : (Fin s ⊕ Fin t) →₀ ℕ) (hm : m.sum (fun _ e => e) = d)
      (I : powersetCard (Fin t) (k + 1)),
      koszulDiff p A hwt d k S (basisTerm d (k + 1) m hm I) =
        ∑ u : Fin (k + 1), (-1 : ZMod p) ^ (u : ℕ) •
          basisTerm (d + p) k
            (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) u)) p)
            (by
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hm,
                Finsupp.sum_single_index rfl])
            ⟨I.1.erase ((Finset.orderEmbOfFin I.1 I.2) u), by
              have := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 u)
              rw [I.2] at this; exact this⟩ := by
    intro d k m hm I
    have hIcard : I.1.card = k + 1 := I.2
    have hb_eq : basisTerm d (k + 1) m hm I =
        mkMon d m hm ⊗ₜ[ZMod p] exteriorPower.ιMulti (ZMod p) (k + 1)
          (bQ ∘ Finset.orderEmbOfFin I.1 hIcard) := by
      dsimp only [basisTerm]
      rw [exteriorPower.basis_apply]
      rfl
    rw [hb_eq, koszulDiff_tmul_ιMulti]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    set j := (Finset.orderEmbOfFin I.1 hIcard) u
    have hpoly_eq : facePolyMul p A d S
        (mkMon d m hm ⊗ₜ[ZMod p] frobQuotMap p A hwt S (bQ j)) =
        mkMon (d + p) (m + Finsupp.single (Sum.inr j) p) (by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl, hm]) := by
      apply Subtype.ext
      rw [← hbL_inr_mk j]
      change Ideal.Quotient.mk (faceIdeal A S) (φ.symm (MvPolynomial.monomial m 1)) *
          (frobQuotMap p A hwt S (Submodule.Quotient.mk (bL (Sum.inr j)))).1 =
        Ideal.Quotient.mk (faceIdeal A S)
          (φ.symm (MvPolynomial.monomial (m + Finsupp.single (Sum.inr j) p) 1))
      rw [frobQuotMap_mk, ← map_mul]
      congr 1
      apply φ.injective
      rw [map_mul, map_pow, φ.apply_symm_apply, φ.apply_symm_apply,
        SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    have hext_eq : exteriorPower.ιMulti (ZMod p) k ((bQ ∘ Finset.orderEmbOfFin I.1 hIcard) ∘ u.succAbove) =
        bQ.exteriorPower k ⟨I.1.erase j, by
          have := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 hIcard u)
          rw [hIcard] at this; exact this⟩ := by
      rw [exteriorPower.basis_apply]
      change exteriorPower.ιMulti (ZMod p) k _ =
        exteriorPower.ιMulti (ZMod p) k (bQ ∘ Finset.orderEmbOfFin (I.1.erase j) _)
      rw [orderEmbOfFin_erase hIcard u]
      rfl
    change facePolyMul p A d S (mkMon d m hm ⊗ₜ[ZMod p] frobQuotMap p A hwt S (bQ j)) ⊗ₜ[ZMod p]
        exteriorPower.ιMulti (ZMod p) k ((bQ ∘ Finset.orderEmbOfFin I.1 hIcard) ∘ u.succAbove) =
      basisTerm (d + p) k (m + Finsupp.single (Sum.inr j) p)
        (by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hm,
            Finsupp.sum_single_index rfl])
        ⟨I.1.erase j, by
          have := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 hIcard u)
          rw [hIcard] at this; exact this⟩
    rw [hpoly_eq, hext_eq]
  -- Define the contracting homotopy `homotopy k` on basisTerm (d, k) -> faceTerm (d - p, k + 1)!
  let bigSet : ((Fin s ⊕ Fin t) →₀ ℕ) → Finset (Fin t) → Finset (Fin t) := fun m I =>
    Finset.univ.filter (fun j : Fin t => p ≤ m (Sum.inr j) ∨ j ∈ I)
  have hbig_add : ∀ (m : (Fin s ⊕ Fin t) →₀ ℕ) (I : Finset (Fin t)) (j : Fin t),
      j ∈ I → bigSet (m + Finsupp.single (Sum.inr j) p) (I.erase j) = bigSet m I := by
    intro m I j hj
    ext i
    simp only [bigSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finsupp.add_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false]
      exact ⟨fun _ => Or.inr hj, fun _ => Nat.le_add_left p _⟩
    · have hne : Sum.inr j ≠ (Sum.inr i : Fin s ⊕ Fin t) := fun h => hij (Sum.inr.inj h).symm
      simp [hne, hij]
  have hbig_sub : ∀ (m : (Fin s ⊕ Fin t) →₀ ℕ) (I : Finset (Fin t)) (j : Fin t),
      p ≤ m (Sum.inr j) → bigSet (m - Finsupp.single (Sum.inr j) p) (insert j I) = bigSet m I := by
    intro m I j hj
    ext i
    simp only [bigSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · have hne : Sum.inr j ≠ (Sum.inr i : Fin s ⊕ Fin t) := fun h => hij (Sum.inr.inj h).symm
      simp [hne, hij]
  -- Define homotopy action on a single pair (m, I) of degree d (requiring p ≤ d):
  let hTerm : ∀ (d k : ℕ), p ≤ d → (m : (Fin s ⊕ Fin t) →₀ ℕ) → m.sum (fun _ e => e) = d →
      powersetCard (Fin t) k → faceTerm A (d - p) (k + 1) S :=
    fun d k _ m hm I =>
      if hne : (bigSet m I.1).Nonempty then
        let j₀ := (bigSet m I.1).min' hne
        if hj₀ : j₀ ∈ I.1 then 0
        else
          have hp_le_j0 : p ≤ m (Sum.inr j₀) := by
            have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
            exact hmem.resolve_right hj₀
          have hdeg_sub : (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) = d - p := by
            have hsplit : m = (m - Finsupp.single (Sum.inr j₀) p) + Finsupp.single (Sum.inr j₀) p := by
              ext idx
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with h
              · subst h; omega
              · omega
            have hsum : m.sum (fun _ e => e) =
                (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) + p := by
              conv_lhs => rw [hsplit]
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl]
            omega
          basisTerm (d - p) (k + 1) (m - Finsupp.single (Sum.inr j₀) p) hdeg_sub
            ⟨insert j₀ I.1, show (insert j₀ I.1).card = k + 1 by
              rw [Finset.card_insert_of_notMem hj₀, show I.1.card = k from I.2]⟩
      else 0
  have hTerm_eq_zero_of_min_mem : ∀ (d k : ℕ) (hpd : p ≤ d) (m : (Fin s ⊕ Fin t) →₀ ℕ)
      (hm : m.sum (fun _ e => e) = d) (I : powersetCard (Fin t) k)
      (hne : (bigSet m I.1).Nonempty), (bigSet m I.1).min' hne ∈ I.1 →
      hTerm d k hpd m hm I = 0 := fun d k hpd m hm I hne hmem => by
    dsimp only [hTerm]
    rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hmem)]
  have hTerm_eq_basis_of_min_notMem : ∀ (d k : ℕ) (hpd : p ≤ d) (m : (Fin s ⊕ Fin t) →₀ ℕ)
      (hm : m.sum (fun _ e => e) = d) (I : powersetCard (Fin t) k)
      (hne : (bigSet m I.1).Nonempty) (j₀ : Fin t) (hmin : (bigSet m I.1).min' hne = j₀)
      (hnot : j₀ ∉ I.1)
      (hdeg : (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) = d - p)
      (hcard : insert j₀ I.1 ∈ powersetCard (Fin t) (k + 1)),
      hTerm d k hpd m hm I =
        basisTerm (d - p) (k + 1) (m - Finsupp.single (Sum.inr j₀) p) hdeg ⟨insert j₀ I.1, hcard⟩ := by
    intro d k hpd m hm I hne j₀ hmin hnot hdeg hcard
    dsimp only [hTerm]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hnot' : (bigSet m I.1).min' hne ∉ I.1 := hmin.symm ▸ hnot
    rw [dite_eq_right_of_eq_false (eq_false hnot')]
    have hcongr : ∀ {a b : Fin t} (_ : a = b)
        {h1 : (m - Finsupp.single (Sum.inr a) p).sum (fun _ e => e) = d - p}
        {h2 : (m - Finsupp.single (Sum.inr b) p).sum (fun _ e => e) = d - p}
        {p1 : insert a I.1 ∈ powersetCard (Fin t) (k + 1)}
        {p2 : insert b I.1 ∈ powersetCard (Fin t) (k + 1)},
        basisTerm (d - p) (k + 1) (m - Finsupp.single (Sum.inr a) p) h1 ⟨insert a I.1, p1⟩ =
          basisTerm (d - p) (k + 1) (m - Finsupp.single (Sum.inr b) p) h2 ⟨insert b I.1, p2⟩ := by
      rintro _ _ rfl _ _ _ _; rfl
    exact hcongr hmin (h1 := hmin.symm ▸ hdeg) (h2 := hdeg)
  -- Totalized hTerm (0 when degree ≠ d) so homotopy is simply Finsupp.linearCombination on toFinsupp!
  let hTermTot : ∀ (d k : ℕ), p ≤ d → ((Fin s ⊕ Fin t) →₀ ℕ) →
      powersetCard (Fin t) k → faceTerm A (d - p) (k + 1) S :=
    fun d k hpd m I =>
      if hm : m.sum (fun _ e => e) = d then hTerm d k hpd m hm I else 0
  let homotopy : ∀ (d k : ℕ), p ≤ d → faceTerm A d k S →ₗ[ZMod p] faceTerm A (d - p) (k + 1) S :=
    fun d k hpd =>
      TensorProduct.lift
        { toFun := fun r =>
            (bQ.exteriorPower k).constr (ZMod p) fun I =>
              Finsupp.linearCombination (ZMod p) (fun m => hTermTot d k hpd m I)
                (polyLift d r).coeff
          map_add' := fun r₁ r₂ => by
            apply (bQ.exteriorPower k).ext
            intro I
            simp only [Basis.constr_basis, LinearMap.add_apply]
            rw [map_add, AddMonoidAlgebra.coeff_add, map_add]
          map_smul' := fun c r => by
            apply (bQ.exteriorPower k).ext
            intro I
            simp only [Basis.constr_basis, LinearMap.smul_apply, RingHom.id_apply]
            have hsmul_coeff : (polyLift d (c • r)).coeff = c • (polyLift d r).coeff := by
              rw [map_smul]
              ext m
              exact MvPolynomial.coeff_smul m c (polyLift d r)
            rw [hsmul_coeff, map_smul] }
  -- Action of homotopy on basisTerm when BoundedMonomial capS m!
  have hhomotopy_basis : ∀ (d k : ℕ) (hpd : p ≤ d) (m : (Fin s ⊕ Fin t) →₀ ℕ)
      (hm : m.sum (fun _ e => e) = d) (hb : BoundedMonomial capS m) (I : powersetCard (Fin t) k),
      homotopy d k hpd (basisTerm d k m hm I) = hTerm d k hpd m hm I := by
    intro d k hpd m hm hb I
    have hlift_mon : polyLift d (mkMon d m hm) = MvPolynomial.monomial m 1 := by
      have hdeg_m : φ.symm (MvPolynomial.monomial m 1) ∈ symPow (ZMod p) L d := by
        rw [mem_symPow_iff_equivMvPolynomial (ZMod p) L bL d, φ.apply_symm_apply]
        intro a ha
        have hEq : a = m := by
          rw [MvPolynomial.coeff_monomial] at ha
          split_ifs at ha with h
          · exact h.symm
          · exact absurd rfl ha
        subst hEq
        simpa [Finsupp.weight_apply, Finsupp.sum] using hm
      rw [hpolyLift_mk d (φ.symm (MvPolynomial.monomial m 1)) hdeg_m, φ.apply_symm_apply]
      refine truncReduce_eq_self_of_bounded capS fun a ha => ?_
      have hEq : a = m := by
        have hne := Finsupp.mem_support_iff.mp ha
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h
        · exact h.symm
        · exact absurd rfl hne
      exact hEq ▸ hb
    simp only [homotopy, basisTerm, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Basis.constr_basis]
    rw [hlift_mon]
    change Finsupp.linearCombination (ZMod p) (fun a => hTermTot d k hpd a I) (Finsupp.single m (1 : ZMod p)) = _
    rw [Finsupp.linearCombination_single, one_smul]
    simp only [hTermTot, hm, ↓reduceDIte]
  -- **THE KEY HOMOTOPY IDENTITY ON BASIS TERMS!**
  -- Case k = 0: for any bounded m of degree D with (bigSet m ∅).Nonempty (so p ≤ D),
  -- koszulDiff (D - p) 0 (hTerm D 0 hpd m hm ∅) = (D - p + p = D) ▸ basisTerm D 0 m hm ∅!
  have hempty0 : (∅ : Finset (Fin t)) ∈ powersetCard (Fin t) 0 := Finset.card_empty
  have hhom_zero : ∀ (hpd : p ≤ D) (m : (Fin s ⊕ Fin t) →₀ ℕ) (hm : m.sum (fun _ e => e) = D)
      (hne : (bigSet m ∅).Nonempty),
      koszulDiff p A hwt (D - p) 0 S (hTerm D 0 hpd m hm ⟨∅, hempty0⟩) =
        (show D = D - p + p by omega) ▸ basisTerm D 0 m hm ⟨∅, hempty0⟩ := by
    intro hpd m hm hne
    set j₀ := (bigSet m ∅).min' hne
    have hj₀_not : j₀ ∉ (∅ : Finset (Fin t)) := Finset.notMem_empty j₀
    have hp_j0 : p ≤ m (Sum.inr j₀) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.resolve_right hj₀_not
    have hm_rec : m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr j₀) p = m := by
      ext idx
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    have hdeg_sub : (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) = D - p := by
      have hsum : m.sum (fun _ e => e) =
          (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) + p := by
        conv_lhs => rw [← hm_rec]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      omega
    dsimp only [hTerm]
    rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_right_of_eq_false (eq_false hj₀_not)]
    rw [hkoszul_basis (D - p) 0 (m - Finsupp.single (Sum.inr j₀) p) hdeg_sub, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    have hv : ∀ (U : Finset (Fin t)) (n : ℕ) (hU : U.card = n) (u : Fin n),
        U = insert j₀ (∅ : Finset (Fin t)) → (Finset.orderEmbOfFin U hU) u = j₀ := fun U _ hU u hEq => by
      subst hEq
      have hmem := Finset.orderEmbOfFin_mem (insert j₀ (∅ : Finset (Fin t))) hU u
      rw [Finset.mem_insert] at hmem
      exact hmem.resolve_right (Finset.notMem_empty _)
    have hI_rec : (insert j₀ (∅ : Finset (Fin t))).erase j₀ = ∅ := by simp
    have hcast_bt : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (m₁ m₂ : (Fin s ⊕ Fin t) →₀ ℕ) (hmEq : m₁ = m₂)
        (I₁ I₂ : Finset (Fin t)) (hIEq : I₁ = I₂)
        (h1 : m₁.sum (fun _ e => e) = n₂) (h2 : m₂.sum (fun _ e => e) = n₁)
        {p1 : I₁ ∈ powersetCard (Fin t) 0} {p2 : I₂ ∈ powersetCard (Fin t) 0},
        basisTerm n₂ 0 m₁ h1 ⟨I₁, p1⟩ = hEq ▸ basisTerm n₁ 0 m₂ h2 ⟨I₂, p2⟩ := by
      rintro _ _ rfl _ _ rfl _ _ rfl _ _ _ _; rfl
    refine hcast_bt (show D = D - p + p by omega) _ m ?_ _ ∅ ?_ ?_ hm
    · exact (congrArg (fun a => m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr a) p)
        (hv _ _ _ _ rfl)).trans hm_rec
    · exact (congrArg (Finset.erase (insert j₀ (∅ : Finset (Fin t))))
        (hv _ _ _ _ rfl)).trans hI_rec
    · exact ((congrArg (fun a =>
          (m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr a) p).sum (fun _ e => e))
        (hv _ _ _ _ rfl)).trans (congrArg (fun a => a.sum (fun _ e => e)) hm_rec)).trans
        (hm.trans (show D = D - p + p by omega))
  -- Case k ≥ 1: for any bounded m of degree d and I of card k (k ≥ 1),
  -- note (bigSet m I.1).Nonempty is ALWAYS true since I.1.card = k ≥ 1!
  -- If j₀ ∈ I.1: hTerm = 0, and homotopy (koszulDiff (basisTerm m I)) = basisTerm m I!
  -- If j₀ ∉ I.1 (so p ≤ m (inr j₀), hence p ≤ d):
  --   koszulDiff (hTerm m I) + homotopy (koszulDiff (basisTerm m I)) = basisTerm m I!
  have hhom_pos : ∀ (d k : ℕ) (m : (Fin s ⊕ Fin t) →₀ ℕ) (hm : m.sum (fun _ e => e) = d)
      (hb : BoundedMonomial capS m) (I : powersetCard (Fin t) (k + 1)),
      (∀ (j₀ : Fin t) (hne : (bigSet m I.1).Nonempty), j₀ = (bigSet m I.1).min' hne →
        j₀ ∈ I.1 →
        homotopy (d + p) k (Nat.le_add_left p d) (koszulDiff p A hwt d k S (basisTerm d (k + 1) m hm I)) =
          (show d = d + p - p by omega) ▸ basisTerm d (k + 1) m hm I) ∧
      (∀ (hpd : p ≤ d),
        (show d - p + p = d by omega) ▸
          koszulDiff p A hwt (d - p) (k + 1) S (hTerm d (k + 1) hpd m hm I) +
        (show d + p - p = d by omega) ▸
          homotopy (d + p) k (Nat.le_add_left p d) (koszulDiff p A hwt d k S (basisTerm d (k + 1) m hm I)) =
        basisTerm d (k + 1) m hm I) := by
    intro d k m hm hb I
    have hne : (bigSet m I.1).Nonempty := by
      have hIne : I.1.Nonempty := Finset.card_pos.mp (by rw [I.2]; omega)
      rcases hIne with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hj⟩⟩
    set j₀ := (bigSet m I.1).min' hne
    have hmin_le : ∀ j ∈ I.1, j₀ ≤ j := fun j hj =>
      Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hj⟩)
    have hdeg_add : ∀ a : Fin t,
        (m + Finsupp.single (Sum.inr a) p).sum (fun _ e => e) = d + p := fun a => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hm,
        Finsupp.sum_single_index rfl]
    have herase_mem : ∀ u : Fin (k + 1),
        I.1.erase ((Finset.orderEmbOfFin I.1 I.2) u) ∈ powersetCard (Fin t) k := fun u => by
      have := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 u)
      rw [show I.1.card = k + 1 from I.2] at this
      exact this
    -- Compute homotopy (koszulDiff (basisTerm m I))!
    have hhk : homotopy (d + p) k (Nat.le_add_left p d)
        (koszulDiff p A hwt d k S (basisTerm d (k + 1) m hm I)) =
        ∑ u : Fin (k + 1), (-1 : ZMod p) ^ (u : ℕ) •
          hTerm (d + p) k (Nat.le_add_left p d)
            (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) u)) p)
            (hdeg_add _)
            ⟨I.1.erase ((Finset.orderEmbOfFin I.1 I.2) u), herase_mem u⟩ := by
      rw [hkoszul_basis d k m hm I, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.map_smul]
      congr 1
      refine hhomotopy_basis (d + p) k (Nat.le_add_left p d) _ (hdeg_add _) ?_ _
      intro idx b hidx
      cases idx with
      | inl a =>
        have hne_idx : Sum.inr ((Finset.orderEmbOfFin I.1 I.2) u) ≠ (Sum.inl a : Fin s ⊕ Fin t) :=
          Sum.inr_ne_inl
        simpa [Finsupp.add_apply, Finsupp.single_apply, hne_idx] using hb (Sum.inl a) b hidx
      | inr j => cases hidx
    have hcast_bt_pos : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (m₁ m₂ : (Fin s ⊕ Fin t) →₀ ℕ) (hmEq : m₁ = m₂)
        (I₁ I₂ : Finset (Fin t)) (hIEq : I₁ = I₂)
        (h1 : m₁.sum (fun _ e => e) = n₂) (h2 : m₂.sum (fun _ e => e) = n₁)
        {p1 : I₁ ∈ powersetCard (Fin t) (k + 1)} {p2 : I₂ ∈ powersetCard (Fin t) (k + 1)},
        basisTerm n₂ (k + 1) m₁ h1 ⟨I₁, p1⟩ = hEq ▸ basisTerm n₁ (k + 1) m₂ h2 ⟨I₂, p2⟩ := by
      rintro _ _ rfl _ _ rfl _ _ rfl _ _ _ _; rfl
    -- First part: j₀ ∈ I.1
    have hpart1 : j₀ ∈ I.1 →
        homotopy (d + p) k (Nat.le_add_left p d) (koszulDiff p A hwt d k S (basisTerm d (k + 1) m hm I)) =
          (show d = d + p - p by omega) ▸ basisTerm d (k + 1) m hm I := by
      intro hj₀_in
      rw [hhk]
      -- j₀ is the minimum of I.1, so orderEmbOfFin I 0 = j₀!
      have hIcard : I.1.card = k + 1 := I.2
      have he0 : (Finset.orderEmbOfFin I.1 hIcard) 0 = j₀ := by
        apply le_antisymm
        · have hmem : j₀ ∈ Set.range (Finset.orderEmbOfFin I.1 hIcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hj₀_in
          rcases hmem with ⟨u, hu⟩
          rw [← hu]
          exact (Finset.orderEmbOfFin I.1 hIcard).monotone (Fin.zero_le u)
        · exact hmin_le _ (Finset.orderEmbOfFin_mem I.1 hIcard 0)
      rw [Fin.sum_univ_succ]
      -- For u = v.succ, j₀ ∈ I.1.erase (e u), and bigSet is unchanged, so hTerm = 0!
      have htail : ∑ v : Fin k, (-1 : ZMod p) ^ (v.succ : ℕ) •
          hTerm (d + p) k (Nat.le_add_left p d)
            (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) v.succ)) p)
            (hdeg_add _)
            ⟨I.1.erase ((Finset.orderEmbOfFin I.1 I.2) v.succ), herase_mem v.succ⟩ = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        set jv := (Finset.orderEmbOfFin I.1 I.2) v.succ
        have hbig_eq : bigSet (m + Finsupp.single (Sum.inr jv) p) (I.1.erase jv) = bigSet m I.1 :=
          hbig_add m I.1 jv (Finset.orderEmbOfFin_mem I.1 I.2 v.succ)
        have hne' : (bigSet (m + Finsupp.single (Sum.inr jv) p) (I.1.erase jv)).Nonempty :=
          hbig_eq.symm ▸ hne
        have hmin' : (bigSet (m + Finsupp.single (Sum.inr jv) p) (I.1.erase jv)).min' hne' = j₀ := by
          simp only [j₀]
          revert hne'; rw [hbig_eq]; intro; rfl
        have hj₀_still : j₀ ∈ I.1.erase jv := by
          refine Finset.mem_erase.mpr ⟨?_, hj₀_in⟩
          rw [← he0]
          exact (Finset.orderEmbOfFin I.1 I.2).injective.ne (Fin.succ_ne_zero v).symm
        exact (congrArg ((-1 : ZMod p) ^ (v.succ : ℕ) • ·)
          (hTerm_eq_zero_of_min_mem (d + p) k (Nat.le_add_left p d)
            (m + Finsupp.single (Sum.inr jv) p) (hdeg_add _)
            ⟨I.1.erase jv, herase_mem v.succ⟩ hne' (hmin'.symm ▸ hj₀_still))).trans (smul_zero _)
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_smul]
      -- For u = 0: j₀ ∉ I.1.erase j₀, bigSet unchanged so min' = j₀, hTerm recovers (m, I)!
      have hbig0 : bigSet (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) 0)) p)
          (I.1.erase ((Finset.orderEmbOfFin I.1 I.2) 0)) = bigSet m I.1 :=
        hbig_add m I.1 _ (Finset.orderEmbOfFin_mem I.1 I.2 0)
      have hne0 : (bigSet (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) 0)) p)
          (I.1.erase ((Finset.orderEmbOfFin I.1 I.2) 0))).Nonempty :=
        hbig0.symm ▸ hne
      have hmin0 : (bigSet (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) 0)) p)
          (I.1.erase ((Finset.orderEmbOfFin I.1 I.2) 0))).min' hne0 = j₀ := by
        simp only [j₀]; revert hne0; rw [hbig0]; intro; rfl
      have hj₀_not : j₀ ∉ I.1.erase ((Finset.orderEmbOfFin I.1 I.2) 0) := by
        rw [show (Finset.orderEmbOfFin I.1 I.2) 0 = j₀ from he0]
        exact Finset.notMem_erase j₀ I.1
      have hm_rec : m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) 0)) p -
          Finsupp.single (Sum.inr j₀) p = m := by
        rw [show (Finset.orderEmbOfFin I.1 I.2) 0 = j₀ from he0]
        exact add_tsub_cancel_right m _
      have hI_rec : insert j₀ (I.1.erase ((Finset.orderEmbOfFin I.1 I.2) 0)) = I.1 := by
        rw [show (Finset.orderEmbOfFin I.1 I.2) 0 = j₀ from he0]
        exact Finset.insert_erase hj₀_in
      exact (hTerm_eq_basis_of_min_notMem (d + p) k (Nat.le_add_left p d)
          (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) 0)) p) (hdeg_add _)
          ⟨I.1.erase ((Finset.orderEmbOfFin I.1 I.2) 0), herase_mem 0⟩ hne0 j₀ hmin0 hj₀_not
          (by rw [hm_rec, hm]; omega) (by rw [hI_rec]; exact I.2)).trans
        (hcast_bt_pos (show d = d + p - p by omega) _ m hm_rec _ I.1 hI_rec
          (by rw [hm_rec, hm]; omega) hm)
    refine ⟨fun j₀' hne' hj₀' hj₀'_in => ?_, fun hpd => ?_⟩
    · have hEq : j₀' = j₀ := by rw [hj₀']
      exact hpart1 (hEq ▸ hj₀'_in)
    · by_cases hj₀_in : j₀ ∈ I.1
      · -- hTerm = 0 and part1 gives basisTerm!
        have hh0 : hTerm d (k + 1) hpd m hm I = 0 := by
          dsimp only [hTerm]
          rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hj₀_in)]
        rw [hh0, LinearMap.map_zero]
        have hzero_cast : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂),
            (heq ▸ (0 : faceTerm A n₁ (k + 1) S)) = 0 := by rintro _ _ rfl; rfl
        have hcast_symm : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (z : faceTerm A n₂ (k + 1) S),
            (heq ▸ (heq.symm ▸ z)) = z := by rintro _ _ rfl z; rfl
        rw [hzero_cast, zero_add, hpart1 hj₀_in]
        exact hcast_symm (show d + p - p = d by omega) (basisTerm d (k + 1) m hm I)
      · -- Case j₀ ∉ I.1: j₀ is strictly smaller than every j ∈ I.1, and p ≤ m (inr j₀)!
        have hp_j0 : p ≤ m (Sum.inr j₀) :=
          (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.resolve_right hj₀_in
        have hlt_all : ∀ j ∈ I.1, j₀ < j := fun j hj =>
          lt_of_le_of_ne (hmin_le j hj) (fun h => hj₀_in (h ▸ hj))
        have hins_card : (insert j₀ I.1).card = k + 2 := by
          rw [Finset.card_insert_of_notMem hj₀_in, show I.1.card = k + 1 from I.2]
        have hm_sub_rec : m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr j₀) p = m := by
          ext idx; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with h
          · subst h; omega
          · omega
        have hdeg_sub : (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) = d - p := by
          have hsum : m.sum (fun _ e => e) =
              (m - Finsupp.single (Sum.inr j₀) p).sum (fun _ e => e) + p := by
            conv_lhs => rw [← hm_sub_rec]
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
          omega
        have hdeg_sub_add : ∀ a : Fin t,
            (m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr a) p).sum (fun _ e => e) =
              d - p + p := fun a => by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hdeg_sub,
            Finsupp.sum_single_index rfl]
        have hins_erase_mem : ∀ w : Fin (k + 2),
            (insert j₀ I.1).erase ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) w) ∈
              powersetCard (Fin t) (k + 1) := fun w => by
          have := Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem (insert j₀ I.1) hins_card w)
          rw [hins_card] at this
          exact this
        -- Expand first term: koszulDiff (hTerm m I)
        have h1_eval :
            koszulDiff p A hwt (d - p) (k + 1) S (hTerm d (k + 1) hpd m hm I) =
            ∑ w : Fin (k + 2), (-1 : ZMod p) ^ (w : ℕ) •
              basisTerm (d - p + p) (k + 1)
                (m - Finsupp.single (Sum.inr j₀) p +
                  Finsupp.single (Sum.inr ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) w)) p)
                (hdeg_sub_add _)
                ⟨(insert j₀ I.1).erase ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) w),
                  hins_erase_mem w⟩ := by
          dsimp only [hTerm]
          rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_right_of_eq_false (eq_false hj₀_in),
            hkoszul_basis (d - p) (k + 1) (m - Finsupp.single (Sum.inr j₀) p) hdeg_sub]
        have hemb := orderEmbOfFin_insert_min hlt_all I.2
        have hd1 : d - p + p = d := by omega
        have hd2 : d + p - p = d := by omega
        have hcast_sum : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) {α : Type} (s : Finset α)
            (f : α → faceTerm A n₁ (k + 1) S),
            (hEq ▸ (∑ a ∈ s, f a)) = ∑ a ∈ s, (hEq ▸ f a) := by
          rintro n₁ _ rfl α s f; rfl
        have hcast_smul : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (c : ZMod p) (x : faceTerm A n₁ (k + 1) S),
            (hEq ▸ (c • x)) = c • (hEq ▸ x) := by
          rintro n₁ _ rfl c x; rfl
        have hcast_basis : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (m' : (Fin s ⊕ Fin t) →₀ ℕ)
            (hm' : m'.sum (fun _ e => e) = n₁) (J : powersetCard (Fin t) (k + 1)),
            (hEq ▸ basisTerm n₁ (k + 1) m' hm' J) = basisTerm n₂ (k + 1) m' (hEq ▸ hm') J := by
          rintro n₁ _ rfl m' hm' J; rfl
        have hbt_congr : ∀ {m₁ m₂ : (Fin s ⊕ Fin t) →₀ ℕ} (_ : m₁ = m₂)
            {I₁ I₂ : Finset (Fin t)} (_ : I₁ = I₂)
            {h1 : m₁.sum (fun _ e => e) = d} {h2 : m₂.sum (fun _ e => e) = d}
            {p1 : I₁ ∈ powersetCard (Fin t) (k + 1)} {p2 : I₂ ∈ powersetCard (Fin t) (k + 1)},
            basisTerm d (k + 1) m₁ h1 ⟨I₁, p1⟩ = basisTerm d (k + 1) m₂ h2 ⟨I₂, p2⟩ := by
          rintro _ _ rfl _ _ rfl _ _ _ _; rfl
        rw [h1_eval, hhk, hcast_sum hd1, hcast_sum hd2, Fin.sum_univ_succ]
        -- Term w = 0 of first sum equals basisTerm d (k + 1) m hm I!
        have hw0 : (hd1 ▸ ((-1 : ZMod p) ^ ((0 : Fin (k + 2)) : ℕ) •
            basisTerm (d - p + p) (k + 1)
              (m - Finsupp.single (Sum.inr j₀) p +
                Finsupp.single (Sum.inr ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) 0)) p)
              (hdeg_sub_add _)
              ⟨(insert j₀ I.1).erase ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) 0),
                hins_erase_mem 0⟩)) =
            basisTerm d (k + 1) m hm I := by
          rw [hcast_smul hd1, hcast_basis hd1 _ (hdeg_sub_add _) _, Fin.val_zero, pow_zero, one_smul]
          have h0_eq : (Finset.orderEmbOfFin (insert j₀ I.1) hins_card) 0 = j₀ := by
            rw [hemb]; rfl
          have hI_rec : (insert j₀ I.1).erase j₀ = I.1 := Finset.erase_insert hj₀_in
          exact hbt_congr
            ((congrArg (fun a => m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr a) p) h0_eq).trans hm_sub_rec)
            ((congrArg (Finset.erase (insert j₀ I.1)) h0_eq).trans hI_rec)
            (h1 := (hdeg_sub_add _).trans hd1) (h2 := hm)
        rw [hw0, add_assoc]
        suffices hcancel :
            (∑ u : Fin (k + 1), hd1 ▸ ((-1 : ZMod p) ^ (u.succ : ℕ) •
              basisTerm (d - p + p) (k + 1)
                (m - Finsupp.single (Sum.inr j₀) p +
                  Finsupp.single (Sum.inr ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) u.succ)) p)
                (hdeg_sub_add _)
                ⟨(insert j₀ I.1).erase ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) u.succ),
                  hins_erase_mem u.succ⟩)) +
            (∑ u : Fin (k + 1), hd2 ▸ ((-1 : ZMod p) ^ (u : ℕ) •
              hTerm (d + p) k (Nat.le_add_left p d)
                (m + Finsupp.single (Sum.inr ((Finset.orderEmbOfFin I.1 I.2) u)) p)
                (hdeg_add _)
                ⟨I.1.erase ((Finset.orderEmbOfFin I.1 I.2) u), herase_mem u⟩)) = 0 by
          rw [hcancel, add_zero]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun u _ => ?_
        set ju := (Finset.orderEmbOfFin I.1 I.2) u
        have hju_in : ju ∈ I.1 := Finset.orderEmbOfFin_mem I.1 I.2 u
        have hju_ne : ju ≠ j₀ := ne_of_gt (hlt_all ju hju_in)
        have hsucc_eq : (Finset.orderEmbOfFin (insert j₀ I.1) hins_card) u.succ = ju := by
          rw [hemb]; rfl
        -- Simplify second summand using bigSet invariance!
        have hbig_u : bigSet (m + Finsupp.single (Sum.inr ju) p) (I.1.erase ju) = bigSet m I.1 :=
          hbig_add m I.1 ju hju_in
        have hne_u : (bigSet (m + Finsupp.single (Sum.inr ju) p) (I.1.erase ju)).Nonempty :=
          hbig_u.symm ▸ hne
        have hmin_u : (bigSet (m + Finsupp.single (Sum.inr ju) p) (I.1.erase ju)).min' hne_u = j₀ := by
          simp only [j₀]; revert hne_u; rw [hbig_u]; intro; rfl
        have hj₀_not_u : j₀ ∉ I.1.erase ju := fun h => hj₀_in (Finset.mem_of_mem_erase h)
        have hm_comm : m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr ju) p =
            m + Finsupp.single (Sum.inr ju) p - Finsupp.single (Sum.inr j₀) p := by
          ext idx
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases h1 : Sum.inr j₀ = idx
          · subst h1
            have h2 : Sum.inr ju ≠ (Sum.inr j₀ : Fin s ⊕ Fin t) := fun h => hju_ne (Sum.inr.inj h)
            simp [h2]
          · simp [h1]
        have hI_comm : (insert j₀ I.1).erase ju = insert j₀ (I.1.erase ju) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxju, rfl | hxI⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxju, hxI⟩
          · rintro (rfl | ⟨hxju, hxI⟩)
            · exact ⟨hju_ne.symm, Or.inl rfl⟩
            · exact ⟨hxju, Or.inr hxI⟩
        have hdeg_ju_sub : (m + Finsupp.single (Sum.inr ju) p - Finsupp.single (Sum.inr j₀) p).sum
            (fun _ e => e) = d + p - p := by
          rw [← hm_comm, hdeg_sub_add]; omega
        have hdeg_ju_d : (m + Finsupp.single (Sum.inr ju) p - Finsupp.single (Sum.inr j₀) p).sum
            (fun _ e => e) = d := by
          rw [← hm_comm, hdeg_sub_add]; exact hd1
        have hcard_ju : insert j₀ (I.1.erase ju) ∈ powersetCard (Fin t) (k + 1) := by
          rw [← hI_comm, ← hsucc_eq]; exact hins_erase_mem u.succ
        have h2_eq : hd2 ▸ hTerm (d + p) k (Nat.le_add_left p d)
            (m + Finsupp.single (Sum.inr ju) p) (hdeg_add _) ⟨I.1.erase ju, herase_mem u⟩ =
            basisTerm d (k + 1) (m + Finsupp.single (Sum.inr ju) p - Finsupp.single (Sum.inr j₀) p)
              hdeg_ju_d ⟨insert j₀ (I.1.erase ju), hcard_ju⟩ :=
          (congrArg (hd2 ▸ ·)
            (hTerm_eq_basis_of_min_notMem (d + p) k (Nat.le_add_left p d)
              (m + Finsupp.single (Sum.inr ju) p) (hdeg_add _)
              ⟨I.1.erase ju, herase_mem u⟩ hne_u j₀ hmin_u hj₀_not_u
              hdeg_ju_sub hcard_ju)).trans
            (hcast_basis hd2 _ hdeg_ju_sub ⟨insert j₀ (I.1.erase ju), hcard_ju⟩)
        have h1_eq : hd1 ▸ ((-1 : ZMod p) ^ (u.succ : ℕ) •
            basisTerm (d - p + p) (k + 1)
              (m - Finsupp.single (Sum.inr j₀) p +
                Finsupp.single (Sum.inr ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) u.succ)) p)
              (hdeg_sub_add _)
              ⟨(insert j₀ I.1).erase ((Finset.orderEmbOfFin (insert j₀ I.1) hins_card) u.succ),
                hins_erase_mem u.succ⟩) =
            (-1 : ZMod p) ^ (u.succ : ℕ) •
            basisTerm d (k + 1) (m + Finsupp.single (Sum.inr ju) p - Finsupp.single (Sum.inr j₀) p)
              hdeg_ju_d ⟨insert j₀ (I.1.erase ju), hcard_ju⟩ :=
          (hcast_smul hd1 _ _).trans (congrArg _
            ((hcast_basis hd1 _ (hdeg_sub_add _) _).trans
              (hbt_congr
                ((congrArg (fun a => m - Finsupp.single (Sum.inr j₀) p + Finsupp.single (Sum.inr a) p) hsucc_eq).trans hm_comm)
                ((congrArg (Finset.erase (insert j₀ I.1)) hsucc_eq).trans hI_comm)
                (h1 := (hdeg_sub_add _).trans hd1) (h2 := hdeg_ju_d))))
        have h2_smul : hd2 ▸ ((-1 : ZMod p) ^ (u : ℕ) •
            hTerm (d + p) k (Nat.le_add_left p d)
              (m + Finsupp.single (Sum.inr ju) p) (hdeg_add _) ⟨I.1.erase ju, herase_mem u⟩) =
            (-1 : ZMod p) ^ (u : ℕ) •
            basisTerm d (k + 1) (m + Finsupp.single (Sum.inr ju) p - Finsupp.single (Sum.inr j₀) p)
              hdeg_ju_d ⟨insert j₀ (I.1.erase ju), hcard_ju⟩ :=
          (hcast_smul hd2 _ _).trans (congrArg _ h2_eq)
        have hsign0 : (-1 : ZMod p) ^ (u.succ : ℕ) + (-1 : ZMod p) ^ (u : ℕ) = 0 := by
          rw [Fin.val_succ, pow_succ]; ring
        exact (congrArg₂ (· + ·) h1_eq h2_smul).trans
          ((add_smul _ _ _).symm.trans ((congrArg (· • _) hsign0).trans (zero_smul _ _)))
  -- NOW DEDUCE ALL THREE CONCLUSIONS OF `face_koszul_exact` FROM `hhom_zero` AND `hhom_pos`!
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Surjectivity of koszulAug
    intro z
    rcases z with ⟨q, y, hy, hq⟩
    have hq' : Ideal.Quotient.mk (truncFaceIdeal p A S) y = q := hq
    subst hq'
    refine ⟨⟨Ideal.Quotient.mk (faceIdeal A S) y,
        ⟨y, hy, congrFun (Ideal.Quotient.mkₐ_eq_mk (ZMod p) (faceIdeal A S)) y⟩⟩ ⊗ₜ[ZMod p]
        (exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S)).symm 1, ?_⟩
    apply Subtype.ext
    rw [koszulAug_tmul, LinearEquiv.apply_symm_apply, one_smul]
    exact Ideal.Quotient.factor_mk _ y
  · -- 2. Exactness at k = 0 (ker koszulAug)
    intro x hx
    -- Write x = r ⊗ₜ e0 where e0 = zeroEquiv.symm 1
    let e0 : faceExt A 0 S := bQ.exteriorPower 0 ⟨∅, Finset.card_empty⟩
    have he0_val : exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S) e0 = 1 := by
      dsimp only [e0]
      rw [exteriorPower.basis_apply]
      exact exteriorPower.zeroEquiv_ιMulti _
    -- Extract r from x = r ⊗ₜ e0
    let r : facePolyDeg A D S :=
      (TensorProduct.rid (ZMod p) (facePolyDeg A D S))
        ((exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S)).toLinearMap.lTensor _ x)
    have hx_eq : x = r ⊗ₜ[ZMod p] e0 := by
      have hlin : (TensorProduct.mk (ZMod p) (facePolyDeg A D S) (faceExt A 0 S)).flip e0 ∘ₗ
          (TensorProduct.rid (ZMod p) (facePolyDeg A D S)).toLinearMap ∘ₗ
          (exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S)).toLinearMap.lTensor _ = LinearMap.id := by
        apply TensorProduct.ext'
        intro a e
        have he_eq : e = exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S) e • e0 := by
          apply (exteriorPower.zeroEquiv (ZMod p) (L ⧸ faceSpan A S)).injective
          rw [map_smul, he0_val, smul_eq_mul, mul_one]
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
          TensorProduct.rid_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.id_apply,
          TensorProduct.smul_tmul, ← he_eq]
      exact (LinearMap.congr_fun hlin x).symm
    -- From koszulAug x = 0, every monomial m ∈ (polyLift D r).support violates BoundedMonomial capT,
    -- hence has some j : Fin t with p ≤ m (Sum.inr j), so (bigSet m ∅).Nonempty!
    have hbig_all : ∀ m ∈ (polyLift D r).support, (bigSet m ∅).Nonempty := by
      intro m hm
      have hbmS : BoundedMonomial capS m := hpolyLift_bounded D r m hm
      have hnotT : ¬ BoundedMonomial capT m := by
        intro hbmT
        rcases r with ⟨q, y, hy, rfl⟩
        have hmemT : y ∈ truncFaceIdeal p A S := by
          have hval : Ideal.Quotient.mk (truncFaceIdeal p A S) y = 0 := by
            have h1 := congrArg Subtype.val hx
            rw [hx_eq, koszulAug_tmul, he0_val, one_smul] at h1
            exact h1
          exact Ideal.Quotient.eq_zero_iff_mem.mp hval
        have hφ_mem : φ y ∈ truncIdeal (ZMod p) capT := by
          rw [← hmap_truncIdeal]; exact Ideal.mem_map_of_mem φ.toRingHom hmemT
        have hc0 : (φ y).coeff m = 0 := (mem_truncIdeal_iff capT (φ y)).mp hφ_mem m hbmT
        have hne : (truncReduce (ZMod p) capS (φ y)).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
        rw [coeff_truncReduce] at hne
        simp [hbmS] at hne
        exact hne hc0
      simp only [BoundedMonomial, not_forall, not_lt] at hnotT
      rcases hnotT with ⟨idx, q, hq, hle⟩
      cases idx with
      | inl a => exact absurd (hbmS (Sum.inl a) q hq) (not_lt.mpr hle)
      | inr j =>
        injection hq with hqp; subst hqp
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl hle⟩⟩
    split_ifs with hN
    · -- 1 ≤ N implies p ≤ D; take y = homotopy D 0 hpd x!
      have hdiv : 1 ≤ D / p := le_trans hN (min_le_right _ _)
      have hpd : p ≤ D := by
        have := (Nat.le_div_iff_mul_le hp_pos).mp hdiv
        linarith
      refine ⟨homotopy D 0 hpd x, ?_⟩
      rw [hx_eq, hpoly_expand D r, TensorProduct.sum_tmul, map_sum, map_sum]
      have hcast_sum : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) {α : Type} (s : Finset α)
          (f : α → faceTerm A n₁ 0 S),
          (hEq ▸ (∑ a ∈ s, f a)) = ∑ a ∈ s, (hEq ▸ f a) := by rintro _ _ rfl _ _ _; rfl
      have hcast_smul : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (c : ZMod p) (z : faceTerm A n₁ 0 S),
          (hEq ▸ (c • z)) = c • (hEq ▸ z) := by rintro _ _ rfl _ _; rfl
      refine Eq.trans ?_ (hcast_sum (show D - p + p = D by omega).symm _ _).symm
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← TensorProduct.smul_tmul', map_smul, map_smul]
      refine Eq.trans ?_ (hcast_smul (show D - p + p = D by omega).symm _ _).symm
      congr 1
      have hbmS := hpolyLift_bounded D r m.1 m.2
      have hbig := hbig_all m.1 m.2
      change koszulDiff p A hwt (D - p) 0 S
        (homotopy D 0 hpd (basisTerm D 0 m.1 (hpolyLift_deg D r m.1 m.2) ⟨∅, hempty0⟩)) = _
      rw [hhomotopy_basis D 0 hpd m.1 (hpolyLift_deg D r m.1 m.2) hbmS,
        hhom_zero hpd m.1 (hpolyLift_deg D r m.1 m.2) hbig]
    · -- N = 0: either finrank L = 0 (so t = 0) or D < p! In either case, bigSet m ∅ is EMPTY,
      -- so (polyLift D r).support = ∅, hence r = 0, hence x = 0!
      have hempty : (polyLift D r).support = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        rcases hbig_all m hm with ⟨j, hj⟩
        have hp_le_j : p ≤ m (Sum.inr j) := (Finset.mem_filter.mp hj).2.resolve_right (Finset.notMem_empty j)
        have hdeg : m.sum (fun _ e => e) = D := hpolyLift_deg D r m hm
        have hle_D : m (Sum.inr j) ≤ D := by
          rw [← hdeg]
          exact Finset.single_le_sum (f := fun idx => m idx) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
        have h1_le_t : 1 ≤ t := Nat.succ_le_of_lt (Fin.pos j)
        have h1_le_dim : 1 ≤ Module.finrank (ZMod p) L := le_trans h1_le_t ht_le
        have h1_le_div : 1 ≤ D / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
        exact hN (le_min h1_le_dim h1_le_div)
      have hr0 : r = 0 := by
        rw [hpoly_expand D r]
        exact Finset.sum_eq_zero fun m _ =>
          absurd m.2 ((Finset.eq_empty_iff_forall_notMem.mp hempty) m.1)
      rw [hx_eq, hr0, TensorProduct.zero_tmul]
  · -- 3. Exactness at 1 ≤ k ≤ N!
    intro k hk1 hkN x hkx
    cases k with
    | zero => omega
    | succ k' =>
    -- Expand x in the basisTerm (D - p*(k'+1), k'+1) basis!
    have hx_expand : ∀ (z : faceTerm A (D - p * (k' + 1)) (k' + 1) S),
        ∃ (Ms : Finset ((Fin s ⊕ Fin t) →₀ ℕ))
          (hMs : ∀ m ∈ Ms, m.sum (fun _ e => e) = D - p * (k' + 1) ∧ BoundedMonomial capS m)
          (c : ((Fin s ⊕ Fin t) →₀ ℕ) → powersetCard (Fin t) (k' + 1) → ZMod p),
          z = ∑ m ∈ Ms.attach, ∑ I : powersetCard (Fin t) (k' + 1),
            c m.1 I • basisTerm (D - p * (k' + 1)) (k' + 1) m.1 (hMs m.1 m.2).1 I := by
      -- Prove directly by TensorProduct.inductionOn!
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r e =>
        refine ⟨(polyLift _ r).support,
          fun m hm => ⟨hpolyLift_deg _ r m hm, hpolyLift_bounded _ r m hm⟩,
          fun m I => (polyLift _ r).coeff m * (bQ.exteriorPower (k' + 1)).repr e I, ?_⟩
        conv_lhs => rw [hpoly_expand _ r, ← (bQ.exteriorPower (k' + 1)).sum_repr e]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [TensorProduct.tmul_smul, smul_smul]
      | add z₁ z₂ hz₁ hz₂ =>
        rcases hz₁ with ⟨M₁, hM₁, c₁, rfl⟩
        rcases hz₂ with ⟨M₂, hM₂, c₂, rfl⟩
        refine ⟨M₁ ∪ M₂, fun m hm => by
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact hM₁ m h1
            · exact hM₂ m h2,
          fun m I => (if m ∈ M₁ then c₁ m I else 0) + (if m ∈ M₂ then c₂ m I else 0), ?_⟩
        have hU : ∀ (M : Finset ((Fin s ⊕ Fin t) →₀ ℕ))
            (hM : ∀ m ∈ M, m.sum (fun _ e => e) = D - p * (k' + 1) ∧ BoundedMonomial capS m)
            (hsub : M ⊆ M₁ ∪ M₂) (c : ((Fin s ⊕ Fin t) →₀ ℕ) → powersetCard (Fin t) (k' + 1) → ZMod p),
            (∑ m ∈ M.attach, ∑ I : powersetCard (Fin t) (k' + 1),
              c m.1 I • basisTerm (D - p * (k' + 1)) (k' + 1) m.1 (hM m.1 m.2).1 I) =
            ∑ m ∈ (M₁ ∪ M₂).attach, ∑ I : powersetCard (Fin t) (k' + 1),
              (if m.1 ∈ M then c m.1 I else 0) •
                basisTerm (D - p * (k' + 1)) (k' + 1) m.1
                  (by
                    rcases Finset.mem_union.mp m.2 with h1 | h2
                    · exact (hM₁ m.1 h1).1
                    · exact (hM₂ m.1 h2).1) I := by
          intro M hM hsub c
          let g : ((Fin s ⊕ Fin t) →₀ ℕ) → faceTerm A (D - p * (k' + 1)) (k' + 1) S := fun m =>
            if hm : m.sum (fun _ e => e) = D - p * (k' + 1) then
              if m ∈ M then ∑ I : powersetCard (Fin t) (k' + 1), c m I • basisTerm _ _ m hm I
              else 0
            else 0
          have h1 : (∑ m ∈ M.attach, ∑ I : powersetCard (Fin t) (k' + 1),
              c m.1 I • basisTerm (D - p * (k' + 1)) (k' + 1) m.1 (hM m.1 m.2).1 I) =
              ∑ m ∈ M, g m := by
            rw [← Finset.sum_attach M]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [g, (hM m.1 m.2).1, m.2]
          have h2 : (∑ m ∈ (M₁ ∪ M₂).attach, ∑ I : powersetCard (Fin t) (k' + 1),
              (if m.1 ∈ M then c m.1 I else 0) •
                basisTerm (D - p * (k' + 1)) (k' + 1) m.1
                  (by rcases Finset.mem_union.mp m.2 with h1 | h2
                      · exact (hM₁ m.1 h1).1
                      · exact (hM₂ m.1 h2).1) I) =
              ∑ m ∈ M₁ ∪ M₂, g m := by
            rw [← Finset.sum_attach (M₁ ∪ M₂)]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hdeg : m.1.sum (fun _ e => e) = D - p * (k' + 1) := by
              rcases Finset.mem_union.mp m.2 with h1 | h2
              · exact (hM₁ m.1 h1).1
              · exact (hM₂ m.1 h2).1
            simp only [g, hdeg, ↓reduceDIte]
            split_ifs with hmM
            · rfl
            · simp
          rw [h1, h2]
          refine Finset.sum_subset hsub fun m _ hm_not => ?_
          simp [g, hm_not]
        rw [hU M₁ hM₁ Finset.subset_union_left c₁, hU M₂ hM₂ Finset.subset_union_right c₂,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [add_smul]
    obtain ⟨Ms, hMs, c, hx_sum⟩ := hx_expand x
    -- Note hkx says koszulDiff (D - p*(k'+1)) k' x = 0!
    have hkx' : koszulDiff p A hwt (D - p * (k' + 1)) k' S x = 0 := by
      simpa using hkx
    have hzero_cast_fn : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂),
        (hEq ▸ (0 : faceTerm A n₁ (k' + 1) S)) = 0 := by rintro _ _ rfl; rfl
    split_ifs with hklt
    · -- k' + 1 < N, so p ≤ D - p*(k' + 1) and take y = homotopy (D - p*(k'+1)) (k'+1) x!
      have hdiv : k' + 2 ≤ D / p := le_trans hklt (min_le_right _ _)
      have hpk2 : p * (k' + 2) ≤ D := by
        have := (Nat.le_div_iff_mul_le hp_pos).mp hdiv
        linarith
      have hpk2' : p * (k' + 1) + p = p * (k' + 2) := by ring
      have hpd : p ≤ D - p * (k' + 1) := by omega
      have hdeg_eq : D - p * (k' + 2) = D - p * (k' + 1) - p := by omega
      -- Compute koszulDiff (homotopy x) = x using hhom_pos!
      have hmain : (show D - p * (k' + 1) - p + p = D - p * (k' + 1) by omega) ▸
          koszulDiff p A hwt (D - p * (k' + 1) - p) (k' + 1) S
            (homotopy (D - p * (k' + 1)) (k' + 1) hpd x) = x := by
        have hzero2 : homotopy (D - p * (k' + 1) + p) k' (Nat.le_add_left p _)
            (koszulDiff p A hwt (D - p * (k' + 1)) k' S x) = 0 := by rw [hkx', map_zero]
        have hzero2_cast : ((show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) ▸
            homotopy (D - p * (k' + 1) + p) k' (Nat.le_add_left p _)
              (koszulDiff p A hwt (D - p * (k' + 1)) k' S x)) = 0 := by
          rw [hzero2, hzero_cast_fn]
        have hadd0 : ((show D - p * (k' + 1) - p + p = D - p * (k' + 1) by omega) ▸
            koszulDiff p A hwt (D - p * (k' + 1) - p) (k' + 1) S
              (homotopy (D - p * (k' + 1)) (k' + 1) hpd x)) =
            ((show D - p * (k' + 1) - p + p = D - p * (k' + 1) by omega) ▸
              koszulDiff p A hwt (D - p * (k' + 1) - p) (k' + 1) S
                (homotopy (D - p * (k' + 1)) (k' + 1) hpd x)) + 0 := (add_zero _).symm
        rw [hadd0, ← hzero2_cast]
        conv_lhs => rw [hx_sum]
        conv_rhs => rw [hx_sum]
        simp only [map_sum, map_smul]
        have hcast_sum : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) {α : Type} (s : Finset α)
            (f : α → faceTerm A n₁ (k' + 1) S),
            (hEq ▸ (∑ a ∈ s, f a)) = ∑ a ∈ s, (hEq ▸ f a) := by rintro _ _ rfl _ _ _; rfl
        have hcast_smul : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (a : ZMod p) (z : faceTerm A n₁ (k' + 1) S),
            (hEq ▸ (a • z)) = a • (hEq ▸ z) := by rintro _ _ rfl _ _; rfl
        refine Eq.trans (congrArg₂ (· + ·)
          (hcast_sum (show D - p * (k' + 1) - p + p = D - p * (k' + 1) by omega) _ _)
          (hcast_sum (show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) _ _)) ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Eq.trans (congrArg₂ (· + ·)
          (hcast_sum (show D - p * (k' + 1) - p + p = D - p * (k' + 1) by omega) _ _)
          (hcast_sum (show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) _ _)) ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        refine Eq.trans (congrArg₂ (· + ·)
          (hcast_smul (show D - p * (k' + 1) - p + p = D - p * (k' + 1) by omega) _ _)
          (hcast_smul (show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) _ _)) ?_
        rw [← smul_add]
        congr 1
        rw [hhomotopy_basis _ _ hpd m.1 (hMs m.1 m.2).1 (hMs m.1 m.2).2 I]
        exact (hhom_pos (D - p * (k' + 1)) k' m.1 (hMs m.1 m.2).1 (hMs m.1 m.2).2 I).2 hpd
      refine ⟨hdeg_eq.symm ▸ homotopy (D - p * (k' + 1)) (k' + 1) hpd x, ?_⟩
      -- Cast hmain along hdeg_eq!
      have hstep : ∀ {d₁ d₂ D0 : ℕ} (hd12 : d₁ = d₂) (hd2 : d₂ + p = D0) (hd1 : d₁ + p = D0)
          (y : faceTerm A d₁ (k' + 2) S) (x0 : faceTerm A D0 (k' + 1) S),
          (hd1 ▸ koszulDiff p A hwt d₁ (k' + 1) S y) = x0 →
          koszulDiff p A hwt d₂ (k' + 1) S (hd12 ▸ y) = hd2.symm ▸ x0 := by
        rintro d₁ _ D0 rfl hd2 hd1 y x0 hy
        subst hd2
        exact hy
      exact hstep hdeg_eq.symm (by omega) (by omega) _ x hmain
    · -- k' + 1 = N! Show EVERY (m, I) in the expansion of x MUST have j₀ ∈ I.1!
      have hk_eq : k' + 1 = N := by omega
      have hzero2 : homotopy (D - p * (k' + 1) + p) k' (Nat.le_add_left p _)
          (koszulDiff p A hwt (D - p * (k' + 1)) k' S x) = 0 := by rw [hkx', map_zero]
      have hcast_sum : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) {α : Type} (s : Finset α)
          (f : α → faceTerm A n₁ (k' + 1) S),
          (hEq ▸ (∑ a ∈ s, f a)) = ∑ a ∈ s, (hEq ▸ f a) := by rintro _ _ rfl _ _ _; rfl
      have hcast_smul : ∀ {n₁ n₂ : ℕ} (hEq : n₁ = n₂) (a : ZMod p) (z : faceTerm A n₁ (k' + 1) S),
          (hEq ▸ (a • z)) = a • (hEq ▸ z) := by rintro _ _ rfl _ _; rfl
      -- Apply (d + p - p = d) ▸ hzero2 and expand via hhom_pos.1!
      have hzero_cast : ((show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) ▸
          homotopy (D - p * (k' + 1) + p) k' (Nat.le_add_left p _)
            (koszulDiff p A hwt (D - p * (k' + 1)) k' S x)) = 0 := by
        rw [hzero2, hzero_cast_fn]
      symm
      rw [← hzero_cast]
      conv_lhs => rw [hx_sum]
      conv_rhs => rw [hx_sum]
      simp only [map_sum, map_smul]
      refine (hcast_sum (show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) _ _).trans ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      refine (hcast_sum (show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) _ _).trans ?_
      refine Finset.sum_congr rfl fun I _ => ?_
      refine (hcast_smul (show D - p * (k' + 1) + p - p = D - p * (k' + 1) by omega) _ _).trans ?_
      congr 1
      have hne : (bigSet m.1 I.1).Nonempty := by
        rcases Finset.card_pos.mp (by rw [I.2]; omega) with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hj⟩⟩
      set j₀ := (bigSet m.1 I.1).min' hne
      have hj₀_in : j₀ ∈ I.1 := by
        by_contra hj₀_not
        have hp_j0 : p ≤ m.1 (Sum.inr j₀) :=
          (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.resolve_right hj₀_not
        -- Then insert j₀ I.1 has size k' + 2 ≤ t ≤ finrank L AND p*(k' + 2) ≤ D!
        have hcard_le : k' + 2 ≤ t := by
          have h1 : (insert j₀ I.1).card ≤ (Finset.univ : Finset (Fin t)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          rw [Finset.card_insert_of_notMem hj₀_not, I.2, Finset.card_fin] at h1
          exact h1
        have hdim_le : k' + 2 ≤ Module.finrank (ZMod p) L := le_trans hcard_le ht_le
        have hdeg_le : p ≤ D - p * (k' + 1) := by
          have h1 : m.1 (Sum.inr j₀) ≤ m.1.sum (fun _ e => e) :=
            Finset.single_le_sum (f := fun idx => m.1 idx) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr (by omega))
          rw [(hMs m.1 m.2).1] at h1
          omega
        have hpk_le : p * (k' + 1) ≤ D := by
          have := le_trans (le_of_eq hk_eq) (min_le_right (Module.finrank (ZMod p) L) (D / p))
          have h2 := (Nat.le_div_iff_mul_le hp_pos).mp this
          linarith
        have hmul_eq : (k' + 2) * p = p * (k' + 1) + p := by ring
        have hdiv_le : k' + 2 ≤ D / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
        have hN_ge : k' + 2 ≤ N := le_min hdim_le hdiv_le
        omega
      have h1 := (hhom_pos (D - p * (k' + 1)) k' m.1 (hMs m.1 m.2).1 (hMs m.1 m.2).2 I).1 j₀ hne rfl hj₀_in
      rw [h1]
      have hcast_cancel : ∀ {n₁ n₂ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₁)
          (z : faceTerm A n₁ (k' + 1) S), h₂ ▸ h₁ ▸ z = z := by
        rintro _ _ rfl _ z; rfl
      exact hcast_cancel _ _ _

end FaceExactness

/-! ## Section 4: Diagonal Cohomology Theorem (`eq:diagonal` in Section 3.2) -/

section DiagonalCohomology

variable (p : ℕ) [Fact p.Prime] {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
  [Module.Finite (ZMod p) L]

omit [Module.Finite (ZMod p) L] in
private noncomputable def koszulAugKerRes (A : WeightedList (ZMod p) L)
    (D : ℕ) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    LinearMap.ker (koszulAug p A D S) →ₗ[ZMod p] LinearMap.ker (koszulAug p A D T) :=
  (faceTermRes A D 0 hST).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← koszulAug_natural p A D hST x, hx, map_zero]

omit [Module.Finite (ZMod p) L] in
private noncomputable def koszulAugKerFaceSystem (A : WeightedList (ZMod p) L)
    (D : ℕ) : FaceSystem (ZMod p) A.len where
  valid := IsFace A
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => ↥(LinearMap.ker (koszulAug p A D S))
  addCommGroup := fun S =>
    @Submodule.addCommGroup (ZMod p) (faceTerm A D 0 S) _
      (@TensorProduct.addCommGroup (ZMod p) _ (facePolyDeg A D S) (faceExt A 0 S)
        ((facePolyDeg A D S).addCommGroup) _ _ _)
      TensorProduct.instModule (LinearMap.ker (koszulAug p A D S))
  module := fun S => (LinearMap.ker (koszulAug p A D S)).module
  res := fun hST => koszulAugKerRes p A D hST
  res_id := fun S x => Subtype.ext (faceTermRes_id A D 0 S x.1)
  res_comp := fun h₁ h₂ x => Subtype.ext (faceTermRes_comp A D 0 h₁ h₂ x.1)

omit [Module.Finite (ZMod p) L] in
private noncomputable def koszulKerRes (A : WeightedList (ZMod p) L)
    (hwt : ∀ i, A.wt i ≤ p) (d k : ℕ) {S T : Finset (Fin A.len)} (hST : S ⊆ T) :
    LinearMap.ker (koszulDiff p A hwt d k S) →ₗ[ZMod p] LinearMap.ker (koszulDiff p A hwt d k T) :=
  (faceTermRes A d (k + 1) hST).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← koszulDiff_natural p A hwt d k hST x, hx, map_zero]

omit [Module.Finite (ZMod p) L] in
private noncomputable def koszulKerFaceSystem (A : WeightedList (ZMod p) L)
    (hwt : ∀ i, A.wt i ≤ p) (d k : ℕ) : FaceSystem (ZMod p) A.len where
  valid := IsFace A
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => ↥(LinearMap.ker (koszulDiff p A hwt d k S))
  addCommGroup := fun S =>
    @Submodule.addCommGroup (ZMod p) (faceTerm A d (k + 1) S) _
      (@TensorProduct.addCommGroup (ZMod p) _ (facePolyDeg A d S) (faceExt A (k + 1) S)
        ((facePolyDeg A d S).addCommGroup) _ _ _)
      TensorProduct.instModule (LinearMap.ker (koszulDiff p A hwt d k S))
  module := fun S => (LinearMap.ker (koszulDiff p A hwt d k S)).module
  res := fun hST => koszulKerRes p A hwt d k hST
  res_id := fun S x => Subtype.ext (faceTermRes_id A d (k + 1) S x.1)
  res_comp := fun h₁ h₂ x => Subtype.ext (faceTermRes_comp A d (k + 1) h₁ h₂ x.1)

private lemma exists_ses_of_facewise' {K' : Type uK} [Field K'] {n : ℕ}
    {F : FaceSystem.{uK, u} K' n} {G : FaceSystem.{uK, v} K' n} {H : FaceSystem.{uK, w} K' n}
    (hFG : F.valid = G.valid) (hGH : G.valid = H.valid)
    (φ : ∀ S, F.term S →ₗ[K'] G.term S)
    (ψ : ∀ S, G.term S →ₗ[K'] H.term S)
    (hφ_comm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) x, G.res hST (φ S x) = φ T (F.res hST x))
    (hψ_comm : ∀ {S T : Finset (Fin n)} (hST : S ⊆ T) x, H.res hST (ψ S x) = ψ T (G.res hST x))
    (hses : ∀ S, G.valid S →
      Function.Injective (φ S) ∧ Function.Surjective (ψ S) ∧
        ∀ x : G.term S, ψ S x = 0 ↔ ∃ a : F.term S, φ S a = x) :
    ∃ (f : CochainMap F.toCochainComplex G.toCochainComplex)
      (g : CochainMap G.toCochainComplex H.toCochainComplex),
      IsShortExact f g :=
  ⟨FaceSystem.mapOfFacewise hFG φ hφ_comm,
    FaceSystem.mapOfFacewise hGH ψ hψ_comm,
    FaceSystem.shortExact_of_facewise hFG hGH φ ψ hφ_comm hψ_comm hses⟩

set_option maxHeartbeats 600000 in
/-- **Diagonal Cohomology Theorem (Section 3.2, eq. 3.3)**:
If `H^0(\overline{C}_D(A; L)) ≠ 0` and all weights satisfy `A.wt i ≤ p`,
then there exists `q ≤ min (finrank L) (D / p)` (so `p * q ≤ D`) such that
`H^q(C_{D - p*q, q}(A; L)) ≠ 0`. -/
theorem exists_diagonal_cohom
    (A : WeightedList (ZMod p) L) (hwt : ∀ i, A.wt i ≤ p)
    (D : ℕ)
    (h0 : HasNonzeroCohom (truncFaceComplex p A D) 0) :
    ∃ q : ℕ, p * q ≤ D ∧ q ≤ Module.finrank (ZMod p) L ∧
      HasNonzeroCohom (faceComplex A (D - p * q) q) q := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set N := min (Module.finrank (ZMod p) L) (D / p)
  -- Define the family of FaceSystems X_k = faceSystem A (D - p*k) k and image/kernel FaceSystems Z_k!
  let Xsys : ℕ → FaceSystem (ZMod p) A.len := fun k => faceSystem A (D - p * k) k
  -- For k = 0: Z_0 = truncFaceSystem p A D;
  -- For 1 ≤ k ≤ N: Z_k has facewise term = ker (koszulDiff (D - p*(k-1)) (k-2)) (for k ≥ 2) or ker (koszulAug) (for k = 1),
  -- which equals range (koszulDiff (D - p*k) (k-1))!
  -- Actually, defining Z_k uniformly as a sub-FaceSystem of X_{k-1} (for k ≥ 1):
  --   for k = 0: Z_0 = truncFaceSystem p A D
  --   for k = 1: Z_1(S) = ker (koszulAug p A D S) ≤ faceTerm A D 0 S
  --   for k = m + 2: Z_{m+2}(S) = ker (koszulDiff p A hwt (D - p*(m+1)) m S) ≤ faceTerm A (D - p*(m+1)) (m+1) S
  let Zsys : ℕ → FaceSystem (ZMod p) A.len := fun k =>
    match k with
    | 0 => truncFaceSystem p A D
    | 1 => koszulAugKerFaceSystem p A D
    | m + 2 => koszulKerFaceSystem p A hwt (D - p * (m + 1)) m
  have hZvalid : ∀ k, (Zsys k).valid = IsFace A := fun k => by
    cases k with
    | zero => rfl
    | succ k' => cases k' <;> rfl
  -- Prove Z_{N+1} is subsingleton on every valid face S!
  have hZN : ∀ j, Subsingleton ((Zsys (N + 1)).toCochainComplex.obj j) := by
    intro j
    refine ⟨fun a b => ?_⟩
    funext S
    have hS_face : IsFace A S.1 := hZvalid (N + 1) ▸ S.2.2
    have hex := face_koszul_exact p A hwt D S.1 hS_face
    have hSub : ∀ n, n = N → Subsingleton ((Zsys (n + 1)).term S.1) := by
      intro n hn
      cases n with
      | zero =>
        change Subsingleton ↥(LinearMap.ker (koszulAug p A D S.1))
        refine ⟨fun u v => Subtype.ext ?_⟩
        have hu := hex.2.1 u.1 (LinearMap.mem_ker.mp u.2)
        have hv := hex.2.1 v.1 (LinearMap.mem_ker.mp v.2)
        have hnot1 : ¬ 1 ≤ min (Module.finrank (ZMod p) L) (D / p) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot1)] at hu hv
        rw [hu, hv]
      | succ m =>
        change Subsingleton ↥(LinearMap.ker (koszulDiff p A hwt (D - p * (m + 1)) m S.1))
        refine ⟨fun u v => Subtype.ext ?_⟩
        have hnotlt : ¬ (m + 1) < min (Module.finrank (ZMod p) L) (D / p) := by omega
        have h1 : 1 ≤ m + 1 := by omega
        have hle : m + 1 ≤ min (Module.finrank (ZMod p) L) (D / p) := by omega
        have hu := hex.2.2 (m + 1) h1 hle u.1 (by simp [LinearMap.mem_ker.mp u.2])
        have hv := hex.2.2 (m + 1) h1 hle v.1 (by simp [LinearMap.mem_ker.mp v.2])
        rw [dite_eq_right_of_eq_false (eq_false hnotlt)] at hu hv
        rw [hu, hv]
    exact (hSub N rfl).elim (a S) (b S)
  -- For each k ≤ N, build facewise SES 0 → Z_{k+1} -f_k→ X_k -g_k→ Z_k → 0!
  have hSES_all : ∀ k (hk : k ≤ N),
      ∃ (fk : CochainMap (Zsys (k + 1)).toCochainComplex (Xsys k).toCochainComplex)
        (gk : CochainMap (Xsys k).toCochainComplex (Zsys k).toCochainComplex),
        IsShortExact fk gk := by
    intro k hk
    cases k with
    | zero =>
      -- 0 → ker(aug) → X_0 → truncFace → 0
      refine exists_ses_of_facewise' (F := Zsys 1) (G := Xsys 0) (H := Zsys 0) rfl rfl
        (fun S => (LinearMap.ker (koszulAug p A D S)).subtype)
        (fun S => koszulAug p A D S)
        (fun _ _ => rfl)
        (fun hST x => koszulAug_natural p A D hST x) ?_
      intro S hS
      have hex := face_koszul_exact p A hwt D S hS
      exact ⟨Subtype.val_injective, hex.1, fun x =>
        ⟨fun hx => ⟨⟨x, LinearMap.mem_ker.mpr hx⟩, rfl⟩,
          fun ⟨a, ha⟩ => by cases ha; exact (LinearMap.mem_ker (f := koszulAug p A D S)).mp a.2⟩⟩
    | succ m =>
      -- 1 ≤ m + 1 ≤ N, so p * (m + 1) ≤ D and D - p*(m+1) + p = D - p*m!
      have hpm1 : p * (m + 1) ≤ D := by
        have hdiv : m + 1 ≤ D / p := le_trans hk (min_le_right _ _)
        have := (Nat.le_div_iff_mul_le hp_pos).mp hdiv
        linarith
      have hdeg_add : D - p * (m + 1) + p = D - p * m := by
        have hmul : p * (m + 1) = p * m + p := by ring
        omega
      let eDeg : ∀ S, faceTerm A (D - p * (m + 1) + p) m S ≃ₗ[ZMod p] faceTerm A (D - p * m) m S :=
        fun S => TensorProduct.congr
          (LinearEquiv.ofEq _ _ (congrArg (fun d => facePolyDeg A d S) hdeg_add))
          (LinearEquiv.refl (ZMod p) (faceExt A m S))
      have heDeg_cast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (S : Finset (Fin A.len)) (x : faceTerm A d₁ m S),
          TensorProduct.congr
            (LinearEquiv.ofEq _ _ (congrArg (fun d => facePolyDeg A d S) hd))
            (LinearEquiv.refl (ZMod p) (faceExt A m S)) x = hd ▸ x := by
        rintro d₁ _ rfl S x
        induction x using TensorProduct.inductionOn with
        | tmul r e => rfl
        | add a b ha hb => rw [map_add, ha, hb]
      have heDeg_res : ∀ {S T} (hST : S ⊆ T) (x : faceTerm A (D - p * (m + 1) + p) m S),
          faceTermRes A (D - p * m) m hST (eDeg S x) = eDeg T (faceTermRes A (D - p * (m + 1) + p) m hST x) := by
        intro S T hST x
        dsimp only [eDeg]
        rw [heDeg_cast hdeg_add, heDeg_cast hdeg_add]
        have hres_cast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (y : faceTerm A d₁ m S),
            faceTermRes A d₂ m hST (hd ▸ y) = hd ▸ (faceTermRes A d₁ m hST y) := by
          rintro _ _ rfl y; rfl
        exact hres_cast hdeg_add x
      cases m with
      | zero =>
        have haug_cast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (S : Finset (Fin A.len)) (y : faceTerm A d₁ 0 S),
            koszulAug p A d₁ S y = 0 → koszulAug p A d₂ S (hd ▸ y) = 0 := by
          rintro _ _ rfl _ _ h; exact h
        let gS : ∀ S, (Xsys 1).term S →ₗ[ZMod p] (Zsys 1).term S := fun S =>
          ((eDeg S).toLinearMap ∘ₗ koszulDiff p A hwt (D - p * 1) 0 S).codRestrict
            (LinearMap.ker (koszulAug p A D S))
            (fun x => by
              rw [LinearMap.mem_ker]
              dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eDeg]
              rw [heDeg_cast hdeg_add]
              exact haug_cast hdeg_add S _ (koszulAug_comp_koszulDiff p A hwt (D - p * 1) S x))
        have hg_comm : ∀ {S T} (hST : S ⊆ T) (x : (Xsys 1).term S),
            (Zsys 1).res hST (gS S x) = gS T ((Xsys 1).res hST x) := by
          intro S T hST x
          let x' : faceTerm A (D - p * 1) 1 S := x
          apply Subtype.ext
          change faceTermRes A (D - p * 0) 0 hST (eDeg S (koszulDiff p A hwt (D - p * 1) 0 S x')) =
            eDeg T (koszulDiff p A hwt (D - p * 1) 0 T (faceTermRes A (D - p * 1) 1 hST x'))
          rw [heDeg_res, koszulDiff_natural]
        refine exists_ses_of_facewise' (F := Zsys 2) (G := Xsys 1) (H := Zsys 1) rfl rfl
          (fun S => (LinearMap.ker (koszulDiff p A hwt (D - p * 1) 0 S)).subtype)
          gS (fun _ _ => rfl) hg_comm ?_
        intro S hS
        have hex := face_koszul_exact p A hwt D S hS
        refine ⟨Subtype.val_injective, ?_, ?_⟩
        · intro z
          have h1N : 1 ≤ N := hk
          have hker := hex.2.1 z.1 (LinearMap.mem_ker.mp z.2)
          rw [dite_eq_left_of_eq_true (eq_true h1N)] at hker
          rcases hker with ⟨y, hy⟩
          let hy' : faceTerm A (D - p * 1) 1 S := (show D - p = D - p * 1 by omega) ▸ y
          refine ⟨hy', Subtype.ext ?_⟩
          change eDeg S (koszulDiff p A hwt (D - p * 1) 0 S hy') = z.1
          dsimp only [eDeg, hy']
          rw [heDeg_cast hdeg_add]
          have hcast_hy : ∀ {d₁ d₂ d₃ : ℕ} (h12 : d₁ = d₂) (h23 : d₂ + p = d₃)
              (h13 : d₁ + p = d₃) (y : faceTerm A d₁ 1 S) (z0 : faceTerm A d₃ 0 S),
              koszulDiff p A hwt d₁ 0 S y = h13.symm ▸ z0 →
              h23 ▸ koszulDiff p A hwt d₂ 0 S (h12 ▸ y) = z0 := by
            rintro d₁ _ _ rfl h23 h13 y z0 hy
            subst h23
            exact hy
          exact hcast_hy (show D - p = D - p * 1 by omega) hdeg_add
            (show D - p + p = D - p * 0 by omega) y z.1 hy
        · intro x
          constructor
          · intro hgx
            have h0 : koszulDiff p A hwt (D - p * 1) 0 S x = 0 := by
              apply (eDeg S).injective
              rw [LinearEquiv.map_zero (eDeg S)]
              exact congrArg Subtype.val hgx
            exact ⟨⟨x, LinearMap.mem_ker.mpr h0⟩, rfl⟩
          · rintro ⟨a, rfl⟩
            apply Subtype.ext
            change eDeg S (koszulDiff p A hwt (D - p * 1) 0 S a.1) = 0
            rw [LinearMap.mem_ker.mp a.2, LinearEquiv.map_zero (eDeg S)]
      | succ m' =>
        have hdiff_cast : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (S : Finset (Fin A.len))
            (y : faceTerm A d₁ (m' + 1) S),
            koszulDiff p A hwt d₁ m' S y = 0 → koszulDiff p A hwt d₂ m' S (hd ▸ y) = 0 := by
          rintro _ _ rfl _ _ h; exact h
        let gS : ∀ S, (Xsys (m' + 2)).term S →ₗ[ZMod p] (Zsys (m' + 2)).term S := fun S =>
          ((eDeg S).toLinearMap ∘ₗ koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) S).codRestrict
            (LinearMap.ker (koszulDiff p A hwt (D - p * (m' + 1)) m' S))
            (fun x => by
              rw [LinearMap.mem_ker]
              dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eDeg]
              rw [heDeg_cast hdeg_add]
              exact hdiff_cast hdeg_add S _ (koszulDiff_comp_koszulDiff p A hwt (D - p * (m' + 2)) m' S x))
        have hg_comm : ∀ {S T} (hST : S ⊆ T) (x : (Xsys (m' + 2)).term S),
            (Zsys (m' + 2)).res hST (gS S x) = gS T ((Xsys (m' + 2)).res hST x) := by
          intro S T hST x
          let x' : faceTerm A (D - p * (m' + 2)) (m' + 2) S := x
          apply Subtype.ext
          change faceTermRes A (D - p * (m' + 1)) (m' + 1) hST
              (eDeg S (koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) S x')) =
            eDeg T (koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) T
              (faceTermRes A (D - p * (m' + 2)) (m' + 2) hST x'))
          rw [heDeg_res, koszulDiff_natural]
        refine exists_ses_of_facewise' (F := Zsys (m' + 3)) (G := Xsys (m' + 2)) (H := Zsys (m' + 2)) rfl rfl
          (fun S => (LinearMap.ker (koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) S)).subtype)
          gS (fun _ _ => rfl) hg_comm ?_
        intro S hS
        have hex := face_koszul_exact p A hwt D S hS
        refine ⟨Subtype.val_injective, ?_, ?_⟩
        · intro z
          have hmlt : m' + 1 < N := by omega
          have hker := hex.2.2 (m' + 1) (by omega) (by omega) z.1 (by simpa using LinearMap.mem_ker.mp z.2)
          rw [dite_eq_left_of_eq_true (eq_true hmlt)] at hker
          rcases hker with ⟨y, hy⟩
          refine ⟨y, Subtype.ext ?_⟩
          change eDeg S (koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) S y) = z.1
          dsimp only [eDeg]
          rw [heDeg_cast hdeg_add]
          have hcast_symm : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (y : faceTerm A d₁ (m' + 1) S)
              (z0 : faceTerm A d₂ (m' + 1) S), y = hd.symm ▸ z0 → hd ▸ y = z0 := by
            rintro _ _ rfl y z0 hy; exact hy
          exact hcast_symm hdeg_add _ z.1 hy
        · intro x
          constructor
          · intro hgx
            have h0 : koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) S x = 0 := by
              apply (eDeg S).injective
              rw [LinearEquiv.map_zero (eDeg S)]
              exact congrArg Subtype.val hgx
            exact ⟨⟨x, LinearMap.mem_ker.mpr h0⟩, rfl⟩
          · rintro ⟨a, rfl⟩
            apply Subtype.ext
            change eDeg S (koszulDiff p A hwt (D - p * (m' + 2)) (m' + 1) S a.1) = 0
            rw [LinearMap.mem_ker.mp a.2, LinearEquiv.map_zero (eDeg S)]
  choose fk gk hses using hSES_all
  have hZ0 : HasNonzeroCohom (Zsys 0).toCochainComplex 0 := h0
  obtain ⟨q, hqN, hXq⟩ := CochainComplex.exists_diagonal_of_resolution
    (fun k => (Xsys k).toCochainComplex) (fun k => (Zsys k).toCochainComplex)
    N hZN fk gk hses hZ0
  have hq_dim : q ≤ Module.finrank (ZMod p) L := le_trans hqN (min_le_left _ _)
  have hq_div : q ≤ D / p := le_trans hqN (min_le_right _ _)
  have hpq : p * q ≤ D := by
    have := (Nat.le_div_iff_mul_le hp_pos).mp hq_div
    linarith
  exact ⟨q, hpq, hq_dim, hXq⟩

end DiagonalCohomology

end AJTF7

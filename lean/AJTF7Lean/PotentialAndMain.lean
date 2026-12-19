module

public import AJTF7Lean.PivotAndRoot
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace AJTF7

open Module
open scoped Classical

universe uK u

/-! ## Section 1: Minimal Vanishing Sublist and Full Projected List -/

section MinAndFullProj

variable (p : ℕ) [Fact p.Prime]

lemma prodForms_nil_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V] :
    prodForms p ([] : List V) ≠ 0 := by
  let b := Module.finBasis (ZMod p) V
  rw [prodForms_ne_zero_iff_basis p b]
  refine ⟨0, fun _ => (Fact.out : p.Prime).pos, ?_⟩
  simp

/-- Every vanishing list of forms contains an inclusion-minimal vanishing sublist (which is nonempty). -/
lemma exists_minimal_vanishing_sublist {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Module.Finite (ZMod p) V]
    (E : List V) (h_zero : prodForms p E = 0) :
    ∃ E' : List V, E'.Sublist E ∧ E' ≠ [] ∧ prodForms p E' = 0 ∧
      ∀ E'' : List V, E''.Sublist E' → E''.length < E'.length → prodForms p E'' ≠ 0 := by
  suffices h : ∀ n : ℕ, ∀ L : List V, L.length = n → prodForms p L = 0 →
      ∃ E' : List V, E'.Sublist L ∧ E' ≠ [] ∧ prodForms p E' = 0 ∧
        ∀ E'' : List V, E''.Sublist E' → E''.length < E'.length → prodForms p E'' ≠ 0 by
    exact h E.length E rfl h_zero
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hL0
    by_cases hmin : ∀ E'' : List V, E''.Sublist L → E''.length < L.length → prodForms p E'' ≠ 0
    · refine ⟨L, List.Sublist.refl L, ?_, hL0, hmin⟩
      intro hnil
      subst hnil
      exact prodForms_nil_ne_zero p hL0
    · push Not at hmin
      rcases hmin with ⟨E'', hsub, hlt, hE''0⟩
      obtain ⟨E', hE'sub, hE'ne, hE'0, hE'min⟩ := ih E''.length (by omega) E'' rfl hE''0
      exact ⟨E', hE'sub.trans hsub, hE'ne, hE'0, hE'min⟩

/-- Full projected list of `E` in `V ⧸ W` (all labels outside `W`, mapped by `mkQ W`, retaining multiplicity). -/
noncomputable def fullProj (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : List V) (W : Submodule K V) : List (V ⧸ W) :=
  (E.filter (fun v => decide (v ∉ W))).map (Submodule.mkQ W)

lemma fullProj_ne_zero (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : List V) (W : Submodule K V) :
    ∀ q ∈ fullProj K E W, q ≠ 0 := by
  intro q hq h0
  rcases List.mem_map.mp hq with ⟨v, hv, rfl⟩
  have hvW : v ∉ W := by simpa using (List.mem_filter.mp hv).2
  exact hvW ((Submodule.Quotient.mk_eq_zero W).mp h0)

lemma dirs_fullProj_eq_projDirs (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : List V) (W : Submodule K V) :
    dirs K (fullProj K E W) = projDirs K E W := by
  ext D
  simp only [projDirs, mem_dirs_iff, fullProj, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨v, ⟨hvE, _⟩, rfl⟩, hq0, rfl⟩
    exact ⟨Submodule.mkQ W v, ⟨v, hvE, rfl⟩, hq0, rfl⟩
  · rintro ⟨q, ⟨v, hvE, rfl⟩, hq0, rfl⟩
    have hvW : v ∉ W := fun h => hq0 ((Submodule.Quotient.mk_eq_zero W).mpr h)
    exact ⟨Submodule.mkQ W v, ⟨v, ⟨hvE, hvW⟩, rfl⟩, hq0, rfl⟩

lemma length_fullProj_add_fCount (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : List V) (W : Submodule K V) :
    (fullProj K E W).length + fCount K E W = E.length := by
  unfold fullProj fCount
  rw [List.length_map, List.countP_eq_length_filter]
  have hperm := perm_filter_append_filter_not E (fun v => decide (v ∈ W))
  have hlen := hperm.length_eq
  rw [List.length_append] at hlen
  have heq : E.filter (fun v => !decide (v ∈ W)) = E.filter (fun v => decide (v ∉ W)) := by
    refine List.filter_congr fun v _ => by by_cases hv : v ∈ W <;> simp [hv]
  rw [heq] at hlen
  omega

lemma dirMult_mono_sublist (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {E₁ E₂ : List V} (hsub : E₁.Sublist E₂) (D : Submodule K V) :
    dirMult K E₁ D ≤ dirMult K E₂ D := by
  unfold dirMult
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    rw [List.countP_cons]
    omega
  | cons_cons a _ ih =>
    rw [List.countP_cons, List.countP_cons]
    omega

lemma fullProj_bot_equiv (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : List V) (hnz : ∀ v ∈ E, v ≠ 0) :
    fullProj K E ⊥ = E.map (Submodule.mkQ (⊥ : Submodule K V)) := by
  unfold fullProj
  congr 1
  rw [List.filter_eq_self]
  intro v hv
  simp [hnz v hv]

lemma fullProj_comap_eq_map (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (E : List V) (W : Submodule K V) (U : Submodule K (V ⧸ W)) :
    fullProj K E (U.comap (Submodule.mkQ W)) =
      (fullProj K (fullProj K E W) U).map (quotComapEquiv W U) := by
  set W' := U.comap (Submodule.mkQ W)
  unfold fullProj
  rw [List.filter_map, List.map_map, List.map_map, List.filter_filter]
  have hfilt : E.filter (fun v => decide (v ∉ W')) =
      E.filter (fun v => decide (Submodule.mkQ W v ∉ U) && decide (v ∉ W)) := by
    refine List.filter_congr fun v _ => ?_
    by_cases hvW : v ∈ W
    · have h0 : Submodule.mkQ W v = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hvW
      have hvW' : v ∈ W' := by change Submodule.mkQ W v ∈ U; rw [h0]; exact U.zero_mem
      simp [hvW, hvW']
    · have hiff : v ∈ W' ↔ Submodule.mkQ W v ∈ U := Iff.rfl
      by_cases hU : Submodule.Quotient.mk v ∈ U <;> simp [hvW, hiff, hU]
  rw [hfilt]
  refine List.map_congr_left fun v _ => ?_
  change Submodule.mkQ W' v = quotComapEquiv W U (Submodule.mkQ U (Submodule.mkQ W v))
  exact (quotComapEquiv_mk W U v).symm

lemma dirMult_map_equiv (K : Type*) [Field K] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (e : V₁ ≃ₗ[K] V₂) (G : List V₁) (D : Submodule K V₁) :
    dirMult K (G.map e) (D.map e.toLinearMap) = dirMult K G D := by
  unfold dirMult
  rw [List.countP_map]
  refine List.countP_congr fun v _ => ?_
  have hne : e v ≠ 0 ↔ v ≠ 0 := by
    constructor <;> intro h hv <;> apply h
    · rw [hv, map_zero]
    · exact e.injective (by rw [hv, map_zero])
  have hsp : K ∙ e v = D.map e.toLinearMap ↔ K ∙ v = D := by
    have hmap : (K ∙ v).map e.toLinearMap = K ∙ e v := map_span_singleton' K e.toLinearMap v
    rw [← hmap]
    constructor
    · intro h
      ext x
      have hx : e x ∈ (K ∙ v).map e.toLinearMap ↔ e x ∈ D.map e.toLinearMap := by rw [h]
      simpa [Submodule.mem_map, e.injective.eq_iff] using hx
    · intro h; rw [h]
  simp only [Function.comp_def, hne, hsp]

/-- Total projected multiplicity in `V ⧸ U` equals the sum of original direction multiplicities
in the fiber over `D'`. -/
lemma dirMult_fullProj_eq_sum_fiber (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (G : List V) (hnz : ∀ v ∈ G, v ≠ 0) (U : Submodule K V) (D' : Submodule K (V ⧸ U))
    (hD' : D' ∈ projDirs K G U) :
    dirMult K (fullProj K G U) D' =
      ∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ U) = D'), dirMult K G D := by
  have hD'_ne_bot : D' ≠ ⊥ := by
    rcases (mem_dirs_iff K _ D').mp hD' with ⟨q, _, hq0, rfl⟩
    intro hbot
    apply hq0
    have : q ∈ (⊥ : Submodule K (V ⧸ U)) := hbot ▸ Submodule.mem_span_singleton_self q
    simpa using this
  induction G with
  | nil => simp [projDirs, dirs] at hD'
  | cons v vs ih =>
    have hv0 : v ≠ 0 := hnz v (List.mem_cons_self ..)
    have hvs : ∀ u ∈ vs, u ≠ 0 := fun u hu => hnz u (List.mem_cons_of_mem _ hu)
    by_cases hD'_vs : D' ∈ projDirs K vs U
    · -- Both vs and v::vs have D' in projDirs
      have hih := ih hvs hD'_vs
      have hdirs_cons : dirs K (v :: vs) = insert (K ∙ v) (dirs K vs) := by
        ext D
        simp only [Finset.mem_insert, mem_dirs_iff, List.mem_cons]
        constructor
        · rintro ⟨u, rfl | hu, hu0, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨u, hu, hu0, rfl⟩
        · rintro (rfl | ⟨u, hu, hu0, rfl⟩)
          · exact ⟨v, Or.inl rfl, hv0, rfl⟩
          · exact ⟨u, Or.inr hu, hu0, rfl⟩
      by_cases hvU : v ∈ U
      · -- v ∈ U: fullProj unchanged, and (K∙v).map mkQ = ⊥ ≠ D'
        have hfp : fullProj K (v :: vs) U = fullProj K vs U := by
          simp [fullProj, hvU]
        have hbot : (K ∙ v).map (Submodule.mkQ U) ≠ D' := by
          rw [map_span_singleton' K, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hvU,
            Submodule.span_zero_singleton]
          exact hD'_ne_bot.symm
        have hfilt_eq : (dirs K (v :: vs)).filter (fun D => D.map (Submodule.mkQ U) = D') =
            (dirs K vs).filter (fun D => D.map (Submodule.mkQ U) = D') := by
          simp only [hdirs_cons, Finset.filter_insert, hbot, ↓reduceIte]
        rw [hfp, hfilt_eq, hih]
        refine Finset.sum_congr rfl fun D hD => ?_
        have hne : K ∙ v ≠ D := fun h => hbot (h ▸ (Finset.mem_filter.mp hD).2)
        rw [dirMult_cons]; simp [hne]
      · -- v ∉ U
        have hmk_ne : Submodule.mkQ U v ≠ 0 := fun h0 => hvU ((Submodule.Quotient.mk_eq_zero U).mp h0)
        have hfp : fullProj K (v :: vs) U = Submodule.mkQ U v :: fullProj K vs U := by
          simp [fullProj, hvU]
        rw [hfp, dirMult_cons, hih]
        by_cases hvD' : K ∙ Submodule.mkQ U v = D'
        · have hcond : (if Submodule.mkQ U v ≠ 0 ∧ K ∙ Submodule.mkQ U v = D' then 1 else 0) = 1 :=
            ite_eq_left_iff.mpr fun h => absurd ⟨hmk_ne, hvD'⟩ h
          rw [hcond]
          have hvmap : (K ∙ v).map (Submodule.mkQ U) = D' := by
            rw [map_span_singleton' K, hvD']
          simp only [hdirs_cons, Finset.filter_insert, hvmap, ↓reduceIte]
          by_cases hmem : K ∙ v ∈ (dirs K vs).filter (fun D => D.map (Submodule.mkQ U) = D')
          · rw [Finset.insert_eq_of_mem hmem]
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
            have hhead : dirMult K (v :: vs) (K ∙ v) = 1 + dirMult K vs (K ∙ v) := by
              rw [dirMult_cons]; simp [hv0]
            have hrest : ∑ D ∈ ((dirs K vs).filter (fun D => D.map (Submodule.mkQ U) = D')).erase (K ∙ v),
                dirMult K (v :: vs) D =
                ∑ D ∈ ((dirs K vs).filter (fun D => D.map (Submodule.mkQ U) = D')).erase (K ∙ v),
                dirMult K vs D := by
              refine Finset.sum_congr rfl fun D hD => ?_
              rw [dirMult_cons]
              have hne : K ∙ v ≠ D := (Finset.ne_of_mem_erase hD).symm
              simp [hne]
            rw [hhead, hrest]; omega
          · rw [Finset.sum_insert hmem]
            have hnot_dirs : K ∙ v ∉ dirs K vs := fun h =>
              hmem (Finset.mem_filter.mpr ⟨h, hvmap⟩)
            have hhead : dirMult K (v :: vs) (K ∙ v) = 1 := by
              rw [dirMult_cons, dirMult_eq_zero_of_notMem_dirs K hnot_dirs]; simp [hv0]
            have hrest : ∑ D ∈ (dirs K vs).filter (fun D => D.map (Submodule.mkQ U) = D'),
                dirMult K (v :: vs) D =
                ∑ D ∈ (dirs K vs).filter (fun D => D.map (Submodule.mkQ U) = D'),
                dirMult K vs D := by
              refine Finset.sum_congr rfl fun D hD => ?_
              rw [dirMult_cons]
              have hne : K ∙ v ≠ D := fun h => hmem (h ▸ hD)
              simp [hne]
            rw [hhead, hrest]
        · have hcond : (if Submodule.mkQ U v ≠ 0 ∧ K ∙ Submodule.mkQ U v = D' then 1 else 0) = 0 :=
            ite_eq_right_iff.mpr fun h => absurd h.2 hvD'
          rw [hcond, zero_add]
          have hvmap : (K ∙ v).map (Submodule.mkQ U) ≠ D' := by
            rw [map_span_singleton' K]; exact hvD'
          simp only [hdirs_cons, Finset.filter_insert, hvmap, ↓reduceIte]
          refine Finset.sum_congr rfl fun D hD => ?_
          rw [dirMult_cons]
          have hne : K ∙ v ≠ D := fun h => hvmap (h ▸ (Finset.mem_filter.mp hD).2)
          simp [hne]
    · -- D' ∉ projDirs K vs U, so v must be the ONLY label mapping to D'!
      rcases (mem_dirs_iff K _ D').mp hD' with ⟨q, hq_mem, hq0, rfl⟩
      rcases List.mem_map.mp hq_mem with ⟨u, hu_mem, rfl⟩
      rcases List.mem_cons.mp hu_mem with huv | hu_vs
      · subst u
        have hvU : v ∉ U := fun h => hq0 ((Submodule.Quotient.mk_eq_zero U).mpr h)
        have hfp : fullProj K (v :: vs) U = Submodule.mkQ U v :: fullProj K vs U := by
          simp [fullProj, hvU]
        have hnot_fp : K ∙ Submodule.mkQ U v ∉ dirs K (fullProj K vs U) := by
          rw [dirs_fullProj_eq_projDirs]; exact hD'_vs
        have hlhs : dirMult K (fullProj K (v :: vs) U) (K ∙ Submodule.mkQ U v) = 1 := by
          rw [hfp, dirMult_cons, dirMult_eq_zero_of_notMem_dirs K hnot_fp]; simp [hvU]
        have hfilt_eq : (dirs K (v :: vs)).filter (fun D => D.map (Submodule.mkQ U) = K ∙ Submodule.mkQ U v) =
            {K ∙ v} := by
          ext D
          simp only [Finset.mem_filter, Finset.mem_singleton, mem_dirs_iff, List.mem_cons]
          constructor
          · rintro ⟨⟨w, rfl | hw_vs, hw0, rfl⟩, hmap⟩
            · rfl
            · exfalso
              apply hD'_vs
              have hw_ne : Submodule.mkQ U w ≠ 0 := by
                intro h0
                rw [map_span_singleton' K, h0, Submodule.span_zero_singleton] at hmap
                exact hD'_ne_bot hmap.symm
              exact (mem_dirs_iff K _ _).mpr ⟨Submodule.mkQ U w, List.mem_map_of_mem hw_vs,
                hw_ne, by rw [← map_span_singleton' K, hmap]⟩
          · rintro rfl
            exact ⟨⟨v, Or.inl rfl, hv0, rfl⟩, map_span_singleton' K (Submodule.mkQ U) v⟩
        have hnot_dirs : K ∙ v ∉ dirs K vs := by
          intro hmem
          apply hD'_vs
          rcases (mem_dirs_iff K vs _).mp hmem with ⟨w, hw_vs, hw0, hspan⟩
          have hw_ne : Submodule.mkQ U w ≠ 0 := by
            intro h0
            have h1 := congrArg (Submodule.map (Submodule.mkQ U)) hspan
            rw [map_span_singleton' K, map_span_singleton' K, h0, Submodule.span_zero_singleton] at h1
            exact hD'_ne_bot h1.symm
          exact (mem_dirs_iff K _ _).mpr ⟨Submodule.mkQ U w, List.mem_map_of_mem hw_vs, hw_ne, by
            rw [← map_span_singleton' K, hspan, map_span_singleton' K]⟩
        rw [hlhs, hfilt_eq, Finset.sum_singleton, dirMult_cons,
          dirMult_eq_zero_of_notMem_dirs K hnot_dirs]
        simp [hv0]
      · exfalso
        exact hD'_vs ((mem_dirs_iff K _ _).mpr ⟨Submodule.mkQ U u, List.mem_map_of_mem hu_vs, hq0, rfl⟩)

end MinAndFullProj

/-! ## Section 2: Scaled Integer Potential, Lemma C, and Maximizer Theorem (Section 4 of `main.tex`) -/

section Potential

variable {K : Type uK} [Field K] {V : Type u} [AddCommGroup V] [Module K V]

/-- Doubled weight `2 * ω(b)`: `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 3`, `b ≥ 3 ↦ 4`. -/
def ω2 (b : ℕ) : ℕ :=
  if b = 0 then 0 else min (b + 1) 4

lemma ω2_le_four (b : ℕ) : ω2 b ≤ 4 := by
  unfold ω2; split_ifs <;> omega

lemma ω2_eq_add_one_of_le_two {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 2) : ω2 b = b + 1 := by
  unfold ω2; split_ifs <;> omega

lemma ω2_eq_four_of_ge_three {b : ℕ} (h3 : 3 ≤ b) : ω2 b = 4 := by
  unfold ω2; split_ifs <;> omega

lemma ω2_le_two_mul (b : ℕ) : ω2 b ≤ 2 * b := by
  unfold ω2; split_ifs <;> omega

/-- Subadditivity of `ω2`: `ω2 (∑ x ∈ S, f x) ≤ ∑ x ∈ S, ω2 (f x)` whenever `f x ≥ 1` on `S`. -/
lemma ω2_sum_le {α : Type*} (S : Finset α) (f : α → ℕ) (hpos : ∀ x ∈ S, 1 ≤ f x) :
    ω2 (∑ x ∈ S, f x) ≤ ∑ x ∈ S, ω2 (f x) := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp [ω2]
  by_cases h1 : S.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    simp
  · have hge2 : 2 ≤ S.card := by omega
    have hge4 : 4 ≤ ∑ x ∈ S, ω2 (f x) := by
      calc 4 ≤ 2 * S.card := by omega
        _ = ∑ _ ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S, ω2 (f x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have := hpos x hx
          unfold ω2; split_ifs <;> omega
    exact le_trans (ω2_le_four _) hge4

/-- Merger inequality of Lemma C (Section 4 of `main.tex`):
for a nonempty set `S` with `1 ≤ f x ≤ 2` on `S`,
`∑ f + ω2 (∑ f) ≤ S.sup f + ∑ ω2 (f x)`. -/
lemma ω2_merger_le {α : Type*} (S : Finset α) (hne : S.Nonempty) (f : α → ℕ)
    (hbnd : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ 2) :
    (∑ x ∈ S, f x) + ω2 (∑ x ∈ S, f x) ≤ S.sup f + ∑ x ∈ S, ω2 (f x) := by
  have hsum_ω : ∑ x ∈ S, ω2 (f x) = (∑ x ∈ S, f x) + S.card := by
    calc ∑ x ∈ S, ω2 (f x)
        = ∑ x ∈ S, (f x + 1) := Finset.sum_congr rfl fun x hx =>
            ω2_eq_add_one_of_le_two (hbnd x hx).1 (hbnd x hx).2
      _ = (∑ x ∈ S, f x) + ∑ _ ∈ S, 1 := Finset.sum_add_distrib
      _ = (∑ x ∈ S, f x) + S.card := by simp
  rw [hsum_ω]
  suffices h : ω2 (∑ x ∈ S, f x) ≤ S.sup f + S.card by omega
  have hsup_pos : 1 ≤ S.sup f := by
    rcases hne with ⟨a, ha⟩
    exact le_trans (hbnd a ha).1 (Finset.le_sup ha)
  by_cases hc1 : S.card = 1
  · rcases Finset.card_eq_one.mp hc1 with ⟨a, rfl⟩
    simp only [Finset.sum_singleton, Finset.sup_singleton, Finset.card_singleton]
    rw [ω2_eq_add_one_of_le_two (hbnd a (Finset.mem_singleton_self a)).1
      (hbnd a (Finset.mem_singleton_self a)).2]
  by_cases hc2 : S.card = 2
  · by_cases hsup2 : 2 ≤ S.sup f
    · exact le_trans (ω2_le_four _) (by omega)
    · have hall1 : ∀ x ∈ S, f x = 1 := fun x hx => by
        have hle : f x ≤ S.sup f := Finset.le_sup hx
        have := (hbnd x hx).1
        omega
      have hsum2 : ∑ x ∈ S, f x = 2 := by
        calc ∑ x ∈ S, f x = ∑ _ ∈ S, 1 := Finset.sum_congr rfl hall1
          _ = S.card := by simp
          _ = 2 := hc2
      rw [hsum2, hc2]
      have : ω2 2 = 3 := by decide
      omega
  · have hge3 : 3 ≤ S.card := by
      have : 1 ≤ S.card := Finset.card_pos.mpr hne
      omega
    exact le_trans (ω2_le_four _) (by omega)

/-- Scaled integer potential `2 * d_den * Φ_{E, a_num/d_den}(W)`.
For `p ≥ 7`, take `(a_num, d_den) = (2, 1)`. For `p = 5` density, take `(a_num, d_den) = (5, 3)`. -/
noncomputable def potScaled (K : Type uK) [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (E : List V) (a_num d_den : ℕ) (W : Submodule K V) : ℤ :=
  (2 * d_den : ℤ) * (E.length : ℤ)
  - (2 * a_num : ℤ) * (Module.finrank K W : ℤ)
  - (d_den : ℤ) * (∑ D ∈ projDirs K E W, (ω2 (dirMult K (fullProj K E W) D) : ℤ))

lemma potScaled_bot_nonneg (E : List V) (hnz : ∀ v ∈ E, v ≠ 0) (a_num d_den : ℕ) :
    0 ≤ potScaled K E a_num d_den ⊥ := by
  unfold potScaled
  have hdim : Module.finrank K (⊥ : Submodule K V) = 0 := finrank_bot K V
  rw [hdim, ← dirs_fullProj_eq_projDirs]
  have hlen : (fullProj K E ⊥).length = E.length := by
    rw [fullProj_bot_equiv K E hnz, List.length_map]
  have hsum_le : ∑ D ∈ dirs K (fullProj K E ⊥), ω2 (dirMult K (fullProj K E ⊥) D) ≤ 2 * E.length := by
    calc ∑ D ∈ dirs K (fullProj K E ⊥), ω2 (dirMult K (fullProj K E ⊥) D)
        ≤ ∑ D ∈ dirs K (fullProj K E ⊥), 2 * dirMult K (fullProj K E ⊥) D :=
          Finset.sum_le_sum fun D _ => ω2_le_two_mul _
      _ = 2 * ∑ D ∈ dirs K (fullProj K E ⊥), dirMult K (fullProj K E ⊥) D :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 * (fullProj K E ⊥).length := by
          rw [sum_dirMult_eq_length K (fullProj_ne_zero K E ⊥)]
      _ = 2 * E.length := by rw [hlen]
  have hsum_le_int : (∑ D ∈ dirs K (fullProj K E ⊥), (ω2 (dirMult K (fullProj K E ⊥) D) : ℤ)) ≤
      2 * (E.length : ℤ) := by
    exact_mod_cast hsum_le
  have hd0 : (0 : ℤ) ≤ d_den := Nat.cast_nonneg _
  simp only [Nat.cast_zero, mul_zero, sub_zero]
  nlinarith

lemma potScaled_of_all_mem (E : List V) (a_num d_den : ℕ) (W : Submodule K V)
    (hall : ∀ v ∈ E, v ∈ W) :
    potScaled K E a_num d_den W =
      (2 * d_den : ℤ) * (fCount K E W : ℤ) - (2 * a_num : ℤ) * (Module.finrank K W : ℤ) := by
  have hfp_nil : fullProj K E W = [] := by
    unfold fullProj
    have hfilt : E.filter (fun v => decide (v ∉ W)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro v hv
      simp [hall v hv]
    rw [hfilt]; rfl
  have hf_eq : fCount K E W = E.length := by
    have h := length_fullProj_add_fCount K E W
    rw [hfp_nil, List.length_nil, zero_add] at h
    exact h
  have hproj_empty : projDirs K E W = ∅ := by
    rw [← dirs_fullProj_eq_projDirs, hfp_nil]; simp [dirs]
  unfold potScaled
  rw [hproj_empty, hf_eq]
  simp

/-- Helper: sum of `ω2` over `projDirs K E W'` equals sum over `projDirs K (fullProj K E W) U`
of `ω2` of fiber sums. -/
lemma sum_ω2_comap_eq (E : List V) (W : Submodule K V) (U : Submodule K (V ⧸ W)) :
    ∑ D'' ∈ projDirs K E (U.comap (Submodule.mkQ W)),
        ω2 (dirMult K (fullProj K E (U.comap (Submodule.mkQ W))) D'') =
      ∑ D' ∈ projDirs K (fullProj K E W) U,
        ω2 (∑ D ∈ (dirs K (fullProj K E W)).filter (fun D => D.map (Submodule.mkQ U) = D'),
          dirMult K (fullProj K E W) D) := by
  set G := fullProj K E W
  set W' := U.comap (Submodule.mkQ W)
  set eQU := quotComapEquiv W U
  have hmap_inj : Function.Injective (fun D' : Submodule K ((V ⧸ W) ⧸ U) => D'.map eQU.toLinearMap) := by
    intro D₁ D₂ h
    dsimp only at h
    ext q
    have h1 : eQU q ∈ D₁.map eQU.toLinearMap ↔ eQU q ∈ D₂.map eQU.toLinearMap := by rw [h]
    simpa [Submodule.mem_map, eQU.injective.eq_iff] using h1
  rw [← dirs_fullProj_eq_projDirs K E W', fullProj_comap_eq_map K E W U,
    ← dirs_fullProj_eq_projDirs K G U]
  symm
  refine Finset.sum_bij (fun D' _ => D'.map eQU.toLinearMap) ?_ ?_ ?_ ?_
  · intro D' hD'
    rcases (mem_dirs_iff K (fullProj K G U) D').mp hD' with ⟨q, hq, hq0, rfl⟩
    refine (mem_dirs_iff K ((fullProj K G U).map eQU) _).mpr
      ⟨eQU q, List.mem_map_of_mem hq, ?_, (map_span_singleton' K eQU.toLinearMap q).symm⟩
    intro h0; exact hq0 (eQU.injective (by rw [h0, map_zero]))
  · intro D₁ _ D₂ _ h; exact hmap_inj h
  · intro D'' hD''
    rcases (mem_dirs_iff K ((fullProj K G U).map eQU) D'').mp hD'' with ⟨q', hq', hq'0, rfl⟩
    rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
    have hq0 : q ≠ 0 := fun h => hq'0 (by rw [h, map_zero])
    exact ⟨K ∙ q, (mem_dirs_iff K (fullProj K G U) _).mpr ⟨q, hq, hq0, rfl⟩,
      map_span_singleton' K eQU.toLinearMap q⟩
  · intro D' hD'
    rw [dirMult_map_equiv K eQU (fullProj K G U) D']
    have hD'_proj : D' ∈ projDirs K G U := by rwa [← dirs_fullProj_eq_projDirs]
    rw [dirMult_fullProj_eq_sum_fiber K G (fullProj_ne_zero K E W) U D' hD'_proj]

/-- **Lemma C (Potential Increment, eq. 4.3 of `main.tex`)**:
If `G = fullProj K E W` has all direction weights `≤ 2`, then for any `U ≤ V ⧸ W` and
`W' = U.comap (mkQ W)`:
`potScaled K E a_num d_den W' - potScaled K E a_num d_den W ≥
  d_den * (FCount K G U + sIn K G U) - 2 * a_num * finrank U`. -/
lemma potScaled_increment [Module.Finite K V]
    (E : List V) (a_num d_den : ℕ) (W : Submodule K V)
    (hwt2 : ∀ D ∈ dirs K (fullProj K E W), dirMult K (fullProj K E W) D ≤ 2)
    (U : Submodule K (V ⧸ W)) :
    (d_den : ℤ) * ((FCount K (fullProj K E W) U : ℤ) + (sIn K (fullProj K E W) U : ℤ))
      - (2 * a_num : ℤ) * (Module.finrank K U : ℤ) ≤
    potScaled K E a_num d_den (U.comap (Submodule.mkQ W)) - potScaled K E a_num d_den W := by
  set G := fullProj K E W
  set W' := U.comap (Submodule.mkQ W)
  have hG_nz : ∀ q ∈ G, q ≠ 0 := fullProj_ne_zero K E W
  have hdim : Module.finrank K W' = Module.finrank K U + Module.finrank K W :=
    finrank_comap_mkQ W U
  -- Partition dirs G into inside U and outside U (grouped by fibers over projDirs G U)
  set Din := (dirs K G).filter (fun D => D ≤ U)
  set Dout := (dirs K G).filter (fun D => ¬ D ≤ U)
  have hpart : Disjoint Din Dout ∧ Din ∪ Dout = dirs K G := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro D h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    · ext D; simp only [Din, Dout, Finset.mem_union, Finset.mem_filter]
      by_cases h : D ≤ U <;> simp [h]
  have hfib_union : Dout = (projDirs K G U).biUnion
      (fun D' => (dirs K G).filter (fun D => D.map (Submodule.mkQ U) = D')) := by
    ext D
    simp only [Dout, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hD, hnot⟩
      rcases (mem_dirs_iff K G D).mp hD with ⟨q, hqG, _, rfl⟩
      have hq_notU : q ∉ U := fun h => hnot ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      have hmk_ne : Submodule.mkQ U q ≠ 0 := fun h0 => hq_notU ((Submodule.Quotient.mk_eq_zero U).mp h0)
      exact ⟨K ∙ Submodule.mkQ U q,
        (mem_dirs_iff K _ _).mpr ⟨Submodule.mkQ U q, List.mem_map_of_mem hqG, hmk_ne, rfl⟩,
        hD, map_span_singleton' K (Submodule.mkQ U) q⟩
    · rintro ⟨D', hD', hD, hmap⟩
      refine ⟨hD, fun hle => ?_⟩
      rcases (mem_dirs_iff K _ D').mp hD' with ⟨q', _, hq'0, rfl⟩
      have hbot : D.map (Submodule.mkQ U) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero U).mpr (hle hx)
      rw [hmap] at hbot
      have : q' ∈ (⊥ : Submodule K ((V ⧸ W) ⧸ U)) := hbot ▸ Submodule.mem_span_singleton_self q'
      exact hq'0 (by simpa using this)
  have hfib_disj : Set.PairwiseDisjoint (projDirs K G U : Set _)
      (fun D' => (dirs K G).filter (fun D => D.map (Submodule.mkQ U) = D')) := by
    intro D₁ _ D₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro D h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib_ne : ∀ D' ∈ projDirs K G U,
      ((dirs K G).filter (fun D => D.map (Submodule.mkQ U) = D')).Nonempty := by
    intro D' hD'
    rcases (mem_dirs_iff K _ D').mp hD' with ⟨q', hq', hq'0, rfl⟩
    rcases List.mem_map.mp hq' with ⟨q, hqG, rfl⟩
    exact ⟨K ∙ q, Finset.mem_filter.mpr
      ⟨(mem_dirs_iff K G _).mpr ⟨q, hqG, hG_nz q hqG, rfl⟩, map_span_singleton' K (Submodule.mkQ U) q⟩⟩
  -- Key ℕ inequality: (FCount G U + sIn G U) + ∑_{W'} ω2 ≤ ∑_{W} ω2
  have hnat : FCount K G U + sIn K G U +
      ∑ D'' ∈ projDirs K E W', ω2 (dirMult K (fullProj K E W') D'') ≤
      ∑ D ∈ projDirs K E W, ω2 (dirMult K G D) := by
    rw [sum_ω2_comap_eq E W U, ← dirs_fullProj_eq_projDirs K E W]
    change FCount K G U + sIn K G U +
        ∑ D' ∈ projDirs K G U,
          ω2 (∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ U) = D'), dirMult K G D) ≤
        ∑ D ∈ dirs K G, ω2 (dirMult K G D)
    have hsplit_ω : ∑ D ∈ dirs K G, ω2 (dirMult K G D) =
        (∑ D ∈ Din, ω2 (dirMult K G D)) + ∑ D ∈ Dout, ω2 (dirMult K G D) := by
      rw [← hpart.2, Finset.sum_union hpart.1]
    have hsplit_b : ∑ D ∈ dirs K G, dirMult K G D =
        (∑ D ∈ Din, dirMult K G D) + ∑ D ∈ Dout, dirMult K G D := by
      rw [← hpart.2, Finset.sum_union hpart.1]
    have hin_eq : ∑ D ∈ Din, ω2 (dirMult K G D) = (∑ D ∈ Din, dirMult K G D) + sIn K G U := by
      calc ∑ D ∈ Din, ω2 (dirMult K G D)
          = ∑ D ∈ Din, (dirMult K G D + 1) := Finset.sum_congr rfl fun D hD =>
              ω2_eq_add_one_of_le_two
                (dirMult_pos_of_mem_dirs K (Finset.mem_filter.mp hD).1)
                (hwt2 D (Finset.mem_filter.mp hD).1)
        _ = (∑ D ∈ Din, dirMult K G D) + ∑ _ ∈ Din, 1 := Finset.sum_add_distrib
        _ = (∑ D ∈ Din, dirMult K G D) + sIn K G U := by simp [Din, sIn]
    have hout_le : (∑ D ∈ Dout, dirMult K G D) +
        ∑ D' ∈ projDirs K G U,
          ω2 (∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ U) = D'), dirMult K G D) ≤
        BCount K G U + ∑ D ∈ Dout, ω2 (dirMult K G D) := by
      rw [hfib_union, Finset.sum_biUnion hfib_disj, Finset.sum_biUnion hfib_disj]
      unfold BCount
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D' hD' => ?_
      exact ω2_merger_le _ (hfib_ne D' hD') (dirMult K G) fun D hD =>
        ⟨dirMult_pos_of_mem_dirs K (Finset.mem_filter.mp hD).1,
         hwt2 D (Finset.mem_filter.mp hD).1⟩
    have hlen : ∑ D ∈ dirs K G, dirMult K G D = G.length := sum_dirMult_eq_length K hG_nz
    have hBle : BCount K G U ≤ G.length := BCount_le_length K hG_nz U
    unfold FCount
    omega
  have hnat_int : (FCount K G U : ℤ) + (sIn K G U : ℤ) +
      (∑ D'' ∈ projDirs K E W', (ω2 (dirMult K (fullProj K E W') D'') : ℤ)) ≤
      ∑ D ∈ projDirs K E W, (ω2 (dirMult K G D) : ℤ) := by
    exact_mod_cast hnat
  unfold potScaled
  have hdim_int : (Module.finrank K W' : ℤ) = (Module.finrank K U : ℤ) + (Module.finrank K W : ℤ) := by
    exact_mod_cast hdim
  change _ ≤ ((2 * d_den : ℤ) * (E.length : ℤ) - (2 * a_num : ℤ) * (Module.finrank K W' : ℤ) -
      (d_den : ℤ) * ∑ D'' ∈ projDirs K E W', (ω2 (dirMult K (fullProj K E W') D'') : ℤ)) -
    ((2 * d_den : ℤ) * (E.length : ℤ) - (2 * a_num : ℤ) * (Module.finrank K W : ℤ) -
      (d_den : ℤ) * ∑ D ∈ projDirs K E W, (ω2 (dirMult K G D) : ℤ))
  nlinarith

/-- If `W` maximizes `potScaled K E a_num d_den` (with largest `finrank` among ties) and
`a_num ≤ 2 * d_den`, then every projected direction at `W` has multiplicity `≤ 2`. -/
lemma max_potScaled_weights_le_two [Module.Finite K V]
    (E : List V) (a_num d_den : ℕ) (hlam : a_num ≤ 2 * d_den)
    (W : Submodule K V)
    (hmax : ∀ W' : Submodule K V, potScaled K E a_num d_den W' ≤ potScaled K E a_num d_den W)
    (htie : ∀ W' : Submodule K V,
      potScaled K E a_num d_den W' = potScaled K E a_num d_den W →
      Module.finrank K W' ≤ Module.finrank K W) :
    ∀ D ∈ dirs K (fullProj K E W), dirMult K (fullProj K E W) D ≤ 2 := by
  set G := fullProj K E W
  have hG_nz : ∀ q ∈ G, q ≠ 0 := fullProj_ne_zero K E W
  intro D₀ hD₀
  by_contra hgt
  have hge3 : 3 ≤ dirMult K G D₀ := by omega
  rcases (mem_dirs_iff K G D₀).mp hD₀ with ⟨q₀, _, hq₀, hD₀_eq⟩
  have hdim_D₀ : Module.finrank K D₀ = 1 := by
    rw [← hD₀_eq]; exact finrank_span_singleton hq₀
  set W' := D₀.comap (Submodule.mkQ W)
  have hdim_W' : Module.finrank K W' = Module.finrank K W + 1 := by
    rw [finrank_comap_mkQ W D₀, hdim_D₀, add_comm]
  -- Show ∑_{W'} ω2 + 4 ≤ ∑_{W} ω2 using subadditivity on outside fibers and ω2 (dirMult G D₀) = 4!
  have hD₀_not_le : ∀ D' ∈ projDirs K G D₀,
      D₀ ∉ (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D') := by
    intro D' hD' hmem
    rcases (mem_dirs_iff K _ D').mp hD' with ⟨y, _, hy0, rfl⟩
    have hbot : D₀.map (Submodule.mkQ D₀) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero D₀).mpr hx
    rw [(Finset.mem_filter.mp hmem).2] at hbot
    have : y ∈ (⊥ : Submodule K ((V ⧸ W) ⧸ D₀)) := hbot ▸ Submodule.mem_span_singleton_self y
    exact hy0 (by simpa using this)
  have hfib_disj : Set.PairwiseDisjoint (projDirs K G D₀ : Set _)
      (fun D' => (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D')) := by
    intro D₁ _ D₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro D h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub_erase : (projDirs K G D₀).biUnion
      (fun D' => (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D')) ⊆
      (dirs K G).erase D₀ := by
    intro D hD
    rcases Finset.mem_biUnion.mp hD with ⟨D', hD', hmem⟩
    refine Finset.mem_erase.mpr ⟨fun hEq => hD₀_not_le D' hD' (hEq ▸ hmem),
      (Finset.mem_filter.mp hmem).1⟩
  have hsum_drop :
      (∑ D'' ∈ projDirs K E W', ω2 (dirMult K (fullProj K E W') D'')) + 4 ≤
      ∑ D ∈ projDirs K E W, ω2 (dirMult K G D) := by
    rw [sum_ω2_comap_eq E W D₀, ← dirs_fullProj_eq_projDirs K E W]
    change (∑ D' ∈ projDirs K G D₀,
          ω2 (∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D'), dirMult K G D)) + 4 ≤
        ∑ D ∈ dirs K G, ω2 (dirMult K G D)
    have h1 : ∑ D' ∈ projDirs K G D₀,
          ω2 (∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D'), dirMult K G D) ≤
        ∑ D ∈ (dirs K G).erase D₀, ω2 (dirMult K G D) := by
      calc ∑ D' ∈ projDirs K G D₀,
            ω2 (∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D'), dirMult K G D)
          ≤ ∑ D' ∈ projDirs K G D₀,
            ∑ D ∈ (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D'), ω2 (dirMult K G D) :=
            Finset.sum_le_sum fun D' _ => ω2_sum_le _ _ fun D hD =>
              dirMult_pos_of_mem_dirs K (Finset.mem_filter.mp hD).1
        _ = ∑ D ∈ (projDirs K G D₀).biUnion
              (fun D' => (dirs K G).filter (fun D => D.map (Submodule.mkQ D₀) = D')),
              ω2 (dirMult K G D) := (Finset.sum_biUnion hfib_disj).symm
        _ ≤ ∑ D ∈ (dirs K G).erase D₀, ω2 (dirMult K G D) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_erase fun _ _ _ => Nat.zero_le _
    rw [← Finset.add_sum_erase _ _ hD₀, ω2_eq_four_of_ge_three hge3]
    omega
  have hsum_drop_int :
      (∑ D'' ∈ projDirs K E W', (ω2 (dirMult K (fullProj K E W') D'') : ℤ)) + 4 ≤
      ∑ D ∈ projDirs K E W, (ω2 (dirMult K G D) : ℤ) := by
    exact_mod_cast hsum_drop
  have hpot_ge : potScaled K E a_num d_den W ≤ potScaled K E a_num d_den W' := by
    unfold potScaled
    have hdim_int : (Module.finrank K W' : ℤ) = (Module.finrank K W : ℤ) + 1 := by
      exact_mod_cast hdim_W'
    have hlam_int : (a_num : ℤ) ≤ 2 * (d_den : ℤ) := by exact_mod_cast hlam
    nlinarith
  have hpot_eq : potScaled K E a_num d_den W' = potScaled K E a_num d_den W :=
    le_antisymm (hmax W') hpot_ge
  have hdim_le := htie W' hpot_eq
  omega

/-- Existence of a maximizer of `potScaled` of largest dimension over a finite field `ZMod p`. -/
lemma exists_max_potScaled (p : ℕ) [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List V) (a_num d_den : ℕ) :
    ∃ W : Submodule (ZMod p) V,
      (∀ W' : Submodule (ZMod p) V,
        potScaled (ZMod p) E a_num d_den W' ≤ potScaled (ZMod p) E a_num d_den W) ∧
      (∀ W' : Submodule (ZMod p) V,
        potScaled (ZMod p) E a_num d_den W' = potScaled (ZMod p) E a_num d_den W →
        Module.finrank (ZMod p) W' ≤ Module.finrank (ZMod p) W) := by
  have : Finite V := Module.finite_of_finite (ZMod p)
  have : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (fun W : Submodule (ZMod p) V => (W : Set V)) SetLike.coe_injective
  have : Fintype (Submodule (ZMod p) V) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (Submodule (ZMod p) V)).Nonempty := ⟨⊥, Finset.mem_univ _⟩
  obtain ⟨W₀, _, hW₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun W : Submodule (ZMod p) V => potScaled (ZMod p) E a_num d_den W) hne
  set M := potScaled (ZMod p) E a_num d_den W₀
  set S_ties : Finset (Submodule (ZMod p) V) :=
    Finset.univ.filter (fun W => potScaled (ZMod p) E a_num d_den W = M)
  have hS_ne : S_ties.Nonempty := ⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨W, hW_mem, hW_dim⟩ := Finset.exists_max_image S_ties
    (fun W => Module.finrank (ZMod p) W) hS_ne
  have hW_eq : potScaled (ZMod p) E a_num d_den W = M := (Finset.mem_filter.mp hW_mem).2
  refine ⟨W, fun W' => ?_, fun W' hEq => ?_⟩
  · rw [hW_eq]; exact hW₀_max W' (Finset.mem_univ W')
  · exact hW_dim W' (Finset.mem_filter.mpr ⟨Finset.mem_univ W', hEq.trans hW_eq⟩)

end Potential

/-! ## Section 3: Theorem 1 (Truncated Nonvanishing for `p ≥ 7`) and Corollary 1 (Affine AJT) -/

section MainTheorems

/-- Helper: given a minimal vanishing list `E` in `V` over `ZMod p` with all weights `< p`,
and a subspace `W ≤ V` with `∀ v ∈ E, v ∉ W`? No — for any `W` with `E ⊄ W`,
if `prodForms p E = 0` and `E` is minimal vanishing, then `prodForms p (fullProj (ZMod p) E W) = 0`. -/
private lemma fullProj_vanishes_of_minimal
    (p : ℕ) [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List V)
    (h_zero : prodForms p E = 0)
    (h_min : ∀ E' : List V, E'.Sublist E → E'.length < E.length → prodForms p E' ≠ 0)
    (W : Submodule (ZMod p) V)
    (h_not_all : ∃ v ∈ E, v ∉ W) :
    prodForms p (fullProj (ZMod p) E W) = 0 := by
  by_contra hG_ne
  set E_in_raw := E.filter (fun v => decide (v ∈ W))
  set E_out := E.filter (fun v => decide (v ∉ W))
  have hperm : E.Perm (E_in_raw ++ E_out) := by
    have h1 := perm_filter_append_filter_not E (fun v => decide (v ∈ W))
    have heq : E.filter (fun v => !decide (v ∈ W)) = E_out := by
      refine List.filter_congr fun v _ => by by_cases hv : v ∈ W <;> simp [hv]
    rwa [heq] at h1
  let E_in : List W := E_in_raw.pmap (fun v hv => ⟨v, hv⟩)
    (fun v hv => by simpa using (List.mem_filter.mp hv).2)
  have hE_in_map : E_in.map Subtype.val = E_in_raw := by
    simp [E_in, List.map_pmap]
  have hE_in_sub : E_in_raw.Sublist E := List.filter_sublist
  have hE_in_lt : E_in_raw.length < E.length := by
    rcases h_not_all with ⟨v, hvE, hvW⟩
    have hlen := hperm.length_eq
    rw [List.length_append] at hlen
    have hout_pos : 0 < E_out.length := List.length_pos_of_mem
      (List.mem_filter.mpr ⟨hvE, by simp [hvW]⟩)
    omega
  have hE_in_V_ne : prodForms p E_in_raw ≠ 0 := h_min E_in_raw hE_in_sub hE_in_lt
  have hE_in_W_ne : prodForms p E_in ≠ 0 := by
    intro h0
    apply hE_in_V_ne
    rw [← hE_in_map]
    have hmap : prodForms p (E_in.map W.subtype) = truncSymMap p W.subtype (prodForms p E_in) :=
      (truncSymMap_prodForms p W.subtype E_in).symm
    change prodForms p (E_in.map W.subtype) = 0
    rw [hmap, h0, map_zero]
  have hpart : E.Perm (E_in.map Subtype.val ++ E_out) := by rwa [hE_in_map]
  exact prodForms_ne_zero_of_inside_and_quotient p W E E_in E_out hpart hE_in_W_ne hG_ne h_zero

/-- **Theorem 1 (`thm:main` of `main.tex`)**:
Let `p ≥ 7` be prime, `V` a finite-dimensional `ZMod p`-vector space, and `E` a `2`-sparse list
of nonzero linear forms in `V` (`fCount (ZMod p) E W ≤ 2 * finrank W` for every subspace `W ≤ V`).
Then `prodForms p E ≠ 0` in `TruncSym p V`. -/
theorem theorem_1_truncated_nonvanishing
    (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List V)
    (h_nz : ∀ v ∈ E, v ≠ 0)
    (h_sparse : ∀ W : Submodule (ZMod p) V,
      fCount (ZMod p) E W ≤ 2 * Module.finrank (ZMod p) W) :
    prodForms p E ≠ 0 := by
  intro h_zero
  -- Replace E by an inclusion-minimal vanishing sublist
  obtain ⟨E₀, hE₀_sub, hE₀_ne, hE₀_zero, hE₀_min⟩ := exists_minimal_vanishing_sublist p E h_zero
  have hE₀_nz : ∀ v ∈ E₀, v ≠ 0 := fun v hv => h_nz v (hE₀_sub.subset hv)
  have hE₀_sparse : ∀ W : Submodule (ZMod p) V,
      fCount (ZMod p) E₀ W ≤ 2 * Module.finrank (ZMod p) W := fun W =>
    le_trans (fCount_mono_sublist (ZMod p) hE₀_sub W) (h_sparse W)
  have hE₀_wt2 : ∀ D ∈ dirs (ZMod p) E₀, dirMult (ZMod p) E₀ D ≤ 2 := by
    intro D hD
    rcases (mem_dirs_iff (ZMod p) E₀ D).mp hD with ⟨v, hvE, hv0, rfl⟩
    rw [dirMult_eq_fCount_of_nonzero (ZMod p) hE₀_nz hv0]
    have hsp := hE₀_sparse (ZMod p ∙ v)
    rw [finrank_span_singleton hv0] at hsp
    omega
  -- Helper: eq. (4.1) from Weighted Root Lemma for any minimal vanishing list over ZMod p (p ≥ 7)
  have h_seven : ∀ {M : Type u} [AddCommGroup M] [Module (ZMod p) M] [Module.Finite (ZMod p) M]
      (H : List M), H ≠ [] → (∀ v ∈ H, v ≠ 0) → prodForms p H = 0 →
      (∀ H' : List M, H'.Sublist H → H'.length < H.length → prodForms p H' ≠ 0) →
      (∀ D ∈ dirs (ZMod p) H, dirMult (ZMod p) H D < p) →
      ∃ U : Submodule (ZMod p) M,
        (4 : ℤ) ≤ (FCount (ZMod p) H U : ℤ) + (sIn (ZMod p) H U : ℤ) -
          4 * (Module.finrank (ZMod p) U : ℤ) := by
    intro M _ _ _ H hH_ne hH_nz hH0 hH_min hH_lt
    rcases List.exists_mem_of_ne_nil H hH_ne with ⟨v₀, hv₀⟩
    obtain ⟨U, q, h, -, -, hhq, ha, hs, hF⟩ :=
      weighted_root_lemma p H hH_nz hH0 hH_min hH_lt v₀ hv₀
    refine ⟨U, ?_⟩
    have hp_int : (7 : ℤ) ≤ p := by exact_mod_cast hp
    have hhq_int : (h : ℤ) ≤ q := by exact_mod_cast hhq
    have ha_int : (Module.finrank (ZMod p) U : ℤ) ≤ 1 + 2 * q + h := by exact_mod_cast ha
    have hs_int : (Module.finrank (ZMod p) U : ℤ) + h ≤ sIn (ZMod p) H U := by exact_mod_cast hs
    have hF_int : (p : ℤ) + p * q + h ≤ FCount (ZMod p) H U := by exact_mod_cast hF
    nlinarith
  -- Choose maximizer W of potScaled (ZMod p) E₀ 2 1 of largest dimension
  obtain ⟨W, hW_max, hW_tie⟩ := exists_max_potScaled p E₀ 2 1
  -- Show 4 ≤ potScaled E₀ 2 1 W by applying eq. (4.1) + Lemma C at ⊥!
  have hW_ge4 : (4 : ℤ) ≤ potScaled (ZMod p) E₀ 2 1 W := by
    have hG0_wt2 : ∀ D ∈ dirs (ZMod p) (fullProj (ZMod p) E₀ ⊥),
        dirMult (ZMod p) (fullProj (ZMod p) E₀ ⊥) D ≤ 2 := by
      intro D hD
      rw [fullProj_bot_equiv (ZMod p) E₀ hE₀_nz] at hD ⊢
      let eBot : V ≃ₗ[ZMod p] (V ⧸ (⊥ : Submodule (ZMod p) V)) :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).symm
      have heBot : ∀ v : V, Submodule.mkQ (⊥ : Submodule (ZMod p) V) v = eBot v := fun _ => rfl
      have hmap_eq : E₀.map (Submodule.mkQ (⊥ : Submodule (ZMod p) V)) = E₀.map eBot := rfl
      rw [hmap_eq] at hD ⊢
      rcases (mem_dirs_iff (ZMod p) _ D).mp hD with ⟨q, hq, hq0, rfl⟩
      rcases List.mem_map.mp hq with ⟨v, hvE, rfl⟩
      have hv0 : v ≠ 0 := hE₀_nz v hvE
      have hmap : (ZMod p ∙ v).map eBot.toLinearMap = ZMod p ∙ eBot v :=
        map_span_singleton' (ZMod p) eBot.toLinearMap v
      rw [← hmap, dirMult_map_equiv]
      exact hE₀_wt2 _ ((mem_dirs_iff (ZMod p) E₀ _).mpr ⟨v, hvE, hv0, rfl⟩)
    -- Apply h_seven to fullProj E₀ ⊥ directly (via eBot)!
    let eBot : V ≃ₗ[ZMod p] (V ⧸ (⊥ : Submodule (ZMod p) V)) :=
      (Submodule.quotEquivOfEqBot ⊥ rfl).symm
    have hG0_eq : fullProj (ZMod p) E₀ ⊥ = E₀.map eBot := fullProj_bot_equiv (ZMod p) E₀ hE₀_nz
    have hG0_ne : fullProj (ZMod p) E₀ ⊥ ≠ [] := by rw [hG0_eq]; simpa using hE₀_ne
    have hG0_zero : prodForms p (fullProj (ZMod p) E₀ ⊥) = 0 := by
      have hG0_lin : fullProj (ZMod p) E₀ ⊥ = E₀.map eBot.toLinearMap := hG0_eq
      rw [hG0_lin, ← truncSymMap_prodForms p eBot.toLinearMap, hE₀_zero, map_zero]
    have hG0_min : ∀ H' : List (V ⧸ (⊥ : Submodule (ZMod p) V)),
        H'.Sublist (fullProj (ZMod p) E₀ ⊥) → H'.length < (fullProj (ZMod p) E₀ ⊥).length →
        prodForms p H' ≠ 0 := by
      intro H' hsub hlt h0
      have hsub_V : (H'.map eBot.symm).Sublist E₀ := by
        rw [hG0_eq] at hsub
        have h1 := hsub.map eBot.symm
        rw [List.map_map] at h1
        have hcomp : (⇑eBot.symm ∘ ⇑eBot) = id := by funext x; exact eBot.symm_apply_apply x
        simpa [hcomp] using h1
      have hlt_V : (H'.map eBot.symm).length < E₀.length := by
        rw [hG0_eq, List.length_map] at hlt; simpa using hlt
      apply hE₀_min (H'.map eBot.symm) hsub_V hlt_V
      have hmap_lin : H'.map eBot.symm = H'.map eBot.symm.toLinearMap := rfl
      rw [hmap_lin, ← truncSymMap_prodForms p eBot.symm.toLinearMap, h0, map_zero]
    obtain ⟨U₀, hU₀⟩ := h_seven (fullProj (ZMod p) E₀ ⊥) hG0_ne (fullProj_ne_zero (ZMod p) E₀ ⊥)
      hG0_zero hG0_min (fun D hD => lt_of_le_of_lt (hG0_wt2 D hD) (by omega))
    have hinc := potScaled_increment E₀ 2 1 ⊥ hG0_wt2 U₀
    have hbot := potScaled_bot_nonneg (K := ZMod p) E₀ hE₀_nz 2 1
    have hle := hW_max (U₀.comap (Submodule.mkQ ⊥))
    norm_num at hinc
    linarith
  -- Therefore E₀ ⊄ W!
  have h_not_all : ∃ v ∈ E₀, v ∉ W := by
    by_contra hall
    push Not at hall
    have hpot := potScaled_of_all_mem E₀ 2 1 W hall
    have hsp : (fCount (ZMod p) E₀ W : ℤ) ≤ 2 * (Module.finrank (ZMod p) W : ℤ) := by
      exact_mod_cast hE₀_sparse W
    norm_num at hpot
    linarith
  -- So G = fullProj (ZMod p) E₀ W vanishes, and by maximality all its weights are ≤ 2!
  set G := fullProj (ZMod p) E₀ W
  have hG_zero : prodForms p G = 0 := fullProj_vanishes_of_minimal p E₀ hE₀_zero hE₀_min W h_not_all
  have hG_wt2 : ∀ D ∈ dirs (ZMod p) G, dirMult (ZMod p) G D ≤ 2 :=
    max_potScaled_weights_le_two E₀ 2 1 (by omega) W hW_max hW_tie
  -- Choose minimal vanishing sublist H of G, apply h_seven, use monotonicity + Lemma C!
  obtain ⟨H, hH_sub, hH_ne, hH_zero, hH_min⟩ := exists_minimal_vanishing_sublist p G hG_zero
  have hH_nz : ∀ q ∈ H, q ≠ 0 := fun q hq => fullProj_ne_zero (ZMod p) E₀ W q (hH_sub.subset hq)
  have hH_lt : ∀ D ∈ dirs (ZMod p) H, dirMult (ZMod p) H D < p := fun D hD =>
    lt_of_le_of_lt
      (le_trans (dirMult_mono_sublist (ZMod p) hH_sub D)
        (hG_wt2 D (dirs_subset_of_sublist (ZMod p) hH_sub hD)))
      (by omega)
  obtain ⟨U, hU⟩ := h_seven H hH_ne hH_nz hH_zero hH_min hH_lt
  have hF_mono : (FCount (ZMod p) H U : ℤ) ≤ FCount (ZMod p) G U := by
    exact_mod_cast FCount_mono_sublist (ZMod p) hH_sub (fullProj_ne_zero (ZMod p) E₀ W) U
  have hs_mono : (sIn (ZMod p) H U : ℤ) ≤ sIn (ZMod p) G U := by
    exact_mod_cast sIn_mono_sublist (ZMod p) hH_sub U
  have hinc := potScaled_increment E₀ 2 1 W hG_wt2 U
  have hle := hW_max (U.comap (Submodule.mkQ W))
  dsimp only [G] at hF_mono hs_mono
  norm_num at hinc
  linarith

/-- Helper: a linearly independent family of `n` vectors contributes at most `finrank W` labels to `W`. -/
private lemma fCount_linIndep_le_finrank {K : Type uK} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {n : ℕ} (u : Fin n → V) (hu : LinearIndependent K u) (W : Submodule K V) :
    fCount K ((List.finRange n).map u) W ≤ Module.finrank K W := by
  set S : Finset (Fin n) := Finset.univ.filter (fun i => u i ∈ W)
  have hf_eq : fCount K ((List.finRange n).map u) W = S.card := by
    unfold fCount
    rw [List.countP_map, List.countP_eq_length_filter]
    have hnodup : ((List.finRange n).filter (fun i => decide (u i ∈ W))).Nodup :=
      (List.nodup_finRange n).filter _
    change ((List.finRange n).filter (fun i => decide (u i ∈ W))).length = S.card
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext i
    simp [S]
  rw [hf_eq]
  have hS_ind : LinearIndependent K (fun i : S => (⟨u i.1, (Finset.mem_filter.mp i.2).2⟩ : W)) := by
    have hcomp : W.subtype ∘ (fun i : S => (⟨u i.1, (Finset.mem_filter.mp i.2).2⟩ : W)) =
        u ∘ Subtype.val := rfl
    have hsub_ind : LinearIndependent K (u ∘ (Subtype.val : S → Fin n)) :=
      hu.comp Subtype.val Subtype.val_injective
    rw [← hcomp] at hsub_ind
    exact LinearIndependent.of_comp W.subtype hsub_ind
  have hcard := LinearIndependent.fintype_card_le_finrank hS_ind
  simpa using hcard

/-- **Corollary 1 (Affine Alon–Jaeger–Tarsi Conjecture for every prime `p ≥ 7`)**:
For every prime `p ≥ 7`, every `n : ℕ`, every invertible `n × n` matrix `M` over `ZMod p`
(`IsUnit M.det`), and all affine offsets `a, b : Fin n → ZMod p`, there exists
`x : Fin n → ZMod p` such that `x i + a i ≠ 0` and `(M.mulVec x) i + b i ≠ 0` for all `i`. -/
theorem alon_jaeger_tarsi_affine_prime_ge_7
    (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) (hM : IsUnit M.det)
    (a b : Fin n → ZMod p) :
    ∃ x : Fin n → ZMod p, (∀ i, x i + a i ≠ 0) ∧ (∀ i, M.mulVec x i + b i ≠ 0) := by
  let e : Fin n → (Fin n → ZMod p) := fun i => Pi.single i 1
  have he_eq : (Pi.basisFun (ZMod p) (Fin n) : Fin n → (Fin n → ZMod p)) = e := by
    ext i j; simp [e, Pi.basisFun_apply]
  have he_ind : LinearIndependent (ZMod p) e :=
    he_eq ▸ (Pi.basisFun (ZMod p) (Fin n)).linearIndependent
  let Mrows : Fin n → (Fin n → ZMod p) := fun i => M i
  have hM_ind : LinearIndependent (ZMod p) Mrows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hvec : M.vecMul c = 0 := by
      ext j
      have hj := congrFun hc j
      simpa [Mrows, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hmul : M⁻¹.vecMul (M.vecMul c) = 0 := by rw [hvec]; simp
    have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    have hc0 : c = 0 := by
      have h1 : M⁻¹.vecMul (M.vecMul c) = (M * M⁻¹).vecMul c := Matrix.vecMul_vecMul c M M⁻¹
      rw [hinv, Matrix.vecMul_one] at h1
      rw [← h1, hmul]
    exact congrFun hc0 i
  let E_pairs : List ((Fin n → ZMod p) × ZMod p) :=
    (List.finRange n).map (fun i => (e i, a i)) ++ (List.finRange n).map (fun i => (Mrows i, b i))
  have hE_fst : E_pairs.map Prod.fst =
      (List.finRange n).map e ++ (List.finRange n).map Mrows := by
    simp [E_pairs, List.map_append, List.map_map, Function.comp_def]
  have h_nz : ∀ v ∈ E_pairs.map Prod.fst, v ≠ 0 := by
    rw [hE_fst]
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
      exact he_ind.ne_zero i
    · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
      exact hM_ind.ne_zero i
  have h_sparse : ∀ W : Submodule (ZMod p) (Fin n → ZMod p),
      fCount (ZMod p) (E_pairs.map Prod.fst) W ≤ 2 * Module.finrank (ZMod p) W := by
    intro W
    rw [hE_fst]
    unfold fCount
    rw [List.countP_append]
    have h1 := fCount_linIndep_le_finrank e he_ind W
    have h2 := fCount_linIndep_le_finrank Mrows hM_ind W
    unfold fCount at h1 h2
    omega
  have hne : prodForms p (E_pairs.map Prod.fst) ≠ 0 :=
    theorem_1_truncated_nonvanishing p hp (E_pairs.map Prod.fst) h_nz h_sparse
  obtain ⟨φ, hφ⟩ := exists_affine_avoidance_of_prodForms_ne_zero p E_pairs hne
  let x : Fin n → ZMod p := fun j => φ (e j)
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · have hmem : (e i, a i) ∈ E_pairs :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    exact hφ (e i, a i) hmem
  · have hmem : (M i, b i) ∈ E_pairs :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hmul_eq : M.mulVec x i = φ (M i) := by
      have hMi : M i = ∑ j : Fin n, M i j • e j := by
        ext k
        simp [e, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hMi]
      rw [map_sum]
      simp only [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul, x]
    rw [hmul_eq]
    exact hφ (M i, b i) hmem

/-- **Concrete `𝔽_7` Affine Alon–Jaeger–Tarsi Theorem** (zero extra hypotheses!). -/
theorem alon_jaeger_tarsi_affine_F7
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 7)) (hM : IsUnit M.det)
    (a b : Fin n → ZMod 7) :
    ∃ x : Fin n → ZMod 7, (∀ i, x i + a i ≠ 0) ∧ (∀ i, M.mulVec x i + b i ≠ 0) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact alon_jaeger_tarsi_affine_prime_ge_7 7 le_rfl n M hM a b

/-- **Concrete `𝔽_7` Classical Alon–Jaeger–Tarsi Conjecture** (zero extra hypotheses!). -/
theorem alon_jaeger_tarsi_F7
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 7)) (hM : IsUnit M.det) :
    ∃ x : Fin n → ZMod 7, (∀ i, x i ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0) := by
  obtain ⟨x, hx, hMx⟩ := alon_jaeger_tarsi_affine_F7 n M hM 0 0
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · simpa using hx i
  · simpa using hMx i

end MainTheorems

/-! ## Section 4: Theorem 2 (Two Sufficient Conditions over `𝔽_5`, Section 5 of `main.tex`) -/

section F5Criteria

/-- Helper deriving indexed affine avoidance from `prodForms p E ≠ 0`. -/
lemma exists_indexed_affine_avoidance
    (p : ℕ) [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List V) (hne : prodForms p E ≠ 0)
    (offsets : Fin E.length → ZMod p) :
    ∃ x : Module.Dual (ZMod p) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0 := by
  let Ep : List (V × ZMod p) := (List.finRange E.length).map (fun i => (E.get i, offsets i))
  have hfst : Ep.map Prod.fst = E := by
    simp only [Ep, List.map_map, Function.comp_def]
    exact List.map_get_finRange E
  have hne' : prodForms p (Ep.map Prod.fst) ≠ 0 := by rwa [hfst]
  obtain ⟨x, hx⟩ := exists_affine_avoidance_of_prodForms_ne_zero p Ep hne'
  refine ⟨x, fun i => ?_⟩
  exact hx (E.get i, offsets i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- **Theorem 2(i) (Density criterion over `𝔽_5`, Section 5 of `main.tex`)**:
If `3 * f_E(W) < 5 * dim W + 4` for every nonzero subspace `W ≤ V`, then `P_E ≠ 0` in `T(V)`
and every list of affine offsets is avoidable. -/
theorem theorem_2_F5_density [Fact (Nat.Prime 5)]
    {V : Type u} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
    (E : List V)
    (h_nz : ∀ v ∈ E, v ≠ 0)
    (h_dens : ∀ W : Submodule (ZMod 5) V, W ≠ ⊥ →
      3 * fCount (ZMod 5) E W < 5 * Module.finrank (ZMod 5) W + 4) :
    prodForms 5 E ≠ 0 ∧
    ∀ offsets : Fin E.length → ZMod 5,
      ∃ x : Module.Dual (ZMod 5) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0 := by
  have hne : prodForms 5 E ≠ 0 := by
    intro h_zero
    obtain ⟨E₀, hE₀_sub, hE₀_ne, hE₀_zero, hE₀_min⟩ := exists_minimal_vanishing_sublist 5 E h_zero
    have hE₀_nz : ∀ v ∈ E₀, v ≠ 0 := fun v hv => h_nz v (hE₀_sub.subset hv)
    have hE₀_dens : ∀ W : Submodule (ZMod 5) V, W ≠ ⊥ →
        3 * fCount (ZMod 5) E₀ W < 5 * Module.finrank (ZMod 5) W + 4 := fun W hW =>
      lt_of_le_of_lt (Nat.mul_le_mul_left 3 (fCount_mono_sublist (ZMod 5) hE₀_sub W)) (h_dens W hW)
    have hE₀_wt2 : ∀ D ∈ dirs (ZMod 5) E₀, dirMult (ZMod 5) E₀ D ≤ 2 := by
      intro D hD
      rcases (mem_dirs_iff (ZMod 5) E₀ D).mp hD with ⟨v, hvE, hv0, rfl⟩
      rw [dirMult_eq_fCount_of_nonzero (ZMod 5) hE₀_nz hv0]
      have hne_bot : (ZMod 5 ∙ v) ≠ ⊥ := by
        intro hbot
        apply hv0
        have : v ∈ (⊥ : Submodule (ZMod 5) V) := hbot ▸ Submodule.mem_span_singleton_self v
        simpa using this
      have hd := hE₀_dens (ZMod 5 ∙ v) hne_bot
      rw [finrank_span_singleton hv0] at hd
      omega
    -- eq. (5.2) from Weighted Root Lemma at p = 5
    have h_five_dens : ∀ {M : Type u} [AddCommGroup M] [Module (ZMod 5) M] [Module.Finite (ZMod 5) M]
        (H : List M), H ≠ [] → (∀ v ∈ H, v ≠ 0) → prodForms 5 H = 0 →
        (∀ H' : List M, H'.Sublist H → H'.length < H.length → prodForms 5 H' ≠ 0) →
        (∀ D ∈ dirs (ZMod 5) H, dirMult (ZMod 5) H D < 5) →
        ∃ U : Submodule (ZMod 5) M,
          (8 : ℤ) ≤ 3 * ((FCount (ZMod 5) H U : ℤ) + (sIn (ZMod 5) H U : ℤ)) -
            10 * (Module.finrank (ZMod 5) U : ℤ) := by
      intro M _ _ _ H hH_ne hH_nz hH0 hH_min hH_lt
      rcases List.exists_mem_of_ne_nil H hH_ne with ⟨v₀, hv₀⟩
      obtain ⟨U, q, h, -, -, hhq, ha, hs, hF⟩ :=
        weighted_root_lemma 5 H hH_nz hH0 hH_min hH_lt v₀ hv₀
      refine ⟨U, ?_⟩
      have hhq_int : (h : ℤ) ≤ q := by exact_mod_cast hhq
      have ha_int : (Module.finrank (ZMod 5) U : ℤ) ≤ 1 + 2 * q + h := by exact_mod_cast ha
      have hs_int : (Module.finrank (ZMod 5) U : ℤ) + h ≤ sIn (ZMod 5) H U := by exact_mod_cast hs
      have hF_int : (5 : ℤ) + 5 * q + h ≤ FCount (ZMod 5) H U := by exact_mod_cast hF
      nlinarith
    -- Maximize potScaled (ZMod 5) E₀ 5 3 (= 6 * Φ_{E₀, 5/3})
    obtain ⟨W, hW_max, hW_tie⟩ := exists_max_potScaled 5 E₀ 5 3
    have hW_ge8 : (8 : ℤ) ≤ potScaled (ZMod 5) E₀ 5 3 W := by
      let eBot : V ≃ₗ[ZMod 5] (V ⧸ (⊥ : Submodule (ZMod 5) V)) :=
        (Submodule.quotEquivOfEqBot ⊥ rfl).symm
      have hG0_eq : fullProj (ZMod 5) E₀ ⊥ = E₀.map eBot := fullProj_bot_equiv (ZMod 5) E₀ hE₀_nz
      have hG0_wt2 : ∀ D ∈ dirs (ZMod 5) (fullProj (ZMod 5) E₀ ⊥),
          dirMult (ZMod 5) (fullProj (ZMod 5) E₀ ⊥) D ≤ 2 := by
        intro D hD
        rw [hG0_eq] at hD ⊢
        rcases (mem_dirs_iff (ZMod 5) _ D).mp hD with ⟨q, hq, _, rfl⟩
        rcases List.mem_map.mp hq with ⟨v, hvE, rfl⟩
        have hmap : (ZMod 5 ∙ v).map eBot.toLinearMap = ZMod 5 ∙ eBot v :=
          map_span_singleton' (ZMod 5) eBot.toLinearMap v
        rw [← hmap, dirMult_map_equiv]
        exact hE₀_wt2 _ ((mem_dirs_iff (ZMod 5) E₀ _).mpr ⟨v, hvE, hE₀_nz v hvE, rfl⟩)
      have hG0_ne : fullProj (ZMod 5) E₀ ⊥ ≠ [] := by rw [hG0_eq]; simpa using hE₀_ne
      have hG0_zero : prodForms 5 (fullProj (ZMod 5) E₀ ⊥) = 0 := by
        have hG0_lin : fullProj (ZMod 5) E₀ ⊥ = E₀.map eBot.toLinearMap := hG0_eq
        rw [hG0_lin, ← truncSymMap_prodForms 5 eBot.toLinearMap, hE₀_zero, map_zero]
      have hG0_min : ∀ H' : List (V ⧸ (⊥ : Submodule (ZMod 5) V)),
          H'.Sublist (fullProj (ZMod 5) E₀ ⊥) → H'.length < (fullProj (ZMod 5) E₀ ⊥).length →
          prodForms 5 H' ≠ 0 := by
        intro H' hsub hlt h0
        have hsub_V : (H'.map eBot.symm).Sublist E₀ := by
          rw [hG0_eq] at hsub
          have h1 := hsub.map eBot.symm
          rw [List.map_map] at h1
          have hcomp : (⇑eBot.symm ∘ ⇑eBot) = id := by funext x; exact eBot.symm_apply_apply x
          simpa [hcomp] using h1
        have hlt_V : (H'.map eBot.symm).length < E₀.length := by
          rw [hG0_eq, List.length_map] at hlt; simpa using hlt
        apply hE₀_min (H'.map eBot.symm) hsub_V hlt_V
        have hmap_lin : H'.map eBot.symm = H'.map eBot.symm.toLinearMap := rfl
        rw [hmap_lin, ← truncSymMap_prodForms 5 eBot.symm.toLinearMap, h0, map_zero]
      obtain ⟨U₀, hU₀⟩ := h_five_dens (fullProj (ZMod 5) E₀ ⊥) hG0_ne
        (fullProj_ne_zero (ZMod 5) E₀ ⊥) hG0_zero hG0_min
        (fun D hD => lt_of_le_of_lt (hG0_wt2 D hD) (by omega))
      have hinc := potScaled_increment E₀ 5 3 ⊥ hG0_wt2 U₀
      have hbot := potScaled_bot_nonneg (K := ZMod 5) E₀ hE₀_nz 5 3
      have hle := hW_max (U₀.comap (Submodule.mkQ ⊥))
      norm_num at hinc
      linarith
    have h_not_all : ∃ v ∈ E₀, v ∉ W := by
      by_contra hall
      push Not at hall
      rcases List.exists_mem_of_ne_nil E₀ hE₀_ne with ⟨v₀, hv₀⟩
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        apply hE₀_nz v₀ hv₀
        have : v₀ ∈ (⊥ : Submodule (ZMod 5) V) := hbot ▸ hall v₀ hv₀
        simpa using this
      have hpot := potScaled_of_all_mem E₀ 5 3 W hall
      have hd : (3 : ℤ) * (fCount (ZMod 5) E₀ W : ℤ) < 5 * (Module.finrank (ZMod 5) W : ℤ) + 4 := by
        exact_mod_cast hE₀_dens W hW_ne
      norm_num at hpot
      linarith
    set G := fullProj (ZMod 5) E₀ W
    have hG_zero : prodForms 5 G = 0 :=
      fullProj_vanishes_of_minimal 5 E₀ hE₀_zero hE₀_min W h_not_all
    have hG_wt2 : ∀ D ∈ dirs (ZMod 5) G, dirMult (ZMod 5) G D ≤ 2 :=
      max_potScaled_weights_le_two E₀ 5 3 (by omega) W hW_max hW_tie
    obtain ⟨H, hH_sub, hH_ne, hH_zero, hH_min⟩ := exists_minimal_vanishing_sublist 5 G hG_zero
    have hH_nz : ∀ q ∈ H, q ≠ 0 := fun q hq => fullProj_ne_zero (ZMod 5) E₀ W q (hH_sub.subset hq)
    have hH_lt : ∀ D ∈ dirs (ZMod 5) H, dirMult (ZMod 5) H D < 5 := fun D hD =>
      lt_of_le_of_lt
        (le_trans (dirMult_mono_sublist (ZMod 5) hH_sub D)
          (hG_wt2 D (dirs_subset_of_sublist (ZMod 5) hH_sub hD)))
        (by omega)
    obtain ⟨U, hU⟩ := h_five_dens H hH_ne hH_nz hH_zero hH_min hH_lt
    have hF_mono : (FCount (ZMod 5) H U : ℤ) ≤ FCount (ZMod 5) G U := by
      exact_mod_cast FCount_mono_sublist (ZMod 5) hH_sub (fullProj_ne_zero (ZMod 5) E₀ W) U
    have hs_mono : (sIn (ZMod 5) H U : ℤ) ≤ sIn (ZMod 5) G U := by
      exact_mod_cast sIn_mono_sublist (ZMod 5) hH_sub U
    have hinc := potScaled_increment E₀ 5 3 W hG_wt2 U
    have hle := hW_max (U.comap (Submodule.mkQ W))
    dsimp only [G] at hF_mono hs_mono
    norm_num at hinc
    linarith
  exact ⟨hne, exists_indexed_affine_avoidance 5 E hne⟩

/-- **Theorem 2(ii) (Projection criterion over `𝔽_5`, Section 5 of `main.tex`)**:
If all direction weights are `≤ 4` and `F_E(W) ≤ 2 * dim W + 2` for every subspace `W ≤ V`,
then `P_E ≠ 0` in `T(V)` and every list of affine offsets is avoidable. -/
theorem theorem_2_F5_projection [Fact (Nat.Prime 5)]
    {V : Type u} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
    (E : List V)
    (h_nz : ∀ v ∈ E, v ≠ 0)
    (h_wt : ∀ D ∈ dirs (ZMod 5) E, dirMult (ZMod 5) E D ≤ 4)
    (h_proj : ∀ W : Submodule (ZMod 5) V,
      FCount (ZMod 5) E W ≤ 2 * Module.finrank (ZMod 5) W + 2) :
    prodForms 5 E ≠ 0 ∧
    ∀ offsets : Fin E.length → ZMod 5,
      ∃ x : Module.Dual (ZMod 5) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0 := by
  have hne : prodForms 5 E ≠ 0 := by
    intro h_zero
    obtain ⟨E₀, hE₀_sub, hE₀_ne, hE₀_zero, hE₀_min⟩ := exists_minimal_vanishing_sublist 5 E h_zero
    have hE₀_nz : ∀ v ∈ E₀, v ≠ 0 := fun v hv => h_nz v (hE₀_sub.subset hv)
    have hE₀_lt : ∀ D ∈ dirs (ZMod 5) E₀, dirMult (ZMod 5) E₀ D < 5 := fun D hD =>
      lt_of_le_of_lt
        (le_trans (dirMult_mono_sublist (ZMod 5) hE₀_sub D)
          (h_wt D (dirs_subset_of_sublist (ZMod 5) hE₀_sub hD)))
        (by omega)
    rcases List.exists_mem_of_ne_nil E₀ hE₀_ne with ⟨v₀, hv₀⟩
    obtain ⟨U, q, h, -, -, hhq, ha, -, hF⟩ :=
      weighted_root_lemma 5 E₀ hE₀_nz hE₀_zero hE₀_min hE₀_lt v₀ hv₀
    have hF_mono := FCount_mono_sublist (ZMod 5) hE₀_sub h_nz U
    have hF_ub := h_proj U
    omega
  exact ⟨hne, exists_indexed_affine_avoidance 5 E hne⟩

/-- **Theorem 2 (Combined `𝔽_5` Sufficient Criteria, `thm:five` of `main.tex`)**:
Over `𝔽_5`, either the density criterion (i) or the projection criterion (ii) implies
`prodForms 5 E ≠ 0` and affine avoidance for every list of offsets. -/
theorem theorem_2_F5_criteria [Fact (Nat.Prime 5)]
    {V : Type u} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
    (E : List V)
    (h_nz : ∀ v ∈ E, v ≠ 0)
    (h_crit :
      (∀ W : Submodule (ZMod 5) V, W ≠ ⊥ →
        3 * fCount (ZMod 5) E W < 5 * Module.finrank (ZMod 5) W + 4) ∨
      ((∀ D ∈ dirs (ZMod 5) E, dirMult (ZMod 5) E D ≤ 4) ∧
       (∀ W : Submodule (ZMod 5) V,
        FCount (ZMod 5) E W ≤ 2 * Module.finrank (ZMod 5) W + 2))) :
    prodForms 5 E ≠ 0 ∧
    ∀ offsets : Fin E.length → ZMod 5,
      ∃ x : Module.Dual (ZMod 5) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0 := by
  rcases h_crit with h_dens | ⟨h_wt, h_proj⟩
  · exact theorem_2_F5_density E h_nz h_dens
  · exact theorem_2_F5_projection E h_nz h_wt h_proj

end F5Criteria

end AJTF7

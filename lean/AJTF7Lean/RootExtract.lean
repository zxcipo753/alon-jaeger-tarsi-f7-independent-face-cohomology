module

public import AJTF7Lean.TruncSym
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace AJTF7

open Module MvPolynomial
open scoped Classical

/-! ## Section 1: Direction Counts and Monotonicity (Section 2.1 of `main.tex`) -/

section DirectionCounts

open scoped Classical

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Number of labels in `E` lying in subspace `W`, counted with multiplicity: `f_E(W)`. -/
noncomputable def fCount (E : List V) (W : Submodule K V) : ℕ :=
  E.countP (fun v => decide (v ∈ W))

/-- Multiplicity of a direction `D` in `E` (counting only nonzero labels generating `D`). -/
noncomputable def dirMult (E : List V) (D : Submodule K V) : ℕ :=
  E.countP (fun v => decide (v ≠ 0 ∧ K ∙ v = D))

/-- Finset of distinct directions (`1`-dimensional subspaces) occurring in `E`. -/
noncomputable def dirs (E : List V) : Finset (Submodule K V) :=
  ((E.filter (fun v => decide (v ≠ 0))).map (fun v => K ∙ v)).toFinset

/-- Number of occurring directions of `E` contained in `U`: `s_{in, E}(U)`. -/
noncomputable def sIn (E : List V) (U : Submodule K V) : ℕ :=
  ((dirs K E).filter (fun D => D ≤ U)).card

/-- Distinct nonzero projected directions of `E` in `V ⧸ U`. -/
noncomputable def projDirs (E : List V) (U : Submodule K V) : Finset (Submodule K (V ⧸ U)) :=
  dirs K (E.map (Submodule.mkQ U))

/-- Sum over nonzero projected directions `D'` in `V ⧸ U` of the heaviest original direction
multiplicity mapping onto `D'`: `B_E(U)`. -/
noncomputable def BCount (E : List V) (U : Submodule K V) : ℕ :=
  ∑ D' ∈ projDirs K E U,
    ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E)

/-- `F_E(U) = |E| - B_E(U)`. -/
noncomputable def FCount (E : List V) (U : Submodule K V) : ℕ :=
  E.length - BCount K E U

lemma map_span_singleton' {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (v : V) : (K ∙ v).map f = K ∙ f v := by
  rw [Submodule.map_span, Set.image_singleton]

lemma span_singleton_eq_iff_exists_smul {u v : V} (hu : u ≠ 0) (_hv : v ≠ 0) :
    (K ∙ u = K ∙ v) ↔ ∃ c : K, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro h
    have hu_mem : u ∈ K ∙ v := h ▸ Submodule.mem_span_singleton_self u
    rcases Submodule.mem_span_singleton.mp hu_mem with ⟨c, hc⟩
    refine ⟨c, ?_, hc.symm⟩
    intro hc0
    subst hc0
    simp only [zero_smul] at hc
    exact hu hc.symm
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) v

lemma mem_span_singleton_iff_eq_span {u v : V} (hu : u ≠ 0) (_hv : v ≠ 0) :
    u ∈ K ∙ v ↔ K ∙ u = K ∙ v := by
  constructor
  · intro h
    rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro h0; subst h0; simp only [zero_smul] at hc; exact hu hc.symm
    rw [← hc]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) v
  · intro h
    rw [← h]
    exact Submodule.mem_span_singleton_self u

lemma fCount_nil (W : Submodule K V) : fCount K ([] : List V) W = 0 := by
  simp [fCount]

lemma fCount_cons (v : V) (E : List V) (W : Submodule K V) :
    fCount K (v :: E) W = (if v ∈ W then 1 else 0) + fCount K E W := by
  unfold fCount
  rw [List.countP_cons]
  split_ifs with h1 h2 h2 <;> simp_all [Nat.add_comm]

lemma fCount_perm {E₁ E₂ : List V} (h : E₁.Perm E₂) (W : Submodule K V) :
    fCount K E₁ W = fCount K E₂ W :=
  h.countP_eq _

lemma fCount_le_length (E : List V) (W : Submodule K V) : fCount K E W ≤ E.length :=
  List.countP_le_length

lemma fCount_eq_length_of_subset {E : List V} {W : Submodule K V} (h : ∀ v ∈ E, v ∈ W) :
    fCount K E W = E.length := by
  rw [fCount, List.countP_eq_length]
  intro v hv
  simpa using h v hv

lemma fCount_mono_sublist {E₁ E₂ : List V} (hsub : E₁.Sublist E₂) (W : Submodule K V) :
    fCount K E₁ W ≤ fCount K E₂ W := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih => rw [fCount_cons]; omega
  | cons_cons a _ ih => rw [fCount_cons, fCount_cons]; omega

lemma dirMult_nil (D : Submodule K V) : dirMult K ([] : List V) D = 0 := by
  simp [dirMult]

lemma dirMult_cons (v : V) (E : List V) (D : Submodule K V) :
    dirMult K (v :: E) D = (if v ≠ 0 ∧ K ∙ v = D then 1 else 0) + dirMult K E D := by
  unfold dirMult
  rw [List.countP_cons]
  split_ifs with h1 h2 h2 <;> simp_all [Nat.add_comm]

lemma dirMult_perm {E₁ E₂ : List V} (h : E₁.Perm E₂) (D : Submodule K V) :
    dirMult K E₁ D = dirMult K E₂ D :=
  h.countP_eq _

lemma dirMult_le_fCount (E : List V) (D : Submodule K V) : dirMult K E D ≤ fCount K E D := by
  unfold dirMult fCount
  refine List.countP_mono_left fun v _ hv => ?_
  simp only [decide_eq_true_eq] at hv ⊢
  rw [← hv.2]
  exact Submodule.mem_span_singleton_self v

lemma dirMult_eq_fCount_of_nonzero {E : List V} (hnz : ∀ u ∈ E, u ≠ 0) {v : V} (hv : v ≠ 0) :
    dirMult K E (K ∙ v) = fCount K E (K ∙ v) := by
  unfold dirMult fCount
  refine List.countP_congr fun u hu => ?_
  have hu0 : u ≠ 0 := hnz u hu
  by_cases hmem : u ∈ K ∙ v
  · have hspan := (mem_span_singleton_iff_eq_span K hu0 hv).mp hmem
    simp [hmem, hu0, hspan]
  · have hspan : K ∙ u ≠ K ∙ v := fun h => hmem ((mem_span_singleton_iff_eq_span K hu0 hv).mpr h)
    simp [hmem, hspan]

lemma mem_dirs_iff (E : List V) (D : Submodule K V) :
    D ∈ dirs K E ↔ ∃ v ∈ E, v ≠ 0 ∧ K ∙ v = D := by
  unfold dirs
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases List.mem_filter.mp hv with ⟨hvE, hv0⟩
    exact ⟨v, hvE, of_decide_eq_true hv0, rfl⟩
  · rintro ⟨v, hvE, hv0, rfl⟩
    exact ⟨v, List.mem_filter.mpr ⟨hvE, decide_eq_true hv0⟩, rfl⟩

lemma dirMult_pos_of_mem_dirs {E : List V} {D : Submodule K V} (hD : D ∈ dirs K E) :
    1 ≤ dirMult K E D := by
  rcases (mem_dirs_iff K E D).mp hD with ⟨v, hvE, hv0, rfl⟩
  unfold dirMult
  exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨v, hvE, by rw [decide_eq_true_eq]; exact ⟨hv0, rfl⟩⟩)

lemma dirMult_eq_zero_of_notMem_dirs {E : List V} {D : Submodule K V} (hD : D ∉ dirs K E) :
    dirMult K E D = 0 := by
  unfold dirMult
  rw [List.countP_eq_zero]
  intro v hv h
  simp only [decide_eq_true_eq] at h
  exact hD ((mem_dirs_iff K E D).mpr ⟨v, hv, h.1, h.2⟩)

lemma dirs_subset_of_sublist {E₁ E₂ : List V} (hsub : E₁.Sublist E₂) :
    dirs K E₁ ⊆ dirs K E₂ := by
  intro D hD
  rcases (mem_dirs_iff K E₁ D).mp hD with ⟨v, hv, hv0, rfl⟩
  exact (mem_dirs_iff K E₂ _).mpr ⟨v, hsub.subset hv, hv0, rfl⟩

lemma dirs_perm {E₁ E₂ : List V} (h : E₁.Perm E₂) : dirs K E₁ = dirs K E₂ := by
  ext D
  simp only [mem_dirs_iff]
  exact exists_congr fun v => by rw [h.mem_iff]

lemma sum_dirMult_eq_length {E : List V} (hnz : ∀ v ∈ E, v ≠ 0) :
    ∑ D ∈ dirs K E, dirMult K E D = E.length := by
  induction E with
  | nil => simp [dirs]
  | cons v vs ih =>
    have hv0 : v ≠ 0 := hnz v (List.mem_cons_self ..)
    have hvs : ∀ u ∈ vs, u ≠ 0 := fun u hu => hnz u (List.mem_cons_of_mem _ hu)
    have hdirs : dirs K (v :: vs) = insert (K ∙ v) (dirs K vs) := by
      ext D
      simp only [Finset.mem_insert, mem_dirs_iff, List.mem_cons]
      constructor
      · rintro ⟨u, rfl | hu, hu0, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hu, hu0, rfl⟩
      · rintro (rfl | ⟨u, hu, hu0, rfl⟩)
        · exact ⟨v, Or.inl rfl, hv0, rfl⟩
        · exact ⟨u, Or.inr hu, hu0, rfl⟩
    rw [hdirs, List.length_cons]
    by_cases hmem : K ∙ v ∈ dirs K vs
    · rw [Finset.insert_eq_of_mem hmem]
      calc ∑ D ∈ dirs K vs, dirMult K (v :: vs) D
          = ∑ D ∈ dirs K vs, ((if K ∙ v = D then 1 else 0) + dirMult K vs D) := by
            refine Finset.sum_congr rfl fun D _ => ?_
            rw [dirMult_cons]; simp [hv0]
        _ = (∑ D ∈ dirs K vs, if K ∙ v = D then 1 else 0) + ∑ D ∈ dirs K vs, dirMult K vs D :=
            Finset.sum_add_distrib
        _ = 1 + vs.length := by
            rw [Finset.sum_ite_eq, ih hvs]; simp [hmem]
        _ = vs.length + 1 := Nat.add_comm _ _
    · rw [Finset.sum_insert hmem]
      have hhead : dirMult K (v :: vs) (K ∙ v) = 1 := by
        rw [dirMult_cons, dirMult_eq_zero_of_notMem_dirs K hmem]
        simp [hv0]
      have htail : ∑ D ∈ dirs K vs, dirMult K (v :: vs) D = ∑ D ∈ dirs K vs, dirMult K vs D := by
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [dirMult_cons]
        have hne : K ∙ v ≠ D := fun h => hmem (h ▸ hD)
        simp [hne]
      rw [hhead, htail, ih hvs, Nat.add_comm]

lemma sIn_mono_sublist {E₁ E₂ : List V} (hsub : E₁.Sublist E₂) (U : Submodule K V) :
    sIn K E₁ U ≤ sIn K E₂ U :=
  Finset.card_le_card (Finset.filter_subset_filter _ (dirs_subset_of_sublist K hsub))

lemma sIn_perm {E₁ E₂ : List V} (h : E₁.Perm E₂) (U : Submodule K V) :
    sIn K E₁ U = sIn K E₂ U := by
  simp [sIn, dirs_perm K h]

lemma BCount_perm {E₁ E₂ : List V} (h : E₁.Perm E₂) (U : Submodule K V) :
    BCount K E₁ U = BCount K E₂ U := by
  unfold BCount projDirs
  rw [dirs_perm K (h.map _), dirs_perm K h]
  refine Finset.sum_congr rfl fun D' _ => ?_
  refine Finset.sup_congr rfl fun D _ => dirMult_perm K h D

lemma FCount_perm {E₁ E₂ : List V} (h : E₁.Perm E₂) (U : Submodule K V) :
    FCount K E₁ U = FCount K E₂ U := by
  simp [FCount, h.length_eq, BCount_perm K h]

lemma BCount_le_length {E : List V} (hnz : ∀ v ∈ E, v ≠ 0) (U : Submodule K V) :
    BCount K E U ≤ E.length := by
  unfold BCount
  have h1 : ∀ D' ∈ projDirs K E U,
      ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E) ≤
      ∑ D ∈ (dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D'), dirMult K E D := by
    intro D' _
    rw [Finset.sup_le_iff]
    intro D hD
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hD
  calc ∑ D' ∈ projDirs K E U,
        ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E)
      ≤ ∑ D' ∈ projDirs K E U,
        ∑ D ∈ (dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D'), dirMult K E D :=
        Finset.sum_le_sum h1
    _ = ∑ D ∈ (projDirs K E U).biUnion
          (fun D' => (dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')),
          dirMult K E D := by
        symm
        refine Finset.sum_biUnion ?_
        intro D₁ _ D₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro D hD₁ hD₂
        exact hne ((Finset.mem_filter.mp hD₁).2.symm.trans (Finset.mem_filter.mp hD₂).2)
    _ ≤ ∑ D ∈ dirs K E, dirMult K E D := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro D hD
        rcases Finset.mem_biUnion.mp hD with ⟨_, _, hmem⟩
        exact (Finset.mem_filter.mp hmem).1
    _ = E.length := sum_dirMult_eq_length K hnz

lemma BCount_cons_le (v : V) (E : List V) (U : Submodule K V) :
    BCount K (v :: E) U ≤ BCount K E U + 1 := by
  unfold BCount
  by_cases hvU : Submodule.mkQ U v = 0
  · have hproj : projDirs K (v :: E) U = projDirs K E U := by
      ext D'
      simp only [projDirs, mem_dirs_iff, List.mem_map, List.mem_cons]
      constructor
      · rintro ⟨w, ⟨u, rfl | hu, rfl⟩, hw0, rfl⟩
        · exact absurd hvU hw0
        · exact ⟨_, ⟨u, hu, rfl⟩, hw0, rfl⟩
      · rintro ⟨w, ⟨u, hu, rfl⟩, hw0, rfl⟩
        exact ⟨_, ⟨u, Or.inr hu, rfl⟩, hw0, rfl⟩
    rw [hproj]
    have hle : ∑ D' ∈ projDirs K E U,
        ((dirs K (v :: E)).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K (v :: E)) ≤
        ∑ D' ∈ projDirs K E U,
        ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E) := by
      refine Finset.sum_le_sum fun D' hD' => ?_
      have hD'_ne_bot : D' ≠ ⊥ := by
        rcases (mem_dirs_iff K _ D').mp hD' with ⟨w, _, hw0, rfl⟩
        intro hbot
        apply hw0
        have : w ∈ (⊥ : Submodule K (V ⧸ U)) := hbot ▸ Submodule.mem_span_singleton_self w
        simpa using this
      rw [Finset.sup_le_iff]
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hD_mem, hD_map⟩
      have hD_ne : D ≠ K ∙ v := by
        intro heq
        subst heq
        apply hD'_ne_bot
        rw [← hD_map, map_span_singleton', hvU, Submodule.span_zero_singleton]
      have hD_in_E : D ∈ dirs K E := by
        rcases (mem_dirs_iff K _ D).mp hD_mem with ⟨u, hu_mem, hu0, rfl⟩
        rcases List.mem_cons.mp hu_mem with rfl | hu
        · exact absurd rfl hD_ne
        · exact (mem_dirs_iff K E _).mpr ⟨u, hu, hu0, rfl⟩
      have hmult : dirMult K (v :: E) D = dirMult K E D := by
        rw [dirMult_cons]
        have : ¬ (v ≠ 0 ∧ K ∙ v = D) := fun h => hD_ne h.2.symm
        simp [this]
      rw [hmult]
      exact Finset.le_sup (f := dirMult K E) (Finset.mem_filter.mpr ⟨hD_in_E, hD_map⟩)
    omega
  · have hv0 : v ≠ 0 := fun h => hvU (by simp [h])
    set D0' : Submodule K (V ⧸ U) := K ∙ Submodule.mkQ U v
    have hproj : projDirs K (v :: E) U = insert D0' (projDirs K E U) := by
      ext D'
      simp only [Finset.mem_insert, projDirs, mem_dirs_iff, List.mem_map, List.mem_cons]
      constructor
      · rintro ⟨w, ⟨u, rfl | hu, rfl⟩, hw0, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨_, ⟨u, hu, rfl⟩, hw0, rfl⟩
      · rintro (rfl | ⟨w, ⟨u, hu, rfl⟩, hw0, rfl⟩)
        · exact ⟨_, ⟨v, Or.inl rfl, rfl⟩, hvU, rfl⟩
        · exact ⟨_, ⟨u, Or.inr hu, rfl⟩, hw0, rfl⟩
    have hother : ∀ D' ∈ projDirs K E U, D' ≠ D0' →
        ((dirs K (v :: E)).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K (v :: E)) ≤
        ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E) := by
      intro D' _ hne
      rw [Finset.sup_le_iff]
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hD_mem, hD_map⟩
      have hD_ne : D ≠ K ∙ v := by
        intro heq; subst heq
        apply hne
        rw [← hD_map, map_span_singleton']
      have hD_in_E : D ∈ dirs K E := by
        rcases (mem_dirs_iff K _ D).mp hD_mem with ⟨u, hu_mem, hu0, rfl⟩
        rcases List.mem_cons.mp hu_mem with rfl | hu
        · exact absurd rfl hD_ne
        · exact (mem_dirs_iff K E _).mpr ⟨u, hu, hu0, rfl⟩
      have hmult : dirMult K (v :: E) D = dirMult K E D := by
        rw [dirMult_cons]
        have : ¬ (v ≠ 0 ∧ K ∙ v = D) := fun h => hD_ne h.2.symm
        simp [this]
      rw [hmult]
      exact Finset.le_sup (f := dirMult K E) (Finset.mem_filter.mpr ⟨hD_in_E, hD_map⟩)
    have hD0'_bound :
        ((dirs K (v :: E)).filter (fun D => D.map (Submodule.mkQ U) = D0')).sup (dirMult K (v :: E)) ≤
        ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D0')).sup (dirMult K E) + 1 := by
      rw [Finset.sup_le_iff]
      intro D hD
      rcases Finset.mem_filter.mp hD with ⟨hD_mem, hD_map⟩
      by_cases hDv : D = K ∙ v
      · subst hDv
        rw [dirMult_cons]
        have hcond : (if v ≠ 0 ∧ K ∙ v = K ∙ v then 1 else 0) = 1 := by simp [hv0]
        rw [hcond]
        by_cases hmemE : K ∙ v ∈ dirs K E
        · have hle : dirMult K E (K ∙ v) ≤
              ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D0')).sup (dirMult K E) :=
            Finset.le_sup (f := dirMult K E) (Finset.mem_filter.mpr ⟨hmemE, hD_map⟩)
          omega
        · rw [dirMult_eq_zero_of_notMem_dirs K hmemE]
          omega
      · have hD_in_E : D ∈ dirs K E := by
          rcases (mem_dirs_iff K _ D).mp hD_mem with ⟨u, hu_mem, hu0, rfl⟩
          rcases List.mem_cons.mp hu_mem with rfl | hu
          · exact absurd rfl hDv
          · exact (mem_dirs_iff K E _).mpr ⟨u, hu, hu0, rfl⟩
        have hmult : dirMult K (v :: E) D = dirMult K E D := by
          rw [dirMult_cons]
          have : ¬ (v ≠ 0 ∧ K ∙ v = D) := fun h => hDv h.2.symm
          simp [this]
        rw [hmult]
        have hle : dirMult K E D ≤
            ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D0')).sup (dirMult K E) :=
          Finset.le_sup (f := dirMult K E) (Finset.mem_filter.mpr ⟨hD_in_E, hD_map⟩)
        omega
    rw [hproj]
    by_cases hmem0 : D0' ∈ projDirs K E U
    · rw [Finset.insert_eq_of_mem hmem0]
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem0]
      have hrest : ∑ D' ∈ (projDirs K E U).erase D0',
          ((dirs K (v :: E)).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K (v :: E)) ≤
          ∑ D' ∈ (projDirs K E U).erase D0',
          ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E) :=
        Finset.sum_le_sum fun D' hD' =>
          hother D' (Finset.mem_of_mem_erase hD') (Finset.ne_of_mem_erase hD')
      omega
    · rw [Finset.sum_insert hmem0]
      have h0_empty : (dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D0') = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro D hD hmap
        apply hmem0
        rcases (mem_dirs_iff K E D).mp hD with ⟨u, huE, _, rfl⟩
        have hmk_ne : Submodule.mkQ U u ≠ 0 := by
          intro hz
          have hbot : D0' = ⊥ := by
            rw [← hmap, map_span_singleton', hz, Submodule.span_zero_singleton]
          have : Submodule.mkQ U v ∈ (⊥ : Submodule K (V ⧸ U)) :=
            hbot ▸ Submodule.mem_span_singleton_self (Submodule.mkQ U v)
          exact hvU (by simpa using this)
        exact (mem_dirs_iff K _ D0').mpr ⟨Submodule.mkQ U u, List.mem_map.mpr ⟨u, huE, rfl⟩,
          hmk_ne, by rw [← hmap, map_span_singleton']⟩
      rw [h0_empty, Finset.sup_empty, Nat.bot_eq_zero] at hD0'_bound
      have hrest : ∑ D' ∈ projDirs K E U,
          ((dirs K (v :: E)).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K (v :: E)) ≤
          ∑ D' ∈ projDirs K E U,
          ((dirs K E).filter (fun D => D.map (Submodule.mkQ U) = D')).sup (dirMult K E) :=
        Finset.sum_le_sum fun D' hD' => hother D' hD' (fun h => hmem0 (h ▸ hD'))
      omega

lemma exists_perm_append_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    ∃ R : List α, l₂.Perm (l₁ ++ R) := by
  induction h with
  | slnil => exact ⟨[], List.Perm.refl _⟩
  | cons a _ ih =>
    rcases ih with ⟨R, hR⟩
    exact ⟨a :: R, (hR.cons a).trans List.perm_middle.symm⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨R, hR⟩
    exact ⟨R, hR.cons a⟩

lemma FCount_mono_sublist {E₁ E₂ : List V} (hsub : E₁.Sublist E₂)
    (hnz₂ : ∀ v ∈ E₂, v ≠ 0) (U : Submodule K V) :
    FCount K E₁ U ≤ FCount K E₂ U := by
  rcases exists_perm_append_of_sublist hsub with ⟨R, hR⟩
  rw [FCount_perm K hR]
  have hnz_app : ∀ v ∈ E₁ ++ R, v ≠ 0 := fun v hv => hnz₂ v (hR.mem_iff.mpr hv)
  clear hR hnz₂ hsub
  induction R with
  | nil => simp
  | cons r rs ih =>
    have hnz_rs : ∀ v ∈ E₁ ++ rs, v ≠ 0 := fun v hv =>
      hnz_app v (by
        rcases List.mem_append.mp hv with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    have hperm_step : (E₁ ++ (r :: rs)).Perm (r :: (E₁ ++ rs)) := List.perm_middle
    rw [FCount_perm K hperm_step]
    have hstep := BCount_cons_le K r (E₁ ++ rs) U
    have hB_le := BCount_le_length K hnz_rs U
    have hih := ih hnz_rs
    unfold FCount at hih ⊢
    rw [List.length_cons]
    omega

end DirectionCounts

/-! ## Section 2: Removing the Root Direction (Section 2.2 of `main.tex`) -/

section RootExtraction

variable (p : ℕ) [Fact p.Prime]

/-- Extract the coefficient of `X (Sum.inl ()) ^ j` from a polynomial in `Unit ⊕ Fin r`. -/
noncomputable def coeffSlice {r : ℕ} (j : ℕ) (f : MvPolynomial (Unit ⊕ Fin r) (ZMod p)) :
    MvPolynomial (Fin r) (ZMod p) :=
  letI := Classical.decEq (Fin r →₀ ℕ)
  ∑ m ∈ f.support with m (Sum.inl ()) = j,
    MvPolynomial.monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) (f.coeff m)

lemma coeff_coeffSlice {r : ℕ} (j : ℕ) (f : MvPolynomial (Unit ⊕ Fin r) (ZMod p))
    (a : Fin r →₀ ℕ) :
    (coeffSlice p j f).coeff a = f.coeff (Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr) := by
  classical
  unfold coeffSlice
  rw [MvPolynomial.coeff_sum]
  set m0 : (Unit ⊕ Fin r) →₀ ℕ := Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr
  have hm0_inl : m0 (Sum.inl ()) = j := by
    have h0 : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
      Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
    simp [m0, h0]
  have hm0_comap : m0.comapDomain Sum.inr Sum.inr_injective.injOn = a := by
    ext k
    simp [m0, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
  have huniq : ∀ m : (Unit ⊕ Fin r) →₀ ℕ, m (Sum.inl ()) = j →
      m.comapDomain Sum.inr Sum.inr_injective.injOn = a → m = m0 := by
    intro m hmj hma
    ext x
    cases x with
    | inl u =>
      cases u
      rw [hmj, hm0_inl]
    | inr k =>
      have hk : m (Sum.inr k) = a k := DFunLike.congr_fun hma k
      rw [hk]
      simp [m0, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
  by_cases hm0 : m0 ∈ f.support
  · rw [Finset.sum_eq_single m0]
    · rw [hm0_comap, MvPolynomial.coeff_monomial]; simp
    · intro m hm hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        exact hne (huniq m (Finset.mem_filter.mp hm).2 heq)
      · rfl
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hm0, hm0_inl⟩)
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hm0).symm
    · intro m hm
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have heqm : m = m0 := huniq m (Finset.mem_filter.mp hm).2 heq
        exact hm0 (heqm ▸ (Finset.mem_filter.mp hm).1)
      · rfl

lemma coeffSlice_mem_homogeneousSubmodule {r d : ℕ} (j : ℕ)
    {f : MvPolynomial (Unit ⊕ Fin r) (ZMod p)}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Unit ⊕ Fin r) (ZMod p) d)
    (hjd : j ≤ d) :
    coeffSlice p j f ∈ MvPolynomial.homogeneousSubmodule (Fin r) (ZMod p) (d - j) := by
  intro a ha
  rw [coeff_coeffSlice] at ha
  have hw := hf ha
  have hsum : (Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr).sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  have hsplit : (Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr).sum (fun _ k => k) =
      j + a.sum (fun _ k => k) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [Finsupp.sum_single_index rfl]
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  have ha_deg : a.sum (fun _ k => k) = d - j := by omega
  simpa [Finsupp.weight_apply, Finsupp.sum] using ha_deg

/-- Expanding `f` modulo `truncIdeal (fun _ => some p)` as `∑ j < p, X (inl ())^j * rename inr (coeffSlice j f)`. -/
lemma sub_sum_coeffSlice_mem_truncIdeal {r : ℕ} (f : MvPolynomial (Unit ⊕ Fin r) (ZMod p)) :
    f - ∑ j ∈ Finset.range p,
        MvPolynomial.X (Sum.inl ()) ^ j * MvPolynomial.rename Sum.inr (coeffSlice p j f) ∈
      truncIdeal (ZMod p) (fun _ : Unit ⊕ Fin r => some p) := by
  rw [mem_truncIdeal_iff]
  intro m hm
  have hlt_inl : m (Sum.inl ()) < p := hm (Sum.inl ()) p rfl
  have hsub : (f - ∑ j ∈ Finset.range p,
      MvPolynomial.X (Sum.inl ()) ^ j * MvPolynomial.rename Sum.inr (coeffSlice p j f)).coeff m =
      f.coeff m - ∑ j ∈ Finset.range p,
        (MvPolynomial.X (Sum.inl ()) ^ j * MvPolynomial.rename Sum.inr (coeffSlice p j f)).coeff m := by
    simp
  rw [hsub]
  set j0 := m (Sum.inl ())
  set a0 : Fin r →₀ ℕ := m.comapDomain Sum.inr Sum.inr_injective.injOn
  have hm_eq : m = Finsupp.single (Sum.inl ()) j0 + a0.mapDomain Sum.inr := by
    ext x
    cases x with
    | inl u =>
      cases u
      have h0 : (a0.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a0 _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
      simp [j0, h0]
    | inr k =>
      simp [a0, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
  have hterm : ∀ j : ℕ,
      (MvPolynomial.X (Sum.inl ()) ^ j * MvPolynomial.rename Sum.inr (coeffSlice p j f)).coeff m =
      if j = j0 then f.coeff m else 0 := by
    intro j
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    by_cases hle : Finsupp.single (Sum.inl ()) j ≤ m
    · simp only [hle, ↓reduceIte, one_mul]
      by_cases hEq : j = j0
      · simp only [hEq, ↓reduceIte]
        have hdiff : m - Finsupp.single (Sum.inl ()) j0 = a0.mapDomain Sum.inr := by
          ext x
          cases x with
          | inl u =>
            cases u
            have h0 : (a0.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
              Finsupp.mapDomain_of_notMem_range a0 _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
            simp [j0, h0]
          | inr k => simp [a0, Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
        rw [hdiff, MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective,
          coeff_coeffSlice, ← hm_eq]
      · simp only [hEq, ↓reduceIte]
        have hpos : ((m - Finsupp.single (Sum.inl ()) j : (Unit ⊕ Fin r) →₀ ℕ)) (Sum.inl ()) ≠ 0 := by
          have hle_j : j ≤ j0 := by
            have := hle (Sum.inl ())
            simpa [j0] using this
          have : j < j0 := lt_of_le_of_ne hle_j hEq
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        by_contra hne
        obtain ⟨a, ha_eq, _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hne
        have h0 : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
          Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
        rw [ha_eq] at h0
        exact hpos h0
    · simp only [hle, ↓reduceIte]
      have hne : j ≠ j0 := by
        intro hEq; subst hEq; apply hle
        intro x; cases x with
        | inl u => cases u; simp [j0]
        | inr k => simp
      simp [hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (Finset.range p) j0]
  simp [Finset.mem_range.mpr hlt_inl]

/-- Two linear sections `σ₁, σ₂ : L → V` of `mkQ (ZMod p ∙ v)` induce maps `T(L) → T(V)`
that agree modulo `Ideal.span {truncMk p v}`. -/
lemma truncSymMap_section_sub_mem_span {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (v : V) {σ₁ σ₂ : (V ⧸ (ZMod p ∙ v)) →ₗ[ZMod p] V}
    (hσ₁ : ∀ w, Submodule.mkQ (ZMod p ∙ v) (σ₁ w) = w)
    (hσ₂ : ∀ w, Submodule.mkQ (ZMod p ∙ v) (σ₂ w) = w)
    (x : TruncSym p (V ⧸ (ZMod p ∙ v))) :
    truncSymMap p σ₁ x - truncSymMap p σ₂ x ∈ Ideal.span {truncMk p v} := by
  rcases Ideal.Quotient.mk_surjective x with ⟨y, rfl⟩
  induction y using SymmetricAlgebra.induction with
  | algebraMap r =>
    have h1 : Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v)))
        (algebraMap (ZMod p) _ r) = algebraMap (ZMod p) _ r := rfl
    rw [h1, AlgHom.commutes, AlgHom.commutes, sub_self]
    exact Ideal.zero_mem _
  | ι w =>
    change truncSymMap p σ₁ (truncMk p w) - truncSymMap p σ₂ (truncMk p w) ∈ _
    rw [truncSymMap_truncMk, truncSymMap_truncMk, ← map_sub]
    have hmem : σ₁ w - σ₂ w ∈ ZMod p ∙ v := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hσ₁, hσ₂, sub_self]
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    rw [← hc, map_smul, Algebra.smul_def (R := ZMod p) (A := TruncSym p V)]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  | mul a b ha hb =>
    have hmk : Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) (a * b) =
        Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) a *
        Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) b := rfl
    rw [hmk, map_mul, map_mul]
    set a₁ := truncSymMap p σ₁ (Ideal.Quotient.mk _ a)
    set a₂ := truncSymMap p σ₂ (Ideal.Quotient.mk _ a)
    set b₁ := truncSymMap p σ₁ (Ideal.Quotient.mk _ b)
    set b₂ := truncSymMap p σ₂ (Ideal.Quotient.mk _ b)
    have hid : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
    rw [hid]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  | add a b ha hb =>
    have hmk : Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) (a + b) =
        Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) a +
        Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) b := rfl
    rw [hmk, map_add, map_add]
    have hid : (truncSymMap p σ₁ (Ideal.Quotient.mk _ a) + truncSymMap p σ₁ (Ideal.Quotient.mk _ b)) -
        (truncSymMap p σ₂ (Ideal.Quotient.mk _ a) + truncSymMap p σ₂ (Ideal.Quotient.mk _ b)) =
        (truncSymMap p σ₁ (Ideal.Quotient.mk _ a) - truncSymMap p σ₂ (Ideal.Quotient.mk _ a)) +
        (truncSymMap p σ₁ (Ideal.Quotient.mk _ b) - truncSymMap p σ₂ (Ideal.Quotient.mk _ b)) := by ring
    rw [hid]
    exact Ideal.add_mem _ ha hb


lemma perm_filter_append_filter_not {α : Type*} (l : List α) (q : α → Bool) :
    l.Perm (l.filter q ++ l.filter (fun x => !q x)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hqa : q a
    · simp only [List.filter_cons, hqa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, hqa, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

lemma prodForms_of_all_smul {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (v : V) (L : List V) (h : ∀ u ∈ L, ∃ c : ZMod p, c ≠ 0 ∧ u = c • v) :
    ∃ c : ZMod p, c ≠ 0 ∧ prodForms p L = c • (truncMk p v) ^ L.length := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons u us ih =>
    rcases h u (List.mem_cons_self ..) with ⟨c₁, hc₁, rfl⟩
    rcases ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) with ⟨c₂, hc₂, hus⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [prodForms_cons, hus, map_smul, List.length_cons, pow_succ', smul_mul_smul_comm]

/-- Linear section `L →ₗ[ZMod p] V` induced by a complement `H` of `ZMod p ∙ v`. -/
noncomputable def complementSection
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {v : V} (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H) :
    (V ⧸ (ZMod p ∙ v)) →ₗ[ZMod p] V :=
  H.subtype ∘ₗ (Submodule.quotientEquivOfIsCompl (ZMod p ∙ v) H hH).toLinearMap

lemma complementSection_sec
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {v : V} (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (w : V ⧸ (ZMod p ∙ v)) :
    Submodule.mkQ (ZMod p ∙ v) (complementSection p H hH w) = w := by
  let eQ := (Submodule.quotientEquivOfIsCompl (ZMod p ∙ v) H hH).symm
  change Submodule.mkQ (ZMod p ∙ v) (eQ.symm w : V) = w
  have : Submodule.mkQ (ZMod p ∙ v) (eQ.symm w : V) = eQ (eQ.symm w) := by
    apply eQ.symm.injective
    simp [eQ, Submodule.quotientEquivOfIsCompl]
  rw [this, LinearEquiv.apply_symm_apply]

lemma complementSection_apply_mem
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {v : V} (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (h : H) :
    complementSection p H hH (Submodule.mkQ (ZMod p ∙ v) h) = h := by
  let eQ := (Submodule.quotientEquivOfIsCompl (ZMod p ∙ v) H hH).symm
  have h1 : Submodule.mkQ (ZMod p ∙ v) (h : V) = eQ h := by
    apply eQ.symm.injective
    simp [eQ, Submodule.quotientEquivOfIsCompl]
  change (eQ.symm (Submodule.mkQ (ZMod p ∙ v) (h : V)) : V) = (h : V)
  rw [h1, LinearEquiv.symm_apply_apply]

/-- Adapted basis on `V` built from `v` and a basis `bL` of `L = V ⧸ (ZMod p ∙ v)` lifted via `complementSection`. -/
noncomputable def complementBasis
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H) :
    Basis (Unit ⊕ Fin (Module.finrank (ZMod p) (V ⧸ (ZMod p ∙ v)))) (ZMod p) V :=
  let bL := Module.finBasis (ZMod p) (V ⧸ (ZMod p ∙ v))
  let eLine := LinearEquiv.toSpanNonzeroSingleton (ZMod p) V v hv0
  let bLine : Basis Unit (ZMod p) (ZMod p ∙ v) := (Basis.singleton Unit (ZMod p)).map eLine
  let bH := bL.map (Submodule.quotientEquivOfIsCompl (ZMod p ∙ v) H hH)
  let eSplit := Submodule.prodEquivOfIsCompl (ZMod p ∙ v) H hH
  (bLine.prod bH).map eSplit

lemma complementBasis_inl
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H) :
    complementBasis p hv0 H hH (Sum.inl ()) = v := by
  simp [complementBasis, Basis.map_apply, Basis.prod_apply]

lemma complementBasis_inr
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (i : Fin (Module.finrank (ZMod p) (V ⧸ (ZMod p ∙ v)))) :
    complementBasis p hv0 H hH (Sum.inr i) =
      complementSection p H hH (Module.finBasis (ZMod p) (V ⧸ (ZMod p ∙ v)) i) := by
  rw [complementBasis, Basis.map_apply, Basis.prod_apply, Sum.elim_inr]
  simp only [Function.comp_apply, Basis.map_apply, LinearMap.inr_apply]
  change ((0 : ZMod p ∙ v) : V) +
      ((Submodule.quotientEquivOfIsCompl (ZMod p ∙ v) H hH)
        (Module.finBasis (ZMod p) (V ⧸ (ZMod p ∙ v)) i) : V) =
    ((Submodule.quotientEquivOfIsCompl (ZMod p ∙ v) H hH)
      (Module.finBasis (ZMod p) (V ⧸ (ZMod p ∙ v)) i) : V)
  simp

lemma equivMvPolynomial_complementBasis_ι_v
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H) :
    SymmetricAlgebra.equivMvPolynomial (complementBasis p hv0 H hH)
      (SymmetricAlgebra.ι (ZMod p) V v) = MvPolynomial.X (Sum.inl ()) := by
  have h1 := SymmetricAlgebra.equivMvPolynomial_ι_apply (complementBasis p hv0 H hH) (Sum.inl ())
  rw [complementBasis_inl] at h1
  exact h1

lemma equivMvPolynomial_complementBasis_symMap
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (y : SymmetricAlgebra (ZMod p) (V ⧸ (ZMod p ∙ v))) :
    SymmetricAlgebra.equivMvPolynomial (complementBasis p hv0 H hH)
        (symMap (ZMod p) (V ⧸ (ZMod p ∙ v)) (complementSection p H hH) y) =
      MvPolynomial.rename Sum.inr
        (SymmetricAlgebra.equivMvPolynomial (Module.finBasis (ZMod p) (V ⧸ (ZMod p ∙ v))) y) := by
  set L := V ⧸ (ZMod p ∙ v)
  set bL := Module.finBasis (ZMod p) L
  set bV := complementBasis p hv0 H hH
  have hcomp :
      (SymmetricAlgebra.equivMvPolynomial bV).toAlgHom.comp
        (symMap (ZMod p) L (complementSection p H hH)) =
      (MvPolynomial.rename Sum.inr).comp (SymmetricAlgebra.equivMvPolynomial bL).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply bL.ext
    intro i
    change SymmetricAlgebra.equivMvPolynomial bV
        (symMap (ZMod p) L (complementSection p H hH) (SymmetricAlgebra.ι (ZMod p) L (bL i))) =
      MvPolynomial.rename Sum.inr
        (SymmetricAlgebra.equivMvPolynomial bL (SymmetricAlgebra.ι (ZMod p) L (bL i)))
    rw [symMap_ι, ← complementBasis_inr p hv0 H hH i]
    simp [bV, bL]
  exact AlgHom.congr_fun hcomp y

lemma complement_expand
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (d : ℕ) (R_sym : SymmetricAlgebra (ZMod p) V) (hR_hom : R_sym ∈ symPow (ZMod p) V d) :
    ∃ Q_sym : ℕ → SymmetricAlgebra (ZMod p) (V ⧸ (ZMod p ∙ v)),
      (∀ j, j ≤ d → Q_sym j ∈ symPow (ZMod p) (V ⧸ (ZMod p ∙ v)) (d - j)) ∧
      (∀ j, d < j → Q_sym j = 0) ∧
      Ideal.Quotient.mk (frobIdeal p V) R_sym =
        ∑ j ∈ Finset.range p, (truncMk p v) ^ j *
          truncSymMap p (complementSection p H hH)
            (Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) (Q_sym j)) := by
  set L := V ⧸ (ZMod p ∙ v)
  set r := Module.finrank (ZMod p) L
  set bL := Module.finBasis (ZMod p) L
  set bV := complementBasis p hv0 H hH
  set φV := SymmetricAlgebra.equivMvPolynomial bV
  set φL := SymmetricAlgebra.equivMvPolynomial bL
  set f := φV R_sym
  have hf_hom : f ∈ MvPolynomial.homogeneousSubmodule (Unit ⊕ Fin r) (ZMod p) d :=
    (mem_symPow_iff_equivMvPolynomial (ZMod p) V bV d R_sym).mp hR_hom
  let Q_sym : ℕ → SymmetricAlgebra (ZMod p) L := fun j => φL.symm (coeffSlice p j f)
  refine ⟨Q_sym, ?_, ?_, ?_⟩
  · intro j hj
    rw [mem_symPow_iff_equivMvPolynomial (ZMod p) L bL]
    simpa [Q_sym, φL] using coeffSlice_mem_homogeneousSubmodule p j hf_hom hj
  · intro j hj
    have hslice0 : coeffSlice p j f = 0 := by
      ext a
      rw [coeff_coeffSlice]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hw := hf_hom hne
      have hsum : (Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr).sum (fun _ k => k) = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hw
      have hsplit : (Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr).sum (fun _ k => k) =
          j + a.sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl,
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      omega
    simp [Q_sym, hslice0]
  · apply sub_eq_zero.mp
    have hsum_mk : ∑ j ∈ Finset.range p, (truncMk p v) ^ j *
        truncSymMap p (complementSection p H hH)
          (Ideal.Quotient.mk (frobIdeal p L) (Q_sym j)) =
        Ideal.Quotient.mk (frobIdeal p V)
          (∑ j ∈ Finset.range p,
            (SymmetricAlgebra.ι (ZMod p) V v) ^ j *
              symMap (ZMod p) L (complementSection p H hH) (Q_sym j)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow]
      rfl
    rw [hsum_mk, ← map_sub, mk_eq_zero_in_truncSym_iff p bV]
    have hφ_eq : φV (R_sym - ∑ j ∈ Finset.range p,
        (SymmetricAlgebra.ι (ZMod p) V v) ^ j *
          symMap (ZMod p) L (complementSection p H hH) (Q_sym j)) =
        f - ∑ j ∈ Finset.range p,
          MvPolynomial.X (Sum.inl ()) ^ j * MvPolynomial.rename Sum.inr (coeffSlice p j f) := by
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, equivMvPolynomial_complementBasis_ι_v,
        equivMvPolynomial_complementBasis_symMap]
      simp [φL, Q_sym, bL, L]
    intro m hm
    rw [hφ_eq]
    exact (mem_truncIdeal_iff _ _).mp (sub_sum_coeffSlice_mem_truncIdeal p f) m
      (fun i q hq => by injection hq with hqp; subst hqp; exact hm i)

lemma complement_unique
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (D : ℕ → TruncSym p (V ⧸ (ZMod p ∙ v)))
    (hsum_eq : (∑ j ∈ Finset.range p,
      (truncMk p v) ^ j * truncSymMap p (complementSection p H hH) (D j)) = 0)
    (j : ℕ) (hj : j < p) :
    D j = 0 := by
  set L := V ⧸ (ZMod p ∙ v)
  set r := Module.finrank (ZMod p) L
  set bL := Module.finBasis (ZMod p) L
  set bV := complementBasis p hv0 H hH
  have hlift : ∀ i, ∃ d : SymmetricAlgebra (ZMod p) L, Ideal.Quotient.mk (frobIdeal p L) d = D i :=
    fun i => Ideal.Quotient.mk_surjective (D i)
  choose d hd using hlift
  rw [← hd j, mk_eq_zero_in_truncSym_iff p bL]
  intro a ha
  have h0_V : Ideal.Quotient.mk (frobIdeal p V)
      (∑ i ∈ Finset.range p,
        (SymmetricAlgebra.ι (ZMod p) V v) ^ i *
          symMap (ZMod p) L (complementSection p H hH) (d i)) = 0 := by
    rw [map_sum]
    convert hsum_eq using 2 with i _
    rw [map_mul, map_pow, ← hd i]
    rfl
  rw [mk_eq_zero_in_truncSym_iff p bV] at h0_V
  let m : (Unit ⊕ Fin r) →₀ ℕ := Finsupp.single (Sum.inl ()) j + a.mapDomain Sum.inr
  have hm_lt : ∀ z, m z < p := by
    intro z; cases z with
    | inl u =>
      cases u
      have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
      simp only [m, Finsupp.add_apply, Finsupp.single_eq_same, h0', add_zero]
      exact hj
    | inr k =>
      have hs0 : (Finsupp.single (Sum.inl () : Unit ⊕ Fin r) j) (Sum.inr k) = 0 :=
        Finsupp.single_eq_of_ne (by simp)
      simp only [m, Finsupp.add_apply, hs0, zero_add,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      exact ha k
  have hc := h0_V m hm_lt
  rw [map_sum, MvPolynomial.coeff_sum] at hc
  rw [Finset.sum_eq_single j] at hc
  · rw [map_mul, map_pow, equivMvPolynomial_complementBasis_ι_v,
      equivMvPolynomial_complementBasis_symMap,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hc
    have hle : Finsupp.single (Sum.inl ()) j ≤ m := by
      intro z; cases z with
      | inl u =>
        cases u
        have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
          Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
        simp [m, h0']
      | inr k => simp
    simp only [hle, ↓reduceIte, one_mul] at hc
    have hsub_m : m - Finsupp.single (Sum.inl ()) j = a.mapDomain Sum.inr := by
      ext z; cases z with
      | inl u =>
        cases u
        have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
          Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
        simp [m, h0']
      | inr k => simp [m]
    rw [hsub_m, MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective] at hc
    exact hc
  · intro i _ hne
    rw [map_mul, map_pow, equivMvPolynomial_complementBasis_ι_v,
      equivMvPolynomial_complementBasis_symMap,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      have hpos : ((m - Finsupp.single (Sum.inl ()) i : (Unit ⊕ Fin r) →₀ ℕ)) (Sum.inl ()) ≠ 0 := by
        have h1 := hle (Sum.inl ())
        have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
          Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
        simp only [m, Finsupp.add_apply, Finsupp.single_eq_same, h0', add_zero] at h1
        simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, h0', add_zero]
        omega
      by_contra hne0
      obtain ⟨a', ha'_eq, _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hne0
      have h0' : (a'.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a' _ (by rintro ⟨k, hk⟩; exact Sum.inr_ne_inl hk)
      rw [ha'_eq] at h0'
      exact hpos h0'
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot

lemma complement_cancel
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    {v : V} (hv0 : v ≠ 0) (H : Submodule (ZMod p) V) (hH : IsCompl (ZMod p ∙ v) H)
    (k : ℕ) (hk : k < p) (x : TruncSym p (V ⧸ (ZMod p ∙ v)))
    (hx : (truncMk p v) ^ k * truncSymMap p (complementSection p H hH) x ∈
      Ideal.span {(truncMk p v) ^ (k + 1)}) :
    x = 0 := by
  set L := V ⧸ (ZMod p ∙ v)
  set r := Module.finrank (ZMod p) L
  set bL := Module.finBasis (ZMod p) L
  set bV := complementBasis p hv0 H hH
  rcases Ideal.Quotient.mk_surjective x with ⟨y, rfl⟩
  rcases Ideal.mem_span_singleton.mp hx with ⟨q, hq⟩
  rcases Ideal.Quotient.mk_surjective q with ⟨q_sym, rfl⟩
  rw [mk_eq_zero_in_truncSym_iff p bL]
  intro a ha
  have hdiff0 : Ideal.Quotient.mk (frobIdeal p V)
      ((SymmetricAlgebra.ι (ZMod p) V v) ^ k * symMap (ZMod p) L (complementSection p H hH) y -
       (SymmetricAlgebra.ι (ZMod p) V v) ^ (k + 1) * q_sym) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow]
    change (truncMk p v) ^ k * truncSymMap p (complementSection p H hH) (Ideal.Quotient.mk _ y) -
      (truncMk p v) ^ (k + 1) * Ideal.Quotient.mk _ q_sym = 0
    rw [hq, sub_self]
  rw [mk_eq_zero_in_truncSym_iff p bV] at hdiff0
  let m : (Unit ⊕ Fin r) →₀ ℕ := Finsupp.single (Sum.inl ()) k + a.mapDomain Sum.inr
  have hm_lt : ∀ z, m z < p := by
    intro z; cases z with
    | inl u =>
      cases u
      have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k', hk'⟩; exact Sum.inr_ne_inl hk')
      simp only [m, Finsupp.add_apply, Finsupp.single_eq_same, h0', add_zero]
      exact hk
    | inr i =>
      have hs0 : (Finsupp.single (Sum.inl () : Unit ⊕ Fin r) k) (Sum.inr i) = 0 :=
        Finsupp.single_eq_of_ne (by simp)
      simp only [m, Finsupp.add_apply, hs0, zero_add,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      exact ha i
  have hc := hdiff0 m hm_lt
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, equivMvPolynomial_complementBasis_ι_v,
    equivMvPolynomial_complementBasis_symMap] at hc
  have hsub_c : (MvPolynomial.X (Sum.inl ()) ^ k *
      MvPolynomial.rename Sum.inr (SymmetricAlgebra.equivMvPolynomial bL y) -
      MvPolynomial.X (Sum.inl ()) ^ (k + 1) * SymmetricAlgebra.equivMvPolynomial bV q_sym).coeff m =
      (MvPolynomial.X (Sum.inl ()) ^ k *
      MvPolynomial.rename Sum.inr (SymmetricAlgebra.equivMvPolynomial bL y)).coeff m -
      (MvPolynomial.X (Sum.inl ()) ^ (k + 1) * SymmetricAlgebra.equivMvPolynomial bV q_sym).coeff m := by
    simp
  rw [hsub_c] at hc
  have h2zero : (MvPolynomial.X (Sum.inl ()) ^ (k + 1) *
      SymmetricAlgebra.equivMvPolynomial bV q_sym).coeff m = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · exfalso
      have h1 := hle (Sum.inl ())
      have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k', hk'⟩; exact Sum.inr_ne_inl hk')
      simp only [m, Finsupp.add_apply, Finsupp.single_eq_same, h0', add_zero] at h1
      omega
    · rfl
  rw [h2zero, sub_zero, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hc
  have hle : Finsupp.single (Sum.inl ()) k ≤ m := by
    intro z; cases z with
    | inl u =>
      cases u
      have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k', hk'⟩; exact Sum.inr_ne_inl hk')
      simp only [m, Finsupp.add_apply, Finsupp.single_eq_same, h0', add_zero]
      exact le_rfl
    | inr i => simp
  simp only [hle, ↓reduceIte, one_mul] at hc
  have hsub_m : m - Finsupp.single (Sum.inl ()) k = a.mapDomain Sum.inr := by
    ext z; cases z with
    | inl u =>
      cases u
      have h0' : (a.mapDomain (Sum.inr : Fin r → Unit ⊕ Fin r)) (Sum.inl ()) = 0 :=
        Finsupp.mapDomain_of_notMem_range a _ (by rintro ⟨k', hk'⟩; exact Sum.inr_ne_inl hk')
      simp [m, h0']
    | inr i => simp [m]
  rw [hsub_m, MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective] at hc
  exact hc

/-- Purely ring-theoretic helper for Section 2.2: if `x^p = 0`, `x^b * R = 0`, and `x^{b-1} * R ≠ 0`,
then in ANY unique `x`-power expansion `R = ∑ j < p, x^j * f(Q_j)`, we have `Q_j = 0` for `j < p - b`
and `Q_{p-b} ≠ 0`. -/
lemma root_vanish_low_ring
    {R₀ A B : Type*} [CommSemiring R₀] [CommRing A] [CommRing B] [Algebra R₀ A] [Algebra R₀ B]
    (p b : ℕ) (hb_pos : 1 ≤ b) (hb_lt : b < p)
    (x R : A) (f : B →ₐ[R₀] A) (Q : ℕ → B)
    (hxp : x ^ p = 0)
    (hxbR : x ^ b * R = 0)
    (hxb1R : x ^ (b - 1) * R ≠ 0)
    (huniq : ∀ D : ℕ → B, (∑ j ∈ Finset.range p, x ^ j * f (D j)) = 0 → ∀ j < p, D j = 0)
    (hR_exp : R = ∑ j ∈ Finset.range p, x ^ j * f (Q j)) :
    (∀ j < p - b, Q j = 0) ∧ Q (p - b) ≠ 0 := by
  have hlow : ∀ j < p - b, Q j = 0 := by
    have hsum0 : ∑ i ∈ Finset.range p, x ^ i * f (if b ≤ i then Q (i - b) else 0) = 0 := by
      have hEq : ∑ i ∈ Finset.range p, x ^ i * f (if b ≤ i then Q (i - b) else 0) = x ^ b * R := by
        rw [hR_exp, Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.range p, x ^ b * (x ^ j * f (Q j)) =
            ∑ j ∈ Finset.range (p - b), x ^ (b + j) * f (Q j) := by
          have h1' : ∀ j, x ^ b * (x ^ j * f (Q j)) = x ^ (b + j) * f (Q j) := fun j => by
            rw [← mul_assoc, ← pow_add]
          simp_rw [h1']
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj_not => ?_
          rw [Finset.mem_range] at hj hj_not
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p ≤ b + j by omega)
          rw [hk, pow_add, hxp, zero_mul, zero_mul]
        rw [h1]
        have h2 : ∑ i ∈ Finset.range p, x ^ i * f (if b ≤ i then Q (i - b) else 0) =
            ∑ i ∈ (Finset.range p).filter (fun i => b ≤ i), x ^ i * f (Q (i - b)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [h2]
        refine Finset.sum_bij (fun i _ => i - b) ?_ ?_ ?_ ?_
        · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hi1, hi2⟩
          rw [Finset.mem_range] at hi1 ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h
          have a1 := (Finset.mem_filter.mp hi₁).2; have a2 := (Finset.mem_filter.mp hi₂).2; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨b + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro i hi
          have a := (Finset.mem_filter.mp hi).2
          have heq : b + (i - b) = i := by omega
          rw [heq]
      rw [hEq, hxbR]
    intro j hj
    have h0 := huniq _ hsum0 (b + j) (by omega)
    have hge : b ≤ b + j := by omega
    simpa [hge] using h0
  refine ⟨hlow, ?_⟩
  intro hQ0
  apply hxb1R
  rw [hR_exp, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hlt : j < p - b
  · rw [hlow j hlt, map_zero, mul_zero, mul_zero]
  · by_cases heq : j = p - b
    · rw [heq, hQ0, map_zero, mul_zero, mul_zero]
    · rw [← mul_assoc, ← pow_add]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show p ≤ (b - 1) + j by omega)
      rw [hk, pow_add, hxp, zero_mul, zero_mul]

/-- Purely ring-theoretic independence of section for the lowest nonzero `x`-power coefficient. -/
lemma root_coeff_indep_ring
    {R₀ A B : Type*} [CommSemiring R₀] [CommRing A] [CommRing B] [Algebra R₀ A] [Algebra R₀ B]
    (p b : ℕ) (hb_pos : 1 ≤ b) (hb_lt : b < p)
    (x R : A) (f₀ f₁ : B →ₐ[R₀] A) (Q₀ Q₁ : ℕ → B)
    (hR₀_exp : R = ∑ j ∈ Finset.range p, x ^ j * f₀ (Q₀ j))
    (hR₁_exp : R = ∑ j ∈ Finset.range p, x ^ j * f₁ (Q₁ j))
    (hQ₀_low : ∀ j < p - b, Q₀ j = 0)
    (hQ₁_low : ∀ j < p - b, Q₁ j = 0)
    (hdiff : ∀ y : B, f₀ y - f₁ y ∈ Ideal.span {x})
    (hcancel : ∀ y : B, x ^ (p - b) * f₁ y ∈ Ideal.span {x ^ (p - b + 1)} → y = 0) :
    Q₀ (p - b) = Q₁ (p - b) := by
  apply sub_eq_zero.mp
  apply hcancel
  have hmod₀ : R - x ^ (p - b) * f₁ (Q₀ (p - b)) ∈ Ideal.span {x ^ (p - b + 1)} := by
    rw [hR₀_exp]
    have hmem_pb : p - b ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have hsplit :
        (∑ j ∈ Finset.range p, x ^ j * f₀ (Q₀ j)) - x ^ (p - b) * f₁ (Q₀ (p - b)) =
        x ^ (p - b) * (f₀ (Q₀ (p - b)) - f₁ (Q₀ (p - b))) +
        ∑ j ∈ (Finset.range p).erase (p - b), x ^ j * f₀ (Q₀ j) := by
      rw [← Finset.add_sum_erase _ _ hmem_pb]; ring
    rw [hsplit]
    refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
    · rcases Ideal.mem_span_singleton.mp (hdiff (Q₀ (p - b))) with ⟨t, ht⟩
      rw [ht, ← mul_assoc, ← pow_succ]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · have hne : j ≠ p - b := Finset.ne_of_mem_erase hj
      by_cases hlt : j < p - b
      · rw [hQ₀_low j hlt, map_zero, mul_zero]; exact Ideal.zero_mem _
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show p - b + 1 ≤ j by omega)
        rw [pow_add x (p - b + 1) k, mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hmod₁ : R - x ^ (p - b) * f₁ (Q₁ (p - b)) ∈ Ideal.span {x ^ (p - b + 1)} := by
    rw [hR₁_exp]
    have hmem_pb : p - b ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_pb, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun j hj => ?_
    have hne : j ≠ p - b := Finset.ne_of_mem_erase hj
    by_cases hlt : j < p - b
    · rw [hQ₁_low j hlt, map_zero, mul_zero]; exact Ideal.zero_mem _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show p - b + 1 ≤ j by omega)
      rw [pow_add x (p - b + 1) k, mul_assoc]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hsub_mem := Ideal.sub_mem _ hmod₁ hmod₀
  have halg : x ^ (p - b) * f₁ (Q₀ (p - b) - Q₁ (p - b)) =
      (R - x ^ (p - b) * f₁ (Q₁ (p - b))) - (R - x ^ (p - b) * f₁ (Q₀ (p - b))) := by
    rw [map_sub]; ring
  rw [halg]
  exact hsub_mem

/-- Every subspace `W` disjoint from `U` extends to a complement `H` of `U` in a vector space `V`. -/
lemma exists_le_isCompl_of_disjoint_vec
    {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {U W : Submodule K V} (hdisj : Disjoint U W) :
    ∃ H : Submodule K V, W ≤ H ∧ IsCompl U H := by
  obtain ⟨H', hH'⟩ := Submodule.exists_isCompl (U ⊔ W)
  refine ⟨W ⊔ H', le_sup_left, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxU hxWH
    rcases Submodule.mem_sup.mp hxWH with ⟨w, hw, h', hh', rfl⟩
    have hsub : w + h' - w ∈ (U ⊔ W) ⊓ H' := by
      refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hxU) (Submodule.mem_sup_right hw), ?_⟩
      simpa using hh'
    rw [hH'.inf_eq_bot, Submodule.mem_bot] at hsub
    have hh'0 : h' = 0 := by simpa using hsub
    subst hh'0
    rw [add_zero] at hxU ⊢
    exact Submodule.disjoint_def.mp hdisj w hxU hw
  · rw [codisjoint_iff, ← sup_assoc, hH'.sup_eq_top]

private lemma truncSym_smul_eq_algMap_mul {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (c : ZMod p) (x : TruncSym p W) :
    c • x = algebraMap (ZMod p) (TruncSym p W) c * x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨y, rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (c • y) =
    Ideal.Quotient.mk (frobIdeal p W) (algebraMap (ZMod p) (SymmetricAlgebra (ZMod p) W) c * y)
  rw [Algebra.smul_def]

private lemma truncSym_smul_mul {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (c : ZMod p) (x y : TruncSym p W) : (c • x) * y = c • (x * y) := by
  rcases Ideal.Quotient.mk_surjective x with ⟨x', rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨y', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (c • x' * y') =
    Ideal.Quotient.mk (frobIdeal p W) (c • (x' * y'))
  rw [smul_mul_assoc]

private lemma truncSym_mul_smul {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (c : ZMod p) (x y : TruncSym p W) : x * (c • y) = c • (x * y) := by
  rcases Ideal.Quotient.mk_surjective x with ⟨x', rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨y', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (x' * (c • y')) =
    Ideal.Quotient.mk (frobIdeal p W) (c • (x' * y'))
  rw [mul_smul_comm]

private lemma truncSym_left_comm {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a b c : TruncSym p W) : a * (b * c) = b * (a * c) := by
  rcases Ideal.Quotient.mk_surjective a with ⟨a', rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨b', rfl⟩
  rcases Ideal.Quotient.mk_surjective c with ⟨c', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (a' * (b' * c')) =
    Ideal.Quotient.mk (frobIdeal p W) (b' * (a' * c'))
  rw [mul_left_comm]

private lemma truncSym_mul_zero {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a : TruncSym p W) : a * (0 : TruncSym p W) = 0 := by
  rcases Ideal.Quotient.mk_surjective a with ⟨a', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (a' * 0) = Ideal.Quotient.mk (frobIdeal p W) 0
  rw [mul_zero]

private lemma truncSym_sub_self {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a : TruncSym p W) : a - a = 0 := by
  rcases Ideal.Quotient.mk_surjective a with ⟨a', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (a' - a') = Ideal.Quotient.mk (frobIdeal p W) 0
  rw [sub_self]

private lemma truncSym_mul_add {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a b c : TruncSym p W) : a * (b + c) = a * b + a * c := by
  rcases Ideal.Quotient.mk_surjective a with ⟨a', rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨b', rfl⟩
  rcases Ideal.Quotient.mk_surjective c with ⟨c', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (a' * (b' + c')) =
    Ideal.Quotient.mk (frobIdeal p W) (a' * b' + a' * c')
  rw [mul_add]

private lemma truncSym_mul_sub {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a b c : TruncSym p W) : a * (b - c) = a * b - a * c := by
  rcases Ideal.Quotient.mk_surjective a with ⟨a', rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨b', rfl⟩
  rcases Ideal.Quotient.mk_surjective c with ⟨c', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) (a' * (b' - c')) =
    Ideal.Quotient.mk (frobIdeal p W) (a' * b' - a' * c')
  rw [mul_sub]

private lemma truncSym_add_sub_add_comm {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a b c d : TruncSym p W) : (a - c) + (b - d) = (a + b) - (c + d) := by
  rcases Ideal.Quotient.mk_surjective a with ⟨a', rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨b', rfl⟩
  rcases Ideal.Quotient.mk_surjective c with ⟨c', rfl⟩
  rcases Ideal.Quotient.mk_surjective d with ⟨d', rfl⟩
  change Ideal.Quotient.mk (frobIdeal p W) ((a' - c') + (b' - d')) =
    Ideal.Quotient.mk (frobIdeal p W) ((a' + b') - (c' + d'))
  rw [add_sub_add_comm]

private lemma truncSym_mul_sum {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (a : TruncSym p W) (s : Finset ℕ) (g : ℕ → TruncSym p W) :
    a * (∑ j ∈ s, g j) = ∑ j ∈ s, a * g j := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, truncSym_mul_zero])
    fun k s' hk ih => ?_
  rw [Finset.sum_insert hk, Finset.sum_insert hk, truncSym_mul_add, ih]

private lemma truncSym_sum_sub {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (s : Finset ℕ) (f g : ℕ → TruncSym p W) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by
  classical
  refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, truncSym_sub_self])
    fun k s' hk ih => ?_
  rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk, ih]
  exact truncSym_add_sub_add_comm p (f k) (∑ i ∈ s', f i) (g k) (∑ i ∈ s', g i)

set_option maxHeartbeats 800000 in
/-- Helper for `extract_root_coefficient`: divisibility of `Q₀ (p - b)` by `(mkQ u)^{b_u}` for `u ∉ ⟨v⟩`. -/
lemma root_coeff_divisible_by_direction
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E E_rest : List V)
    (h_nz : ∀ u ∈ E, u ≠ 0)
    (v : V) (hv0 : v ≠ 0)
    (hE_rest : E_rest = E.filter (fun u => decide (u ∉ ZMod p ∙ v)))
    (b : ℕ) (hb_pos : 1 ≤ b) (hb_lt : b < p)
    (hvp : (truncMk p v) ^ p = 0)
    (hvbR : (truncMk p v) ^ b * prodForms p E_rest = 0)
    (hvb1R : (truncMk p v) ^ (b - 1) * prodForms p E_rest ≠ 0)
    (H₀ : Submodule (ZMod p) V) (hH₀ : IsCompl (ZMod p ∙ v) H₀)
    (Q₀ : ℕ → TruncSym p (V ⧸ (ZMod p ∙ v)))
    (hR₀_exp : prodForms p E_rest = ∑ j ∈ Finset.range p, (truncMk p v) ^ j *
      truncSymMap p (complementSection p H₀ hH₀) (Q₀ j))
    (hQ₀_low : ∀ j < p - b, Q₀ j = 0)
    (u : V) (huE : u ∈ E) (hu_not : u ∉ ZMod p ∙ v) :
    Q₀ (p - b) ∈
      Ideal.span { (truncMk p (Submodule.mkQ (ZMod p ∙ v) u)) ^
        (dirMult (ZMod p) E (ZMod p ∙ u)) } := by
  classical
  set L := V ⧸ (ZMod p ∙ v)
  let mkL : SymmetricAlgebra (ZMod p) L → TruncSym p L := Ideal.Quotient.mk (frobIdeal p L)
  set R_sym : SymmetricAlgebra (ZMod p) V := (E_rest.map (SymmetricAlgebra.ι (ZMod p) V)).prod
  have hR_eq : prodForms p E_rest = Ideal.Quotient.mk (frobIdeal p V) R_sym :=
    prodForms_eq_mk_list_prod p E_rest
  have hR_hom : R_sym ∈ symPow (ZMod p) V E_rest.length := list_prod_ι_mem_symPow (ZMod p) V E_rest
  have hu0 : u ≠ 0 := h_nz u huE
  have hdisj : Disjoint (ZMod p ∙ v) (ZMod p ∙ u) := by
    rw [Submodule.disjoint_def]
    intro x hxv hxu
    rcases Submodule.mem_span_singleton.mp hxu with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hu_not
      have : c⁻¹ • (c • u) ∈ ZMod p ∙ v := Submodule.smul_mem _ c⁻¹ hxv
      simpa [smul_smul, inv_mul_cancel₀ hc] using this
  obtain ⟨H, hleH, hH⟩ := exists_le_isCompl_of_disjoint_vec hdisj
  have huH : u ∈ H := hleH (Submodule.mem_span_singleton_self u)
  let σH := complementSection p H hH
  let fH_alg : TruncSym p L →ₐ[ZMod p] TruncSym p V := truncSymMap p σH
  let fH : TruncSym p L → TruncSym p V := fH_alg
  have hfH_sub : ∀ a c, fH (a - c) = fH a - fH c := fun a c => map_sub fH_alg a c
  have hfH_mul : ∀ a c, fH (a * c) = fH a * fH c := fun a c => map_mul fH_alg a c
  have hfH_pow : ∀ a n, fH (a ^ n) = (fH a) ^ n := fun a n => map_pow fH_alg a n
  have hfH_algMap : ∀ c : ZMod p,
      fH (algebraMap (ZMod p) (TruncSym p L) c) = algebraMap (ZMod p) (TruncSym p V) c :=
    fun c => AlgHom.commutes fH_alg c
  have hσH_H := complementSection_apply_mem p H hH
  obtain ⟨QH_sym, _, _, hRH_exp⟩ := complement_expand p hv0 H hH E_rest.length R_sym hR_hom
  rw [← hR_eq] at hRH_exp
  let QH : ℕ → TruncSym p L := fun j => mkL (QH_sym j)
  obtain ⟨hQH_low, _⟩ := root_vanish_low_ring p b hb_pos hb_lt (truncMk p v) (prodForms p E_rest)
    fH_alg QH hvp hvbR hvb1R (complement_unique p hv0 H hH) hRH_exp
  have hQ_eq : Q₀ (p - b) = QH (p - b) :=
    root_coeff_indep_ring p b hb_pos hb_lt (truncMk p v) (prodForms p E_rest)
      (truncSymMap p (complementSection p H₀ hH₀)) fH_alg Q₀ QH
      hR₀_exp hRH_exp hQ₀_low hQH_low
      (truncSymMap_section_sub_mem_span p v
        (complementSection_sec p H₀ hH₀) (complementSection_sec p H hH))
      (complement_cancel p hv0 H hH (p - b) (by omega))
  rw [hQ_eq]
  set bu := dirMult (ZMod p) E (ZMod p ∙ u)
  set E_u := E_rest.filter (fun w => decide (w ∈ ZMod p ∙ u))
  set E_other := E_rest.filter (fun w => decide (w ∉ ZMod p ∙ u))
  have hperm_u : E_rest.Perm (E_u ++ E_other) := by
    have := perm_filter_append_filter_not E_rest (fun w => decide (w ∈ ZMod p ∙ u))
    simpa [E_u, E_other] using this
  have hbu_eq : E_u.length = bu := by
    have hEq_filter : E_u = E.filter (fun w => decide (w ∈ ZMod p ∙ u)) := by
      simp only [E_u, hE_rest, List.filter_filter]
      refine List.filter_congr fun w hw => ?_
      by_cases hwu : w ∈ ZMod p ∙ u
      · have hwv : w ∉ ZMod p ∙ v := fun hwv => h_nz w hw (Submodule.disjoint_def.mp hdisj w hwv hwu)
        simp [hwu, hwv]
      · simp [hwu]
    rw [hEq_filter]
    have h1 := dirMult_eq_fCount_of_nonzero (ZMod p) h_nz hu0
    simp [bu, h1, fCount, List.countP_eq_length_filter]
  have hmem_u : ∀ w ∈ E_u, ∃ c : ZMod p, c ≠ 0 ∧ w = c • u := by
    intro w hw
    rcases List.mem_filter.mp hw with ⟨hwR, hwU⟩
    rw [hE_rest] at hwR
    have hwE : w ∈ E := (List.mem_filter.mp hwR).1
    simp only [decide_eq_true_eq] at hwU
    exact (span_singleton_eq_iff_exists_smul (ZMod p) (h_nz w hwE) hu0).mp
      ((mem_span_singleton_iff_eq_span (ZMod p) (h_nz w hwE) hu0).mp hwU)
  rcases prodForms_of_all_smul p u E_u hmem_u with ⟨cu, -, hEu_eq⟩
  rw [hbu_eq] at hEu_eq
  set R'_sym := (E_other.map (SymmetricAlgebra.ι (ZMod p) V)).prod
  obtain ⟨Q'_sym, _, _, hR'_exp⟩ :=
    complement_expand p hv0 H hH E_other.length R'_sym (list_prod_ι_mem_symPow (ZMod p) V E_other)
  rw [← prodForms_eq_mk_list_prod] at hR'_exp
  let Q' : ℕ → TruncSym p L := fun j => mkL (Q'_sym j)
  set ubar := truncMk p (Submodule.mkQ (ZMod p ∙ v) u)
  have hu_sec : fH ubar = truncMk p u := by
    change truncSymMap p σH (truncMk p (Submodule.mkQ (ZMod p ∙ v) u)) = truncMk p u
    rw [truncSymMap_truncMk]
    exact congrArg (truncMk p) (hσH_H ⟨u, huH⟩)
  have hR'_exp' : prodForms p E_other = ∑ j ∈ Finset.range p, (truncMk p v) ^ j * fH (Q' j) :=
    hR'_exp
  have hfH_smul : ∀ (c : ZMod p) (x : TruncSym p L), fH (c • x) = c • fH x := fun c x => by
    rw [truncSym_smul_eq_algMap_mul, hfH_mul, hfH_algMap, ← truncSym_smul_eq_algMap_mul]
  have hRH_exp' : prodForms p E_rest = ∑ i ∈ Finset.range p, (truncMk p v) ^ i * fH (QH i) :=
    hRH_exp
  have hR_factor : prodForms p E_rest = ∑ j ∈ Finset.range p, (truncMk p v) ^ j *
      fH (cu • (ubar ^ bu * Q' j)) := by
    rw [prodForms_perm p hperm_u, prodForms_append, hEu_eq]
    rw [hR'_exp', truncSym_mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [truncSym_smul_mul, hfH_smul, hfH_mul, hfH_pow, hu_sec, truncSym_mul_smul]
    congr 1
    exact truncSym_left_comm p ((truncMk p u) ^ bu) ((truncMk p v) ^ j) (fH (Q' j))
  have hdiff0 : ∑ i ∈ Finset.range p, (truncMk p v) ^ i *
      fH (QH i - cu • (ubar ^ bu * Q' i)) = 0 := by
    have hstep : ∑ i ∈ Finset.range p, (truncMk p v) ^ i * fH (QH i - cu • (ubar ^ bu * Q' i)) =
        ∑ i ∈ Finset.range p, ((truncMk p v) ^ i * fH (QH i) -
          (truncMk p v) ^ i * fH (cu • (ubar ^ bu * Q' i))) :=
      Finset.sum_congr rfl fun i _ => by rw [hfH_sub, truncSym_mul_sub]
    rw [hstep, truncSym_sum_sub, ← hRH_exp', ← hR_factor, truncSym_sub_self]
  have hpb := sub_eq_zero.mp (complement_unique p hv0 H hH _ hdiff0 (p - b) (by omega))
  rw [hpb, Ideal.mem_span_singleton]
  refine ⟨cu • Q' (p - b), ?_⟩
  rw [truncSym_mul_smul]

set_option maxHeartbeats 600000 in
/-- **Section 2.2 (Removing the root direction)**:
Given a minimal vanishing list `E` in `V` with all elements nonzero and all direction weights `< p`,
and any `v ∈ E`, let `L = V ⧸ (ZMod p ∙ v)`. Then `p ≤ E.length`, and there exists
`Q ∈ symPow (ZMod p) L (E.length - p)` such that:
1. `Q` is nonzero in `T(L)`, and
2. for every `u ∈ E` with `u ∉ ZMod p ∙ v`, `Q` is divisible in `T(L)` by `(mkQ u)^{b_u}`
   where `b_u = dirMult (ZMod p) E (ZMod p ∙ u)`. -/
theorem extract_root_coefficient
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (E : List V)
    (h_nz : ∀ u ∈ E, u ≠ 0)
    (h_zero : prodForms p E = 0)
    (h_min : ∀ E' : List V, E'.Sublist E → E'.length < E.length → prodForms p E' ≠ 0)
    (h_lt : ∀ D ∈ dirs (ZMod p) E, dirMult (ZMod p) E D < p)
    (v : V) (hv : v ∈ E) :
    p ≤ E.length ∧
    ∃ Q : SymmetricAlgebra (ZMod p) (V ⧸ (ZMod p ∙ v)),
      Q ∈ symPow (ZMod p) (V ⧸ (ZMod p ∙ v)) (E.length - p) ∧
      Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) Q ≠ 0 ∧
      ∀ u ∈ E, u ∉ ZMod p ∙ v →
        Ideal.Quotient.mk (frobIdeal p (V ⧸ (ZMod p ∙ v))) Q ∈
          Ideal.span { (truncMk p (Submodule.mkQ (ZMod p ∙ v) u)) ^
            (dirMult (ZMod p) E (ZMod p ∙ u)) } := by
  classical
  have hv0 : v ≠ 0 := h_nz v hv
  set L := V ⧸ (ZMod p ∙ v)
  let mkL : SymmetricAlgebra (ZMod p) L → TruncSym p L := Ideal.Quotient.mk (frobIdeal p L)
  set E_v := E.filter (fun u => decide (u ∈ ZMod p ∙ v))
  set E_rest := E.filter (fun u => decide (u ∉ ZMod p ∙ v))
  have hperm : E.Perm (E_v ++ E_rest) := by
    have := perm_filter_append_filter_not E (fun u => decide (u ∈ ZMod p ∙ v))
    simpa [E_v, E_rest] using this
  set b := E_v.length
  have hb_eq : b = dirMult (ZMod p) E (ZMod p ∙ v) := by
    rw [dirMult_eq_fCount_of_nonzero (ZMod p) h_nz hv0]
    simp [b, E_v, fCount, List.countP_eq_length_filter]
  have hb_pos : 1 ≤ b := by
    rw [hb_eq]
    exact dirMult_pos_of_mem_dirs (ZMod p) ((mem_dirs_iff (ZMod p) E _).mpr ⟨v, hv, hv0, rfl⟩)
  have hb_lt : b < p := by
    rw [hb_eq]
    exact h_lt _ ((mem_dirs_iff (ZMod p) E _).mpr ⟨v, hv, hv0, rfl⟩)
  have hmem_v : ∀ u ∈ E_v, ∃ c : ZMod p, c ≠ 0 ∧ u = c • v := by
    intro u hu
    rcases List.mem_filter.mp hu with ⟨huE, huV⟩
    simp only [decide_eq_true_eq] at huV
    exact (span_singleton_eq_iff_exists_smul (ZMod p) (h_nz u huE) hv0).mp
      ((mem_span_singleton_iff_eq_span (ZMod p) (h_nz u huE) hv0).mp huV)
  rcases prodForms_of_all_smul p v E_v hmem_v with ⟨c_v, hc_v, hEv_eq⟩
  set R_sym : SymmetricAlgebra (ZMod p) V := (E_rest.map (SymmetricAlgebra.ι (ZMod p) V)).prod
  set R : TruncSym p V := prodForms p E_rest
  have hR_eq : R = Ideal.Quotient.mk (frobIdeal p V) R_sym := prodForms_eq_mk_list_prod p E_rest
  have hR_hom : R_sym ∈ symPow (ZMod p) V E_rest.length :=
    list_prod_ι_mem_symPow (ZMod p) V E_rest
  have hlen_E : E.length = b + E_rest.length := by simpa [b] using hperm.length_eq
  have hvbR : (truncMk p v) ^ b * R = 0 := by
    have h0 : prodForms p E = 0 := h_zero
    rw [prodForms_perm p hperm, prodForms_append, hEv_eq, smul_mul_assoc] at h0
    have hc_inv : c_v⁻¹ * c_v = 1 := inv_mul_cancel₀ hc_v
    have := congrArg (c_v⁻¹ • ·) h0
    simpa [smul_smul, hc_inv, R] using this
  have hvb1R : (truncMk p v) ^ (b - 1) * R ≠ 0 := by
    intro h0
    cases hEv_cases : E_v with
    | nil => simp [b, hEv_cases] at hb_pos
    | cons u us =>
      have huE : u ∈ E := (List.mem_filter.mp (hEv_cases ▸ List.mem_cons_self ..)).1
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem huE
      have hE'_sub : (l₁ ++ l₂).Sublist E := by
        rw [hl]; exact (List.Sublist.refl l₁).append (List.Sublist.cons u (List.Sublist.refl l₂))
      have hE'_len : (l₁ ++ l₂).length < E.length := by rw [hl]; simp
      have hE'_perm : E.Perm (u :: (l₁ ++ l₂)) := by rw [hl]; exact List.perm_middle
      have hE'_ne : prodForms p (l₁ ++ l₂) ≠ 0 := h_min (l₁ ++ l₂) hE'_sub hE'_len
      have hperm' : (l₁ ++ l₂).Perm (us ++ E_rest) := by
        have h1 : (u :: (l₁ ++ l₂)).Perm (u :: (us ++ E_rest)) := by
          refine hE'_perm.symm.trans ?_
          simpa [hEv_cases] using hperm
        exact (List.perm_cons u).mp h1
      have hlen_us : us.length = b - 1 := by
        have : b = us.length + 1 := by simp [b, hEv_cases]
        omega
      rcases prodForms_of_all_smul p v us (fun w hw => hmem_v w (hEv_cases ▸ List.mem_cons_of_mem _ hw)) with
        ⟨c', -, hus_eq⟩
      rw [hlen_us] at hus_eq
      apply hE'_ne
      rw [prodForms_perm p hperm', prodForms_append, hus_eq, smul_mul_assoc]
      change c' • ((truncMk p v) ^ (b - 1) * R) = 0
      rw [h0, smul_zero]
  have hvp : (truncMk p v) ^ p = 0 := by
    change Ideal.Quotient.mk (frobIdeal p V) ((SymmetricAlgebra.ι (ZMod p) V v) ^ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨v, rfl⟩
  obtain ⟨H₀, hH₀⟩ := Submodule.exists_isCompl (ZMod p ∙ v)
  obtain ⟨Q₀_sym, hQ₀_hom, hQ₀_zero_high, hR₀_exp⟩ :=
    complement_expand p hv0 H₀ hH₀ E_rest.length R_sym hR_hom
  rw [← hR_eq] at hR₀_exp
  let Q₀ : ℕ → TruncSym p L := fun j => mkL (Q₀_sym j)
  obtain ⟨hQ₀_low, hQ₀_ne⟩ := root_vanish_low_ring p b hb_pos hb_lt (truncMk p v) R
    (truncSymMap p (complementSection p H₀ hH₀)) Q₀
    hvp hvbR hvb1R (complement_unique p hv0 H₀ hH₀) hR₀_exp
  have hp_le : p ≤ E.length := by
    by_contra hlt
    push Not at hlt
    have hgt : E_rest.length < p - b := by omega
    have h0 : Q₀_sym (p - b) = 0 := hQ₀_zero_high (p - b) hgt
    exact hQ₀_ne (by simp [Q₀, mkL, h0])
  have hQ₀_deg : Q₀_sym (p - b) ∈ symPow (ZMod p) L (E.length - p) := by
    have hdeg_eq : E.length - p = E_rest.length - (p - b) := by omega
    rw [hdeg_eq]
    exact hQ₀_hom (p - b) (by omega)
  refine ⟨hp_le, Q₀_sym (p - b), hQ₀_deg, hQ₀_ne, ?_⟩
  intro u huE hu_not
  exact root_coeff_divisible_by_direction p E E_rest h_nz v hv0 rfl b hb_pos hb_lt
    hvp hvbR hvb1R H₀ hH₀ Q₀ hR₀_exp hQ₀_low u huE hu_not

end RootExtraction

end AJTF7

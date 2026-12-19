module

public import AJTF7Lean.PotentialAndMain

@[expose] public section

namespace AJTF7.SpecGate

open scoped Classical

/-! ## Part 1: Definitional Unfolding Gates (Project Vocabulary → Pure Mathlib) -/

/-- `frobIdeal p V` is definitionally `Ideal.span {x | ∃ v : V, x = (SymmetricAlgebra.ι (ZMod p) V v) ^ p}`. -/
theorem def_gate_frobIdeal (p : ℕ) [Fact p.Prime]
    {V : Type _} [AddCommGroup V] [Module (ZMod p) V] :
    AJTF7.frobIdeal p V =
      Ideal.span { x : SymmetricAlgebra (ZMod p) V |
        ∃ v : V, x = (SymmetricAlgebra.ι (ZMod p) V v) ^ p } := rfl

/-- `prodForms p E` is definitionally the product in `SymmetricAlgebra (ZMod p) V ⧸ (v^p : v ∈ V)`. -/
theorem def_gate_prodForms (p : ℕ) [Fact p.Prime]
    {V : Type _} [AddCommGroup V] [Module (ZMod p) V] (E : List V) :
    AJTF7.prodForms p E =
      (E.map (fun v : V =>
        Ideal.Quotient.mk
          (Ideal.span { x : SymmetricAlgebra (ZMod p) V |
            ∃ u : V, x = (SymmetricAlgebra.ι (ZMod p) V u) ^ p })
          (SymmetricAlgebra.ι (ZMod p) V v))).prod := rfl

/-- `fCount K E W` is definitionally `E.countP (fun v => decide (v ∈ W))`. -/
theorem def_gate_fCount (K : Type _) [Field K]
    {V : Type _} [AddCommGroup V] [Module K V] (E : List V) (W : Submodule K V) :
    AJTF7.fCount K E W = E.countP (fun v => decide (v ∈ W)) := rfl

/-- `dirMult K E D` is definitionally `E.countP (fun v => decide (v ≠ 0 ∧ K ∙ v = D))`. -/
theorem def_gate_dirMult (K : Type _) [Field K]
    {V : Type _} [AddCommGroup V] [Module K V] (E : List V) (D : Submodule K V) :
    AJTF7.dirMult K E D = E.countP (fun v => decide (v ≠ 0 ∧ K ∙ v = D)) := rfl

/-- `dirs K E` is definitionally `((E.filter (fun v => decide (v ≠ 0))).map (fun v => K ∙ v)).toFinset`. -/
theorem def_gate_dirs (K : Type _) [Field K]
    {V : Type _} [AddCommGroup V] [Module K V] (E : List V) :
    AJTF7.dirs K E = ((E.filter (fun v => decide (v ≠ 0))).map (fun v => K ∙ v)).toFinset := rfl

/-- `sIn K E U` is definitionally the cardinality of occurring directions contained in `U`. -/
theorem def_gate_sIn (K : Type _) [Field K]
    {V : Type _} [AddCommGroup V] [Module K V] (E : List V) (U : Submodule K V) :
    AJTF7.sIn K E U =
      ((((E.filter (fun v => decide (v ≠ 0))).map (fun v => K ∙ v)).toFinset).filter
        (fun D => D ≤ U)).card := rfl

/-- `FCount K E U` is definitionally `E.length - BCount K E U` expanded to raw Mathlib. -/
theorem def_gate_FCount (K : Type _) [Field K]
    {V : Type _} [AddCommGroup V] [Module K V] (E : List V) (U : Submodule K V) :
    AJTF7.FCount K E U =
      E.length -
        ∑ D' ∈ (((E.map (Submodule.mkQ U)).filter (fun q => decide (q ≠ 0))).map
            (fun q => K ∙ q)).toFinset,
          ((((E.filter (fun v => decide (v ≠ 0))).map (fun v => K ∙ v)).toFinset).filter
            (fun D => D.map (Submodule.mkQ U) = D')).sup
            (fun D => E.countP (fun v => decide (v ≠ 0 ∧ K ∙ v = D))) := rfl

/-- `fullProj K E W` is definitionally `(E.filter (fun v => decide (v ∉ W))).map (Submodule.mkQ W)`. -/
theorem def_gate_fullProj (K : Type _) [Field K]
    {V : Type _} [AddCommGroup V] [Module K V] (E : List V) (W : Submodule K V) :
    AJTF7.fullProj K E W = (E.filter (fun v => decide (v ∉ W))).map (Submodule.mkQ W) := rfl

/-- `ω2 b` is definitionally `if b = 0 then 0 else min (b + 1) 4`. -/
theorem def_gate_ω2 (b : ℕ) :
    AJTF7.ω2 b = if b = 0 then 0 else min (b + 1) 4 := rfl

/-! ## Part 2: Expanded Pure-Mathlib Type Gates for All Headline Results & Key Lemmas -/

/-- Pure-Mathlib Spec-Gate for Corollary 1 (Affine Alon–Jaeger–Tarsi for every prime `p ≥ 7`). -/
theorem spec_gate_alon_jaeger_tarsi_affine_prime_ge_7 :
    @AJTF7.alon_jaeger_tarsi_affine_prime_ge_7 =
      (@AJTF7.alon_jaeger_tarsi_affine_prime_ge_7 :
        ∀ (p : ℕ) [Fact p.Prime] (_hp : 7 ≤ p)
          (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) (_hM : IsUnit M.det)
          (a b : Fin n → ZMod p),
          ∃ x : Fin n → ZMod p, (∀ i, x i + a i ≠ 0) ∧ (∀ i, M.mulVec x i + b i ≠ 0)) := rfl

/-- Pure-Mathlib Spec-Gate for concrete `𝔽_7` Affine Alon–Jaeger–Tarsi (zero extra hypotheses). -/
theorem spec_gate_alon_jaeger_tarsi_affine_F7 :
    @AJTF7.alon_jaeger_tarsi_affine_F7 =
      (@AJTF7.alon_jaeger_tarsi_affine_F7 :
        ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 7)) (_hM : IsUnit M.det)
          (a b : Fin n → ZMod 7),
          ∃ x : Fin n → ZMod 7, (∀ i, x i + a i ≠ 0) ∧ (∀ i, M.mulVec x i + b i ≠ 0)) := rfl

/-- Pure-Mathlib Spec-Gate for concrete `𝔽_7` Classical Alon–Jaeger–Tarsi (zero extra hypotheses). -/
theorem spec_gate_alon_jaeger_tarsi_F7 :
    @AJTF7.alon_jaeger_tarsi_F7 =
      (@AJTF7.alon_jaeger_tarsi_F7 :
        ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 7)) (_hM : IsUnit M.det),
          ∃ x : Fin n → ZMod 7, (∀ i, x i ≠ 0) ∧ (∀ i, M.mulVec x i ≠ 0)) := rfl

/-- Expanded Pure-Mathlib Spec-Gate for Theorem 1 (`thm:main`, `p ≥ 7`, zero project vocabulary). -/
theorem spec_gate_theorem_1_truncated_nonvanishing :
    @AJTF7.theorem_1_truncated_nonvanishing =
      (@AJTF7.theorem_1_truncated_nonvanishing :
        ∀ (p : ℕ) [Fact p.Prime] (_hp : 7 ≤ p)
          {V : Type _} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
          (E : List V)
          (_h_nz : ∀ v ∈ E, v ≠ 0)
          (_h_sparse : ∀ W : Submodule (ZMod p) V,
            E.countP (fun v => decide (v ∈ W)) ≤ 2 * Module.finrank (ZMod p) W),
          (E.map (fun v : V =>
            Ideal.Quotient.mk
              (Ideal.span { x : SymmetricAlgebra (ZMod p) V |
                ∃ u : V, x = (SymmetricAlgebra.ι (ZMod p) V u) ^ p })
              (SymmetricAlgebra.ι (ZMod p) V v))).prod ≠ 0) := rfl

/-- Expanded Pure-Mathlib Spec-Gate for Theorem 2(i) (`𝔽_5` density criterion, zero project vocabulary). -/
theorem spec_gate_theorem_2_F5_density :
    @AJTF7.theorem_2_F5_density =
      (@AJTF7.theorem_2_F5_density :
        ∀ [Fact (Nat.Prime 5)]
          {V : Type _} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
          (E : List V)
          (_h_nz : ∀ v ∈ E, v ≠ 0)
          (_h_dens : ∀ W : Submodule (ZMod 5) V, W ≠ ⊥ →
            3 * E.countP (fun v => decide (v ∈ W)) < 5 * Module.finrank (ZMod 5) W + 4),
          (E.map (fun v : V =>
            Ideal.Quotient.mk
              (Ideal.span { x : SymmetricAlgebra (ZMod 5) V |
                ∃ u : V, x = (SymmetricAlgebra.ι (ZMod 5) V u) ^ 5 })
              (SymmetricAlgebra.ι (ZMod 5) V v))).prod ≠ 0 ∧
          ∀ offsets : Fin E.length → ZMod 5,
            ∃ x : Module.Dual (ZMod 5) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0) := rfl

/-- Expanded Pure-Mathlib Spec-Gate for Theorem 2(ii) (`𝔽_5` projection criterion, zero project vocabulary). -/
theorem spec_gate_theorem_2_F5_projection :
    @AJTF7.theorem_2_F5_projection =
      (@AJTF7.theorem_2_F5_projection :
        ∀ [Fact (Nat.Prime 5)]
          {V : Type _} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
          (E : List V)
          (_h_nz : ∀ v ∈ E, v ≠ 0)
          (_h_wt : ∀ D ∈ ((E.filter (fun v => decide (v ≠ 0))).map (fun v => ZMod 5 ∙ v)).toFinset,
            E.countP (fun v => decide (v ≠ 0 ∧ ZMod 5 ∙ v = D)) ≤ 4)
          (_h_proj : ∀ W : Submodule (ZMod 5) V,
            E.length -
              ∑ D' ∈ (((E.map (Submodule.mkQ W)).filter (fun q => decide (q ≠ 0))).map
                  (fun q => ZMod 5 ∙ q)).toFinset,
                ((((E.filter (fun v => decide (v ≠ 0))).map (fun v => ZMod 5 ∙ v)).toFinset).filter
                  (fun D => D.map (Submodule.mkQ W) = D')).sup
                  (fun D => E.countP (fun v => decide (v ≠ 0 ∧ ZMod 5 ∙ v = D))) ≤
              2 * Module.finrank (ZMod 5) W + 2),
          (E.map (fun v : V =>
            Ideal.Quotient.mk
              (Ideal.span { x : SymmetricAlgebra (ZMod 5) V |
                ∃ u : V, x = (SymmetricAlgebra.ι (ZMod 5) V u) ^ 5 })
              (SymmetricAlgebra.ι (ZMod 5) V v))).prod ≠ 0 ∧
          ∀ offsets : Fin E.length → ZMod 5,
            ∃ x : Module.Dual (ZMod 5) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0) := rfl

/-- Expanded Pure-Mathlib Spec-Gate for Theorem 2 (combined `𝔽_5` criteria, zero project vocabulary). -/
theorem spec_gate_theorem_2_F5_criteria :
    @AJTF7.theorem_2_F5_criteria =
      (@AJTF7.theorem_2_F5_criteria :
        ∀ [Fact (Nat.Prime 5)]
          {V : Type _} [AddCommGroup V] [Module (ZMod 5) V] [Module.Finite (ZMod 5) V]
          (E : List V)
          (_h_nz : ∀ v ∈ E, v ≠ 0)
          (_h_crit :
            (∀ W : Submodule (ZMod 5) V, W ≠ ⊥ →
              3 * E.countP (fun v => decide (v ∈ W)) < 5 * Module.finrank (ZMod 5) W + 4) ∨
            ((∀ D ∈ ((E.filter (fun v => decide (v ≠ 0))).map (fun v => ZMod 5 ∙ v)).toFinset,
                E.countP (fun v => decide (v ≠ 0 ∧ ZMod 5 ∙ v = D)) ≤ 4) ∧
             (∀ W : Submodule (ZMod 5) V,
              E.length -
                ∑ D' ∈ (((E.map (Submodule.mkQ W)).filter (fun q => decide (q ≠ 0))).map
                    (fun q => ZMod 5 ∙ q)).toFinset,
                  ((((E.filter (fun v => decide (v ≠ 0))).map (fun v => ZMod 5 ∙ v)).toFinset).filter
                    (fun D => D.map (Submodule.mkQ W) = D')).sup
                    (fun D => E.countP (fun v => decide (v ≠ 0 ∧ ZMod 5 ∙ v = D))) ≤
                2 * Module.finrank (ZMod 5) W + 2))),
          (E.map (fun v : V =>
            Ideal.Quotient.mk
              (Ideal.span { x : SymmetricAlgebra (ZMod 5) V |
                ∃ u : V, x = (SymmetricAlgebra.ι (ZMod 5) V u) ^ 5 })
              (SymmetricAlgebra.ι (ZMod 5) V v))).prod ≠ 0 ∧
          ∀ offsets : Fin E.length → ZMod 5,
            ∃ x : Module.Dual (ZMod 5) V, ∀ i : Fin E.length, x (E.get i) + offsets i ≠ 0) := rfl

/-- Expanded Pure-Mathlib Spec-Gate for Lemma B (Weighted Root Lemma, `lem:root` / eq. 2.1,
including exact label-generation `U = Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U}`). -/
theorem spec_gate_weighted_root_lemma :
    @AJTF7.weighted_root_lemma =
      (@AJTF7.weighted_root_lemma :
        ∀ (p : ℕ) [Fact p.Prime]
          {V : Type _} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
          (E : List V)
          (_h_nz : ∀ u ∈ E, u ≠ 0)
          (_h_zero :
            (E.map (fun u : V =>
              Ideal.Quotient.mk
                (Ideal.span { x : SymmetricAlgebra (ZMod p) V |
                  ∃ w : V, x = (SymmetricAlgebra.ι (ZMod p) V w) ^ p })
                (SymmetricAlgebra.ι (ZMod p) V u))).prod = 0)
          (_h_min : ∀ E' : List V, E'.Sublist E → E'.length < E.length →
            (E'.map (fun u : V =>
              Ideal.Quotient.mk
                (Ideal.span { x : SymmetricAlgebra (ZMod p) V |
                  ∃ w : V, x = (SymmetricAlgebra.ι (ZMod p) V w) ^ p })
                (SymmetricAlgebra.ι (ZMod p) V u))).prod ≠ 0)
          (_h_lt : ∀ D ∈ ((E.filter (fun u => decide (u ≠ 0))).map (fun u => ZMod p ∙ u)).toFinset,
            E.countP (fun u => decide (u ≠ 0 ∧ ZMod p ∙ u = D)) < p)
          (v : V) (_hv : v ∈ E),
          ∃ (U : Submodule (ZMod p) V) (q h : ℕ),
            v ∈ U ∧
            U = Submodule.span (ZMod p) {u : V | u ∈ E ∧ u ∈ U} ∧
            h ≤ q ∧
            Module.finrank (ZMod p) U ≤ 1 + 2 * q + h ∧
            Module.finrank (ZMod p) U + h ≤
              ((((E.filter (fun u => decide (u ≠ 0))).map (fun u => ZMod p ∙ u)).toFinset).filter
                (fun D => D ≤ U)).card ∧
            p + p * q + h ≤
              E.length -
                ∑ D' ∈ (((E.map (Submodule.mkQ U)).filter (fun y => decide (y ≠ 0))).map
                    (fun y => ZMod p ∙ y)).toFinset,
                  ((((E.filter (fun u => decide (u ≠ 0))).map (fun u => ZMod p ∙ u)).toFinset).filter
                    (fun D => D.map (Submodule.mkQ U) = D')).sup
                    (fun D => E.countP (fun u => decide (u ≠ 0 ∧ ZMod p ∙ u = D)))) := rfl

/-- Expanded Pure-Mathlib Spec-Gate for Lemma A (Lowest inside degree, `lem:split`). -/
theorem spec_gate_lemma_A_lowest_inside_degree :
    @AJTF7.prodForms_ne_zero_of_inside_and_quotient =
      (@AJTF7.prodForms_ne_zero_of_inside_and_quotient :
        ∀ (p : ℕ) [Fact p.Prime]
          {V : Type _} [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
          (W : Submodule (ZMod p) V)
          (E : List V)
          (E_in : List W) (E_out : List V)
          (_hpart : E.Perm (E_in.map Subtype.val ++ E_out))
          (_h_in :
            (E_in.map (fun u : W =>
              Ideal.Quotient.mk
                (Ideal.span { x : SymmetricAlgebra (ZMod p) W |
                  ∃ w : W, x = (SymmetricAlgebra.ι (ZMod p) W w) ^ p })
                (SymmetricAlgebra.ι (ZMod p) W u))).prod ≠ 0)
          (_h_out :
            ((E_out.map (Submodule.mkQ W)).map (fun u : V ⧸ W =>
              Ideal.Quotient.mk
                (Ideal.span { x : SymmetricAlgebra (ZMod p) (V ⧸ W) |
                  ∃ w : V ⧸ W, x = (SymmetricAlgebra.ι (ZMod p) (V ⧸ W) w) ^ p })
                (SymmetricAlgebra.ι (ZMod p) (V ⧸ W) u))).prod ≠ 0),
          (E.map (fun u : V =>
            Ideal.Quotient.mk
              (Ideal.span { x : SymmetricAlgebra (ZMod p) V |
                ∃ w : V, x = (SymmetricAlgebra.ι (ZMod p) V w) ^ p })
              (SymmetricAlgebra.ι (ZMod p) V u))).prod ≠ 0) := rfl

/-- Spec-Gate for Lemma C (Scaled integer potential increment, `lem:increment` / eq. 4.3). -/
theorem spec_gate_lemma_C_potential_increment :
    @AJTF7.potScaled_increment =
      (@AJTF7.potScaled_increment :
        ∀ {K : Type _} [Field K] {V : Type _} [AddCommGroup V] [Module K V] [Module.Finite K V]
          (E : List V) (a_num d_den : ℕ) (W : Submodule K V)
          (_hwt2 : ∀ D ∈ AJTF7.dirs K (AJTF7.fullProj K E W),
            AJTF7.dirMult K (AJTF7.fullProj K E W) D ≤ 2)
          (U : Submodule K (V ⧸ W)),
          (d_den : ℤ) * ((AJTF7.FCount K (AJTF7.fullProj K E W) U : ℤ) +
              (AJTF7.sIn K (AJTF7.fullProj K E W) U : ℤ))
            - (2 * a_num : ℤ) * (Module.finrank K U : ℤ) ≤
          AJTF7.potScaled K E a_num d_den (U.comap (Submodule.mkQ W)) -
            AJTF7.potScaled K E a_num d_den W) := rfl

/-! ## Part 3: Concrete Primality Witness -/

/-- Concrete primality witness for `5` and `7` (uses no additional axioms beyond
`[propext, Classical.choice, Quot.sound]`). -/
theorem spec_gate_primes_5_and_7 : Fact (Nat.Prime 5) ∧ Fact (Nat.Prime 7) :=
  ⟨⟨by decide⟩, ⟨by decide⟩⟩

end AJTF7.SpecGate

module

public import AJTF7Lean.FaceComplex
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section

namespace AJTF7

open Module
open scoped TensorProduct Classical

universe uK u

/-! ## Section 1: Exactness of Tensoring with a Vector Space over a Field -/

section TensorExact

variable {K : Type uK} [Field K]

/-- Tensoring a short exact sequence `0 → A → B → C → 0` of `K`-vector spaces on the right
with any `K`-vector space `E` remains short exact. -/
lemma rTensor_shortExact
    {A B C : Type u} {E : Type*}
    [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    [AddCommGroup E] [Module K E]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ x : B, g x = 0 ↔ ∃ a : A, f a = x) :
    Function.Injective (f.rTensor E) ∧
    Function.Surjective (g.rTensor E) ∧
    ∀ x : B ⊗[K] E, g.rTensor E x = 0 ↔ ∃ a : A ⊗[K] E, f.rTensor E a = x := by
  let b := Module.Basis.ofVectorSpace K E
  -- Coordinate projection onto a basis element of E: M ⊗ E →ₗ[K] M
  let coordMap : ∀ {M : Type u} [AddCommGroup M] [Module K M],
      Module.Basis.ofVectorSpaceIndex K E → (M ⊗[K] E) →ₗ[K] M :=
    fun {M} _ _ i => (TensorProduct.rid K M).toLinearMap ∘ₗ (b.coord i).lTensor M
  have hcoord_rTensor : ∀ {M N : Type u} [AddCommGroup M] [Module K M]
      [AddCommGroup N] [Module K N] (h : M →ₗ[K] N) (i : Module.Basis.ofVectorSpaceIndex K E)
      (x : M ⊗[K] E),
      coordMap (M := N) i (h.rTensor E x) = h (coordMap (M := M) i x) := by
    intro M N _ _ _ _ h i x
    induction x using TensorProduct.inductionOn with
    | tmul m e => simp [coordMap, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hdecomp : ∀ {M : Type u} [AddCommGroup M] [Module K M] (x : M ⊗[K] E),
      ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K E),
        x = ∑ i ∈ s, coordMap i x ⊗ₜ[K] b i := by
    intro M _ _ x
    induction x using TensorProduct.inductionOn with
    | tmul m e =>
      refine ⟨(b.repr e).support, ?_⟩
      have hrepr : e = ∑ i ∈ (b.repr e).support, (b.repr e i) • b i :=
        (b.linearCombination_repr e).symm
      conv_lhs => rw [hrepr]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp [coordMap]
    | add x y hx hy =>
      classical
      rcases hx with ⟨sx, hsx⟩
      rcases hy with ⟨sy, hsy⟩
      refine ⟨sx ∪ sy, ?_⟩
      have hzero_x : ∀ i ∉ sx, coordMap i x = 0 := by
        intro i hi
        rw [hsx, map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        change b.coord i (b k) • coordMap k x = 0
        rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, zero_smul]
      have hzero_y : ∀ i ∉ sy, coordMap i y = 0 := by
        intro i hi
        rw [hsy, map_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ i := fun h => hi (h ▸ hk)
        change b.coord i (b k) • coordMap k y = 0
        rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, zero_smul]
      have hx_ext : x = ∑ i ∈ sx ∪ sy, coordMap i x ⊗ₜ[K] b i := by
        conv_lhs => rw [hsx]
        refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
        rw [hzero_x i hi, TensorProduct.zero_tmul]
      have hy_ext : y = ∑ i ∈ sx ∪ sy, coordMap i y ⊗ₜ[K] b i := by
        conv_lhs => rw [hsy]
        refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
        rw [hzero_y i hi, TensorProduct.zero_tmul]
      conv_lhs => rw [hx_ext, hy_ext]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, TensorProduct.add_tmul]
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of f.rTensor E
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨s, hs⟩ := hdecomp a
    rw [hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : f (coordMap i a) = 0 := by
      rw [← hcoord_rTensor f i a, ha, map_zero]
    have h0 : coordMap i a = 0 := hf (by rw [hi, map_zero])
    rw [h0, TensorProduct.zero_tmul]
  · -- Surjectivity of g.rTensor E
    intro z
    obtain ⟨s, hs⟩ := hdecomp z
    have hpre : ∀ i : Module.Basis.ofVectorSpaceIndex K E, ∃ y : B, g y = coordMap i z :=
      fun i => hg (coordMap i z)
    choose y hy using hpre
    refine ⟨∑ i ∈ s, y i ⊗ₜ[K] b i, ?_⟩
    rw [map_sum, hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, hy i]
  · -- Exactness at B ⊗ E
    intro x
    constructor
    · intro hgx
      obtain ⟨s, hs⟩ := hdecomp x
      have hpre : ∀ i, ∃ a : A, f a = coordMap i x := fun i =>
        (hex (coordMap i x)).mp (by rw [← hcoord_rTensor g i x, hgx, map_zero])
      choose a ha using hpre
      refine ⟨∑ i ∈ s, a i ⊗ₜ[K] b i, ?_⟩
      rw [map_sum, hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.rTensor_tmul, ha i]
    · rintro ⟨a, rfl⟩
      obtain ⟨s, hs⟩ := hdecomp a
      rw [hs, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        (hex (f (coordMap i a))).mpr ⟨coordMap i a, rfl⟩, TensorProduct.zero_tmul]

end TensorExact

/-! ## Section 2: Contraction of a Weighted List and `FixedFaceSystem` -/

section ContractDef

variable {K : Type uK} [Field K] {L : Type u} [AddCommGroup L] [Module K L]

/-- Surviving indices after contracting `I`: those `i : Fin A.len` with `A.vec i ∉ faceSpan A I`. -/
noncomputable def contractSurvSet (A : WeightedList K L) (I : Finset (Fin A.len)) :
    Finset (Fin A.len) :=
  Finset.univ.filter (fun i : Fin A.len => A.vec i ∉ faceSpan A I)

/-- Raw order-preserving embedding of surviving indices into `Fin A.len`. -/
noncomputable def contractEmbRaw (A : WeightedList K L) (I : Finset (Fin A.len)) :
    Fin (contractSurvSet A I).card ↪o Fin A.len :=
  (contractSurvSet A I).orderEmbOfFin rfl

lemma contractEmbRaw_notMem_faceSpan (A : WeightedList K L) (I : Finset (Fin A.len))
    (j : Fin (contractSurvSet A I).card) :
    A.vec (contractEmbRaw A I j) ∉ faceSpan A I := by
  have hmem := Finset.orderEmbOfFin_mem (contractSurvSet A I) rfl j
  exact (Finset.mem_filter.mp hmem).2

/-- The contracted weighted list `A / I` in `L ⧸ faceSpan A I` (removing zero images, preserving weights). -/
noncomputable def WeightedList.contract (A : WeightedList K L) (I : Finset (Fin A.len)) :
    WeightedList K (L ⧸ faceSpan A I) where
  len := (contractSurvSet A I).card
  vec := fun j => Submodule.mkQ (faceSpan A I) (A.vec (contractEmbRaw A I j))
  wt := fun j => A.wt (contractEmbRaw A I j)
  vec_ne := fun j h0 => by
    apply contractEmbRaw_notMem_faceSpan A I j
    exact (Submodule.Quotient.mk_eq_zero (faceSpan A I)).mp h0
  wt_pos := fun j => A.wt_pos (contractEmbRaw A I j)

/-- Order-preserving embedding of `Fin (A.contract I).len` into `Fin A.len`. -/
noncomputable def contractEmb (A : WeightedList K L) (I : Finset (Fin A.len)) :
    Fin (A.contract I).len ↪o Fin A.len :=
  contractEmbRaw A I

lemma contractEmb_notMem_faceSpan (A : WeightedList K L) (I : Finset (Fin A.len))
    (j : Fin (A.contract I).len) :
    A.vec (contractEmb A I j) ∉ faceSpan A I :=
  contractEmbRaw_notMem_faceSpan A I j

lemma contractEmb_notMem (A : WeightedList K L) (I : Finset (Fin A.len))
    (j : Fin (A.contract I).len) :
    contractEmb A I j ∉ I := by
  intro hmem
  apply contractEmb_notMem_faceSpan A I j
  exact Submodule.subset_span ⟨contractEmb A I j, hmem, rfl⟩

@[simp]
lemma contract_vec (A : WeightedList K L) (I : Finset (Fin A.len)) (j : Fin (A.contract I).len) :
    (A.contract I).vec j = Submodule.mkQ (faceSpan A I) (A.vec (contractEmb A I j)) := rfl

@[simp]
lemma contract_wt (A : WeightedList K L) (I : Finset (Fin A.len)) (j : Fin (A.contract I).len) :
    (A.contract I).wt j = A.wt (contractEmb A I j) := rfl

/-- Independence in `A / I` is equivalent to independence of `I ∪ S.image emb` in `A`. -/
lemma isFace_contract_iff (A : WeightedList K L) {I : Finset (Fin A.len)} (hI : IsFace A I)
    (S : Finset (Fin (A.contract I).len)) :
    IsFace (A.contract I) S ↔ IsFace A (I ∪ S.image (contractEmb A I)) := by
  have hdisj : Disjoint I (S.image (contractEmb A I)) := by
    rw [Finset.disjoint_left]
    intro i hi himg
    rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
    exact contractEmb_notMem A I j hi
  constructor
  · intro hS
    rw [IsFace, Fintype.linearIndependent_iff]
    intro g hg
    -- Project hg to L ⧸ faceSpan A I: the I-terms vanish!
    have hproj : ∑ j : S,
        g ⟨contractEmb A I j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩ •
        (A.contract I).vec j.1 = 0 := by
      have hmk := congrArg (Submodule.mkQ (faceSpan A I)) hg
      rw [map_zero, map_sum] at hmk
      have hsplit : (∑ x : ↥(I ∪ S.image (contractEmb A I)),
          Submodule.mkQ (faceSpan A I) (g x • A.vec x.1)) =
          (∑ i ∈ I.attach, Submodule.mkQ (faceSpan A I)
            (g ⟨i.1, Finset.mem_union_left _ i.2⟩ • A.vec i.1)) +
          (∑ j ∈ S.attach, Submodule.mkQ (faceSpan A I)
            (g ⟨contractEmb A I j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩ •
              A.vec (contractEmb A I j.1))) := by
        let f : Fin A.len → (L ⧸ faceSpan A I) := fun x =>
          if hx : x ∈ I ∪ S.image (contractEmb A I) then
            Submodule.mkQ (faceSpan A I) (g ⟨x, hx⟩ • A.vec x)
          else 0
        have hl : (∑ x : ↥(I ∪ S.image (contractEmb A I)),
            Submodule.mkQ (faceSpan A I) (g x • A.vec x.1)) =
            ∑ x ∈ I ∪ S.image (contractEmb A I), f x := by
          rw [Finset.univ_eq_attach, ← Finset.sum_attach (I ∪ S.image (contractEmb A I)) f]
          refine Finset.sum_congr rfl fun x _ => by simp only [f, x.2, ↓reduceDIte]
        rw [hl, Finset.sum_union hdisj]
        congr 1
        · rw [← Finset.sum_attach I f]
          refine Finset.sum_congr rfl fun i _ => by
            simp only [f, Finset.mem_union_left _ i.2, ↓reduceDIte]
        · rw [Finset.sum_image (fun a _ b _ h => (contractEmb A I).injective h),
            ← Finset.sum_attach S]
          refine Finset.sum_congr rfl fun j _ => by
            simp only [f, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2), ↓reduceDIte]
      rw [hsplit] at hmk
      have hI0 : (∑ i ∈ I.attach, Submodule.mkQ (faceSpan A I)
          (g ⟨i.1, Finset.mem_union_left _ i.2⟩ • A.vec i.1)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul]
        have : Submodule.mkQ (faceSpan A I) (A.vec i.1) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
        rw [this, smul_zero]
      rw [hI0, zero_add] at hmk
      simpa [contract_vec, map_smul, Finset.univ_eq_attach] using hmk
    have hgS : ∀ j : S,
        g ⟨contractEmb A I j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩ = 0 :=
      (Fintype.linearIndependent_iff.mp hS) _ hproj
    -- Now the remaining sum over I vanishes, so g vanishes on I too!
    have hgI_sum : ∑ i : I, g ⟨i.1, Finset.mem_union_left _ i.2⟩ • A.vec i.1 = 0 := by
      let f : Fin A.len → L := fun x =>
        if hx : x ∈ I ∪ S.image (contractEmb A I) then g ⟨x, hx⟩ • A.vec x else 0
      have hl : (∑ x : ↥(I ∪ S.image (contractEmb A I)), g x • A.vec x.1) =
          ∑ x ∈ I ∪ S.image (contractEmb A I), f x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach (I ∪ S.image (contractEmb A I)) f]
        refine Finset.sum_congr rfl fun x _ => by simp only [f, x.2, ↓reduceDIte]
      rw [hl, Finset.sum_union hdisj] at hg
      have hS0 : ∑ x ∈ S.image (contractEmb A I), f x = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => (contractEmb A I).injective h),
          ← Finset.sum_attach S]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hmem := Finset.mem_union_right I (Finset.mem_image_of_mem (contractEmb A I) j.2)
        simp only [f, hmem, ↓reduceDIte]
        rw [hgS j, zero_smul]
      rw [hS0, add_zero] at hg
      rw [Finset.univ_eq_attach]
      rw [← Finset.sum_attach I f] at hg
      convert hg using 2 with i _
      simp only [f, Finset.mem_union_left _ i.2, ↓reduceDIte]
    have hgI : ∀ i : I, g ⟨i.1, Finset.mem_union_left _ i.2⟩ = 0 :=
      (Fintype.linearIndependent_iff.mp hI) _ hgI_sum
    intro x
    rcases Finset.mem_union.mp x.2 with hxI | hxS
    · exact hgI ⟨x.1, hxI⟩
    · rcases Finset.mem_image.mp hxS with ⟨j, hj, hjx⟩
      have hx_eq : x = ⟨contractEmb A I j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩ :=
        Subtype.ext hjx.symm
      rw [hx_eq]
      exact hgS ⟨j, hj⟩
  · intro hIS
    rw [IsFace, Fintype.linearIndependent_iff]
    intro g hg
    have hmem_span : ∑ j : S, g j • A.vec (contractEmb A I j.1) ∈ faceSpan A I := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ (faceSpan A I) (∑ j : S, g j • A.vec (contractEmb A I j.1)) = 0
      rw [map_sum]
      simpa [contract_vec, map_smul] using hg
    -- Express this sum as a linear combination of I
    have hspan_eq : faceSpan A I = Submodule.span K (Set.range (fun i : I => A.vec i.1)) := by
      unfold faceSpan; congr 1; ext v; simp
    have hmem_span' : ∑ j : S, g j • A.vec (contractEmb A I j.1) ∈
        Submodule.span K (Set.range (fun i : I => A.vec i.1)) := hspan_eq ▸ hmem_span
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span'
    rcases hmem_span' with ⟨c, hc⟩
    -- Combine into a linear relation on I ∪ S.image emb
    classical
    let hcoeff : ↥(I ∪ S.image (contractEmb A I)) → K := fun x =>
      if hxI : x.1 ∈ I then - c ⟨x.1, hxI⟩
      else
        if hxS : ∃ j : S, contractEmb A I j.1 = x.1 then g hxS.choose
        else 0
    have hsum0 : ∑ x : ↥(I ∪ S.image (contractEmb A I)), hcoeff x • A.vec x.1 = 0 := by
      let f : Fin A.len → L := fun x =>
        if hx : x ∈ I ∪ S.image (contractEmb A I) then hcoeff ⟨x, hx⟩ • A.vec x else 0
      have hl : (∑ x : ↥(I ∪ S.image (contractEmb A I)), hcoeff x • A.vec x.1) =
          ∑ x ∈ I ∪ S.image (contractEmb A I), f x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach (I ∪ S.image (contractEmb A I)) f]
        refine Finset.sum_congr rfl fun x _ => by simp only [f, x.2, ↓reduceDIte]
      rw [hl, Finset.sum_union hdisj]
      have h1 : ∑ x ∈ I, f x = - (∑ i : I, c i • A.vec i.1) := by
        rw [← Finset.sum_attach I f, ← Finset.sum_neg_distrib, Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [f, hcoeff, i.2]
      have h2 : ∑ x ∈ S.image (contractEmb A I), f x = ∑ j : S, g j • A.vec (contractEmb A I j.1) := by
        rw [Finset.sum_image (fun a _ b _ h => (contractEmb A I).injective h),
          ← Finset.sum_attach S, Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnotI : contractEmb A I j.1 ∉ I := contractEmb_notMem A I j.1
        have hex : ∃ j' : S, contractEmb A I j'.1 = contractEmb A I j.1 := ⟨j, rfl⟩
        have hch : hex.choose = j := Subtype.ext ((contractEmb A I).injective hex.choose_spec)
        simp only [f, hcoeff, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2), hnotI, hex, hch,
          ↓reduceDIte]
      rw [h1, h2]
      have hc' : (∑ i : I, c i • A.vec i.1) = ∑ j : S, g j • A.vec (contractEmb A I j.1) := by
        simpa [Finsupp.sum_fintype] using hc
      rw [hc', neg_add_cancel]
    have hall0 := (Fintype.linearIndependent_iff.mp hIS) hcoeff hsum0
    intro j
    have hj0 := hall0 ⟨contractEmb A I j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2)⟩
    have hnotI : contractEmb A I j.1 ∉ I := contractEmb_notMem A I j.1
    have hex : ∃ j' : S, contractEmb A I j'.1 = contractEmb A I j.1 := ⟨j, rfl⟩
    have hch : hex.choose = j := Subtype.ext ((contractEmb A I).injective hex.choose_spec)
    simpa [hcoeff, hnotI, hex, hch] using hj0

/-- Every independent face `T` of `A` containing `I` is `I ∪ S.image (contractEmb A I)`
for a unique face `S` of `A.contract I`. -/
lemma exists_face_contract_of_contains (A : WeightedList K L) {I T : Finset (Fin A.len)}
    (hIT : I ⊆ T) (hT : IsFace A T) :
    ∃ S : Finset (Fin (A.contract I).len),
      T = I ∪ S.image (contractEmb A I) ∧ IsFace (A.contract I) S := by
  classical
  have hI : IsFace A I := hT.subset hIT
  have hsub : T \ I ⊆ contractSurvSet A I := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxnotI⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxspan
    -- Contradicts linear independence of T!
    have hspan_eq : faceSpan A I = Submodule.span K (Set.range (fun i : I => A.vec i.1)) := by
      unfold faceSpan; congr 1; ext v; simp
    have hxspan' : A.vec x ∈ Submodule.span K (Set.range (fun i : I => A.vec i.1)) :=
      hspan_eq ▸ hxspan
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxspan'
    rcases hxspan' with ⟨c, hc⟩
    let g : T → K := fun y =>
      if hyI : y.1 ∈ I then c ⟨y.1, hyI⟩
      else if y.1 = x then -1 else 0
    have hsum : ∑ y : T, g y • A.vec y.1 = 0 := by
      let f : Fin A.len → L := fun y => if hy : y ∈ T then g ⟨y, hy⟩ • A.vec y else 0
      have hl : (∑ y : T, g y • A.vec y.1) = ∑ y ∈ T, f y := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach T f]
        refine Finset.sum_congr rfl fun y _ => by simp [f, y.2]
      rw [hl, ← Finset.sum_sdiff hIT]
      have h1 : ∑ y ∈ I, f y = A.vec x := by
        rw [← Finset.sum_attach I f]
        have hc' : (∑ i : I, c i • A.vec i.1) = A.vec x := by simpa [Finsupp.sum_fintype] using hc
        rw [← hc', Finset.univ_eq_attach]
        refine Finset.sum_congr rfl fun i _ => by simp [f, g, hIT i.2, i.2]
      have h2 : ∑ y ∈ T \ I, f y = - A.vec x := by
        rw [Finset.sum_eq_single x]
        · simp [f, g, hxT, hxnotI]
        · intro y hy hne
          rcases Finset.mem_sdiff.mp hy with ⟨hyT, hynotI⟩
          simp [f, g, hyT, hynotI, hne]
        · intro hnot; exact absurd (Finset.mem_sdiff.mpr ⟨hxT, hxnotI⟩) hnot
      rw [h1, h2, neg_add_cancel]
    have gx0 := (Fintype.linearIndependent_iff.mp hT) g hsum ⟨x, hxT⟩
    simp [g, hxnotI] at gx0
  let S : Finset (Fin (A.contract I).len) :=
    Finset.univ.filter (fun j => contractEmb A I j ∈ T \ I)
  have hT_eq : T = I ∪ S.image (contractEmb A I) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxT
      by_cases hxI : x ∈ I
      · exact Or.inl hxI
      · right
        have hxs : x ∈ contractSurvSet A I := hsub (Finset.mem_sdiff.mpr ⟨hxT, hxI⟩)
        have hrange : x ∈ Set.range (contractEmb A I) := by
          have h1 : x ∈ Set.range ((contractSurvSet A I).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hxs
          exact h1
        rcases hrange with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_sdiff.mpr ⟨hxT, hxI⟩, rfl⟩
    · rintro (hxI | ⟨j, hj, rfl⟩)
      · exact hIT hxI
      · exact (Finset.mem_sdiff.mp hj).1
  refine ⟨S, hT_eq, (isFace_contract_iff A hI S).mpr (hT_eq ▸ hT)⟩

/-- **Unified Fixed-Face System (`FixedFaceSystem A I d k`)**:
Indexed directly by faces `S` of `A.contract I` (so `S` has size `j`, cochain degree `j`),
with face term `faceTerm A d k (I ∪ S.image (contractEmb A I))`!
Handles BOTH standard contraction (via `shiftSign |I|`) AND the fixed-power variant `Y_{d,k}`! -/
noncomputable def fixedFaceSystem (A : WeightedList K L) (I : Finset (Fin A.len)) (d k : ℕ) :
    FaceSystem K (A.contract I).len where
  valid := IsFace (A.contract I)
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => faceTerm A d k (I ∪ S.image (contractEmb A I))
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => faceTermRes A d k (Finset.union_subset_union_right (Finset.image_subset_image hST))
  res_id := fun _ x => faceTermRes_id A d k _ x
  res_comp := fun _ _ x => faceTermRes_comp A d k _ _ x

noncomputable def fixedFaceComplex (A : WeightedList K L) (I : Finset (Fin A.len)) (d k : ℕ) :
    CochainComplex K :=
  (fixedFaceSystem A I d k).toCochainComplex

end ContractDef

/-! ## Section 3: The $W_I$-Adic Filtration and Contraction Theorem (eq. 3.4 & 3.5) -/

section ContractionSetup

variable {K : Type uK} [Field K] {L : Type u} [AddCommGroup L] [Module K L]

/-- Ideal `J_I = (W_I)` inside `SymmetricAlgebra K L`. -/
def spanIdeal (A : WeightedList K L) (I : Finset (Fin A.len)) :
    Ideal (SymmetricAlgebra K L) :=
  Ideal.span (SymmetricAlgebra.ι K L '' (faceSpan A I : Set L))

/-- Degree-`t` polynomial quotient on `W_I`: `(Sym(W_I) / (u_i^{b_i} : i ∈ I))_t`. -/
def fixedPolyIdeal (A : WeightedList K L) (I : Finset (Fin A.len)) :
    Ideal (SymmetricAlgebra K (faceSpan A I)) :=
  Ideal.span { x : SymmetricAlgebra K (faceSpan A I) |
    ∃ (i : Fin A.len) (hi : i ∈ I),
      x = (SymmetricAlgebra.ι K (faceSpan A I)
        ⟨A.vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩) ^ (A.wt i) }

abbrev fixedPolyQuot (A : WeightedList K L) (I : Finset (Fin A.len)) :=
  SymmetricAlgebra K (faceSpan A I) ⧸ fixedPolyIdeal A I

def fixedPolyDeg (A : WeightedList K L) (I : Finset (Fin A.len)) (t : ℕ) :
    Submodule K (fixedPolyQuot A I) :=
  Submodule.map (Ideal.Quotient.mkₐ K (fixedPolyIdeal A I)).toLinearMap
    (symPow K (faceSpan A I) t)

/-- The `t`-th $W_I$-adic filtration piece of `(R_T)_d` directly inside `facePolyQuot A T`. -/
def filtPolySub (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (T : Finset (Fin A.len)) : Submodule K (facePolyQuot A T) :=
  Submodule.map (Ideal.Quotient.mkₐ K (faceIdeal A T)).toLinearMap
    (((spanIdeal A I ^ t : Ideal (SymmetricAlgebra K L)).restrictScalars K) ⊓ symPow K L d)

lemma filtPolySub_anti (A : WeightedList K L) (I : Finset (Fin A.len)) (d : ℕ)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (T : Finset (Fin A.len)) :
    filtPolySub A I d t₂ T ≤ filtPolySub A I d t₁ T := by
  refine Submodule.map_mono (inf_le_inf_right _ ?_)
  exact Ideal.pow_le_pow_right h

lemma filtPolySub_zero (A : WeightedList K L) (I : Finset (Fin A.len)) (d : ℕ)
    (T : Finset (Fin A.len)) :
    filtPolySub A I d 0 T = facePolyDeg A d T := by
  apply le_antisymm
  · exact Submodule.map_mono inf_le_right
  · rintro q ⟨x, hx, rfl⟩
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top

lemma filtPolySub_res (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    {T₁ T₂ : Finset (Fin A.len)} (hT : T₁ ⊆ T₂) {r : facePolyQuot A T₁}
    (hr : r ∈ filtPolySub A I d t T₁) :
    facePolyQuotRes A hT r ∈ filtPolySub A I d t T₂ := by
  rcases hr with ⟨x, hx, hxr⟩
  refine ⟨x, hx, ?_⟩
  change Ideal.Quotient.mk (faceIdeal A T₁) x = r at hxr
  change Ideal.Quotient.mk (faceIdeal A T₂) x = facePolyQuotRes A hT r
  rw [← hxr]
  exact (facePolyQuotRes_mk A hT x).symm

/-- Image of `faceSpan A (I ∪ S.image (contractEmb A I))` under `mkQ (faceSpan A I)` is
`faceSpan (A.contract I) S`. -/
lemma map_faceSpan_union_contractEmb (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) :
    (faceSpan A (I ∪ S.image (contractEmb A I))).map (Submodule.mkQ (faceSpan A I)) =
      faceSpan (A.contract I) S := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_union.mp hx with hxI | hxS
    · have h0 : Submodule.mkQ (faceSpan A I) (A.vec x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x, hxI, rfl⟩)
      simp [h0]
    · rcases Finset.mem_image.mp hxS with ⟨j, hj, rfl⟩
      exact Submodule.subset_span ⟨j, hj, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨A.vec (contractEmb A I j),
      Submodule.subset_span ⟨contractEmb A I j,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩, rfl⟩

/-- Canonical Third Isomorphism equivalence `L ⧸ W_{I ∪ S} ≃ₗ[K] (L ⧸ W_I) ⧸ W'_S`. -/
noncomputable def contractQuotEquiv (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) :
    (L ⧸ faceSpan A (I ∪ S.image (contractEmb A I))) ≃ₗ[K]
      ((L ⧸ faceSpan A I) ⧸ faceSpan (A.contract I) S) :=
  (Submodule.quotientQuotientEquivQuotient (faceSpan A I)
      (faceSpan A (I ∪ S.image (contractEmb A I)))
      (faceSpan_mono A Finset.subset_union_left)).symm.trans
    (Submodule.quotEquivOfEq _ _ (map_faceSpan_union_contractEmb A I S))

lemma contractQuotEquiv_mk (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (v : L) :
    contractQuotEquiv A I S (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (Submodule.Quotient.mk v) := by
  rfl

/-- Canonical exterior isomorphism `⋀^k (L ⧸ W_{I ∪ S}) ≃ₗ[K] ⋀^k ((L ⧸ W_I) ⧸ W'_S)`. -/
noncomputable def contractExtEquiv (A : WeightedList K L) (I : Finset (Fin A.len))
    (k : ℕ) (S : Finset (Fin (A.contract I).len)) :
    faceExt A k (I ∪ S.image (contractEmb A I)) ≃ₗ[K] faceExt (A.contract I) k S :=
  LinearEquiv.ofLinearMap
    (exteriorPower.map k (contractQuotEquiv A I S).toLinearMap)
    (exteriorPower.map k (contractQuotEquiv A I S).symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have h : (contractQuotEquiv A I S).toLinearMap ∘ₗ (contractQuotEquiv A I S).symm.toLinearMap =
          LinearMap.id := by ext x; simp
      rw [h, exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp]
      have h : (contractQuotEquiv A I S).symm.toLinearMap ∘ₗ (contractQuotEquiv A I S).toLinearMap =
          LinearMap.id := by ext x; simp
      rw [h, exteriorPower.map_id])

lemma contractExtEquiv_comm (A : WeightedList K L) (I : Finset (Fin A.len)) (k : ℕ)
    {S T : Finset (Fin (A.contract I).len)} (hST : S ⊆ T)
    (x : faceExt A k (I ∪ S.image (contractEmb A I))) :
    faceExtRes (A.contract I) k hST (contractExtEquiv A I k S x) =
      contractExtEquiv A I k T
        (faceExtRes A k (Finset.union_subset_union_right (Finset.image_subset_image hST)) x) := by
  change (exteriorPower.map k (Submodule.factor (faceSpan_mono (A.contract I) hST)) ∘ₗ
      exteriorPower.map k (contractQuotEquiv A I S).toLinearMap) x =
    (exteriorPower.map k (contractQuotEquiv A I T).toLinearMap ∘ₗ
      exteriorPower.map k (Submodule.factor (faceSpan_mono A
        (Finset.union_subset_union_right (Finset.image_subset_image hST))))) x
  rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
  congr 2
  ext v
  rfl

/-- `symMap` of a degree-`t` element of `Sym(W_I)` lies in `(spanIdeal A I)^t`. -/
lemma symMap_subtype_mem_spanIdeal_pow (A : WeightedList K L) (I : Finset (Fin A.len))
    (t : ℕ) {y : SymmetricAlgebra K (faceSpan A I)} (hy : y ∈ symPow K (faceSpan A I) t) :
    symMap K (faceSpan A I) (faceSpan A I).subtype y ∈ (spanIdeal A I) ^ t := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | add x y _ _ _ ihx ihy =>
    rw [map_add]; exact Ideal.add_mem _ ihx ihy
  | mem_mul a ha k b _ ihb =>
    rcases ha with ⟨w, rfl⟩
    rw [map_mul, symMap_ι, pow_succ']
    refine Ideal.mul_mem_mul ?_ ihb
    exact Ideal.subset_span ⟨w.1, w.2, rfl⟩

/-- Changing linear sections of `mkQ W` alters `symMap` on `symPow m` by an element of
`spanIdeal(W) ⊓ symPow m`. -/
lemma symMap_section_sub_mem_spanIdeal_inf_symPow
    (W : Submodule K L) (σ₁ σ₂ : (L ⧸ W) →ₗ[K] L)
    (h₁ : ∀ w, Submodule.mkQ W (σ₁ w) = w)
    (h₂ : ∀ w, Submodule.mkQ W (σ₂ w) = w)
    (m : ℕ) {y : SymmetricAlgebra K (L ⧸ W)} (hy : y ∈ symPow K (L ⧸ W) m) :
    symMap K (L ⧸ W) σ₁ y - symMap K (L ⧸ W) σ₂ y ∈
      (Ideal.span (SymmetricAlgebra.ι K L '' (W : Set L))).restrictScalars K ⊓ symPow K L m := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, sub_self]
    exact Submodule.zero_mem _
  | add x y _ _ _ ihx ihy =>
    rw [map_add, map_add]
    have hsplit : (symMap K (L ⧸ W) σ₁ x + symMap K (L ⧸ W) σ₁ y) -
        (symMap K (L ⧸ W) σ₂ x + symMap K (L ⧸ W) σ₂ y) =
        (symMap K (L ⧸ W) σ₁ x - symMap K (L ⧸ W) σ₂ x) +
        (symMap K (L ⧸ W) σ₁ y - symMap K (L ⧸ W) σ₂ y) := by ring
    rw [hsplit]
    exact Submodule.add_mem _ ihx ihy
  | mem_mul a ha k b hb ihb =>
    rcases ha with ⟨q, rfl⟩
    rw [map_mul, map_mul, symMap_ι, symMap_ι]
    have hsplit : SymmetricAlgebra.ι K L (σ₁ q) * symMap K (L ⧸ W) σ₁ b -
        SymmetricAlgebra.ι K L (σ₂ q) * symMap K (L ⧸ W) σ₂ b =
        SymmetricAlgebra.ι K L (σ₁ q - σ₂ q) * symMap K (L ⧸ W) σ₁ b +
        SymmetricAlgebra.ι K L (σ₂ q) * (symMap K (L ⧸ W) σ₁ b - symMap K (L ⧸ W) σ₂ b) := by
      rw [map_sub]; ring
    rw [hsplit]
    refine Submodule.add_mem _ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · have hmemW : σ₁ q - σ₂ q ∈ W := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.mkQ W (σ₁ q - σ₂ q) = 0
        rw [map_sub, h₁ q, h₂ q, sub_self]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨σ₁ q - σ₂ q, hmemW, rfl⟩)
    · have h := mul_mem_symPow K L (ι_mem_symPow_one K L (σ₁ q - σ₂ q))
        (symMap_mem_symPow K (L ⧸ W) σ₁ hb)
      rwa [Nat.add_comm] at h
    · exact Ideal.mul_mem_left _ _ ihb.1
    · have h := mul_mem_symPow K L (ι_mem_symPow_one K L (σ₂ q)) ihb.2
      rwa [Nat.add_comm] at h

/-- Sum of exponents on the `Sum.inl` block of a monomial on `α ⊕ β`. -/
def inlDeg {α β : Type*} [Fintype α] (m : (α ⊕ β) →₀ ℕ) : ℕ :=
  ∑ i : α, m (Sum.inl i)

lemma inlDeg_add {α β : Type*} [Fintype α] (m₁ m₂ : (α ⊕ β) →₀ ℕ) :
    inlDeg (m₁ + m₂) = inlDeg m₁ + inlDeg m₂ := by
  simp [inlDeg, Finset.sum_add_distrib]

lemma inlDeg_le_sum {α β : Type*} [Fintype α] (m : (α ⊕ β) →₀ ℕ) :
    inlDeg m ≤ m.sum (fun _ k => k) := by
  classical
  have hsub : Finset.univ.image (Sum.inl : α → α ⊕ β) ⊆ m.support ∪ Finset.univ.image Sum.inl :=
    Finset.subset_union_right
  have h1 : inlDeg m = ∑ z ∈ Finset.univ.image (Sum.inl : α → α ⊕ β), m z := by
    rw [Finset.sum_image (fun a _ b _ h => Sum.inl.inj h)]
    rfl
  have h2 : m.sum (fun _ k => k) = ∑ z ∈ m.support ∪ Finset.univ.image (Sum.inl : α → α ⊕ β), m z := by
    rw [Finsupp.sum]
    refine Finset.sum_subset Finset.subset_union_left fun z _ hz => ?_
    exact Finsupp.notMem_support_iff.mp hz
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset hsub

/-- Characterization of powers of the monomial ideal `(X (Sum.inl i) : i : α)` in `MvPolynomial (α ⊕ β) K`. -/
lemma mem_ideal_span_inl_pow_iff {α β : Type*} [Fintype α]
    (t : ℕ) (f : MvPolynomial (α ⊕ β) K) :
    f ∈ (Ideal.span (Set.range (fun i : α => (MvPolynomial.X (Sum.inl i) : MvPolynomial (α ⊕ β) K)))) ^ t ↔
      ∀ m, f.coeff m ≠ 0 → t ≤ inlDeg m := by
  classical
  set J : Ideal (MvPolynomial (α ⊕ β) K) :=
    Ideal.span (Set.range (fun i : α => (MvPolynomial.X (Sum.inl i) : MvPolynomial (α ⊕ β) K)))
  have hJ1 : ∀ g ∈ J, ∀ m, g.coeff m ≠ 0 → 1 ≤ inlDeg m := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩ m hm
      rw [MvPolynomial.coeff_X] at hm
      split_ifs at hm with h
      · have hpos : 1 ≤ m (Sum.inl i) := by rw [← h]; simp
        have hle : m (Sum.inl i) ≤ ∑ a : α, m (Sum.inl a) :=
          Finset.single_le_sum (f := fun a => m (Sum.inl a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change 1 ≤ ∑ a : α, m (Sum.inl a)
        omega
      · exact absurd rfl hm
    · intro m hm; simp at hm
    · intro x y _ _ ihx ihy m hm
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
      by_cases hx0 : x.coeff m = 0
      · rw [hx0, zero_add] at hm; exact ihy m hm
      · exact ihx m hx0
    · intro c x _ ihx m hm
      change (c * x).coeff m ≠ 0 at hm
      rw [MvPolynomial.coeff_mul] at hm
      obtain ⟨⟨m₁, m₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have h12 : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
      have hx2 : x.coeff m₂ ≠ 0 := right_ne_zero_of_mul hterm
      have hge := ihx m₂ hx2
      rw [← h12, inlDeg_add]
      omega
  constructor
  · intro hf
    induction t generalizing f with
    | zero => intro m _; exact Nat.zero_le _
    | succ k ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro g hg h hh m hm
        rw [MvPolynomial.coeff_mul] at hm
        obtain ⟨⟨m₁, m₂⟩, hmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        have h12 : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
        have hg1 : g.coeff m₁ ≠ 0 := left_ne_zero_of_mul hterm
        have hh2 : h.coeff m₂ ≠ 0 := right_ne_zero_of_mul hterm
        have hle1 := ih g hg m₁ hg1
        have hle2 := hJ1 h hh m₂ hh2
        rw [← h12, inlDeg_add]
        omega
      · intro x y ihx ihy m hm
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hm
        by_cases hx0 : x.coeff m = 0
        · rw [hx0, zero_add] at hm; exact ihy m hm
        · exact ihx m hx0
  · intro hf
    rw [MvPolynomial.as_sum f]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : t ≤ inlDeg m := hf m (MvPolynomial.mem_support_iff.mp hm)
    let mL : (α ⊕ β) →₀ ℕ := ∑ i : α, Finsupp.single (Sum.inl i) (m (Sum.inl i))
    let mR : (α ⊕ β) →₀ ℕ := m.filter (fun z => match z with | Sum.inl _ => false | Sum.inr _ => true)
    have hm_eq : m = mL + mR := by
      ext z; cases z with
      | inl i =>
        have hR0 : mR (Sum.inl i) = 0 := by simp [mR]
        have hL : mL (Sum.inl i) = m (Sum.inl i) := by
          simp only [mL, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; exact Finsupp.single_eq_of_ne (fun h => hji (Sum.inl.inj h.symm))
          · intro h; exact absurd (Finset.mem_univ i) h
        simp [hL, hR0]
      | inr b =>
        have hR : mR (Sum.inr b) = m (Sum.inr b) := by simp [mR]
        have hL0 : mL (Sum.inr b) = 0 := by
          simp only [mL, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by simp)
        simp [hL0, hR]
    have hmon_eq : MvPolynomial.monomial m (f.coeff m) =
        (∏ i : α, (MvPolynomial.X (Sum.inl i) : MvPolynomial (α ⊕ β) K) ^ (m (Sum.inl i))) *
        MvPolynomial.monomial mR (f.coeff m) := by
      have hprod : (∏ i : α, (MvPolynomial.X (Sum.inl i) : MvPolynomial (α ⊕ β) K) ^ (m (Sum.inl i))) =
          MvPolynomial.monomial mL 1 := by
        simp only [MvPolynomial.X_pow_eq_monomial, mL]
        induction (Finset.univ : Finset α) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hprod, MvPolynomial.monomial_mul_monomial, one_mul, ← hm_eq]
    rw [hmon_eq]
    refine Ideal.mul_mem_right _ _ ?_
    have hpow_prod : ∀ s : Finset α,
        (∏ i ∈ s, (MvPolynomial.X (Sum.inl i) : MvPolynomial (α ⊕ β) K) ^ (m (Sum.inl i))) ∈
          J ^ (∑ i ∈ s, m (Sum.inl i)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Ideal.one_eq_top, Submodule.mem_top]
      | cons a s' ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, pow_add]
        refine Ideal.mul_mem_mul ?_ ih
        have hgen : (MvPolynomial.X (Sum.inl a) : MvPolynomial (α ⊕ β) K) ∈ J :=
          Ideal.subset_span ⟨a, rfl⟩
        exact Ideal.pow_mem_pow hgen _
    exact Ideal.pow_le_pow_right hdeg (hpow_prod Finset.univ)

/-! ### Adapted Basis and Monomial Ideal Identifications for a Contracted Face -/

/-- Basis of `faceSpan A I` given by `A.vec i` (`i ∈ I`) when `IsFace A I`. -/
noncomputable def faceSpanBasis (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) : Basis I K (faceSpan A I) :=
  let v : I → faceSpan A I := fun i => ⟨A.vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
  have hv_li : LinearIndependent K v := by
    have hcomp : (faceSpan A I).subtype ∘ v = fun i : I => A.vec i.1 := rfl
    exact LinearIndependent.of_comp (faceSpan A I).subtype (hcomp.symm ▸ hI)
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro w _
    rcases w with ⟨x, hx⟩
    refine Submodule.span_induction
      (p := fun x (hx : x ∈ faceSpan A I) =>
        (⟨x, hx⟩ : faceSpan A I) ∈ Submodule.span K (Set.range v)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ iha ihb; exact Submodule.add_mem _ iha ihb
    · intro c a _ iha; exact Submodule.smul_mem _ c iha
  Basis.mk hv_li hv_span

lemma faceSpanBasis_apply (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) (i : I) :
    (faceSpanBasis A I hI i : L) = A.vec i.1 := by
  simp [faceSpanBasis]

/-- Global fixed complement of `faceSpan A I` in `L`. -/
noncomputable def globalCompl (A : WeightedList K L) (I : Finset (Fin A.len)) : Submodule K L :=
  Classical.choose (Submodule.exists_isCompl (faceSpan A I))

lemma globalCompl_isCompl (A : WeightedList K L) (I : Finset (Fin A.len)) :
    IsCompl (faceSpan A I) (globalCompl A I) :=
  Classical.choose_spec (Submodule.exists_isCompl (faceSpan A I))

/-- Global fixed linear section `(L ⧸ faceSpan A I) →ₗ[K] L` of `Submodule.mkQ (faceSpan A I)`. -/
noncomputable def globalSection (A : WeightedList K L) (I : Finset (Fin A.len)) :
    (L ⧸ faceSpan A I) →ₗ[K] L :=
  (globalCompl A I).subtype ∘ₗ
    (Submodule.quotientEquivOfIsCompl (faceSpan A I) (globalCompl A I)
      (globalCompl_isCompl A I)).toLinearMap

lemma globalSection_sec (A : WeightedList K L) (I : Finset (Fin A.len)) (w : L ⧸ faceSpan A I) :
    Submodule.mkQ (faceSpan A I) (globalSection A I w) = w := by
  let eQ := (Submodule.quotientEquivOfIsCompl (faceSpan A I) (globalCompl A I)
    (globalCompl_isCompl A I)).symm
  change Submodule.mkQ (faceSpan A I) (eQ.symm w : L) = w
  have h1 : Submodule.mkQ (faceSpan A I) (eQ.symm w : L) = eQ (eQ.symm w) := by
    apply eQ.symm.injective
    simp [eQ, Submodule.quotientEquivOfIsCompl]
  rw [h1, LinearEquiv.apply_symm_apply]

/-- Complement of `faceSpan (A.contract I) S` inside `L ⧸ faceSpan A I`. -/
noncomputable def contractQuotCompl (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) : Submodule K (L ⧸ faceSpan A I) :=
  Classical.choose (Submodule.exists_isCompl (faceSpan (A.contract I) S))

lemma contractQuotCompl_isCompl (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) :
    IsCompl (faceSpan (A.contract I) S) (contractQuotCompl A I S) :=
  Classical.choose_spec (Submodule.exists_isCompl (faceSpan (A.contract I) S))

end ContractionSetup

section ContractionTheorem

variable {K : Type uK} [Field K] {L : Type u} [AddCommGroup L] [Module K L] [Module.Finite K L]

/-- Adapted basis of `L ⧸ faceSpan A I` extending `{(A.contract I).vec j : j ∈ S}`. -/
noncomputable def contractQuotBasis (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    Basis (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S))) K (L ⧸ faceSpan A I) :=
  ((faceSpanBasis (A.contract I) S hS).prod
      (Module.finBasis K (contractQuotCompl A I S))).map
    (Submodule.prodEquivOfIsCompl (faceSpan (A.contract I) S)
      (contractQuotCompl A I S) (contractQuotCompl_isCompl A I S))

lemma contractQuotBasis_inl (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) (j : S) :
    contractQuotBasis A I S hS (Sum.inl j) = (A.contract I).vec j.1 := by
  simp only [contractQuotBasis, Basis.map_apply, Basis.prod_apply, Sum.elim_inl,
    Function.comp_apply, LinearMap.inl_apply]
  change ((faceSpanBasis (A.contract I) S hS j : L ⧸ faceSpan A I) +
      (0 : contractQuotCompl A I S)) = (A.contract I).vec j.1
  simp [faceSpanBasis_apply]

/-- `S`-adapted linear section `(L ⧸ faceSpan A I) →ₗ[K] L` sending `(A.contract I).vec j ↦ A.vec (emb j)`. -/
noncomputable def adaptedSection (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    (L ⧸ faceSpan A I) →ₗ[K] L :=
  (contractQuotBasis A I S hS).constr K
    (Sum.elim (fun j : S => A.vec (contractEmb A I j.1))
      (fun r => globalSection A I (contractQuotBasis A I S hS (Sum.inr r))))

lemma adaptedSection_sec (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S)
    (w : L ⧸ faceSpan A I) :
    Submodule.mkQ (faceSpan A I) (adaptedSection A I S hS w) = w := by
  have hcomp : Submodule.mkQ (faceSpan A I) ∘ₗ adaptedSection A I S hS = LinearMap.id := by
    apply (contractQuotBasis A I S hS).ext
    intro z; cases z with
    | inl j =>
      change Submodule.mkQ (faceSpan A I) (adaptedSection A I S hS (contractQuotBasis A I S hS (Sum.inl j))) =
        contractQuotBasis A I S hS (Sum.inl j)
      rw [adaptedSection, Basis.constr_basis]
      exact (contractQuotBasis_inl A I S hS j).symm
    | inr r =>
      change Submodule.mkQ (faceSpan A I) (adaptedSection A I S hS (contractQuotBasis A I S hS (Sum.inr r))) =
        contractQuotBasis A I S hS (Sum.inr r)
      rw [adaptedSection, Basis.constr_basis]
      exact globalSection_sec A I _
  exact LinearMap.congr_fun hcomp w

lemma adaptedSection_vec (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) (j : S) :
    adaptedSection A I S hS ((A.contract I).vec j.1) = A.vec (contractEmb A I j.1) := by
  rw [← contractQuotBasis_inl A I S hS j]
  simp [adaptedSection]

/-- Direct-sum splitting `(faceSpan A I × (L ⧸ faceSpan A I)) ≃ₗ[K] L` induced by `adaptedSection`. -/
noncomputable def adaptedSplitEquiv (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    (faceSpan A I × (L ⧸ faceSpan A I)) ≃ₗ[K] L where
  toFun := fun p => (p.1 : L) + adaptedSection A I S hS p.2
  invFun := fun x =>
    (⟨x - adaptedSection A I S hS (Submodule.mkQ (faceSpan A I) x), by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ (faceSpan A I) (x - adaptedSection A I S hS (Submodule.mkQ (faceSpan A I) x)) = 0
      rw [map_sub, adaptedSection_sec, sub_self]⟩,
     Submodule.mkQ (faceSpan A I) x)
  left_inv := fun ⟨w, q⟩ => by
    have hmk : Submodule.mkQ (faceSpan A I) ((w : L) + adaptedSection A I S hS q) = q := by
      rw [map_add, adaptedSection_sec]
      have hw0 : Submodule.mkQ (faceSpan A I) (w : L) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr w.2
      rw [hw0, zero_add]
    ext
    · change ((w : L) + adaptedSection A I S hS q) -
        adaptedSection A I S hS (Submodule.mkQ (faceSpan A I) ((w : L) + adaptedSection A I S hS q)) = w
      rw [hmk, add_sub_cancel_right]
    · exact hmk
  right_inv := fun x => by
    change (x - adaptedSection A I S hS (Submodule.mkQ (faceSpan A I) x)) +
      adaptedSection A I S hS (Submodule.mkQ (faceSpan A I) x) = x
    exact sub_add_cancel _ _
  map_add' := fun p₁ p₂ => by
    change ((p₁.1 : L) + (p₂.1 : L)) + adaptedSection A I S hS (p₁.2 + p₂.2) =
      ((p₁.1 : L) + adaptedSection A I S hS p₁.2) + ((p₂.1 : L) + adaptedSection A I S hS p₂.2)
    rw [map_add]; abel
  map_smul' := fun c p => by
    change c • (p.1 : L) + adaptedSection A I S hS (c • p.2) =
      c • ((p.1 : L) + adaptedSection A I S hS p.2)
    rw [map_smul, smul_add]

/-- Full adapted basis of `L` for a face `S` of `A.contract I`. -/
noncomputable def adaptedBasis (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    Basis (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K L :=
  ((faceSpanBasis A I hI).prod (contractQuotBasis A I S hS)).map (adaptedSplitEquiv A I S hS)

lemma adaptedBasis_inl (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) (i : I) :
    adaptedBasis A I hI S hS (Sum.inl i) = A.vec i.1 := by
  simp only [adaptedBasis, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, adaptedSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    faceSpanBasis_apply, map_zero, add_zero]

lemma adaptedBasis_inr (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S)
    (z : S ⊕ Fin (Module.finrank K (contractQuotCompl A I S))) :
    adaptedBasis A I hI S hS (Sum.inr z) = adaptedSection A I S hS (contractQuotBasis A I S hS z) := by
  simp only [adaptedBasis, Basis.map_apply, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
    LinearMap.inr_apply, adaptedSplitEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_zero, zero_add]

lemma adaptedBasis_inr_inl (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) (j : S) :
    adaptedBasis A I hI S hS (Sum.inr (Sum.inl j)) = A.vec (contractEmb A I j.1) := by
  rw [adaptedBasis_inr, contractQuotBasis_inl, adaptedSection_vec]

lemma equivMvPolynomial_adaptedBasis_subtype (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S)
    (y : SymmetricAlgebra K (faceSpan A I)) :
    SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
        (symMap K (faceSpan A I) (faceSpan A I).subtype y) =
      MvPolynomial.rename Sum.inl
        (SymmetricAlgebra.equivMvPolynomial (faceSpanBasis A I hI) y) := by
  have hcomp :
      (SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)).toAlgHom.comp
        (symMap K (faceSpan A I) (faceSpan A I).subtype) =
      (MvPolynomial.rename Sum.inl).comp
        (SymmetricAlgebra.equivMvPolynomial (faceSpanBasis A I hI)).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply (faceSpanBasis A I hI).ext
    intro i
    change SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
        (symMap K (faceSpan A I) (faceSpan A I).subtype
          (SymmetricAlgebra.ι K (faceSpan A I) (faceSpanBasis A I hI i))) =
      MvPolynomial.rename Sum.inl
        (SymmetricAlgebra.equivMvPolynomial (faceSpanBasis A I hI)
          (SymmetricAlgebra.ι K (faceSpan A I) (faceSpanBasis A I hI i)))
    rw [symMap_ι]
    have hsub : (faceSpan A I).subtype (faceSpanBasis A I hI i) =
        adaptedBasis A I hI S hS (Sum.inl i) := by
      rw [Submodule.coe_subtype, faceSpanBasis_apply, adaptedBasis_inl]
    rw [hsub, SymmetricAlgebra.equivMvPolynomial_ι_apply,
      SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.rename_X]
  exact AlgHom.congr_fun hcomp y

lemma equivMvPolynomial_adaptedBasis_adaptedSection (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S)
    (z : SymmetricAlgebra K (L ⧸ faceSpan A I)) :
    SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
        (symMap K (L ⧸ faceSpan A I) (adaptedSection A I S hS) z) =
      MvPolynomial.rename Sum.inr
        (SymmetricAlgebra.equivMvPolynomial (contractQuotBasis A I S hS) z) := by
  have hcomp :
      (SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)).toAlgHom.comp
        (symMap K (L ⧸ faceSpan A I) (adaptedSection A I S hS)) =
      (MvPolynomial.rename Sum.inr).comp
        (SymmetricAlgebra.equivMvPolynomial (contractQuotBasis A I S hS)).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply (contractQuotBasis A I S hS).ext
    intro q
    change SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
        (symMap K (L ⧸ faceSpan A I) (adaptedSection A I S hS)
          (SymmetricAlgebra.ι K (L ⧸ faceSpan A I) (contractQuotBasis A I S hS q))) =
      MvPolynomial.rename Sum.inr
        (SymmetricAlgebra.equivMvPolynomial (contractQuotBasis A I S hS)
          (SymmetricAlgebra.ι K (L ⧸ faceSpan A I) (contractQuotBasis A I S hS q)))
    rw [symMap_ι, ← adaptedBasis_inr A I hI S hS q,
      SymmetricAlgebra.equivMvPolynomial_ι_apply,
      SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.rename_X]
  exact AlgHom.congr_fun hcomp z

def boundI (A : WeightedList K L) (I : Finset (Fin A.len)) : I → Option ℕ :=
  fun i => some (A.wt i.1)

noncomputable def boundQ (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) :
    (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S))) → Option ℕ :=
  Sum.elim (fun j => some (A.wt (contractEmb A I j.1))) (fun _ => none)

noncomputable def boundT (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) :
    (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) → Option ℕ :=
  Sum.elim (boundI A I) (boundQ A I S)

omit [Module.Finite K L] in
lemma map_fixedPolyIdeal_eq_truncIdeal (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial (faceSpanBasis A I hI)).toRingHom
        (fixedPolyIdeal A I) =
      truncIdeal K (boundI A I) := by
  unfold fixedPolyIdeal truncIdeal
  rw [Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, boundI]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨⟨i, hi⟩, A.wt i, rfl, ?_⟩
    rw [map_pow]
    have hvec : (⟨A.vec i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ : faceSpan A I) =
        faceSpanBasis A I hI ⟨i, hi⟩ := Subtype.ext (faceSpanBasis_apply A I hI ⟨i, hi⟩).symm
    rw [hvec]
    exact congrArg (· ^ A.wt i) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
  · rintro ⟨i, b, hb, rfl⟩
    injection hb with hbi; subst hbi
    refine ⟨(SymmetricAlgebra.ι K (faceSpan A I)
      ⟨A.vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩) ^ A.wt i.1, ⟨i.1, i.2, rfl⟩, ?_⟩
    rw [map_pow]
    have hvec : (⟨A.vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩ : faceSpan A I) =
        faceSpanBasis A I hI i := Subtype.ext (faceSpanBasis_apply A I hI i).symm
    rw [hvec]
    exact congrArg (· ^ A.wt i.1) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)

lemma map_faceIdeal_contract_eq_truncIdeal (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial (contractQuotBasis A I S hS)).toRingHom
        (faceIdeal (A.contract I) S) =
      truncIdeal K (boundQ A I S) := by
  unfold faceIdeal truncIdeal
  rw [Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, boundQ]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨Sum.inl ⟨j, hj⟩, A.wt (contractEmb A I j), rfl, ?_⟩
    rw [map_pow, ← contractQuotBasis_inl A I S hS ⟨j, hj⟩]
    exact congrArg (· ^ A.wt (contractEmb A I j)) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
  · rintro ⟨z, b, hb, rfl⟩
    cases z with
    | inl j =>
      simp only [Sum.elim_inl, Option.some.injEq] at hb; subst hb
      refine ⟨(SymmetricAlgebra.ι K (L ⧸ faceSpan A I) ((A.contract I).vec j.1)) ^
        (A.contract I).wt j.1, ⟨j.1, j.2, rfl⟩, ?_⟩
      rw [map_pow, ← contractQuotBasis_inl A I S hS j]
      exact congrArg (· ^ (A.contract I).wt j.1) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
    | inr r => simp at hb

lemma map_faceIdeal_union_eq_truncIdeal (A : WeightedList K L) (I : Finset (Fin A.len))
    (hI : IsFace A I) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)).toRingHom
        (faceIdeal A (I ∪ S.image (contractEmb A I))) =
      truncIdeal K (boundT A I S) := by
  unfold faceIdeal truncIdeal
  rw [Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, boundT]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rcases Finset.mem_union.mp hx with hxI | hxS
    · refine ⟨Sum.inl ⟨x, hxI⟩, A.wt x, rfl, ?_⟩
      rw [map_pow, ← adaptedBasis_inl A I hI S hS ⟨x, hxI⟩]
      exact congrArg (· ^ A.wt x) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
    · rcases Finset.mem_image.mp hxS with ⟨j, hj, rfl⟩
      refine ⟨Sum.inr (Sum.inl ⟨j, hj⟩), A.wt (contractEmb A I j), rfl, ?_⟩
      rw [map_pow, ← adaptedBasis_inr_inl A I hI S hS ⟨j, hj⟩]
      exact congrArg (· ^ A.wt (contractEmb A I j)) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
  · rintro ⟨z, b, hb, rfl⟩
    cases z with
    | inl i =>
      simp only [Sum.elim_inl, boundI, Option.some.injEq] at hb; subst hb
      refine ⟨(SymmetricAlgebra.ι K L (A.vec i.1)) ^ A.wt i.1,
        ⟨i.1, Finset.mem_union_left _ i.2, rfl⟩, ?_⟩
      rw [map_pow, ← adaptedBasis_inl A I hI S hS i]
      exact congrArg (· ^ A.wt i.1) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
    | inr q =>
      cases q with
      | inl j =>
        simp only [Sum.elim_inr, boundQ, Sum.elim_inl, Option.some.injEq] at hb; subst hb
        refine ⟨(SymmetricAlgebra.ι K L (A.vec (contractEmb A I j.1))) ^ A.wt (contractEmb A I j.1),
          ⟨contractEmb A I j.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ j.2), rfl⟩, ?_⟩
        rw [map_pow, ← adaptedBasis_inr_inl A I hI S hS j]
        exact congrArg (· ^ A.wt (contractEmb A I j.1)) (SymmetricAlgebra.equivMvPolynomial_ι_apply _ _)
      | inr r => simp [boundQ] at hb

lemma map_spanIdeal_eq_inl (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    Ideal.map (SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)).toRingHom
        (spanIdeal A I) =
      Ideal.span (Set.range (fun i : I =>
        (MvPolynomial.X (Sum.inl i) :
          MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K))) := by
  set φL := SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
  apply le_antisymm
  · rw [spanIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hrepr : (⟨w, hw⟩ : faceSpan A I) =
        ∑ i : I, ((faceSpanBasis A I hI).repr ⟨w, hw⟩ i) • faceSpanBasis A I hI i :=
      ((faceSpanBasis A I hI).sum_repr ⟨w, hw⟩).symm
    have hw_eq : w = ∑ i : I, ((faceSpanBasis A I hI).repr ⟨w, hw⟩ i) • A.vec i.1 := by
      have h1 := congrArg (fun u : faceSpan A I => (u : L)) hrepr
      simpa [faceSpanBasis_apply] using h1
    change φL (SymmetricAlgebra.ι K L w) ∈ _
    rw [hw_eq, map_sum, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_smul, map_smul, ← adaptedBasis_inl A I hI S hS i,
      SymmetricAlgebra.equivMvPolynomial_ι_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span
      (Set.mem_range_self (f := fun i : I =>
        (MvPolynomial.X (Sum.inl i) :
          MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K)) i))
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : SymmetricAlgebra.ι K L (A.vec i.1) ∈ spanIdeal A I :=
      Ideal.subset_span ⟨A.vec i.1, Submodule.subset_span ⟨i.1, i.2, rfl⟩, rfl⟩
    have hImg := Ideal.mem_map_of_mem φL.toRingHom hmem
    rw [← adaptedBasis_inl A I hI S hS i] at hImg
    simpa [φL] using hImg

lemma filtPolySub_top_zero (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (d : ℕ) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    filtPolySub A I d (d + 1) (I ∪ S.image (contractEmb A I)) = ⊥ := by
  rw [eq_bot_iff]
  rintro q ⟨x, ⟨hx_pow, hx_deg⟩, hx_eq⟩
  change Ideal.Quotient.mk (faceIdeal A (I ∪ S.image (contractEmb A I))) x = q at hx_eq
  change q = 0
  rw [← hx_eq]
  set φL := SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
  have hx0 : φL x = 0 := by
    ext m
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_contra hm
    have hpow : φL x ∈ (Ideal.span (Set.range (fun i : I =>
        (MvPolynomial.X (Sum.inl i) :
          MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K)))) ^ (d + 1) := by
      rw [← map_spanIdeal_eq_inl A I hI S hS, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem φL.toRingHom hx_pow
    have hge : d + 1 ≤ inlDeg m := (mem_ideal_span_inl_pow_iff (d + 1) (φL x)).mp hpow m hm
    have hhom := (mem_symPow_iff_equivMvPolynomial K L (adaptedBasis A I hI S hS) d x).mp hx_deg hm
    have hsum : m.sum (fun _ k => k) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hhom
    have hle := inlDeg_le_sum m
    omega
  have hx_zero : x = 0 := φL.injective (by rw [hx0, map_zero])
  simp [hx_zero]

/-! ### Graded Quotients `filtQuot` and Canonical Isomorphism `gradedPolyEquiv` -/

/-- The `t`-th graded quotient of the `W_I`-adic filtration on `(R_T)_d`. -/
abbrev filtQuot (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (T : Finset (Fin A.len)) :=
  ↥(filtPolySub A I d t T) ⧸
    Submodule.comap (filtPolySub A I d t T).subtype (filtPolySub A I d (t + 1) T)

/-- Restriction map on `filtPolySub A I d t`. -/
def filtPolyRes (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    {T₁ T₂ : Finset (Fin A.len)} (hT : T₁ ⊆ T₂) :
    filtPolySub A I d t T₁ →ₗ[K] filtPolySub A I d t T₂ :=
  (facePolyQuotRes A hT).toLinearMap.restrict (fun _ hr => filtPolySub_res A I d t hT hr)

/-- Restriction map on `filtQuot A I d t`. -/
noncomputable def filtQuotRes (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    {T₁ T₂ : Finset (Fin A.len)} (hT : T₁ ⊆ T₂) :
    filtQuot A I d t T₁ →ₗ[K] filtQuot A I d t T₂ :=
  Submodule.mapQ _ _ (filtPolyRes A I d t hT)
    (fun _ hr => filtPolySub_res A I d (t + 1) hT hr)

omit [Module.Finite K L] in
lemma filtQuotRes_mk (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    {T₁ T₂ : Finset (Fin A.len)} (hT : T₁ ⊆ T₂) (x : filtPolySub A I d t T₁) :
    filtQuotRes A I d t hT (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (filtPolyRes A I d t hT x) := rfl

omit [Module.Finite K L] in
private lemma facePolyQuotRes_id_aux (A : WeightedList K L) (T : Finset (Fin A.len))
    (x : facePolyQuot A T) :
    facePolyQuotRes A (Finset.Subset.refl T) x = x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨y, rfl⟩
  exact facePolyQuotRes_mk A _ y

omit [Module.Finite K L] in
private lemma facePolyQuotRes_comp_aux (A : WeightedList K L)
    {T₁ T₂ T₃ : Finset (Fin A.len)} (h₁ : T₁ ⊆ T₂) (h₂ : T₂ ⊆ T₃) (x : facePolyQuot A T₁) :
    facePolyQuotRes A h₂ (facePolyQuotRes A h₁ x) =
      facePolyQuotRes A (Finset.Subset.trans h₁ h₂) x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨y, rfl⟩
  rw [facePolyQuotRes_mk, facePolyQuotRes_mk, facePolyQuotRes_mk]

omit [Module.Finite K L] in
lemma filtQuotRes_id (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (T : Finset (Fin A.len)) (x : filtQuot A I d t T) :
    filtQuotRes A I d t (Finset.Subset.refl T) x = x := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
  change Submodule.Quotient.mk (filtPolyRes A I d t (Finset.Subset.refl T) y) = Submodule.Quotient.mk y
  congr 1
  apply Subtype.ext
  exact facePolyQuotRes_id_aux A T y.1

omit [Module.Finite K L] in
lemma filtQuotRes_comp (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    {T₁ T₂ T₃ : Finset (Fin A.len)} (h₁ : T₁ ⊆ T₂) (h₂ : T₂ ⊆ T₃) (x : filtQuot A I d t T₁) :
    filtQuotRes A I d t h₂ (filtQuotRes A I d t h₁ x) =
      filtQuotRes A I d t (Finset.Subset.trans h₁ h₂) x := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨y, rfl⟩
  change Submodule.Quotient.mk (filtPolyRes A I d t h₂ (filtPolyRes A I d t h₁ y)) =
    Submodule.Quotient.mk (filtPolyRes A I d t (Finset.Subset.trans h₁ h₂) y)
  congr 1
  apply Subtype.ext
  exact facePolyQuotRes_comp_aux A h₁ h₂ y.1

/-- Raw bilinear multiplication `symPow W_I t × symPow (L/W_I) (d - t) → filtQuot A I d t T`
using any linear section `σ` of `mkQ (faceSpan A I)`. -/
def rawGradedMul (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ) (ht : t ≤ d)
    (T : Finset (Fin A.len)) (σ : (L ⧸ faceSpan A I) →ₗ[K] L) :
    symPow K (faceSpan A I) t →ₗ[K] symPow K (L ⧸ faceSpan A I) (d - t) →ₗ[K]
      filtQuot A I d t T :=
  LinearMap.mk₂ K
    (fun a b =>
      Submodule.Quotient.mk
        ⟨Ideal.Quotient.mkₐ K (faceIdeal A T)
            (symMap K (faceSpan A I) (faceSpan A I).subtype a.1 *
              symMap K (L ⧸ faceSpan A I) σ b.1),
          ⟨symMap K (faceSpan A I) (faceSpan A I).subtype a.1 *
            symMap K (L ⧸ faceSpan A I) σ b.1,
           ⟨Ideal.mul_mem_right _ _ (symMap_subtype_mem_spanIdeal_pow A I t a.2),
            by
              have h := mul_mem_symPow K L
                (symMap_mem_symPow K (faceSpan A I) (faceSpan A I).subtype a.2)
                (symMap_mem_symPow K (L ⧸ faceSpan A I) σ b.2)
              rwa [Nat.add_sub_cancel' ht] at h⟩,
           rfl⟩⟩)
    (fun a₁ a₂ b => by
      rw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change Ideal.Quotient.mkₐ K (faceIdeal A T)
          (symMap K (faceSpan A I) (faceSpan A I).subtype (a₁.1 + a₂.1) * _) =
        Ideal.Quotient.mkₐ K (faceIdeal A T) _ + Ideal.Quotient.mkₐ K (faceIdeal A T) _
      rw [map_add, add_mul, map_add])
    (fun c a b => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change Ideal.Quotient.mkₐ K (faceIdeal A T)
          (symMap K (faceSpan A I) (faceSpan A I).subtype (c • a.1) * _) =
        c • Ideal.Quotient.mkₐ K (faceIdeal A T) _
      rw [map_smul, smul_mul_assoc, map_smul])
    (fun a b₁ b₂ => by
      rw [← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change Ideal.Quotient.mkₐ K (faceIdeal A T)
          (_ * symMap K (L ⧸ faceSpan A I) σ (b₁.1 + b₂.1)) =
        Ideal.Quotient.mkₐ K (faceIdeal A T) _ + Ideal.Quotient.mkₐ K (faceIdeal A T) _
      rw [map_add, mul_add, map_add])
    (fun c a b => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1; apply Subtype.ext
      change Ideal.Quotient.mkₐ K (faceIdeal A T)
          (_ * symMap K (L ⧸ faceSpan A I) σ (c • b.1)) =
        c • Ideal.Quotient.mkₐ K (faceIdeal A T) _
      rw [map_smul, mul_smul_comm, map_smul])

omit [Module.Finite K L] in
lemma rawGradedMul_section_indep (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (ht : t ≤ d) (T : Finset (Fin A.len)) (σ₁ σ₂ : (L ⧸ faceSpan A I) →ₗ[K] L)
    (h₁ : ∀ w, Submodule.mkQ (faceSpan A I) (σ₁ w) = w)
    (h₂ : ∀ w, Submodule.mkQ (faceSpan A I) (σ₂ w) = w)
    (a : symPow K (faceSpan A I) t) (b : symPow K (L ⧸ faceSpan A I) (d - t)) :
    rawGradedMul A I d t ht T σ₁ a b = rawGradedMul A I d t ht T σ₂ a b := by
  apply sub_eq_zero.mp
  change Submodule.Quotient.mk _ = (0 : filtQuot A I d t T)
  rw [Submodule.Quotient.mk_eq_zero]
  set x := symMap K (faceSpan A I) (faceSpan A I).subtype a.1 *
    (symMap K (L ⧸ faceSpan A I) σ₁ b.1 - symMap K (L ⧸ faceSpan A I) σ₂ b.1)
  have hdiff := symMap_section_sub_mem_spanIdeal_inf_symPow (faceSpan A I) σ₁ σ₂ h₁ h₂ (d - t) b.2
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_mem_mul (symMap_subtype_mem_spanIdeal_pow A I t a.2) hdiff.1
  · have h := mul_mem_symPow K L
      (symMap_mem_symPow K (faceSpan A I) (faceSpan A I).subtype a.2) hdiff.2
    rwa [Nat.add_sub_cancel' ht] at h
  · change Ideal.Quotient.mk (faceIdeal A T) x =
      Ideal.Quotient.mk (faceIdeal A T) _ - Ideal.Quotient.mk (faceIdeal A T) _
    simp [x, mul_sub, map_sub]

omit [Module.Finite K L] in
lemma rawGradedMul_eq_zero_left (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (ht : t ≤ d) {T : Finset (Fin A.len)} (hIT : I ⊆ T) (σ : (L ⧸ faceSpan A I) →ₗ[K] L)
    (a : symPow K (faceSpan A I) t) (b : symPow K (L ⧸ faceSpan A I) (d - t))
    (ha : Ideal.Quotient.mk (fixedPolyIdeal A I) a.1 = 0) :
    rawGradedMul A I d t ht T σ a b = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem] at ha
  have hmem : symMap K (faceSpan A I) (faceSpan A I).subtype a.1 ∈ faceIdeal A T := by
    have hle : Ideal.map (symMap K (faceSpan A I) (faceSpan A I).subtype).toRingHom
        (fixedPolyIdeal A I) ≤ faceIdeal A T := by
      rw [fixedPolyIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [map_pow]
      change (symMap K (faceSpan A I) (faceSpan A I).subtype
        (SymmetricAlgebra.ι K (faceSpan A I) ⟨A.vec i, _⟩)) ^ A.wt i ∈ faceIdeal A T
      rw [symMap_ι]
      exact Ideal.subset_span ⟨i, hIT hi, rfl⟩
    exact hle (Ideal.mem_map_of_mem _ ha)
  change Submodule.Quotient.mk _ = (0 : filtQuot A I d t T)
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  change (0 : facePolyQuot A T) = Ideal.Quotient.mk (faceIdeal A T) _
  symm
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hmem

lemma rawGradedMul_eq_zero_right (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (ht : t ≤ d) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S)
    (a : symPow K (faceSpan A I) t) (b : symPow K (L ⧸ faceSpan A I) (d - t))
    (hb : Ideal.Quotient.mk (faceIdeal (A.contract I) S) b.1 = 0) :
    rawGradedMul A I d t ht (I ∪ S.image (contractEmb A I)) (globalSection A I) a b = 0 := by
  rw [rawGradedMul_section_indep A I d t ht _ (globalSection A I) (adaptedSection A I S hS)
    (globalSection_sec A I) (adaptedSection_sec A I S hS)]
  rw [Ideal.Quotient.eq_zero_iff_mem] at hb
  have hmem : symMap K (L ⧸ faceSpan A I) (adaptedSection A I S hS) b.1 ∈
      faceIdeal A (I ∪ S.image (contractEmb A I)) := by
    have hle : Ideal.map (symMap K (L ⧸ faceSpan A I) (adaptedSection A I S hS)).toRingHom
        (faceIdeal (A.contract I) S) ≤ faceIdeal A (I ∪ S.image (contractEmb A I)) := by
      rw [faceIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [map_pow]
      change (symMap K (L ⧸ faceSpan A I) (adaptedSection A I S hS)
        (SymmetricAlgebra.ι K (L ⧸ faceSpan A I) ((A.contract I).vec j))) ^ A.wt (contractEmb A I j) ∈ _
      rw [symMap_ι, adaptedSection_vec A I S hS ⟨j, hj⟩]
      exact Ideal.subset_span ⟨contractEmb A I j,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj), rfl⟩
    exact hle (Ideal.mem_map_of_mem _ hb)
  change Submodule.Quotient.mk _ = (0 : filtQuot A I d t (I ∪ S.image (contractEmb A I)))
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  change (0 : facePolyQuot A _) = Ideal.Quotient.mk _ _
  symm
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ _ hmem

/-- Canonical graded multiplication map
`fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S →ₗ[K] filtQuot A I d t (I ∪ S.image emb)`. -/
noncomputable def gradedPolyMap (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (ht : t ≤ d) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S →ₗ[K]
      filtQuot A I d t (I ∪ S.image (contractEmb A I)) := by
  let T := I ∪ S.image (contractEmb A I)
  have hIT : I ⊆ T := Finset.subset_union_left
  let liftI : fixedPolyDeg A I t → symPow K (faceSpan A I) t := fun a =>
    ⟨Classical.choose a.2, (Classical.choose_spec a.2).1⟩
  have hliftI : ∀ a, Ideal.Quotient.mk (fixedPolyIdeal A I) (liftI a).1 = a.1 :=
    fun a => (Classical.choose_spec a.2).2
  let liftQ : facePolyDeg (A.contract I) (d - t) S → symPow K (L ⧸ faceSpan A I) (d - t) := fun b =>
    ⟨Classical.choose b.2, (Classical.choose_spec b.2).1⟩
  have hliftQ : ∀ b, Ideal.Quotient.mk (faceIdeal (A.contract I) S) (liftQ b).1 = b.1 :=
    fun b => (Classical.choose_spec b.2).2
  have hindep : ∀ (a₁ a₂ : symPow K (faceSpan A I) t)
      (b₁ b₂ : symPow K (L ⧸ faceSpan A I) (d - t)),
      Ideal.Quotient.mk (fixedPolyIdeal A I) a₁.1 = Ideal.Quotient.mk (fixedPolyIdeal A I) a₂.1 →
      Ideal.Quotient.mk (faceIdeal (A.contract I) S) b₁.1 =
        Ideal.Quotient.mk (faceIdeal (A.contract I) S) b₂.1 →
      rawGradedMul A I d t ht T (globalSection A I) a₁ b₁ =
        rawGradedMul A I d t ht T (globalSection A I) a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    have h1 : rawGradedMul A I d t ht T (globalSection A I) a₁ b₁ -
        rawGradedMul A I d t ht T (globalSection A I) a₂ b₁ = 0 := by
      rw [← LinearMap.sub_apply, ← map_sub]
      exact rawGradedMul_eq_zero_left A I d t ht hIT (globalSection A I) (a₁ - a₂) b₁
        (by change Ideal.Quotient.mk _ (a₁.1 - a₂.1) = 0; rw [map_sub, ha, sub_self])
    have h2 : rawGradedMul A I d t ht T (globalSection A I) a₂ b₁ -
        rawGradedMul A I d t ht T (globalSection A I) a₂ b₂ = 0 := by
      rw [← map_sub]
      exact rawGradedMul_eq_zero_right A I d t ht S hS a₂ (b₁ - b₂)
        (by change Ideal.Quotient.mk _ (b₁.1 - b₂.1) = 0; rw [map_sub, hb, sub_self])
    exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2)
  exact TensorProduct.lift (LinearMap.mk₂ K
    (fun a b => rawGradedMul A I d t ht T (globalSection A I) (liftI a) (liftQ b))
    (fun a₁ a₂ b => by
      rw [← LinearMap.add_apply, ← map_add]
      exact hindep _ (liftI a₁ + liftI a₂) _ _ (by
        change Ideal.Quotient.mk _ (liftI (a₁ + a₂)).1 = Ideal.Quotient.mk _ ((liftI a₁).1 + (liftI a₂).1)
        rw [map_add, hliftI, hliftI, hliftI]; rfl) rfl)
    (fun c a b => by
      rw [← LinearMap.smul_apply, ← map_smul]
      exact hindep _ (c • liftI a) _ _ (by
        change Ideal.Quotient.mk (fixedPolyIdeal A I) (liftI (c • a)).1 =
          c • Ideal.Quotient.mk (fixedPolyIdeal A I) (liftI a).1
        rw [hliftI, hliftI]; rfl) rfl)
    (fun a b₁ b₂ => by
      rw [← map_add]
      exact hindep _ _ _ (liftQ b₁ + liftQ b₂) rfl (by
        change Ideal.Quotient.mk _ (liftQ (b₁ + b₂)).1 = Ideal.Quotient.mk _ ((liftQ b₁).1 + (liftQ b₂).1)
        rw [map_add, hliftQ, hliftQ, hliftQ]; rfl))
    (fun c a b => by
      rw [← map_smul]
      exact hindep _ _ _ (c • liftQ b) rfl (by
        change Ideal.Quotient.mk (faceIdeal (A.contract I) S) (liftQ (c • b)).1 =
          c • Ideal.Quotient.mk (faceIdeal (A.contract I) S) (liftQ b).1
        rw [hliftQ, hliftQ]; rfl)))

lemma gradedPolyMap_tmul_mk (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ)
    (ht : t ≤ d) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S)
    (a : symPow K (faceSpan A I) t) (b : symPow K (L ⧸ faceSpan A I) (d - t)) :
    gradedPolyMap A I d t ht S hS
      (⟨Ideal.Quotient.mk (fixedPolyIdeal A I) a.1,
        ⟨a.1, a.2, congrFun (Ideal.Quotient.mkₐ_eq_mk K (fixedPolyIdeal A I)) a.1⟩⟩ ⊗ₜ[K]
       ⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) b.1,
        ⟨b.1, b.2, congrFun (Ideal.Quotient.mkₐ_eq_mk K (faceIdeal (A.contract I) S)) b.1⟩⟩) =
      rawGradedMul A I d t ht (I ∪ S.image (contractEmb A I)) (globalSection A I) a b := by
  dsimp only [gradedPolyMap, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  set a' : symPow K (faceSpan A I) t :=
    ⟨Classical.choose (⟨a.1, a.2, rfl⟩ : Ideal.Quotient.mk (fixedPolyIdeal A I) a.1 ∈ fixedPolyDeg A I t),
     (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : Ideal.Quotient.mk (fixedPolyIdeal A I) a.1 ∈ fixedPolyDeg A I t)).1⟩
  set b' : symPow K (L ⧸ faceSpan A I) (d - t) :=
    ⟨Classical.choose (⟨b.1, b.2, rfl⟩ : Ideal.Quotient.mk (faceIdeal (A.contract I) S) b.1 ∈ facePolyDeg (A.contract I) (d - t) S),
     (Classical.choose_spec (⟨b.1, b.2, rfl⟩ : Ideal.Quotient.mk (faceIdeal (A.contract I) S) b.1 ∈ facePolyDeg (A.contract I) (d - t) S)).1⟩
  have ha' : Ideal.Quotient.mk (fixedPolyIdeal A I) a'.1 = Ideal.Quotient.mk (fixedPolyIdeal A I) a.1 :=
    (Classical.choose_spec (⟨a.1, a.2, rfl⟩ : Ideal.Quotient.mk (fixedPolyIdeal A I) a.1 ∈ fixedPolyDeg A I t)).2
  have hb' : Ideal.Quotient.mk (faceIdeal (A.contract I) S) b'.1 =
      Ideal.Quotient.mk (faceIdeal (A.contract I) S) b.1 :=
    (Classical.choose_spec (⟨b.1, b.2, rfl⟩ : Ideal.Quotient.mk (faceIdeal (A.contract I) S) b.1 ∈ facePolyDeg (A.contract I) (d - t) S)).2
  have h1 : rawGradedMul A I d t ht (I ∪ S.image (contractEmb A I)) (globalSection A I) a' b' -
      rawGradedMul A I d t ht (I ∪ S.image (contractEmb A I)) (globalSection A I) a b' = 0 := by
    rw [← LinearMap.sub_apply, ← map_sub]
    exact rawGradedMul_eq_zero_left A I d t ht Finset.subset_union_left (globalSection A I) (a' - a) b'
      (by change Ideal.Quotient.mk _ (a'.1 - a.1) = 0; rw [map_sub, ha', sub_self])
  have h2 : rawGradedMul A I d t ht (I ∪ S.image (contractEmb A I)) (globalSection A I) a b' -
      rawGradedMul A I d t ht (I ∪ S.image (contractEmb A I)) (globalSection A I) a b = 0 := by
    rw [← map_sub]
    exact rawGradedMul_eq_zero_right A I d t ht S hS a (b' - b)
      (by change Ideal.Quotient.mk _ (b'.1 - b.1) = 0; rw [map_sub, hb', sub_self])
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2)

lemma gradedPolyMap_comm (A : WeightedList K L) (I : Finset (Fin A.len)) (d t : ℕ) (ht : t ≤ d)
    {S₁ S₂ : Finset (Fin (A.contract I).len)} (hS₁ : IsFace (A.contract I) S₁)
    (hS₂ : IsFace (A.contract I) S₂) (hST : S₁ ⊆ S₂)
    (x : fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S₁) :
    filtQuotRes A I d t (Finset.union_subset_union_right (Finset.image_subset_image hST))
        (gradedPolyMap A I d t ht S₁ hS₁ x) =
      gradedPolyMap A I d t ht S₂ hS₂ ((facePolyDegRes (A.contract I) (d - t) hST).lTensor _ x) := by
  have hlin :
      (filtQuotRes A I d t (Finset.union_subset_union_right (Finset.image_subset_image hST))).comp
        (gradedPolyMap A I d t ht S₁ hS₁) =
      (gradedPolyMap A I d t ht S₂ hS₂).comp
        ((facePolyDegRes (A.contract I) (d - t) hST).lTensor _) := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul]
    rcases a with ⟨qa, a_sym, ha_deg, haq⟩
    have haq' : Ideal.Quotient.mk (fixedPolyIdeal A I) a_sym = qa := haq
    subst haq'
    rcases b with ⟨qb, b_sym, hb_deg, hbq⟩
    have hbq' : Ideal.Quotient.mk (faceIdeal (A.contract I) S₁) b_sym = qb := hbq
    subst hbq'
    have hres_b : facePolyDegRes (A.contract I) (d - t) hST
        ⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S₁) b_sym, ⟨b_sym, hb_deg, hbq⟩⟩ =
        ⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S₂) b_sym,
          ⟨b_sym, hb_deg, congrFun (Ideal.Quotient.mkₐ_eq_mk K _) b_sym⟩⟩ :=
      Subtype.ext (facePolyQuotRes_mk (A.contract I) hST b_sym)
    rw [hres_b, gradedPolyMap_tmul_mk A I d t ht S₁ hS₁ ⟨a_sym, ha_deg⟩ ⟨b_sym, hb_deg⟩,
      gradedPolyMap_tmul_mk A I d t ht S₂ hS₂ ⟨a_sym, ha_deg⟩ ⟨b_sym, hb_deg⟩]
    change Submodule.Quotient.mk (filtPolyRes A I d t
      (Finset.union_subset_union_right (Finset.image_subset_image hST)) _) = Submodule.Quotient.mk _
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact facePolyQuotRes_mk A (Finset.union_subset_union_right (Finset.image_subset_image hST)) _
  exact LinearMap.congr_fun hlin x

set_option maxHeartbeats 800000 in
/-- Bijectivity of `gradedPolyMap A I d t ht S hS` via the adapted-basis monomial inverse. -/
lemma gradedPolyMap_bijective (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (d t : ℕ) (ht : t ≤ d) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    Function.Bijective (gradedPolyMap A I d t ht S hS) := by
  classical
  set T := I ∪ S.image (contractEmb A I)
  set φI := SymmetricAlgebra.equivMvPolynomial (faceSpanBasis A I hI)
  set φQ := SymmetricAlgebra.equivMvPolynomial (contractQuotBasis A I S hS)
  set φL := SymmetricAlgebra.equivMvPolynomial (adaptedBasis A I hI S hS)
  set bI := boundI A I
  set bQ := boundQ A I S
  set bT := boundT A I S
  -- Monomial projection helpers
  let splitL : ((I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ) → (I →₀ ℕ) :=
    fun m => m.comapDomain Sum.inl Sum.inl_injective.injOn
  let splitR : ((I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ) →
      ((S ⊕ Fin (Module.finrank K (contractQuotCompl A I S))) →₀ ℕ) :=
    fun m => m.comapDomain Sum.inr Sum.inr_injective.injOn
  have hsplit_add : ∀ m, (splitL m).mapDomain Sum.inl + (splitR m).mapDomain Sum.inr = m := by
    intro m; ext z; cases z with
    | inl i =>
      have h0 : ((splitR m).mapDomain Sum.inr) (Sum.inl i) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; exact Sum.inr_ne_inl h)
      simp [splitL, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h0]
    | inr q =>
      have h0 : ((splitL m).mapDomain Sum.inl) (Sum.inr q) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)
      simp [splitR, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, h0]
  have hsplitL_deg : ∀ m, (splitL m).sum (fun _ k => k) = inlDeg m := by
    intro m
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  have hsplit_deg_sum : ∀ m, (splitL m).sum (fun _ k => k) + (splitR m).sum (fun _ k => k) =
      m.sum (fun _ k => k) := by
    intro m
    conv_rhs => rw [← hsplit_add m]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  -- Opaque membership helpers to keep `implicit` transparency clean
  have hmkI_mem : ∀ (a : SymmetricAlgebra K (faceSpan A I)), a ∈ symPow K (faceSpan A I) t →
      Ideal.Quotient.mk (fixedPolyIdeal A I) a ∈ fixedPolyDeg A I t :=
    fun a ha => ⟨a, ha, rfl⟩
  have hmkQ_mem : ∀ (b : SymmetricAlgebra K (L ⧸ faceSpan A I)),
      b ∈ symPow K (L ⧸ faceSpan A I) (d - t) →
      Ideal.Quotient.mk (faceIdeal (A.contract I) S) b ∈ facePolyDeg (A.contract I) (d - t) S :=
    fun b hb => ⟨b, hb, rfl⟩
  have hsplitL_symPow : ∀ (m : (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ),
      inlDeg m = t → φI.symm (MvPolynomial.monomial (splitL m) 1) ∈ symPow K (faceSpan A I) t := by
    intro m hm
    rw [mem_symPow_iff_equivMvPolynomial K _ (faceSpanBasis A I hI)]
    simp only [φI, AlgEquiv.apply_symm_apply]
    intro m' hm'
    rw [MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with h
    · subst h
      have hdeg : (splitL m).sum (fun _ k => k) = t := by rw [hsplitL_deg, hm]
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    · exact absurd rfl hm'
  have hsplitR_symPow : ∀ (m : (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ),
      m.sum (fun _ k => k) = d → inlDeg m = t →
      φQ.symm (MvPolynomial.monomial (splitR m) 1) ∈ symPow K (L ⧸ faceSpan A I) (d - t) := by
    intro m hmd hmt
    rw [mem_symPow_iff_equivMvPolynomial K _ (contractQuotBasis A I S hS)]
    simp only [φQ, AlgEquiv.apply_symm_apply]
    intro m' hm'
    rw [MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with h
    · subst h
      have h1 := hsplit_deg_sum m
      have h2 := hsplitL_deg m
      have hdeg : (splitR m).sum (fun _ k => k) = d - t := by omega
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    · exact absurd rfl hm'
  -- Term constructor for a single monomial (m, c)
  let termOfMon :
      ((I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ) → K →
      fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S := fun m c =>
    if hm : m.sum (fun _ k => k) = d ∧ inlDeg m = t then
      (c • (⟨Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm (MvPolynomial.monomial (splitL m) 1)),
        hmkI_mem _ (hsplitL_symPow m hm.2)⟩ : fixedPolyDeg A I t)) ⊗ₜ[K]
      (⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm (MvPolynomial.monomial (splitR m) 1)),
        hmkQ_mem _ (hsplitR_symPow m hm.1 hm.2)⟩ : facePolyDeg (A.contract I) (d - t) S)
    else 0
  have hterm0 : ∀ m, termOfMon m 0 = 0 := fun m => by
    dsimp only [termOfMon]; split_ifs <;> simp
  have hterm_add : ∀ m c₁ c₂, termOfMon m (c₁ + c₂) = termOfMon m c₁ + termOfMon m c₂ := fun m c₁ c₂ => by
    dsimp only [termOfMon]
    split_ifs
    · rw [add_smul, TensorProduct.add_tmul]
    · simp
  let slicePoly : MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K →
      fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S := fun g =>
    (truncReduce K bT g).coeff.sum termOfMon
  have hslice_add : ∀ g₁ g₂, slicePoly (g₁ + g₂) = slicePoly g₁ + slicePoly g₂ := fun g₁ g₂ => by
    dsimp only [slicePoly]
    rw [map_add]
    change ((truncReduce K bT g₁).coeff + (truncReduce K bT g₂).coeff).sum termOfMon = _
    exact Finsupp.sum_add_index' hterm0 hterm_add
  have hslice_zero_trunc : ∀ g, g ∈ truncIdeal K bT → slicePoly g = 0 := fun g hg => by
    dsimp only [slicePoly]
    rw [(truncReduce_eq_zero_iff bT g).mpr hg]
    simp
  have hslice_zero_pow : ∀ g,
      g ∈ (Ideal.span (Set.range (fun i : I =>
        (MvPolynomial.X (Sum.inl i) :
          MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K)))) ^ (t + 1) →
      slicePoly g = 0 := by
    intro g hg
    dsimp only [slicePoly, Finsupp.sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hcoeff_ne : (truncReduce K bT g).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    rw [coeff_truncReduce] at hcoeff_ne
    split_ifs at hcoeff_ne with hbm
    · have hge := (mem_ideal_span_inl_pow_iff (t + 1) g).mp hg m hcoeff_ne
      dsimp only [termOfMon]
      have hnot : ¬ (m.sum (fun _ k => k) = d ∧ inlDeg m = t) := fun h => by omega
      simp [hnot]
    · exact absurd rfl hcoeff_ne
  -- Direct well-definedness lemma
  have hslice_eq : ∀ (x₁ x₂ : SymmetricAlgebra K L)
      (_hx₁ : x₁ ∈ ((spanIdeal A I ^ t : Ideal (SymmetricAlgebra K L)).restrictScalars K) ⊓ symPow K L d)
      (_hx₂ : x₂ ∈ ((spanIdeal A I ^ t : Ideal (SymmetricAlgebra K L)).restrictScalars K) ⊓ symPow K L d),
      Ideal.Quotient.mk (faceIdeal A T) (x₁ - x₂) ∈ filtPolySub A I d (t + 1) T →
      slicePoly (φL x₁) = slicePoly (φL x₂) := by
    intro x₁ x₂ _ _ hdiff
    rcases hdiff with ⟨y, ⟨hy_pow, _⟩, hy_eq⟩
    have hmem_face : (x₁ - x₂) - y ∈ faceIdeal A T := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      change Ideal.Quotient.mk (faceIdeal A T) (x₁ - x₂) - Ideal.Quotient.mk (faceIdeal A T) y = 0
      change Ideal.Quotient.mk (faceIdeal A T) y = Ideal.Quotient.mk (faceIdeal A T) (x₁ - x₂) at hy_eq
      rw [hy_eq, sub_self]
    have hmap_face : φL ((x₁ - x₂) - y) ∈ truncIdeal K bT := by
      rw [← map_faceIdeal_union_eq_truncIdeal A I hI S hS]
      exact Ideal.mem_map_of_mem φL.toRingHom hmem_face
    have hmap_pow : φL y ∈ (Ideal.span (Set.range (fun i : I =>
        (MvPolynomial.X (Sum.inl i) :
          MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K)))) ^ (t + 1) := by
      rw [← map_spanIdeal_eq_inl A I hI S hS, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem φL.toRingHom hy_pow
    have hdecomp : φL x₁ = φL x₂ + φL ((x₁ - x₂) - y) + φL y := by
      rw [map_sub, map_sub]; ring
    rw [hdecomp, hslice_add, hslice_add, hslice_zero_trunc _ hmap_face,
      hslice_zero_pow _ hmap_pow, add_zero, add_zero]
  -- Define invFun on filtQuot A I d t T
  let invFun : filtQuot A I d t T →
      fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S := fun q =>
    let z : filtPolySub A I d t T := Classical.choose (Submodule.Quotient.mk_surjective _ q)
    slicePoly (φL (Classical.choose z.2))
  have hinv_mk : ∀ (x : SymmetricAlgebra K L)
      (hx : x ∈ ((spanIdeal A I ^ t : Ideal (SymmetricAlgebra K L)).restrictScalars K) ⊓ symPow K L d),
      invFun (Submodule.Quotient.mk ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x, ⟨x, hx, rfl⟩⟩) =
        slicePoly (φL x) := by
    intro x hx
    dsimp only [invFun]
    set z := Classical.choose (Submodule.Quotient.mk_surjective _
      (Submodule.Quotient.mk ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x, ⟨x, hx, rfl⟩⟩ :
        filtQuot A I d t T))
    have hz_eq : (Submodule.Quotient.mk z : filtQuot A I d t T) =
        Submodule.Quotient.mk ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x, ⟨x, hx, rfl⟩⟩ :=
      Classical.choose_spec (Submodule.Quotient.mk_surjective _ _)
    set x' := Classical.choose z.2
    have hx' : x' ∈ ((spanIdeal A I ^ t : Ideal (SymmetricAlgebra K L)).restrictScalars K) ⊓ symPow K L d :=
      (Classical.choose_spec z.2).1
    have hx'_eq : Ideal.Quotient.mk (faceIdeal A T) x' = z.1 := (Classical.choose_spec z.2).2
    apply hslice_eq x' x hx' hx
    have hsub : (z - ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x, ⟨x, hx, rfl⟩⟩ :
        filtPolySub A I d t T).1 ∈ filtPolySub A I d (t + 1) T :=
      (Submodule.Quotient.eq (Submodule.comap (filtPolySub A I d t T).subtype
        (filtPolySub A I d (t + 1) T))).mp hz_eq
    have heq_sub : Ideal.Quotient.mk (faceIdeal A T) (x' - x) =
        (z - ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x, ⟨x, hx, rfl⟩⟩ :
          filtPolySub A I d t T).1 := by
      change Ideal.Quotient.mk (faceIdeal A T) (x' - x) = z.1 - Ideal.Quotient.mk (faceIdeal A T) x
      rw [map_sub, hx'_eq]
    rw [heq_sub]
    exact hsub
  have hinv_add : ∀ q₁ q₂ : filtQuot A I d t T, invFun (q₁ + q₂) = invFun q₁ + invFun q₂ := by
    intro q₁ q₂
    rcases Submodule.Quotient.mk_surjective _ q₁ with ⟨⟨_, x₁, hx₁, hq₁⟩, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ q₂ with ⟨⟨_, x₂, hx₂, hq₂⟩, rfl⟩
    let a₁ : filtPolySub A I d t T := ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x₁, ⟨x₁, hx₁, rfl⟩⟩
    let a₂ : filtPolySub A I d t T := ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x₂, ⟨x₂, hx₂, rfl⟩⟩
    have h1 : (⟨_, ⟨x₁, hx₁, hq₁⟩⟩ : filtPolySub A I d t T) = a₁ := Subtype.ext hq₁.symm
    have h2 : (⟨_, ⟨x₂, hx₂, hq₂⟩⟩ : filtPolySub A I d t T) = a₂ := Subtype.ext hq₂.symm
    have hsum_sub : a₁ + a₂ = ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) (x₁ + x₂),
        ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, rfl⟩⟩ := Subtype.ext (map_add _ x₁ x₂).symm
    rw [h1, h2]
    have hqadd : (Submodule.Quotient.mk a₁ : filtQuot A I d t T) + Submodule.Quotient.mk a₂ =
        Submodule.Quotient.mk (a₁ + a₂) := rfl
    rw [hqadd, hsum_sub, hinv_mk _ (Submodule.add_mem _ hx₁ hx₂), hinv_mk _ hx₁, hinv_mk _ hx₂,
      map_add, hslice_add]
  have hmon_pow : ∀ (m : (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ) (c : K),
      inlDeg m = t → φL.symm (MvPolynomial.monomial m c) ∈ (spanIdeal A I) ^ t := by
    intro m c hm_inl
    have hmem_map : MvPolynomial.monomial m c ∈ Ideal.map φL.toRingHom ((spanIdeal A I) ^ t) := by
      rw [Ideal.map_pow, map_spanIdeal_eq_inl A I hI S hS, mem_ideal_span_inl_pow_iff]
      intro m' hm'
      rw [MvPolynomial.coeff_monomial] at hm'
      split_ifs at hm' with h
      · subst h; omega
      · exact absurd rfl hm'
    rw [Ideal.mem_map_iff_of_surjective φL.toRingHom φL.surjective] at hmem_map
    rcases hmem_map with ⟨z, hz, hzeq⟩
    exact (φL.injective (show φL z = φL (φL.symm (MvPolynomial.monomial m c)) by
      rw [φL.apply_symm_apply]; exact hzeq)) ▸ hz
  have hmon_deg : ∀ (m : (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ) (c : K),
      m.sum (fun _ k => k) = d → φL.symm (MvPolynomial.monomial m c) ∈ symPow K L d := by
    intro m c hm_deg
    rw [mem_symPow_iff_equivMvPolynomial K L (adaptedBasis A I hI S hS)]
    simp only [φL, AlgEquiv.apply_symm_apply]
    intro m' hm'
    rw [MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with h
    · subst h; simpa [Finsupp.weight_apply, Finsupp.sum] using hm_deg
    · exact absurd rfl hm'
  -- Helper: evaluate gradedPolyMap on a single monomial tensor termOfMon m c
  have hmap_term : ∀ (m : (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) →₀ ℕ) (c : K)
      (hm_deg : m.sum (fun _ k => k) = d) (hm_inl : inlDeg m = t),
      gradedPolyMap A I d t ht S hS (termOfMon m c) =
        Submodule.Quotient.mk
          ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) (φL.symm (MvPolynomial.monomial m c)),
           ⟨φL.symm (MvPolynomial.monomial m c), ⟨hmon_pow m c hm_inl, hmon_deg m c hm_deg⟩, rfl⟩⟩ := by
    intro m c hm_deg hm_inl
    dsimp only [termOfMon]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hm_deg, hm_inl⟩)]
    rw [← TensorProduct.smul_tmul', map_smul,
      gradedPolyMap_tmul_mk A I d t ht S hS ⟨_, hsplitL_symPow m hm_inl⟩ ⟨_, hsplitR_symPow m hm_deg hm_inl⟩,
      rawGradedMul_section_indep A I d t ht T (globalSection A I) (adaptedSection A I S hS)
        (globalSection_sec A I) (adaptedSection_sec A I S hS)]
    dsimp only [rawGradedMul, LinearMap.mk₂_apply]
    rw [← Submodule.Quotient.mk_smul]
    congr 1; apply Subtype.ext
    change c • Ideal.Quotient.mkₐ K (faceIdeal A T) _ = Ideal.Quotient.mkₐ K (faceIdeal A T) _
    rw [← map_smul]
    congr 1
    apply φL.injective
    rw [map_smul, map_mul, equivMvPolynomial_adaptedBasis_subtype,
      equivMvPolynomial_adaptedBasis_adaptedSection]
    simp only [φL, φI, φQ, AlgEquiv.apply_symm_apply, MvPolynomial.rename_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, hsplit_add, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  -- Prove left inverse and right inverse!
  have hleft : ∀ z, invFun (gradedPolyMap A I d t ht S hS z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      rcases a with ⟨qa, a₀, ha₀_deg, haq⟩
      have haq' : Ideal.Quotient.mk (fixedPolyIdeal A I) a₀ = qa := haq
      subst haq'
      rcases b with ⟨qb, b₀, hb₀_deg, hbq⟩
      have hbq' : Ideal.Quotient.mk (faceIdeal (A.contract I) S) b₀ = qb := hbq
      subst hbq'
      let pI := truncReduce K bI (φI a₀)
      let pQ := truncReduce K bQ (φQ b₀)
      have hpI_deg : φI.symm pI ∈ symPow K (faceSpan A I) t := by
        rw [mem_symPow_iff_equivMvPolynomial K _ (faceSpanBasis A I hI)]
        simp only [φI, AlgEquiv.apply_symm_apply]
        exact truncReduce_mem_homogeneousSubmodule bI t
          ((mem_symPow_iff_equivMvPolynomial K _ (faceSpanBasis A I hI) t a₀).mp ha₀_deg)
      have hpQ_deg : φQ.symm pQ ∈ symPow K (L ⧸ faceSpan A I) (d - t) := by
        rw [mem_symPow_iff_equivMvPolynomial K _ (contractQuotBasis A I S hS)]
        simp only [φQ, AlgEquiv.apply_symm_apply]
        exact truncReduce_mem_homogeneousSubmodule bQ (d - t)
          ((mem_symPow_iff_equivMvPolynomial K _ (contractQuotBasis A I S hS) (d - t) b₀).mp hb₀_deg)
      have ha_eq : (⟨Ideal.Quotient.mk (fixedPolyIdeal A I) a₀, ⟨a₀, ha₀_deg, haq⟩⟩ : fixedPolyDeg A I t) =
          ⟨Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm pI), hmkI_mem _ hpI_deg⟩ := by
        apply Subtype.ext
        apply sub_eq_zero.mp
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have hmem : φI (a₀ - φI.symm pI) ∈ Ideal.map φI.toRingHom (fixedPolyIdeal A I) := by
          rw [map_fixedPolyIdeal_eq_truncIdeal A I hI, map_sub]
          simpa [φI, pI] using truncReduce_sub_mem_truncIdeal bI (φI a₀)
        rw [Ideal.mem_map_iff_of_surjective φI.toRingHom φI.surjective] at hmem
        rcases hmem with ⟨w, hw, hweq⟩
        exact (φI.injective hweq) ▸ hw
      have hb_eq : (⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) b₀, ⟨b₀, hb₀_deg, hbq⟩⟩ :
            facePolyDeg (A.contract I) (d - t) S) =
          ⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm pQ), hmkQ_mem _ hpQ_deg⟩ := by
        apply Subtype.ext
        apply sub_eq_zero.mp
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have hmem : φQ (b₀ - φQ.symm pQ) ∈ Ideal.map φQ.toRingHom (faceIdeal (A.contract I) S) := by
          rw [map_faceIdeal_contract_eq_truncIdeal A I S hS, map_sub]
          simpa [φQ, pQ] using truncReduce_sub_mem_truncIdeal bQ (φQ b₀)
        rw [Ideal.mem_map_iff_of_surjective φQ.toRingHom φQ.surjective] at hmem
        rcases hmem with ⟨w, hw, hweq⟩
        exact (φQ.injective hweq) ▸ hw
      rw [ha_eq, hb_eq, gradedPolyMap_tmul_mk A I d t ht S hS ⟨φI.symm pI, hpI_deg⟩ ⟨φQ.symm pQ, hpQ_deg⟩,
        rawGradedMul_section_indep A I d t ht T (globalSection A I) (adaptedSection A I S hS)
          (globalSection_sec A I) (adaptedSection_sec A I S hS)]
      dsimp only [rawGradedMul, LinearMap.mk₂_apply]
      rw [hinv_mk _ ⟨Ideal.mul_mem_right _ _ (symMap_subtype_mem_spanIdeal_pow A I t hpI_deg), by
        have h := mul_mem_symPow K L
          (symMap_mem_symPow K (faceSpan A I) (faceSpan A I).subtype hpI_deg)
          (symMap_mem_symPow K (L ⧸ faceSpan A I) (adaptedSection A I S hS) hpQ_deg)
        rwa [Nat.add_sub_cancel' ht] at h⟩]
      rw [map_mul, equivMvPolynomial_adaptedBasis_subtype,
        equivMvPolynomial_adaptedBasis_adaptedSection]
      simp only [φI, φQ, AlgEquiv.apply_symm_apply]
      -- Expand pI and pQ into monomials and evaluate slicePoly!
      have hpI_sum : pI = ∑ mI ∈ pI.support, MvPolynomial.monomial mI (pI.coeff mI) := pI.as_sum
      have hpQ_sum : pQ = ∑ mQ ∈ pQ.support, MvPolynomial.monomial mQ (pQ.coeff mQ) := pQ.as_sum
      have hprod_eq : MvPolynomial.rename Sum.inl pI * MvPolynomial.rename Sum.inr pQ =
          ∑ mI ∈ pI.support, ∑ mQ ∈ pQ.support,
            MvPolynomial.monomial (mI.mapDomain Sum.inl + mQ.mapDomain Sum.inr)
              (pI.coeff mI * pQ.coeff mQ) := by
        conv_lhs => rw [hpI_sum, hpQ_sum, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mI _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mQ _ => ?_
        rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial]
      have hslice_sum : ∀ {α : Type} (s : Finset α)
          (f : α → MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K),
          slicePoly (∑ a ∈ s, f a) = ∑ a ∈ s, slicePoly (f a) := by
        intro α s f
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          exact hslice_zero_trunc 0 (Ideal.zero_mem _)
        | cons a s' ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, hslice_add, ih]
      rw [hprod_eq, hslice_sum]
      have hmI_symPow : ∀ mI ∈ pI.support,
          φI.symm (MvPolynomial.monomial mI 1) ∈ symPow K (faceSpan A I) t := by
        intro mI hmI
        rw [mem_symPow_iff_equivMvPolynomial K _ (faceSpanBasis A I hI)]
        simp only [φI, AlgEquiv.apply_symm_apply]
        have hhom := (mem_symPow_iff_equivMvPolynomial K _ (faceSpanBasis A I hI) t (φI.symm pI)).mp hpI_deg
        have hdeg := hhom (by simpa [φI] using Finsupp.mem_support_iff.mp hmI)
        intro m' hm'
        rw [MvPolynomial.coeff_monomial] at hm'
        split_ifs at hm' with h
        · subst h; exact hdeg
        · exact absurd rfl hm'
      have hmQ_symPow : ∀ mQ ∈ pQ.support,
          φQ.symm (MvPolynomial.monomial mQ 1) ∈ symPow K (L ⧸ faceSpan A I) (d - t) := by
        intro mQ hmQ
        rw [mem_symPow_iff_equivMvPolynomial K _ (contractQuotBasis A I S hS)]
        simp only [φQ, AlgEquiv.apply_symm_apply]
        have hhom := (mem_symPow_iff_equivMvPolynomial K _ (contractQuotBasis A I S hS) (d - t) (φQ.symm pQ)).mp hpQ_deg
        have hw := hhom (by simpa [φQ] using Finsupp.mem_support_iff.mp hmQ)
        intro m' hm'
        rw [MvPolynomial.coeff_monomial] at hm'
        split_ifs at hm' with h
        · subst h; exact hw
        · exact absurd rfl hm'
      have hinner : ∀ mI (hmI : mI ∈ pI.support),
          slicePoly (∑ mQ ∈ pQ.support,
            MvPolynomial.monomial (mI.mapDomain Sum.inl + mQ.mapDomain Sum.inr)
              (pI.coeff mI * pQ.coeff mQ)) =
          (pI.coeff mI •
            (⟨Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm (MvPolynomial.monomial mI 1)),
              hmkI_mem _ (hmI_symPow mI hmI)⟩ : fixedPolyDeg A I t)) ⊗ₜ[K]
          (⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm pQ),
            hmkQ_mem _ hpQ_deg⟩ : facePolyDeg (A.contract I) (d - t) S) := by
        intro mI hmI
        rw [hslice_sum]
        have hmI_bm : BoundedMonomial bI mI := by
          have hne := Finsupp.mem_support_iff.mp hmI
          rw [coeff_truncReduce] at hne
          split_ifs at hne with h
          · exact h
          · exact absurd rfl hne
        have hmI_deg : mI.sum (fun _ k => k) = t := by
          have hhom := (mem_symPow_iff_equivMvPolynomial K _ (faceSpanBasis A I hI) t (φI.symm pI)).mp hpI_deg
          have hw := hhom (by simpa [φI] using Finsupp.mem_support_iff.mp hmI)
          simpa [Finsupp.weight_apply, Finsupp.sum] using hw
        have hQ_decomp : (⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm pQ),
              hmkQ_mem _ hpQ_deg⟩ : facePolyDeg (A.contract I) (d - t) S) =
            ∑ mQ ∈ pQ.support.attach, pQ.coeff mQ.1 •
              (⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm (MvPolynomial.monomial mQ.1 1)),
                hmkQ_mem _ (hmQ_symPow mQ.1 mQ.2)⟩ : facePolyDeg (A.contract I) (d - t) S) := by
          apply Subtype.ext
          change Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm pQ) = _
          rw [AddSubmonoidClass.coe_finsetSum]
          have hmkQ_sum : ∀ {α : Type} (s : Finset α)
              (f : α → SymmetricAlgebra K (L ⧸ faceSpan A I)),
              Ideal.Quotient.mk (faceIdeal (A.contract I) S) (∑ a ∈ s, f a) =
                ∑ a ∈ s, Ideal.Quotient.mk (faceIdeal (A.contract I) S) (f a) := fun s f => by
            refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty]; exact map_zero _)
              fun a s' ha ih => ?_
            rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]
          conv_lhs => rw [hpQ_sum, map_sum, hmkQ_sum]
          rw [← Finset.sum_attach pQ.support]
          refine Finset.sum_congr rfl fun mQ _ => ?_
          change Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm (MvPolynomial.monomial mQ.1 (pQ.coeff mQ.1))) =
            pQ.coeff mQ.1 • Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm (MvPolynomial.monomial mQ.1 1))
          have hsm : Ideal.Quotient.mk (faceIdeal (A.contract I) S)
              (pQ.coeff mQ.1 • φQ.symm (MvPolynomial.monomial mQ.1 1)) =
              pQ.coeff mQ.1 • Ideal.Quotient.mk (faceIdeal (A.contract I) S)
                (φQ.symm (MvPolynomial.monomial mQ.1 1)) := rfl
          rw [← hsm, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hQ_decomp, TensorProduct.tmul_sum, ← Finset.sum_attach pQ.support]
        refine Finset.sum_congr rfl fun mQ _ => ?_
        have hmQ_bm : BoundedMonomial bQ mQ.1 := by
          have hne := Finsupp.mem_support_iff.mp mQ.2
          rw [coeff_truncReduce] at hne
          split_ifs at hne with h
          · exact h
          · exact absurd rfl hne
        have hmQ_deg : mQ.1.sum (fun _ k => k) = d - t := by
          have hhom := (mem_symPow_iff_equivMvPolynomial K _ (contractQuotBasis A I S hS) (d - t) (φQ.symm pQ)).mp hpQ_deg
          have hw := hhom (by simpa [φQ] using Finsupp.mem_support_iff.mp mQ.2)
          simpa [Finsupp.weight_apply, Finsupp.sum] using hw
        set m := mI.mapDomain Sum.inl + mQ.1.mapDomain Sum.inr
        have hm_bm : BoundedMonomial bT m := by
          intro z b hz
          cases z with
          | inl i =>
            have h0 : (mQ.1.mapDomain (Sum.inr : _ → I ⊕ _)) (Sum.inl i) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; exact Sum.inr_ne_inl h)
            simp only [m, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h0, add_zero]
            exact hmI_bm i b hz
          | inr q =>
            have h0 : (mI.mapDomain (Sum.inl : I → I ⊕ _)) (Sum.inr q) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)
            simp only [m, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, h0, zero_add]
            exact hmQ_bm q b hz
        have hred_mon : truncReduce K bT (MvPolynomial.monomial m (pI.coeff mI * pQ.coeff mQ.1)) =
            MvPolynomial.monomial m (pI.coeff mI * pQ.coeff mQ.1) := by
          ext m'
          rw [coeff_truncReduce, MvPolynomial.coeff_monomial]
          by_cases h2 : m = m'
          · subst h2; simp [hm_bm]
          · simp [h2]
        have hsplitL_m : splitL m = mI := by
          ext i
          have h0 : (mQ.1.mapDomain (Sum.inr : _ → I ⊕ _)) (Sum.inl i) = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; exact Sum.inr_ne_inl h)
          simp [splitL, m, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h0]
        have hsplitR_m : splitR m = mQ.1 := by
          ext q
          have h0 : (mI.mapDomain (Sum.inl : I → I ⊕ _)) (Sum.inr q) = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; exact Sum.inl_ne_inr h)
          simp [splitR, m, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, h0]
        have hm_inl : inlDeg m = t := by rw [← hsplitL_deg, hsplitL_m, hmI_deg]
        have hm_sum : m.sum (fun _ k => k) = d := by
          rw [← hsplit_deg_sum, hsplitL_m, hsplitR_m, hmI_deg, hmQ_deg, Nat.add_sub_cancel' ht]
        dsimp only [slicePoly]
        rw [hred_mon]
        change (Finsupp.single m (pI.coeff mI * pQ.coeff mQ.1)).sum termOfMon = _
        rw [Finsupp.sum_single_index (hterm0 m)]
        dsimp only [termOfMon]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hm_sum, hm_inl⟩)]
        simp only [hsplitL_m, hsplitR_m]
        rw [mul_smul, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      rw [← Finset.sum_attach pI.support]
      have hinner_att : ∑ mI ∈ pI.support.attach,
          slicePoly (∑ mQ ∈ pQ.support,
            MvPolynomial.monomial (mI.1.mapDomain Sum.inl + mQ.mapDomain Sum.inr)
              (pI.coeff mI.1 * pQ.coeff mQ)) =
          ∑ mI ∈ pI.support.attach,
            (pI.coeff mI.1 •
              (⟨Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm (MvPolynomial.monomial mI.1 1)),
                hmkI_mem _ (hmI_symPow mI.1 mI.2)⟩ : fixedPolyDeg A I t)) ⊗ₜ[K]
            (⟨Ideal.Quotient.mk (faceIdeal (A.contract I) S) (φQ.symm pQ),
              hmkQ_mem _ hpQ_deg⟩ : facePolyDeg (A.contract I) (d - t) S) :=
        Finset.sum_congr rfl fun mI _ => hinner mI.1 mI.2
      rw [hinner_att, ← TensorProduct.sum_tmul]
      congr 1
      apply Subtype.ext
      change _ = Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm pI)
      rw [AddSubmonoidClass.coe_finsetSum]
      have hmkI_sum : ∀ {α : Type} (s : Finset α)
          (f : α → SymmetricAlgebra K (faceSpan A I)),
          Ideal.Quotient.mk (fixedPolyIdeal A I) (∑ a ∈ s, f a) =
            ∑ a ∈ s, Ideal.Quotient.mk (fixedPolyIdeal A I) (f a) := fun s f => by
        refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty]; exact map_zero _)
          fun a s' ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]
      conv_rhs => rw [hpI_sum, map_sum, hmkI_sum]
      rw [← Finset.sum_attach pI.support]
      refine Finset.sum_congr rfl fun mI _ => ?_
      change pI.coeff mI • Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm (MvPolynomial.monomial mI 1)) =
        Ideal.Quotient.mk (fixedPolyIdeal A I) (φI.symm (MvPolynomial.monomial mI (pI.coeff mI)))
      have hsm : Ideal.Quotient.mk (fixedPolyIdeal A I)
          (pI.coeff mI • φI.symm (MvPolynomial.monomial mI 1)) =
          pI.coeff mI • Ideal.Quotient.mk (fixedPolyIdeal A I)
            (φI.symm (MvPolynomial.monomial mI 1)) := rfl
      rw [← hsm, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, hinv_add, hx, hy]
  have hright : ∀ q, gradedPolyMap A I d t ht S hS (invFun q) = q := by
    intro q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨_, x, hx, hxq⟩, rfl⟩
    have hq_eq : (⟨_, ⟨x, hx, hxq⟩⟩ : filtPolySub A I d t T) =
        ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) x, ⟨x, hx, rfl⟩⟩ := Subtype.ext hxq.symm
    rw [hq_eq, hinv_mk x hx]
    let g := truncReduce K bT (φL x)
    have hg_hom : g ∈ MvPolynomial.homogeneousSubmodule _ K d :=
      truncReduce_mem_homogeneousSubmodule bT d
        ((mem_symPow_iff_equivMvPolynomial K L (adaptedBasis A I hI S hS) d x).mp hx.2)
    have hg_pow : ∀ m, g.coeff m ≠ 0 → t ≤ inlDeg m := by
      have hx_pow_map : φL x ∈ (Ideal.span (Set.range (fun i : I =>
          (MvPolynomial.X (Sum.inl i) :
            MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K)))) ^ t := by
        rw [← map_spanIdeal_eq_inl A I hI S hS, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem φL.toRingHom hx.1
      intro m hm
      rw [coeff_truncReduce] at hm
      split_ifs at hm with hbm
      · exact (mem_ideal_span_inl_pow_iff t (φL x)).mp hx_pow_map m hm
      · exact absurd rfl hm
    dsimp only [slicePoly, Finsupp.sum]
    rw [map_sum]
    let gEq : MvPolynomial (I ⊕ (S ⊕ Fin (Module.finrank K (contractQuotCompl A I S)))) K :=
      ∑ m ∈ g.support.filter (fun m => inlDeg m = t), MvPolynomial.monomial m (g.coeff m)
    have hgEq_deg : φL.symm gEq ∈ symPow K L d := by
      rw [mem_symPow_iff_equivMvPolynomial K L (adaptedBasis A I hI S hS)]
      simp only [φL, AlgEquiv.apply_symm_apply]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hm_supp := (Finset.mem_filter.mp hm).1
      intro m' hm'
      rw [MvPolynomial.coeff_monomial] at hm'
      split_ifs at hm' with h
      · subst h; exact hg_hom (Finsupp.mem_support_iff.mp hm_supp)
      · exact absurd rfl hm'
    have hgEq_pow : φL.symm gEq ∈ (spanIdeal A I) ^ t := by
      have hmem : gEq ∈ Ideal.map φL.toRingHom ((spanIdeal A I) ^ t) := by
        rw [Ideal.map_pow, map_spanIdeal_eq_inl A I hI S hS]
        refine Ideal.sum_mem _ fun m hm => ?_
        rw [mem_ideal_span_inl_pow_iff]
        intro m' hm'
        rw [MvPolynomial.coeff_monomial] at hm'
        split_ifs at hm' with h
        · subst h; exact hg_pow m (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1)
        · exact absurd rfl hm'
      rw [Ideal.mem_map_iff_of_surjective φL.toRingHom φL.surjective] at hmem
      rcases hmem with ⟨z, hz, hzeq⟩
      exact (φL.injective (show φL z = φL (φL.symm gEq) by
        rw [φL.apply_symm_apply]; exact hzeq)) ▸ hz
    have hsum_eq : (∑ m ∈ g.coeff.support, gradedPolyMap A I d t ht S hS (termOfMon m (g.coeff m))) =
        Submodule.Quotient.mk ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) (φL.symm gEq),
          ⟨φL.symm gEq, ⟨hgEq_pow, hgEq_deg⟩, rfl⟩⟩ := by
      have hfilt : (∑ m ∈ g.coeff.support, gradedPolyMap A I d t ht S hS (termOfMon m (g.coeff m))) =
          ∑ m ∈ g.support.filter (fun m => inlDeg m = t),
            gradedPolyMap A I d t ht S hS (termOfMon m (g.coeff m)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hm_not => ?_
        have hne : inlDeg m ≠ t := fun h => hm_not (Finset.mem_filter.mpr ⟨hm, h⟩)
        dsimp only [termOfMon]
        have hnot : ¬ (m.sum (fun _ k => k) = d ∧ inlDeg m = t) := fun h => hne h.2
        simp [hnot]
      rw [hfilt]
      have hterm_rw : ∀ m (hm : m ∈ g.support.filter (fun m => inlDeg m = t)),
          gradedPolyMap A I d t ht S hS (termOfMon m (g.coeff m)) =
            Submodule.Quotient.mk
              ⟨Ideal.Quotient.mkₐ K (faceIdeal A T) (φL.symm (MvPolynomial.monomial m (g.coeff m))),
               ⟨φL.symm (MvPolynomial.monomial m (g.coeff m)),
                ⟨hmon_pow m (g.coeff m) (Finset.mem_filter.mp hm).2,
                 hmon_deg m (g.coeff m) (by
                   simpa [Finsupp.weight_apply, Finsupp.sum] using
                     hg_hom (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hm).1))⟩, rfl⟩⟩ := by
        intro m hm
        have hm_supp := (Finset.mem_filter.mp hm).1
        have hm_inl := (Finset.mem_filter.mp hm).2
        have hm_deg : m.sum (fun _ k => k) = d := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using hg_hom (Finsupp.mem_support_iff.mp hm_supp)
        exact hmap_term m (g.coeff m) hm_deg hm_inl
      rw [← Finset.sum_attach (g.support.filter (fun m => inlDeg m = t))]
      have hterm_att : ∑ m ∈ (g.support.filter (fun m => inlDeg m = t)).attach,
          gradedPolyMap A I d t ht S hS (termOfMon m.1 (g.coeff m.1)) =
          Submodule.Quotient.mk (∑ m ∈ (g.support.filter (fun m => inlDeg m = t)).attach,
            (⟨Ideal.Quotient.mkₐ K (faceIdeal A T) (φL.symm (MvPolynomial.monomial m.1 (g.coeff m.1))),
              ⟨φL.symm (MvPolynomial.monomial m.1 (g.coeff m.1)),
               ⟨hmon_pow m.1 (g.coeff m.1) (Finset.mem_filter.mp m.2).2,
                hmon_deg m.1 (g.coeff m.1) (by
                  simpa [Finsupp.weight_apply, Finsupp.sum] using
                    hg_hom (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp m.2).1))⟩, rfl⟩⟩ :
              filtPolySub A I d t T)) := by
        change _ = (Submodule.mkQ (Submodule.comap (filtPolySub A I d t T).subtype
          (filtPolySub A I d (t + 1) T))) _
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => hterm_rw m.1 m.2
      rw [hterm_att]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      have hmk_sum : ∀ {α : Type} (s : Finset α) (f : α → SymmetricAlgebra K L),
          Ideal.Quotient.mk (faceIdeal A T) (∑ a ∈ s, f a) =
            ∑ a ∈ s, Ideal.Quotient.mk (faceIdeal A T) (f a) := fun s f => by
        refine Finset.induction_on s (by rw [Finset.sum_empty, Finset.sum_empty]; exact map_zero _)
          fun a s' ha ih => ?_
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]
      change ∑ m ∈ (g.support.filter (fun m => inlDeg m = t)).attach,
          Ideal.Quotient.mk (faceIdeal A T) (φL.symm (MvPolynomial.monomial m.1 (g.coeff m.1))) =
        Ideal.Quotient.mk (faceIdeal A T) (φL.symm gEq)
      rw [← hmk_sum, ← map_sum]
      congr 2
      dsimp only [gEq]
      exact Finset.sum_attach (g.support.filter (fun m => inlDeg m = t))
        (fun m => MvPolynomial.monomial m (g.coeff m))
    rw [hsum_eq]
    -- Finally show mk (φL.symm gEq) = mk x in filtQuot A I d t T!
    rw [Submodule.Quotient.eq]
    let gGt := g - gEq
    have hgGt_deg : φL.symm gGt ∈ symPow K L d := by
      rw [mem_symPow_iff_equivMvPolynomial K L (adaptedBasis A I hI S hS)]
      simp only [φL, AlgEquiv.apply_symm_apply]
      have hgEq_hom : gEq ∈ MvPolynomial.homogeneousSubmodule _ K d := by
        simpa [φL] using (mem_symPow_iff_equivMvPolynomial K L (adaptedBasis A I hI S hS) d (φL.symm gEq)).mp hgEq_deg
      exact Submodule.sub_mem _ hg_hom hgEq_hom
    have hgGt_pow : φL.symm gGt ∈ (spanIdeal A I) ^ (t + 1) := by
      have hmem : gGt ∈ Ideal.map φL.toRingHom ((spanIdeal A I) ^ (t + 1)) := by
        rw [Ideal.map_pow, map_spanIdeal_eq_inl A I hI S hS, mem_ideal_span_inl_pow_iff]
        intro m hm
        have hgGt_coeff : gGt.coeff m = g.coeff m - gEq.coeff m := by simp [gGt]
        rw [hgGt_coeff] at hm
        have hgEq_c : gEq.coeff m = if inlDeg m = t then g.coeff m else 0 := by
          dsimp only [gEq]
          rw [MvPolynomial.coeff_sum]
          by_cases hmt : inlDeg m = t
          · simp only [hmt, ↓reduceIte]
            by_cases hms : m ∈ g.support
            · rw [Finset.sum_eq_single m]
              · simp
              · intro m' _ hne; simp [MvPolynomial.coeff_monomial, hne]
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hms, hmt⟩) hnot
            · have h0 : g.coeff m = 0 := Finsupp.notMem_support_iff.mp hms
              rw [h0]
              refine Finset.sum_eq_zero fun m' hm' => ?_
              have hne : m' ≠ m := fun h => hms (h ▸ (Finset.mem_filter.mp hm').1)
              simp [MvPolynomial.coeff_monomial, hne]
          · simp only [hmt, ↓reduceIte]
            refine Finset.sum_eq_zero fun m' hm' => ?_
            have hne : m' ≠ m := fun h => hmt (h ▸ (Finset.mem_filter.mp hm').2)
            simp [MvPolynomial.coeff_monomial, hne]
        rw [hgEq_c] at hm
        split_ifs at hm with hmt
        · simp at hm
        · rw [sub_zero] at hm
          have hge := hg_pow m hm
          omega
      rw [Ideal.mem_map_iff_of_surjective φL.toRingHom φL.surjective] at hmem
      rcases hmem with ⟨z, hz, hzeq⟩
      exact (φL.injective (show φL z = φL (φL.symm gGt) by
        rw [φL.apply_symm_apply]; exact hzeq)) ▸ hz
    refine ⟨- φL.symm gGt, ⟨Submodule.neg_mem _ hgGt_pow, Submodule.neg_mem _ hgGt_deg⟩, ?_⟩
    change Ideal.Quotient.mk (faceIdeal A T) (- φL.symm gGt) =
      Ideal.Quotient.mk (faceIdeal A T) (φL.symm gEq) - Ideal.Quotient.mk (faceIdeal A T) x
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : φL (- φL.symm gGt - (φL.symm gEq - x)) ∈ Ideal.map φL.toRingHom (faceIdeal A T) := by
      rw [map_faceIdeal_union_eq_truncIdeal A I hI S hS, map_sub, map_sub, map_neg,
        map_sub, map_sub, φL.apply_symm_apply, φL.apply_symm_apply]
      have halg : - (g - gEq) - (gEq - φL x) = φL x - g := by ring
      rw [halg]
      exact truncReduce_sub_mem_truncIdeal bT (φL x)
    rw [Ideal.mem_map_iff_of_surjective φL.toRingHom φL.surjective] at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    exact (φL.injective hzeq) ▸ hz
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

/-- Linear equivalence version of `gradedPolyMap` for valid faces `S` of `A.contract I`. -/
noncomputable def gradedPolyEquiv (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I)
    (d t : ℕ) (ht : t ≤ d) (S : Finset (Fin (A.contract I).len)) (hS : IsFace (A.contract I) S) :
    fixedPolyDeg A I t ⊗[K] facePolyDeg (A.contract I) (d - t) S ≃ₗ[K]
      filtQuot A I d t (I ∪ S.image (contractEmb A I)) :=
  LinearEquiv.ofBijective (gradedPolyMap A I d t ht S hS)
    (gradedPolyMap_bijective A I hI d t ht S hS)

/-! ### Filtered Face Systems & Main Contraction Theorems -/

/-- `t`-th filtered `FaceSystem` of `fixedFaceSystem A I d k`. -/
noncomputable def filtFaceSystem (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ) :
    FaceSystem K (A.contract I).len where
  valid := IsFace (A.contract I)
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => filtPolySub A I d t (I ∪ S.image (contractEmb A I)) ⊗[K]
    faceExt A k (I ∪ S.image (contractEmb A I))
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => TensorProduct.map
    (filtPolyRes A I d t (Finset.union_subset_union_right (Finset.image_subset_image hST)))
    (faceExtRes A k (Finset.union_subset_union_right (Finset.image_subset_image hST)))
  res_id := fun S x => by
    have h : TensorProduct.map
        (filtPolyRes A I d t (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.refl S))))
        (faceExtRes A k (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.refl S)))) =
        LinearMap.id := by
      apply TensorProduct.ext'
      intro a b
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      · apply Subtype.ext; exact facePolyQuotRes_id_aux A _ a.1
      · exact faceExtRes_id A k _ b
    exact LinearMap.congr_fun h x
  res_comp := fun h₁ h₂ x => by
    have h : (TensorProduct.map
        (filtPolyRes A I d t (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) h₂)))
        (faceExtRes A k (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) h₂)))).comp
        (TensorProduct.map
          (filtPolyRes A I d t (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) h₁)))
          (faceExtRes A k (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) h₁)))) =
        TensorProduct.map
          (filtPolyRes A I d t (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.trans h₁ h₂))))
          (faceExtRes A k (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.trans h₁ h₂)))) := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
      congr 1
      · apply Subtype.ext
        exact facePolyQuotRes_comp_aux A
          (Finset.union_subset_union_right (s := I) (Finset.image_subset_image (f := contractEmb A I) h₁))
          (Finset.union_subset_union_right (s := I) (Finset.image_subset_image (f := contractEmb A I) h₂)) a.1
      · exact faceExtRes_comp A k
          (Finset.union_subset_union_right (s := I) (Finset.image_subset_image (f := contractEmb A I) h₁))
          (Finset.union_subset_union_right (s := I) (Finset.image_subset_image (f := contractEmb A I) h₂)) b
    exact LinearMap.congr_fun h x

/-- `t`-th graded quotient `FaceSystem` of `fixedFaceSystem A I d k`. -/
noncomputable def grFaceSystem (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ) :
    FaceSystem K (A.contract I).len where
  valid := IsFace (A.contract I)
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => filtQuot A I d t (I ∪ S.image (contractEmb A I)) ⊗[K]
    faceExt A k (I ∪ S.image (contractEmb A I))
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => TensorProduct.map
    (filtQuotRes A I d t (Finset.union_subset_union_right (Finset.image_subset_image hST)))
    (faceExtRes A k (Finset.union_subset_union_right (Finset.image_subset_image hST)))
  res_id := fun S x => by
    have h : TensorProduct.map
        (filtQuotRes A I d t (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.refl S))))
        (faceExtRes A k (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.refl S)))) =
        LinearMap.id := by
      apply TensorProduct.ext'
      intro a b
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, filtQuotRes_id, faceExtRes_id]
    exact LinearMap.congr_fun h x
  res_comp := fun h₁ h₂ x => by
    have h : (TensorProduct.map
        (filtQuotRes A I d t (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) h₂)))
        (faceExtRes A k (Finset.union_subset_union_right (s := I)
          (Finset.image_subset_image (f := contractEmb A I) h₂)))).comp
        (TensorProduct.map
          (filtQuotRes A I d t (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) h₁)))
          (faceExtRes A k (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) h₁)))) =
        TensorProduct.map
          (filtQuotRes A I d t (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.trans h₁ h₂))))
          (faceExtRes A k (Finset.union_subset_union_right (s := I)
            (Finset.image_subset_image (f := contractEmb A I) (Finset.Subset.trans h₁ h₂)))) := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, filtQuotRes_comp, faceExtRes_comp]
    exact LinearMap.congr_fun h x

omit [Module.Finite K L] in
private noncomputable def filtIncMap (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ)
    (S : Finset (Fin (A.contract I).len)) :
    (filtFaceSystem A I d k (t + 1)).term S →ₗ[K] (filtFaceSystem A I d k t).term S :=
  (Submodule.inclusion (filtPolySub_anti A I d (Nat.le_succ t) _)).rTensor
    (faceExt A k (I ∪ S.image (contractEmb A I)))

omit [Module.Finite K L] in
private noncomputable def filtProjMap (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ)
    (S : Finset (Fin (A.contract I).len)) :
    (filtFaceSystem A I d k t).term S →ₗ[K] (grFaceSystem A I d k t).term S :=
  (Submodule.mkQ _).rTensor (faceExt A k (I ∪ S.image (contractEmb A I)))

set_option maxHeartbeats 400000 in
omit [Module.Finite K L] in
private lemma filtIncMap_comm (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ)
    {S T : Finset (Fin (A.contract I).len)} (hST : S ⊆ T)
    (x : (filtFaceSystem A I d k (t + 1)).term S) :
    (filtFaceSystem A I d k t).res hST (filtIncMap A I d k t S x) =
      filtIncMap A I d k t T ((filtFaceSystem A I d k (t + 1)).res hST x) := by
  have hlin : ((filtFaceSystem A I d k t).res hST).comp (filtIncMap A I d k t S) =
      (filtIncMap A I d k t T).comp ((filtFaceSystem A I d k (t + 1)).res hST) := by
    apply TensorProduct.ext'
    intro a b
    let hsub := Finset.union_subset_union_right (s := I)
      (Finset.image_subset_image (f := contractEmb A I) hST)
    change TensorProduct.map (filtPolyRes A I d t hsub) (faceExtRes A k hsub)
        (LinearMap.rTensor _ (Submodule.inclusion _) (a ⊗ₜ[K] b)) =
      LinearMap.rTensor _ (Submodule.inclusion _)
        (TensorProduct.map (filtPolyRes A I d (t + 1) hsub) (faceExtRes A k hsub) (a ⊗ₜ[K] b))
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    refine congrArg (· ⊗ₜ[K] _) ?_
    apply Subtype.ext; rfl
  exact LinearMap.congr_fun hlin x

set_option maxHeartbeats 400000 in
omit [Module.Finite K L] in
private lemma filtProjMap_comm (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ)
    {S T : Finset (Fin (A.contract I).len)} (hST : S ⊆ T)
    (x : (filtFaceSystem A I d k t).term S) :
    (grFaceSystem A I d k t).res hST (filtProjMap A I d k t S x) =
      filtProjMap A I d k t T ((filtFaceSystem A I d k t).res hST x) := by
  have hlin : ((grFaceSystem A I d k t).res hST).comp (filtProjMap A I d k t S) =
      (filtProjMap A I d k t T).comp ((filtFaceSystem A I d k t).res hST) := by
    apply TensorProduct.ext'
    intro a b
    let hsub := Finset.union_subset_union_right (s := I)
      (Finset.image_subset_image (f := contractEmb A I) hST)
    change TensorProduct.map (filtQuotRes A I d t hsub) (faceExtRes A k hsub)
        (LinearMap.rTensor _ (Submodule.mkQ _) (a ⊗ₜ[K] b)) =
      LinearMap.rTensor _ (Submodule.mkQ _)
        (TensorProduct.map (filtPolyRes A I d t hsub) (faceExtRes A k hsub) (a ⊗ₜ[K] b))
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    refine congrArg (· ⊗ₜ[K] _) ?_
    exact filtQuotRes_mk A I d t hsub a
  exact LinearMap.congr_fun hlin x

set_option maxHeartbeats 400000 in
omit [Module.Finite K L] in
private lemma filtFace_ses_pointwise (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ)
    (S : Finset (Fin (A.contract I).len)) :
    Function.Injective (filtIncMap A I d k t S) ∧
    Function.Surjective (filtProjMap A I d k t S) ∧
    ∀ x : (filtFaceSystem A I d k t).term S,
      filtProjMap A I d k t S x = 0 ↔
        ∃ a : (filtFaceSystem A I d k (t + 1)).term S, filtIncMap A I d k t S a = x := by
  refine rTensor_shortExact
    (Submodule.inclusion (filtPolySub_anti A I d (Nat.le_succ t) _))
    (Submodule.mkQ _) (Submodule.inclusion_injective _) ?_ ?_
  · exact Submodule.Quotient.mk_surjective _
  · intro x
    rw [show (Submodule.mkQ _ x = 0) ↔ x ∈ Submodule.comap (filtPolySub A I d t _).subtype
        (filtPolySub A I d (t + 1) _) from Submodule.Quotient.mk_eq_zero _]
    constructor
    · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact a.2

private lemma exists_ses_of_facewise {K' : Type uK} [Field K'] {n : ℕ}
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

set_option maxHeartbeats 400000 in
omit [Module.Finite K L] in
/-- Short exact sequence `0 → filtFaceSystem (t+1) → filtFaceSystem t → grFaceSystem t → 0`. -/
lemma exists_ses_filtFace (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t : ℕ) :
    ∃ (f : CochainMap (filtFaceSystem A I d k (t + 1)).toCochainComplex
        (filtFaceSystem A I d k t).toCochainComplex)
      (g : CochainMap (filtFaceSystem A I d k t).toCochainComplex
        (grFaceSystem A I d k t).toCochainComplex),
      IsShortExact f g :=
  exists_ses_of_facewise rfl rfl
    (filtIncMap A I d k t) (filtProjMap A I d k t)
    (filtIncMap_comm A I d k t) (filtProjMap_comm A I d k t)
    (fun S _ => filtFace_ses_pointwise A I d k t S)

/-- Helper FaceSystem for `V₀ ⊗ faceTerm (A.contract I) (d - t) k S`. -/
noncomputable def tensorFaceSystem (A : WeightedList K L) (I : Finset (Fin A.len))
    (d k t : ℕ) : FaceSystem K (A.contract I).len where
  valid := IsFace (A.contract I)
  convex := fun _ hU _ hTU => hU.subset hTU
  term := fun S => fixedPolyDeg A I t ⊗[K] faceTerm (A.contract I) (d - t) k S
  addCommGroup := fun _ => inferInstance
  module := fun _ => inferInstance
  res := fun hST => (faceTermRes (A.contract I) (d - t) k hST).lTensor (fixedPolyDeg A I t)
  res_id := fun S x => by
    have h : (faceTermRes (A.contract I) (d - t) k (Finset.Subset.refl S)).lTensor (fixedPolyDeg A I t) =
        LinearMap.id := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.lTensor_tmul, LinearMap.id_apply, faceTermRes_id]
    exact LinearMap.congr_fun h x
  res_comp := fun h₁ h₂ x => by
    have h : ((faceTermRes (A.contract I) (d - t) k h₂).lTensor (fixedPolyDeg A I t)).comp
        ((faceTermRes (A.contract I) (d - t) k h₁).lTensor (fixedPolyDeg A I t)) =
        (faceTermRes (A.contract I) (d - t) k (Finset.Subset.trans h₁ h₂)).lTensor (fixedPolyDeg A I t) := by
      apply TensorProduct.ext'
      intro a b
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, faceTermRes_comp]
    exact LinearMap.congr_fun h x

set_option maxHeartbeats 600000 in
/-- Step 4a helper: `tensorFaceSystem` ≃ `grFaceSystem`. -/
lemma hasNonzeroCohom_tensorFaceSystem_of_gr
    (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I) (d k t ℓ : ℕ)
    (ht_le : t ≤ d)
    (hgr : HasNonzeroCohom (grFaceSystem A I d k t).toCochainComplex ℓ) :
    HasNonzeroCohom (tensorFaceSystem A I d k t).toCochainComplex ℓ := by
  let V₀ := fixedPolyDeg A I t
  let eFace : ∀ (S : Finset (Fin (A.contract I).len)) (_hS : IsFace (A.contract I) S),
      (tensorFaceSystem A I d k t).term S ≃ₗ[K] (grFaceSystem A I d k t).term S := fun S hS =>
    (TensorProduct.assoc K V₀ (facePolyDeg (A.contract I) (d - t) S)
        (faceExt (A.contract I) k S)).symm.trans
      (TensorProduct.congr (gradedPolyEquiv A I hI d t ht_le S hS)
        (contractExtEquiv A I k S).symm)
  let E : ∀ j, (tensorFaceSystem A I d k t).toCochainComplex.obj j ≃ₗ[K]
      (grFaceSystem A I d k t).toCochainComplex.obj j := fun j =>
    { toFun := fun x S => eFace S.1 S.2.2 (x S)
      invFun := fun y S => (eFace S.1 S.2.2).symm (y S)
      left_inv := fun x => by funext S; simp
      right_inv := fun y => by funext S; simp
      map_add' := fun x y => by funext S; exact map_add (eFace S.1 S.2.2) _ _
      map_smul' := fun c x => by funext S; exact map_smul (eFace S.1 S.2.2) c _ }
  refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mpr hgr
  intro j x
  funext T
  have hten_valid : ∀ S, (tensorFaceSystem A I d k t).valid S ↔ IsFace (A.contract I) S := fun _ => Iff.rfl
  change (∑ i ∈ T.1.attach,
    if h : IsFace (A.contract I) (T.1.erase i.1) then
      faceSign K T.1 i.1 • (grFaceSystem A I d k t).res (Finset.erase_subset i.1 T.1)
        (eFace (T.1.erase i.1) h (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, (hten_valid _).mpr h⟩))
    else 0) =
    (eFace T.1 T.2.2).toLinearMap (∑ i ∈ T.1.attach,
      if h : IsFace (A.contract I) (T.1.erase i.1) then
        faceSign K T.1 i.1 • (tensorFaceSystem A I d k t).res (Finset.erase_subset i.1 T.1)
          (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, (hten_valid _).mpr h⟩)
      else 0)
  rw [map_sum (eFace T.1 T.2.2).toLinearMap]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : IsFace (A.contract I) (T.1.erase i.1)
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
      LinearMap.map_smul (eFace T.1 T.2.2).toLinearMap]
    congr 1
    have hlin : ((grFaceSystem A I d k t).res (Finset.erase_subset i.1 T.1)).comp
        (eFace (T.1.erase i.1) h).toLinearMap =
        (eFace T.1 T.2.2).toLinearMap.comp
          ((tensorFaceSystem A I d k t).res (Finset.erase_subset i.1 T.1)) := by
      apply TensorProduct.ext'
      intro a bc
      have hlin2 : (((grFaceSystem A I d k t).res (Finset.erase_subset i.1 T.1)).comp
          (eFace (T.1.erase i.1) h).toLinearMap).comp (TensorProduct.mk K V₀ _ a) =
          ((eFace T.1 T.2.2).toLinearMap.comp
            ((tensorFaceSystem A I d k t).res (Finset.erase_subset i.1 T.1))).comp
            (TensorProduct.mk K V₀ _ a) := by
        apply TensorProduct.ext'
        intro b c
        have hExt : faceExtRes A k (Finset.union_subset_union_right
              (Finset.image_subset_image (Finset.erase_subset i.1 T.1)))
            ((contractExtEquiv A I k (T.1.erase i.1)).symm c) =
            (contractExtEquiv A I k T.1).symm
              (faceExtRes (A.contract I) k (Finset.erase_subset i.1 T.1) c) := by
          apply (contractExtEquiv A I k T.1).injective
          rw [← contractExtEquiv_comm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        change TensorProduct.map (filtQuotRes A I d t _) (faceExtRes A k _)
            (gradedPolyMap A I d t ht_le (T.1.erase i.1) h (a ⊗ₜ[K] b) ⊗ₜ[K]
              (contractExtEquiv A I k (T.1.erase i.1)).symm c) =
          gradedPolyMap A I d t ht_le T.1 T.2.2
            (a ⊗ₜ[K] facePolyDegRes (A.contract I) (d - t) (Finset.erase_subset i.1 T.1) b) ⊗ₜ[K]
            (contractExtEquiv A I k T.1).symm
              (faceExtRes (A.contract I) k (Finset.erase_subset i.1 T.1) c)
        rw [TensorProduct.map_tmul, hExt, gradedPolyMap_comm A I d t ht_le h T.2.2
          (Finset.erase_subset i.1 T.1) (a ⊗ₜ[K] b), LinearMap.lTensor_tmul]
      exact LinearMap.congr_fun hlin2 bc
    exact LinearMap.congr_fun hlin (x ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, (hten_valid _).mpr h⟩)
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
      LinearMap.map_zero (eFace T.1 T.2.2).toLinearMap]

set_option maxHeartbeats 800000 in
omit [Module.Finite K L] in
/-- Step 4b helper: `CochainComplex.tensorLeft V₀ (faceComplex (A.contract I) (d - t) k)` ≃ `tensorFaceSystem`. -/
lemma hasNonzeroCohom_tensorLeft_of_tensorFaceSystem
    (A : WeightedList K L) (I : Finset (Fin A.len)) (d k t ℓ : ℕ)
    (htensor_gr : HasNonzeroCohom (tensorFaceSystem A I d k t).toCochainComplex ℓ) :
    HasNonzeroCohom (CochainComplex.tensorLeft (fixedPolyDeg A I t)
      (faceComplex (A.contract I) (d - t) k)) ℓ := by
  let V₀ := fixedPolyDeg A I t
  let Fcon := faceSystem (A.contract I) (d - t) k
  let C_con := Fcon.toCochainComplex
  have hvalid_iff : ∀ S, Fcon.valid S ↔ (tensorFaceSystem A I d k t).valid S := fun _ => Iff.rfl
  let Φ : ∀ j, (V₀ ⊗[K] (∀ S : Fcon.ValidFace j, faceTerm (A.contract I) (d - t) k S.1)) →ₗ[K]
      (∀ S : (tensorFaceSystem A I d k t).ValidFace j,
        V₀ ⊗[K] faceTerm (A.contract I) (d - t) k S.1) :=
    fun j => TensorProduct.lift (LinearMap.mk₂ K
      (fun v f S => v ⊗ₜ[K] f ⟨S.1, S.2.1, (hvalid_iff S.1).mpr S.2.2⟩)
      (fun v₁ v₂ f => by funext S; exact TensorProduct.add_tmul v₁ v₂ _)
      (fun c v f => by funext S; exact TensorProduct.smul_tmul' c v _)
      (fun v f₁ f₂ => by funext S; exact TensorProduct.tmul_add v _ _)
      (fun c v f => by funext S; exact TensorProduct.tmul_smul c v _))
  have hΦ_bij : ∀ j, Function.Bijective (Φ j) := by
    intro j
    let ind : ∀ (S : Fcon.ValidFace j),
        faceTerm (A.contract I) (d - t) k S.1 →ₗ[K]
          (∀ T : Fcon.ValidFace j, faceTerm (A.contract I) (d - t) k T.1) := fun S =>
      { toFun := fun x T => if h : T = S then h ▸ x else 0
        map_add' := fun x y => by
          funext T
          change (if h : T = S then h ▸ (x + y) else 0) =
            (if h : T = S then h ▸ x else 0) + (if h : T = S then h ▸ y else 0)
          by_cases h : T = S
          · subst h; simp
          · simp [h]
        map_smul' := fun c x => by
          funext T
          change (if h : T = S then h ▸ (c • x) else 0) =
            c • (if h : T = S then h ▸ x else 0)
          by_cases h : T = S
          · subst h; simp
          · simp [h] }
    let Ψ : (∀ S : (tensorFaceSystem A I d k t).ValidFace j,
        V₀ ⊗[K] faceTerm (A.contract I) (d - t) k S.1) →ₗ[K]
        (V₀ ⊗[K] (∀ S : Fcon.ValidFace j, faceTerm (A.contract I) (d - t) k S.1)) :=
      ∑ S : Fcon.ValidFace j,
        ((ind S).lTensor V₀).comp
          (LinearMap.proj (R := K) (⟨S.1, S.2.1, (hvalid_iff S.1).mp S.2.2⟩ :
            (tensorFaceSystem A I d k t).ValidFace j))
    have hΨ_apply : ∀ g, Ψ g = ∑ S : Fcon.ValidFace j,
        (ind S).lTensor V₀ (g ⟨S.1, S.2.1, (hvalid_iff S.1).mp S.2.2⟩) := fun g => by
      simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have hleft_lin : Ψ.comp (Φ j) = LinearMap.id := by
      apply TensorProduct.ext'
      intro v f
      change Ψ (Φ j (v ⊗ₜ[K] f)) = v ⊗ₜ[K] f
      rw [hΨ_apply]
      have hterm : ∀ S : Fcon.ValidFace j,
          (ind S).lTensor V₀ (Φ j (v ⊗ₜ[K] f) ⟨S.1, S.2.1, (hvalid_iff S.1).mp S.2.2⟩) =
          v ⊗ₜ[K] ind S (f S) := fun S => by
        change (ind S).lTensor V₀ (v ⊗ₜ[K] f S) = v ⊗ₜ[K] ind S (f S)
        exact LinearMap.lTensor_tmul V₀ (ind S) v (f S)
      simp_rw [hterm]
      rw [← TensorProduct.tmul_sum]
      congr 1
      funext T
      rw [Finset.sum_apply, Finset.sum_eq_single T]
      · simp [ind]
      · intro S _ hne; simp [ind, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ T) h
    have hright : Function.RightInverse Ψ (Φ j) := by
      intro g
      funext T
      let T' : Fcon.ValidFace j := ⟨T.1, T.2.1, (hvalid_iff T.1).mpr T.2.2⟩
      change (Φ j (Ψ g)) T = g T
      rw [hΨ_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single T']
      · have hlin : ((LinearMap.proj T).comp (Φ j)).comp ((ind T').lTensor V₀) = LinearMap.id := by
          apply TensorProduct.ext'
          intro v x
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.lTensor_tmul,
            LinearMap.id_apply, Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          simp [ind, T']
        exact LinearMap.congr_fun hlin (g T)
      · intro S _ hne
        have hlin : ((LinearMap.proj T).comp (Φ j)).comp ((ind S).lTensor V₀) = 0 := by
          apply TensorProduct.ext'
          intro v x
          simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.lTensor_tmul,
            LinearMap.zero_apply, Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          have hTne : T' ≠ S := hne.symm
          change v ⊗ₜ[K] (if h : T' = S then h ▸ x else 0) = 0
          rw [dite_eq_right_of_eq_false (eq_false hTne), TensorProduct.tmul_zero]
        exact LinearMap.congr_fun hlin (g ⟨S.1, S.2.1, (hvalid_iff S.1).mp S.2.2⟩)
      · intro h; exact absurd (Finset.mem_univ T') h
    exact ⟨Function.LeftInverse.injective (f := Φ j) (g := Ψ) (fun x => by
      have h := LinearMap.congr_fun hleft_lin x
      rwa [LinearMap.comp_apply, LinearMap.id_apply] at h), hright.surjective⟩
  let E : ∀ j, (CochainComplex.tensorLeft V₀ C_con).obj j ≃ₗ[K]
      (tensorFaceSystem A I d k t).toCochainComplex.obj j := fun j =>
    LinearEquiv.ofBijective (Φ j) (hΦ_bij j)
  refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ ℓ).mpr htensor_gr
  intro j z
  have hlin : ((tensorFaceSystem A I d k t).toCochainComplex.d j).comp (E j).toLinearMap =
      (E (j + 1)).toLinearMap.comp ((CochainComplex.tensorLeft V₀ C_con).d j) := by
    apply TensorProduct.ext'
    intro v f
    funext T
    change ((tensorFaceSystem A I d k t).toCochainComplex.d j) (E j (v ⊗ₜ[K] f)) T =
      (E (j + 1) (v ⊗ₜ[K] (C_con.d j f))) T
    rw [FaceSystem.toCochainComplex_d_apply]
    change (∑ i ∈ T.1.attach,
      if h : IsFace (A.contract I) (T.1.erase i.1) then
        faceSign K T.1 i.1 • (v ⊗ₜ[K] faceTermRes (A.contract I) (d - t) k (Finset.erase_subset i.1 T.1)
          (f ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, h⟩))
      else 0) =
      v ⊗ₜ[K] (∑ i ∈ T.1.attach,
        if h : IsFace (A.contract I) (T.1.erase i.1) then
          faceSign K T.1 i.1 • faceTermRes (A.contract I) (d - t) k (Finset.erase_subset i.1 T.1)
            (f ⟨T.1.erase i.1, FaceSystem.card_erase_of_valid T i, h⟩)
        else 0)
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : IsFace (A.contract I) (T.1.erase i.1)
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
        TensorProduct.tmul_smul]
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
        TensorProduct.tmul_zero]
  exact LinearMap.congr_fun hlin z

omit [Module.Finite K L] in
lemma filtPolyRes_zero_eq_facePolyDegRes (A : WeightedList K L) (I : Finset (Fin A.len)) (d : ℕ)
    {T₁ T₂ : Finset (Fin A.len)} (hT : T₁ ⊆ T₂) (a : filtPolySub A I d 0 T₁) :
    facePolyDegRes A d hT (LinearEquiv.ofEq (filtPolySub A I d 0 T₁) (facePolyDeg A d T₁)
        (filtPolySub_zero A I d T₁) a) =
      LinearEquiv.ofEq (filtPolySub A I d 0 T₂) (facePolyDeg A d T₂)
        (filtPolySub_zero A I d T₂) (filtPolyRes A I d 0 hT a) := by
  apply Subtype.ext; rfl

set_option maxHeartbeats 400000 in
/-- **Contraction Theorem (Fixed-Face Version, eq. 3.5 of `main.tex`)**:
If `H^ℓ(fixedFaceComplex A I d k) ≠ 0` for a face `I` of `A`, then there exists `t ≤ d`
with `H^ℓ(C_{d - t, k}(A / I; L / W_I)) ≠ 0`. -/
theorem hasNonzeroCohom_contract_of_fixedFace
    (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I) (d k ℓ : ℕ)
    (hH : HasNonzeroCohom (fixedFaceComplex A I d k) ℓ) :
    ∃ t ≤ d, HasNonzeroCohom (faceComplex (A.contract I) (d - t) k) ℓ := by
  -- Step 1: Transfer from fixedFaceComplex to filtFaceSystem 0
  have h0 : HasNonzeroCohom (filtFaceSystem A I d k 0).toCochainComplex ℓ := by
    let e0 : ∀ S : Finset (Fin (A.contract I).len),
        (filtFaceSystem A I d k 0).term S ≃ₗ[K] (fixedFaceSystem A I d k).term S :=
      fun S => TensorProduct.congr
        (LinearEquiv.ofEq _ _ (filtPolySub_zero A I d _))
        (LinearEquiv.refl K _)
    refine (FaceSystem.hasNonzeroCohom_iff_of_facewise
      (F := filtFaceSystem A I d k 0) (G := fixedFaceSystem A I d k) rfl e0 ?_ ℓ).mpr hH
    intro S T hST x
    have hlin : ((fixedFaceSystem A I d k).res hST).comp (e0 S).toLinearMap =
        (e0 T).toLinearMap.comp ((filtFaceSystem A I d k 0).res hST) := by
      apply TensorProduct.ext'
      intro a b
      have hL : ((fixedFaceSystem A I d k).res hST) (e0 S (a ⊗ₜ[K] b)) =
          facePolyDegRes A d (Finset.union_subset_union_right (s := I)
              (Finset.image_subset_image (f := contractEmb A I) hST))
            (LinearEquiv.ofEq (filtPolySub A I d 0 (I ∪ S.image (contractEmb A I)))
              (facePolyDeg A d (I ∪ S.image (contractEmb A I))) (filtPolySub_zero A I d _) a) ⊗ₜ[K]
          faceExtRes A k (Finset.union_subset_union_right (s := I)
              (Finset.image_subset_image (f := contractEmb A I) hST)) b := by
        change TensorProduct.map (facePolyDegRes A d _) (faceExtRes A k _)
          ((TensorProduct.congr (LinearEquiv.ofEq _ _ (filtPolySub_zero A I d _))
            (LinearEquiv.refl K _)) (a ⊗ₜ[K] b)) = _
        rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul]
      have hR : e0 T (((filtFaceSystem A I d k 0).res hST) (a ⊗ₜ[K] b)) =
          LinearEquiv.ofEq (filtPolySub A I d 0 (I ∪ T.image (contractEmb A I)))
            (facePolyDeg A d (I ∪ T.image (contractEmb A I))) (filtPolySub_zero A I d _)
            (filtPolyRes A I d 0 (Finset.union_subset_union_right (s := I)
              (Finset.image_subset_image (f := contractEmb A I) hST)) a) ⊗ₜ[K]
          faceExtRes A k (Finset.union_subset_union_right (s := I)
              (Finset.image_subset_image (f := contractEmb A I) hST)) b := by
        change (TensorProduct.congr (LinearEquiv.ofEq _ _ (filtPolySub_zero A I d _))
          (LinearEquiv.refl K _)) (TensorProduct.map (filtPolyRes A I d 0 _) (faceExtRes A k _)
            (a ⊗ₜ[K] b)) = _
        rw [TensorProduct.map_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      change ((fixedFaceSystem A I d k).res hST) (e0 S (a ⊗ₜ[K] b)) =
        e0 T (((filtFaceSystem A I d k 0).res hST) (a ⊗ₜ[K] b))
      rw [hL, hR, filtPolyRes_zero_eq_facePolyDegRes]
    exact LinearMap.congr_fun hlin x
  -- Step 2: filtFaceSystem (d + 1) has zero cohomology
  have htop : ¬ HasNonzeroCohom (filtFaceSystem A I d k (d + 1)).toCochainComplex ℓ := by
    apply CochainComplex.not_hasNonzeroCohom_of_subsingleton
    intro j
    refine ⟨fun x y => ?_⟩
    funext S
    have hbot := filtPolySub_top_zero A I hI d S.1 S.2.2
    have hsub : Subsingleton (filtPolySub A I d (d + 1) (I ∪ S.1.image (contractEmb A I))) := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      have ha : a.1 = 0 := (Submodule.mem_bot K).mp (hbot ▸ a.2)
      have hb : b.1 = 0 := (Submodule.mem_bot K).mp (hbot ▸ b.2)
      rw [ha, hb]
    have hterm0 : ∀ z : filtPolySub A I d (d + 1) (I ∪ S.1.image (contractEmb A I)) ⊗[K]
        faceExt A k (I ∪ S.1.image (contractEmb A I)), z = 0 := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        have ha : a = 0 := Subsingleton.elim a 0
        rw [ha, TensorProduct.zero_tmul]
      | add u v hu hv => rw [hu, hv, add_zero]
    exact (hterm0 (x S)).trans (hterm0 (y S)).symm
  -- Step 3: Find t ≤ d with HasNonzeroCohom (grFaceSystem A I d k t) ℓ
  have hex_gr : ∀ m : ℕ, m ≤ d + 1 →
      HasNonzeroCohom (filtFaceSystem A I d k (d + 1 - m)).toCochainComplex ℓ →
      ∃ t, d + 1 - m ≤ t ∧ t ≤ d ∧ HasNonzeroCohom (grFaceSystem A I d k t).toCochainComplex ℓ := by
    intro m
    induction m with
    | zero =>
      intro _ h
      exact absurd (by simpa using h) htop
    | succ m ih =>
      intro hm h
      set t := d + 1 - (m + 1)
      have ht_succ : t + 1 = d + 1 - m := by omega
      obtain ⟨f, g, hses⟩ := exists_ses_filtFace A I d k t
      rcases CochainComplex.hasNonzeroCohom_middle_of_ses hses h with hsub | hgr
      · obtain ⟨t', ht'1, ht'2, hgt'⟩ := ih (by omega) (ht_succ ▸ hsub)
        exact ⟨t', by omega, ht'2, hgt'⟩
      · exact ⟨t, le_rfl, by omega, hgr⟩
  obtain ⟨t, _, ht_le, hgr⟩ := hex_gr (d + 1) le_rfl (by simpa using h0)
  -- Step 4: Identify grFaceSystem A I d k t with fixedPolyDeg A I t ⊗ faceComplex (A.contract I) (d - t) k!
  refine ⟨t, ht_le, ?_⟩
  have htensor_gr := hasNonzeroCohom_tensorFaceSystem_of_gr A I hI d k t ℓ ht_le hgr
  have htensor_left := hasNonzeroCohom_tensorLeft_of_tensorFaceSystem A I d k t ℓ htensor_gr
  exact CochainComplex.hasNonzeroCohom_of_tensorLeft (fixedPolyDeg A I t)
    (faceComplex (A.contract I) (d - t) k) htensor_left

omit [Module.Finite K L] in
/-- Sign tracking inversions between `I` and `S.image (contractEmb A I)` for `SubI ≃ fixedFace`. -/
noncomputable def crossSign (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) : K :=
  (-1 : K) ^ (∑ j ∈ S, (I.filter (fun i => contractEmb A I j < i)).card)

omit [Module.Finite K L] in
lemma crossSign_mul_self (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) :
    crossSign A I S * crossSign A I S = 1 := by
  unfold crossSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

omit [Module.Finite K L] in
lemma crossSign_faceSign (A : WeightedList K L) (I : Finset (Fin A.len))
    (S : Finset (Fin (A.contract I).len)) {r : Fin (A.contract I).len} (hr : r ∈ S) :
    faceSign K S r * crossSign A I (S.erase r) =
      crossSign A I S * (-1 : K) ^ I.card *
        faceSign K (I ∪ S.image (contractEmb A I)) (contractEmb A I r) := by
  have hnotI : contractEmb A I r ∉ I := contractEmb_notMem A I r
  have hI_split : (I.filter (· < contractEmb A I r)).card +
      (I.filter (fun i => contractEmb A I r < i)).card = I.card := by
    have hdisj : Disjoint (I.filter (· < contractEmb A I r))
        (I.filter (fun i => contractEmb A I r < i)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hunion : I.filter (· < contractEmb A I r) ∪
        I.filter (fun i => contractEmb A I r < i) = I := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hne : x ≠ contractEmb A I r := fun h => hnotI (h ▸ hx)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact Or.inr ⟨hx, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hT_filt : ((I ∪ S.image (contractEmb A I)).filter (· < contractEmb A I r)).card =
      (I.filter (· < contractEmb A I r)).card + (S.filter (· < r)).card := by
    have hdisj : Disjoint (I.filter (· < contractEmb A I r))
        ((S.image (contractEmb A I)).filter (· < contractEmb A I r)) := by
      rw [Finset.disjoint_left]
      intro x hxI hxS
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hxS).1 with ⟨j, _, rfl⟩
      exact contractEmb_notMem A I j (Finset.mem_filter.mp hxI).1
    have h1 : (I ∪ S.image (contractEmb A I)).filter (· < contractEmb A I r) =
        I.filter (· < contractEmb A I r) ∪
        (S.image (contractEmb A I)).filter (· < contractEmb A I r) := Finset.filter_union _ _ _
    have h2 : (S.image (contractEmb A I)).filter (· < contractEmb A I r) =
        (S.filter (· < r)).image (contractEmb A I) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
        exact ⟨j, ⟨hj, (contractEmb A I).lt_iff_lt.mp hlt⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hlt⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, (contractEmb A I).lt_iff_lt.mpr hlt⟩
    rw [h1, Finset.card_union_of_disjoint hdisj, h2,
      Finset.card_image_of_injective _ (contractEmb A I).injective]
  have hsum_erase : ∑ j ∈ S, (I.filter (fun i => contractEmb A I j < i)).card =
      (I.filter (fun i => contractEmb A I r < i)).card +
        ∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card :=
    (Finset.add_sum_erase S _ hr).symm
  unfold faceSign crossSign
  rw [hT_filt, hsum_erase]
  have hlhs : (-1 : K) ^ (S.filter (· < r)).card *
      (-1 : K) ^ (∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card) =
      (-1 : K) ^ ((S.filter (· < r)).card +
        ∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card) := (pow_add _ _ _).symm
  have hrhs : (-1 : K) ^ ((I.filter (fun i => contractEmb A I r < i)).card +
        ∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card) *
      (-1 : K) ^ I.card *
      (-1 : K) ^ ((I.filter (· < contractEmb A I r)).card + (S.filter (· < r)).card) =
      (-1 : K) ^ ((I.filter (fun i => contractEmb A I r < i)).card +
        ∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card + I.card +
        ((I.filter (· < contractEmb A I r)).card + (S.filter (· < r)).card)) := by
    rw [← pow_add, ← pow_add]
  have hexp : (I.filter (fun i => contractEmb A I r < i)).card +
      (∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card) + I.card +
      ((I.filter (· < contractEmb A I r)).card + (S.filter (· < r)).card) =
      ((S.filter (· < r)).card +
        ∑ j ∈ S.erase r, (I.filter (fun i => contractEmb A I j < i)).card) + 2 * I.card := by
    omega
  rw [hlhs, hrhs, hexp, pow_add _ _ (2 * I.card), pow_mul]
  norm_num

set_option maxHeartbeats 800000 in
/-- **Contraction Theorem (Subcomplex Version)**:
For a face `I` of `A`, let `SubI` be the upward-closed subcomplex of `faceComplex A d k` on faces
containing `I`. If `H^ℓ(SubI) ≠ 0`, then `I.card ≤ ℓ` and there exists `t ≤ d` such that
`H^{ℓ - I.card}(C_{d - t, k}(A / I; L / W_I)) ≠ 0`. -/
theorem hasNonzeroCohom_contract_of_subContains
    (A : WeightedList K L) (I : Finset (Fin A.len)) (hI : IsFace A I) (d k ℓ : ℕ)
    (hH : HasNonzeroCohom
      ((faceSystem A d k).subOfUpward (fun S => I ⊆ S) (fun hST hIS => hIS.trans hST)).toCochainComplex ℓ) :
    I.card ≤ ℓ ∧ ∃ t ≤ d, HasNonzeroCohom (faceComplex (A.contract I) (d - t) k) (ℓ - I.card) := by
  set SubI := (faceSystem A d k).subOfUpward (fun S => I ⊆ S) (fun hST hIS => hIS.trans hST)
  have hvan : ∀ j < I.card, Subsingleton (SubI.toCochainComplex.obj j) := by
    intro j hj
    refine ⟨fun x y => ?_⟩
    funext T
    have hcard_le : I.card ≤ T.1.card := Finset.card_le_card T.2.2.2
    rw [T.2.1] at hcard_le
    omega
  obtain ⟨hle, hshift⟩ := CochainComplex.hasNonzeroCohom_shiftSign SubI.toCochainComplex I.card hvan hH
  refine ⟨hle, ?_⟩
  apply hasNonzeroCohom_contract_of_fixedFace A I hI d k (ℓ - I.card)
  have hdisj : ∀ S : Finset (Fin (A.contract I).len), Disjoint I (S.image (contractEmb A I)) := by
    intro S; rw [Finset.disjoint_left]
    intro x hxI hxS
    rcases Finset.mem_image.mp hxS with ⟨j, _, rfl⟩
    exact contractEmb_notMem A I j hxI
  have hcard_union : ∀ S : Finset (Fin (A.contract I).len),
      (I ∪ S.image (contractEmb A I)).card = I.card + S.card := fun S => by
    rw [Finset.card_union_of_disjoint (hdisj S),
      Finset.card_image_of_injective S (contractEmb A I).injective]
  -- Cast-free linear map Φ j : (SubI.shiftSign I.card).obj j →ₗ[K] (fixedFaceSystem A I d k).toCochainComplex.obj j
  let Φ : ∀ j, (SubI.toCochainComplex.shiftSign I.card).obj j →ₗ[K]
      (fixedFaceSystem A I d k).toCochainComplex.obj j := fun j =>
    { toFun := fun y S =>
        crossSign A I S.1 •
          y ⟨I ∪ S.1.image (contractEmb A I), by rw [hcard_union, S.2.1],
            (isFace_contract_iff A hI S.1).mp (show IsFace (A.contract I) S.1 from S.2.2),
            Finset.subset_union_left⟩
      map_add' := fun y₁ y₂ => by
        funext S
        let T' : SubI.ValidFace (I.card + j) :=
          ⟨I ∪ S.1.image (contractEmb A I), by rw [hcard_union, S.2.1],
            (isFace_contract_iff A hI S.1).mp (show IsFace (A.contract I) S.1 from S.2.2),
            Finset.subset_union_left⟩
        change crossSign A I S.1 • (y₁ T' + y₂ T') =
          crossSign A I S.1 • y₁ T' + crossSign A I S.1 • y₂ T'
        rw [smul_add]
      map_smul' := fun c y => by
        funext S
        let T' : SubI.ValidFace (I.card + j) :=
          ⟨I ∪ S.1.image (contractEmb A I), by rw [hcard_union, S.2.1],
            (isFace_contract_iff A hI S.1).mp (show IsFace (A.contract I) S.1 from S.2.2),
            Finset.subset_union_left⟩
        change crossSign A I S.1 • (c • y T') = c • (crossSign A I S.1 • y T')
        rw [smul_comm] }
  have hbij : ∀ j, Function.Bijective (Φ j) := by
    intro j
    constructor
    · intro y₁ y₂ hy
      funext T
      obtain ⟨S, hT_eq, hS_face⟩ := exists_face_contract_of_contains A T.2.2.2 T.2.2.1
      have hScard : S.card = j := by
        have h1 := hcard_union S
        rw [← hT_eq, T.2.1] at h1
        omega
      let T' : SubI.ValidFace (I.card + j) :=
        ⟨I ∪ S.image (contractEmb A I), by rw [hcard_union, hScard],
          (isFace_contract_iff A hI S).mp hS_face, Finset.subset_union_left⟩
      have hpt := congr_fun hy ⟨S, hScard, hS_face⟩
      change crossSign A I S • y₁ T' = crossSign A I S • y₂ T' at hpt
      have hpt2 := congrArg (crossSign A I S • ·) hpt
      simp only [smul_smul, crossSign_mul_self, one_smul] at hpt2
      have hTeq : T' = T := Subtype.ext hT_eq.symm
      exact hTeq ▸ hpt2
    · intro x
      let x' : ∀ S : (fixedFaceSystem A I d k).ValidFace j,
          faceTerm A d k (I ∪ S.1.image (contractEmb A I)) := x
      have hex : ∀ T : SubI.ValidFace (I.card + j), ∃ v : faceTerm A d k T.1,
          ∀ (S : Finset (Fin (A.contract I).len)) (hScard : S.card = j)
            (hSface : IsFace (A.contract I) S) (hEq : I ∪ S.image (contractEmb A I) = T.1),
            crossSign A I S • (hEq.symm ▸ v : faceTerm A d k (I ∪ S.image (contractEmb A I))) =
              x' ⟨S, hScard, hSface⟩ := by
        intro T
        obtain ⟨S₀, hT_eq, hS₀_face⟩ := exists_face_contract_of_contains A T.2.2.2 T.2.2.1
        have hS₀_card : S₀.card = j := by
          have h1 := hcard_union S₀
          rw [← hT_eq, T.2.1] at h1
          omega
        have hS₀_val : (fixedFaceSystem A I d k).valid S₀ := hS₀_face
        refine ⟨hT_eq.symm ▸ (crossSign A I S₀ • x' ⟨S₀, hS₀_card, hS₀_val⟩), ?_⟩
        intro S hScard hSface hEq
        have hSS₀ : S = S₀ := by
          ext r
          have hmem : contractEmb A I r ∈ I ∪ S.image (contractEmb A I) ↔
              contractEmb A I r ∈ I ∪ S₀.image (contractEmb A I) := by rw [hEq, hT_eq]
          simp only [Finset.mem_union, contractEmb_notMem, false_or, Finset.mem_image,
            (contractEmb A I).injective.eq_iff, exists_eq_right] at hmem
          exact hmem
        subst hSS₀
        have hcast : ∀ {U₁ U₂ : Finset (Fin A.len)} (h₁ : U₁ = U₂) (h₂ : U₂ = U₁)
            (w : faceTerm A d k U₁),
            (h₂ ▸ (h₁ ▸ w : faceTerm A d k U₂) : faceTerm A d k U₁) = w := by
          rintro _ _ rfl _ w; rfl
        rw [hcast hT_eq.symm hEq.symm, smul_smul, crossSign_mul_self, one_smul]
      choose y hy using hex
      refine ⟨y, ?_⟩
      funext S
      exact hy ⟨I ∪ S.1.image (contractEmb A I), by rw [hcard_union, S.2.1],
        (isFace_contract_iff A hI S.1).mp S.2.2, Finset.subset_union_left⟩ S.1 S.2.1 S.2.2 rfl
  let E : ∀ j, (SubI.toCochainComplex.shiftSign I.card).obj j ≃ₗ[K]
      (fixedFaceSystem A I d k).toCochainComplex.obj j := fun j => LinearEquiv.ofBijective (Φ j) (hbij j)
  refine (CochainComplex.hasNonzeroCohom_iff_of_equiv E ?_ (ℓ - I.card)).mp hshift
  intro j y
  funext S
  set T := I ∪ S.1.image (contractEmb A I)
  have hT_card : T.card = I.card + (j + 1) := by rw [hcard_union, S.2.1]
  have hT_face : IsFace A T := (isFace_contract_iff A hI S.1).mp S.2.2
  have hT_sub : I ⊆ T := Finset.subset_union_left
  have hfix_valid : ∀ U, (fixedFaceSystem A I d k).valid U ↔ IsFace (A.contract I) U := fun _ => Iff.rfl
  have hSubI_valid : ∀ U, SubI.valid U ↔ IsFace A U ∧ I ⊆ U := fun _ => Iff.rfl
  have hlhs_eq : ((fixedFaceSystem A I d k).toCochainComplex.d j) (Φ j y) S =
      ∑ r ∈ S.1.attach,
        if h : IsFace (A.contract I) (S.1.erase r.1) then
          faceSign K S.1 r.1 • faceTermRes A d k
            (Finset.union_subset_union_right (Finset.image_subset_image (Finset.erase_subset r.1 S.1)))
            (crossSign A I (S.1.erase r.1) •
              y ⟨I ∪ (S.1.erase r.1).image (contractEmb A I),
                by rw [hcard_union, FaceSystem.card_erase_of_valid S r],
                (isFace_contract_iff A hI _).mp h, Finset.subset_union_left⟩)
        else 0 := by
    rw [FaceSystem.toCochainComplex_d_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : (fixedFaceSystem A I d k).valid (S.1.erase r.1)
    · have h2 : IsFace (A.contract I) (S.1.erase r.1) := (hfix_valid _).mp h1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      rfl
    · have h2 : ¬ IsFace (A.contract I) (S.1.erase r.1) := fun h => h1 ((hfix_valid _).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      rfl
  let y' : SubI.toCochainComplex.obj (I.card + j) := y
  have hrhs_eq : Φ (j + 1) (((SubI.toCochainComplex.shiftSign I.card).d j) y) S =
      crossSign A I S.1 • ((-1 : K) ^ I.card •
        ∑ a ∈ T.attach,
          if h : IsFace A (T.erase a.1) ∧ I ⊆ T.erase a.1 then
            faceSign K T a.1 • faceTermRes A d k (Finset.erase_subset a.1 T)
              (y ⟨T.erase a.1, by
                have := Finset.card_erase_of_mem a.2
                rw [hT_card] at this
                omega, h⟩)
          else 0) := by
    change crossSign A I S.1 • ((-1 : K) ^ I.card •
      (SubI.toCochainComplex.d (I.card + j) y') ⟨T, hT_card, (hSubI_valid T).mpr ⟨hT_face, hT_sub⟩⟩) = _
    rw [FaceSystem.toCochainComplex_d_apply]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : SubI.valid (T.erase a.1)
    · have h2 : IsFace A (T.erase a.1) ∧ I ⊆ T.erase a.1 := (hSubI_valid _).mp h1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      rfl
    · have h2 : ¬ (IsFace A (T.erase a.1) ∧ I ⊆ T.erase a.1) := fun h => h1 ((hSubI_valid _).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
      rfl
  change ((fixedFaceSystem A I d k).toCochainComplex.d j) (Φ j y) S =
    Φ (j + 1) (((SubI.toCochainComplex.shiftSign I.card).d j) y) S
  rw [hlhs_eq, hrhs_eq]
  rw [Finset.smul_sum, Finset.smul_sum]
  -- Drop elements of I from the RHS sum over T.attach!
  have hrhs_filt :
      (∑ a ∈ T.attach,
        crossSign A I S.1 • (-1 : K) ^ I.card •
          if h : IsFace A (T.erase a.1) ∧ I ⊆ T.erase a.1 then
            faceSign K T a.1 • faceTermRes A d k (Finset.erase_subset a.1 T)
              (y ⟨T.erase a.1, by have := Finset.card_erase_of_mem a.2; rw [hT_card] at this; omega, h⟩)
          else 0) =
      ∑ a ∈ T.attach.filter (fun a => a.1 ∉ I),
        crossSign A I S.1 • (-1 : K) ^ I.card •
          if h : IsFace A (T.erase a.1) ∧ I ⊆ T.erase a.1 then
            faceSign K T a.1 • faceTermRes A d k (Finset.erase_subset a.1 T)
              (y ⟨T.erase a.1, by have := Finset.card_erase_of_mem a.2; rw [hT_card] at this; omega, h⟩)
          else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not => ?_
    have haI : a.1 ∈ I := by
      by_contra hnot
      exact ha_not (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnot⟩)
    have hnot_sub : ¬ (IsFace A (T.erase a.1) ∧ I ⊆ T.erase a.1) := fun h =>
      (Finset.mem_erase.mp (h.2 haI)).1 rfl
    rw [dite_eq_right_of_eq_false (eq_false hnot_sub), smul_zero, smul_zero]
  rw [hrhs_filt]
  refine Finset.sum_bij
    (fun r _ => ⟨contractEmb A I r.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ r.2)⟩)
    ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, contractEmb_notMem A I r.1⟩
  · intro r₁ _ r₂ _ h
    exact Subtype.ext ((contractEmb A I).injective (congrArg (Subtype.val : {x // x ∈ T} → Fin A.len) h))
  · intro a ha
    have ha_notI : a.1 ∉ I := (Finset.mem_filter.mp ha).2
    have ha_img : a.1 ∈ S.1.image (contractEmb A I) := by
      rcases Finset.mem_union.mp a.2 with haI | haS
      · exact absurd haI ha_notI
      · exact haS
    rcases Finset.mem_image.mp ha_img with ⟨r, hr, hreq⟩
    exact ⟨⟨r, hr⟩, Finset.mem_attach _ _, Subtype.ext hreq⟩
  · intro r _
    have herase : T.erase (contractEmb A I r.1) = I ∪ (S.1.erase r.1).image (contractEmb A I) := by
      ext x
      simp only [T, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hne, hxI | ⟨j, hj, rfl⟩⟩
        · exact Or.inl hxI
        · exact Or.inr ⟨j, ⟨fun h => hne (congrArg (contractEmb A I) h), hj⟩, rfl⟩
      · rintro (hxI | ⟨j, ⟨hne, hj⟩, rfl⟩)
        · exact ⟨fun h => contractEmb_notMem A I r.1 (h ▸ hxI), Or.inl hxI⟩
        · exact ⟨fun h => hne ((contractEmb A I).injective h), Or.inr ⟨j, hj, rfl⟩⟩
    have hI_er : I ⊆ T.erase (contractEmb A I r.1) := by
      rw [herase]; exact Finset.subset_union_left
    by_cases hS : IsFace (A.contract I) (S.1.erase r.1)
    · have hT_er : IsFace A (T.erase (contractEmb A I r.1)) ∧ I ⊆ T.erase (contractEmb A I r.1) :=
        ⟨herase.symm ▸ (isFace_contract_iff A hI _).mp hS, hI_er⟩
      rw [dite_eq_left_of_eq_true (eq_true hS), dite_eq_left_of_eq_true (eq_true hT_er)]
      have hsign : faceSign K S.1 r.1 * crossSign A I (S.1.erase r.1) =
          crossSign A I S.1 * ((-1 : K) ^ I.card * faceSign K T (contractEmb A I r.1)) := by
        rw [← mul_assoc]
        exact crossSign_faceSign A I S.1 r.2
      have hcast_res : ∀ {U₁ U₂ : Finset (Fin A.len)} (hEq : U₁ = U₂)
          (h1 : U₁ ⊆ T) (h2 : U₂ ⊆ T)
          (p1 : U₁.card = I.card + j) (p2 : U₂.card = I.card + j)
          (q1 : SubI.valid U₁) (q2 : SubI.valid U₂),
          faceTermRes A d k h1 (y ⟨U₁, p1, q1⟩) = faceTermRes A d k h2 (y ⟨U₂, p2, q2⟩) := by
        rintro _ _ rfl _ _ _ _ _ _; rfl
      set x₁ : faceTerm A d k T := faceTermRes A d k
        (Finset.union_subset_union_right (Finset.image_subset_image (Finset.erase_subset r.1 S.1)))
        (y ⟨I ∪ (S.1.erase r.1).image (contractEmb A I),
          by rw [hcard_union, FaceSystem.card_erase_of_valid S r],
          (isFace_contract_iff A hI _).mp hS, Finset.subset_union_left⟩)
      set x₂ : faceTerm A d k T := faceTermRes A d k
        (Finset.erase_subset (contractEmb A I r.1) T)
        (y ⟨T.erase (contractEmb A I r.1),
          by rw [herase, hcard_union, FaceSystem.card_erase_of_valid S r],
          hT_er⟩)
      have hx_eq : x₁ = x₂ :=
        hcast_res herase.symm
          (Finset.union_subset_union_right (Finset.image_subset_image (Finset.erase_subset r.1 S.1)))
          (Finset.erase_subset (contractEmb A I r.1) T)
          (by rw [hcard_union, FaceSystem.card_erase_of_valid S r])
          (by rw [herase, hcard_union, FaceSystem.card_erase_of_valid S r])
          ⟨(isFace_contract_iff A hI _).mp hS, Finset.subset_union_left⟩
          hT_er
      have hms : faceTermRes A d k
          (Finset.union_subset_union_right (Finset.image_subset_image (Finset.erase_subset r.1 S.1)))
          (crossSign A I (S.1.erase r.1) •
            y ⟨I ∪ (S.1.erase r.1).image (contractEmb A I),
              by rw [hcard_union, FaceSystem.card_erase_of_valid S r],
              (isFace_contract_iff A hI _).mp hS, Finset.subset_union_left⟩) =
          crossSign A I (S.1.erase r.1) • x₁ :=
        LinearMap.map_smul (faceTermRes A d k _) _ _
      have hgoal_lhs : faceSign K S.1 r.1 • (crossSign A I (S.1.erase r.1) • x₁) =
          (faceSign K S.1 r.1 * crossSign A I (S.1.erase r.1)) • x₁ :=
        smul_smul _ _ x₁
      have hgoal_rhs : crossSign A I S.1 • ((-1 : K) ^ I.card • (faceSign K T (contractEmb A I r.1) • x₂)) =
          (crossSign A I S.1 * ((-1 : K) ^ I.card * faceSign K T (contractEmb A I r.1))) • x₂ := by
        rw [smul_smul, smul_smul, mul_assoc]
      calc
        _ = faceSign K S.1 r.1 • (crossSign A I (S.1.erase r.1) • x₁) := congrArg _ hms
        _ = (faceSign K S.1 r.1 * crossSign A I (S.1.erase r.1)) • x₁ := hgoal_lhs
        _ = (crossSign A I S.1 * ((-1 : K) ^ I.card * faceSign K T (contractEmb A I r.1))) • x₂ := by
              rw [hsign, hx_eq]
        _ = _ := hgoal_rhs.symm
    · have hT_er : ¬ (IsFace A (T.erase (contractEmb A I r.1)) ∧ I ⊆ T.erase (contractEmb A I r.1)) := by
        rintro ⟨hf, _⟩
        rw [herase] at hf
        exact hS ((isFace_contract_iff A hI _).mpr hf)
      rw [dite_eq_right_of_eq_false (eq_false hS), dite_eq_right_of_eq_false (eq_false hT_er),
        smul_zero, smul_zero]

end ContractionTheorem

end AJTF7

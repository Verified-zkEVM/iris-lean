import Bluebell.Assertion
import Bluebell.DiscreteLaw
import Bluebell.MeasureOnSpace
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Iris.BI.WeakestPre

open ProbabilityTheory
open MeasureTheory (Measure IsProbabilityMeasure isProbabilityMeasure_iff measure_univ)

namespace Bluebell

noncomputable section BluebellRules

/-
Note on use of generative AI in the `BluebellRules` section:
- The translation of specifications corresponding to the rules in the paper was done manually (by humans).
- Generative AI tools have been used to complete some proofs.
- Some helper lemmas were generated using generative AI tools.
- Some comments were also generated using generative AI tools,
    these are indicated by "🤖:" preceding the comment.
- The git history indictes most cases where generative AI has been used,
    primarily by `Assisted-by: ...` trailers in commit messages.
- Most AI-generated lemmas are made `private`.

-/

-- # Additional definitions used in Bluebell rules

variable {I Var Val : Type*} [DecidableEq Var] [Inhabited Val]
variable [Finite Var] [Countable Val]

/-
🤖: The product distribution `μ₁ ⊗ μ₂` is the iterated `bind`.
-/
private lemma product_eq_bind {A B : Type*} (μ₁ : PMF A) (μ₂ : PMF B) :
    (μ₁ ⊗ μ₂) = PMF.bind μ₁ (fun a => PMF.bind μ₂ (fun b => PMF.pure (a, b))) := by
  ext ⟨a, b⟩; simp [PMF.bind_apply, PMF.pure_apply];
  erw [ tsum_eq_single a ];
  · rw [ tsum_eq_single b ] ; aesop;
    grind;
  · aesop

omit [Finite Var] [Countable Val] in
private lemma ValidPSpPm.map_μ_eq_map_PSpace_μ {A : Type*}
    (pp : ValidPSpPm Var Val) (E : (Var → Val) → A) :
    @Measure.map _ _ pp.ms ⊤ E pp.μ = @Measure.map _ _ pp.PSpace.1.ms ⊤ E pp.PSpace.1.μ := by
  obtain ⟨⟨⟨P, perm⟩, hcomp⟩, hv⟩ := pp
  simp [valid] at hv
  cases P with
  | none => exact absurd rfl hv.1
  | some m' => rfl

/-- `irrel` from p17 of the Bluebell paper -/
def irrelevant
  (J : Set I) (P : bProp I Var Val) :=
    ∀ a : (I → (PSpPm Var Val)),
      (∃ (a' : (I → (PSpPm Var Val))), valid a'
                                      ∧ (∀ (i : I), i ∉ J → a i = a' i)
                                      ∧ P a')
      → P a

/-- `idx` from p17 of the Bluebell paper -/
def idx
  (P : bProp I Var Val) : Set I :=
    ⋂₀ {J : Set I | irrelevant {i:I | i ∉ J} P} -- Intersection of all sets satisfying a property is the smallest subset satisfying it.

-- For SURE-AND-STAR and RL-SURE-MERGE
def pvar {A : Type*} (E : (Var → Val) → A) : Set Var :=
  {x : Var | ∃ (σ : Var → Val) (v : Val), E σ ≠ E (Function.update σ x v)}

-- For SURE-AND-STAR
-- 🤖: The `PSpace.compatiblePerm` predicate only constrains a permission's behaviour on its
-- zero-valued (`Irr`) variables, so swapping the value at a single variable for any nonzero
-- value preserves compatibility.
omit [Finite Var] [Countable Val] [Inhabited Val] in
private lemma compatiblePerm_update_update_of_ne_zero [DecidableEq I]
    {P : PSpace (Var → Val)} {p : I → Permission Var} {v : I × Var}
    {a b : ℚ≥0} (hb : b ≠ 0) {i : I}
    (h : PSpace.compatiblePerm P
          (Function.update p v.1 (Function.update (p v.1) v.2 a) i)) :
    PSpace.compatiblePerm P
      (Function.update p v.1 (Function.update (p v.1) v.2 b) i) := by
  intro u hu s hs x hx v_val
  apply h u hu s hs x ?_ v_val
  simp only [Irr, Set.mem_setOf_eq] at hx ⊢
  by_cases hi : i = v.1
  · subst hi
    rw [Function.update_self] at hx ⊢
    by_cases hxv : x = v.2
    · subst hxv
      rw [Function.update_self] at hx
      exact absurd hx hb
    · rw [Function.update_of_ne hxv] at hx ⊢
      exact hx
  · rw [Function.update_of_ne hi] at hx ⊢
    exact hx

-- For SURE-AND-STAR
def pabs [DecidableEq I] (P : bProp I Var Val) (X : Set (I × Var)) : Prop :=
  ∀ v ∈ X,
  ∀ ℱ : I → MeasurableSpace (Var → Val),
  ∀ μ : (i : I) → @Measure (Var → Val) (ℱ i),
  ∀ mu_compat : (i : I) → IsProbabilityMeasure (μ i),
  ∀ p : I → Permission Var,
  ∀ q n : ℕ+,
  ∀ p_compat : (i : I) → PSpace.compatiblePerm
      ⟨{ ms := ℱ i, μ := μ i }, mu_compat i⟩
      (Function.update p v.1 (Function.update (p v.1) v.2 q.1) i),
  (fun i ↦
    ⟨⟨.some ⟨⟨ℱ i, μ i⟩, mu_compat i⟩,
        Function.update p v.1 (Function.update (p v.1) v.2 q.1) i⟩,
      by simp only [PSp.compatiblePerm]; exact p_compat i⟩) ∈ P →
  (fun i ↦
    ⟨⟨.some ⟨⟨ℱ i, μ i⟩, mu_compat i⟩,
        Function.update p v.1 (Function.update (p v.1) v.2
          ⟨mkRat q.1 n.1, Rat.mkRat_nonneg (Int.natCast_nonneg ↑q) ↑n⟩) i⟩,
      by
        simp only [PSp.compatiblePerm]
        refine compatiblePerm_update_update_of_ne_zero ?_ (p_compat i)
        intro h
        have hval : mkRat (q.1 : ℤ) n.1 = (0 : ℚ) := by
          have h' := congrArg Subtype.val h
          simpa using h'
        rw [Rat.mkRat_eq_zero n.2.ne'] at hval
        exact q.2.ne' (by exact_mod_cast hval)⟩) ∈ P


-- For C-TRUE
noncomputable instance : OfNat (ValidIndexedPSpPm I Var Val) 1 where
  ofNat := ⟨1, by unfold valid; simp⟩

-- For C-TRUE
noncomputable def validOne : ValidIndexedPSpPm I Var Val := 1

-- For C-TRUE
noncomputable def k {A : Type*} : CompatibleKernel A (@validOne I Var Val _ _) := {
  kernel := fun i _ => PSpace.unit.1.μ
  isProb := fun i a => by
    have := (@validOne.PSpace I Var Val _ _ i).2
    assumption
  isComp := by
    intro i a
    cases h : (@validOne I Var Val _ _).1 i
    obtain ⟨p, h⟩ := h
    aesop
}

-- ## PMF satisfies monadic laws
-- `PMF.instLawfulMonad` comes from `Mathlib.Probability.ProbabilityMassFunction.Constructions`
-- #check PMF.instLawfulMonad

-- ### UNIT-R
theorem Unit_R {A : Type*} {μ : PMF A} :
  PMF.bind μ (λ x ↦ PMF.pure x) = μ := by simp

-- ### UNIT-L
theorem Unit_L {A B : Type*} {v : A} {κ : A → PMF B} :
  PMF.bind (PMF.pure v) κ = κ v := by simp

-- ### ASSOC
theorem Assoc {A B C : Type*} {μ : PMF A} {κ₁ : A → PMF B} {κ₂ : B → PMF C} :
  PMF.bind (PMF.bind μ κ₁) κ₂ = PMF.bind μ (λ x ↦ PMF.bind (κ₁ x) κ₂) := by simp

-- ## 🤖: Helper infrastructure for joint-conditioning rules

open MeasureTheory in
/-- 🤖: A `bind` of a probability measure on the top σ-algebra with a family of probability
measures is again a probability measure (the source space being `⊤`, every function is
measurable). -/
private lemma isProbabilityMeasure_bind_top {A β : Type*} {mβ : MeasurableSpace β}
    (μ : @Measure A ⊤) [IsProbabilityMeasure μ]
    (f : A → @Measure β mβ) (hf : ∀ a, IsProbabilityMeasure (f a)) :
    IsProbabilityMeasure (@Measure.bind A β ⊤ mβ μ f) := by
  constructor
  have hmeas : @Measurable A _ ⊤ _ f := fun s _ => trivial
  rw [Measure.bind_apply MeasurableSet.univ hmeas.aemeasurable]
  simp [measure_univ]

open MeasureTheory in
/-- 🤖: The `PMF`-`bind`/`toMeasure` commutation: the measure of a bound PMF is the measure
bind of the component measures (all on the top σ-algebra). -/
private lemma PMF_toMeasure_bind {A B : Type*} (μ : PMF A) (κ : A → PMF B) :
    @PMF.toMeasure B ⊤ (μ.bind κ)
    = @Measure.bind A B ⊤ ⊤ (@PMF.toMeasure A ⊤ μ) (fun a => @PMF.toMeasure B ⊤ (κ a)) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSpace B := ⊤
  haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
  have hmeas : @Measurable A (Measure B) ⊤ _ (fun a => @PMF.toMeasure B ⊤ (κ a)) :=
    fun s _ => trivial
  ext s hs
  rw [PMF.toMeasure_bind_apply (s := s) μ κ hs, Measure.bind_apply hs hmeas.aemeasurable]
  have hsum : (@PMF.toMeasure A ⊤ μ)
      = Measure.sum (fun a => (μ a : ENNReal) • Measure.dirac a) := by
    ext t ht
    rw [PMF.toMeasure_apply μ ht, Measure.sum_apply _ ht]
    congr 1; ext a
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' a ht, Set.indicator]
    split_ifs <;> simp
  rw [hsum, lintegral_sum_measure]
  congr 1; ext a
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

omit [Finite Var] [Countable Val] in
/-- 🤖: `PSpace.compatiblePerm` depends only on the underlying measurable space and the
permission, not on the measure. Hence any probability measure on `m₀.ms i` is compatible
with `m₀.perm i`, just like `m₀`'s own measure is. -/
private lemma compat_of_ms (m₀ : ValidIndexedPSpPm I Var Val) (i : I)
    (ν : @Measure (Var → Val) (m₀.ms i)) (hν : IsProbabilityMeasure ν) :
    PSpace.compatiblePerm (⟨⟨m₀.ms i, ν⟩, hν⟩ : PSpace (Var → Val)) (m₀.perm i) := by
  obtain ⟨ m₁, h₁ ⟩ := m₀;
  rcases h : m₁ i with ⟨ ⟨ Pm, permm ⟩, hcomp ⟩;
  cases Pm <;> simp_all +decide [ ValidIndexedPSpPm.ms, ValidIndexedPSpPm.perm ];
  · grind;
  · unfold PSp.compatiblePerm at *;
    unfold PSpace.compatiblePerm at *;
    grind +qlia

open MeasureTheory in
/-- 🤖: Compose a `CompatibleKernel B m₀` with a `PMF`-indexed family `κ : A → PMF B`,
giving a `CompatibleKernel A m₀` whose kernel at `(i, a)` is
`bind (κ a) (κ₀.kernel i)`. -/
private def CompatibleKernel.pmfBind {A B : Type*} {m₀ : ValidIndexedPSpPm I Var Val}
    (κ₀ : CompatibleKernel B m₀) (κ : A → PMF B) : CompatibleKernel A m₀ where
  kernel i a := @Measure.bind B (Var → Val) ⊤ (m₀.ms i) (@PMF.toMeasure B ⊤ (κ a)) (κ₀.kernel i)
  isProb i a := by
    letI : MeasurableSpace B := ⊤
    haveI : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
    haveI : IsProbabilityMeasure (@PMF.toMeasure B ⊤ (κ a)) := inferInstance
    exact isProbabilityMeasure_bind_top (@PMF.toMeasure B ⊤ (κ a)) (κ₀.kernel i) (κ₀.isProb i)
  isComp i a := by
    letI : MeasurableSpace B := ⊤
    haveI : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
    haveI : IsProbabilityMeasure (@PMF.toMeasure B ⊤ (κ a)) := inferInstance
    exact compat_of_ms m₀ i _
      (isProbabilityMeasure_bind_top (@PMF.toMeasure B ⊤ (κ a)) (κ₀.kernel i) (κ₀.isProb i))

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: The outer-bind identity used by `C-UNASSOC`: binding the measure of `μ.bind κ` with a
kernel `κ₀` equals binding the measure of `μ` with the composed kernel `κ₀.pmfBind κ`. -/
private lemma pmfBind_kernel_bind {A B : Type*} {m₀ : ValidIndexedPSpPm I Var Val}
    (κ₀ : CompatibleKernel B m₀) (μ : PMF A) (κ : A → PMF B) (i : I) :
    @Measure.bind B (Var → Val) ⊤ (m₀.ms i) (@PMF.toMeasure B ⊤ (μ.bind κ)) (κ₀.kernel i)
    = @Measure.bind A (Var → Val) ⊤ (m₀.ms i) (@PMF.toMeasure A ⊤ μ)
        ((κ₀.pmfBind κ).kernel i) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSpace B := ⊤
  rw [PMF_toMeasure_bind μ κ]
  exact @Measure.bind_bind A B ⊤ ⊤ (Var → Val) (m₀.ms i) (@PMF.toMeasure A ⊤ μ)
    (fun a => @PMF.toMeasure B ⊤ (κ a)) (κ₀.kernel i)
    measurable_from_top.aemeasurable measurable_from_top.aemeasurable

omit [Finite Var] [Countable Val] in
/-- 🤖: The measure `pp.μ` agrees with the measure of the extracted `PSpace` on every set. -/
private lemma ValidPSpPm.mu_apply_eq_PSpace (pp : ValidPSpPm Var Val)
    (s : Set (Var → Val)) : pp.μ s = (pp.PSpace).1.μ s := by
  obtain ⟨⟨⟨P, perm⟩, hcomp⟩, hv⟩ := pp
  simp only [valid] at hv
  cases P with
  | none => exact absurd rfl hv.1
  | some m' => rfl

omit [Finite Var] [Countable Val] in
/-- 🤖: Indexed version of `ValidPSpPm.mu_apply_eq_PSpace`. -/
private lemma ValidIndexedPSpPm.mu_apply_eq_PSpace (m : ValidIndexedPSpPm I Var Val)
    (i : I) (s : Set (Var → Val)) : m.μ i s = (m.PSpace i).1.μ s :=
  ValidPSpPm.mu_apply_eq_PSpace ⟨m.val i, m.property i⟩ s

omit [Finite Var] [Countable Val] in
/-- 🤖: For a valid indexed space, the underlying `PSp` at index `i` is `some` of the
extracted `PSpace`. -/
private lemma ValidIndexedPSpPm.val_psp_eq_some (m : ValidIndexedPSpPm I Var Val) (i : I) :
    (m.val i).1.1 = some (m.PSpace i) := by
  obtain ⟨mval, mprop⟩ := m
  have hv := mprop i
  simp only [valid] at hv
  rcases hmi : mval i with ⟨⟨Pm, permm⟩, hcomp⟩
  cases hPm : Pm with
  | none =>
    exfalso
    apply hv.1
    have h1 : (↑(mval i) : PSpPmProd Var Val).1 = Pm := by rw [hmi]
    rw [h1, hPm]; rfl
  | some m' => simp only [ValidIndexedPSpPm.PSpace, ValidPSpPm.PSpace, hmi, hPm]; rfl

omit [Finite Var] [Countable Val] in
/-- 🤖: Each component measure `m.μ i` of a valid indexed space is a probability measure. -/
private lemma mu_isProb (m : ValidIndexedPSpPm I Var Val) (i : I) :
    IsProbabilityMeasure (m.μ i) := by
  constructor
  rw [ValidIndexedPSpPm.mu_apply_eq_PSpace m i Set.univ]
  exact (m.PSpace i).2.measure_univ

omit [Finite Var] [Countable Val] in
/-- 🤖: The extracted `PSpace` of a valid indexed space is the measure space built from its
measurable space and measure at that index. -/
private lemma ValidPSpPm.PSpace_eq (pp : ValidPSpPm Var Val) :
    (pp.PSpace).1 = ⟨pp.ms, pp.μ⟩ := by
  obtain ⟨⟨⟨P, perm⟩, hcomp⟩, hv⟩ := pp
  cases P with
  | none => simp only [valid] at hv; exact absurd rfl hv.1
  | some m' => rfl

omit [Finite Var] [Countable Val] in
/-- 🤖: Indexed version of `ValidPSpPm.PSpace_eq`. -/
private lemma PSpace_eq (m : ValidIndexedPSpPm I Var Val) (i : I) :
    (m.PSpace i).1 = ⟨m.ms i, m.μ i⟩ :=
  ValidPSpPm.PSpace_eq ⟨m.val i, m.property i⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: Reconstruction: a valid indexed space equals the indexed space built from its own
measurable spaces, measures, and permissions. Useful to identify the `point space` of a
dirac/self kernel with `m.val`. -/
private lemma val_eq_point (m : ValidIndexedPSpPm I Var Val) :
    (fun i => (⟨⟨some ⟨⟨m.ms i, m.μ i⟩, mu_isProb m i⟩, m.perm i⟩,
      compat_of_ms m i (m.μ i) (mu_isProb m i)⟩ : PSpPm Var Val)) = m.val := by
  funext i
  apply Subtype.ext
  apply Prod.ext
  · show some _ = (m.val i).1.1
    rw [m.val_psp_eq_some i]
    congr 1
    exact Subtype.ext (PSpace_eq m i).symm
  · rfl

/-- 🤖: The constant kernel sending every value to `m`'s own measure at each index. -/
private def CompatibleKernel.constSelf {A : Type*} (m : ValidIndexedPSpPm I Var Val) :
    CompatibleKernel A m where
  kernel i _ := m.μ i
  isProb i _ := mu_isProb m i
  isComp i _ := compat_of_ms m i (m.μ i) (mu_isProb m i)

open MeasureTheory in
/-- 🤖: Binding the dirac PMF's measure with a kernel evaluates the kernel at the point. -/
private lemma dirac_bind_top {A β : Type*} [Countable A] {mβ : MeasurableSpace β}
    (v₀ : A) (k : A → @Measure β mβ) :
    @Measure.bind A β ⊤ mβ (@PMF.toMeasure A ⊤ (δ v₀)) k = k v₀ := by
  letI : MeasurableSpace A := ⊤
  simp only [PMF.dirac]
  rw [Measure.toPMF_toMeasure, Measure.dirac_bind measurable_from_top]

open MeasureTheory in
/-- 🤖: Binding a probability measure with a constant kernel returns that constant. -/
private lemma const_bind_top {A β : Type*} {mβ : MeasurableSpace β}
    (μ : PMF A) (ν : @Measure β mβ) :
    @Measure.bind A β ⊤ mβ (@PMF.toMeasure A ⊤ μ) (fun _ => ν) = ν := by
  letI : MeasurableSpace A := ⊤
  haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  rw [Measure.bind_const]
  simp [measure_univ]

-- ## Other helper lemmas

omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If every `F`-measurable set has measure `0` or `1` under `ps`, then `ps` is the
independent product of its restriction to the sub-σ-algebra `F` and itself.
(Events of measure `0`/`1` are independent of every measurable set.) -/
private lemma psp_trim_indep {ps : PSpace (Var → Val)} {F : MeasurableSpace (Var → Val)}
    (hF : F ≤ ps.1.ms)
    (hbin : ∀ u, @MeasurableSet (Var → Val) F u → ps.1.μ u = 0 ∨ ps.1.μ u = 1) :
    PSpace.isIndependentProduct ps (PSpace.trim (p := ps) (h := hF)) ps := by
  unfold PSpace.isIndependentProduct
  refine ⟨?_, ?_⟩
  · simp +decide
    refine' le_antisymm _ _
    · exact fun s hs => MeasurableSpace.measurableSet_generateFrom ( Set.mem_union_right _ hs )
    · exact MeasurableSpace.generateFrom_le fun s hs => by aesop
  · intro E hE s hs
    haveI : IsProbabilityMeasure ps.1.μ := ps.2
    have hEF : @MeasurableSet _ F E := hE
    have hE' : @MeasurableSet _ ps.1.ms E := hF E hEF
    show ps.1.μ (E ∩ s) = (ps.1.μ.trim hF) E * ps.1.μ s
    rw [MeasureTheory.trim_measurableSet_eq hF hEF]
    rcases hbin E hEF with h0 | h1
    · rw [h0, zero_mul]
      exact MeasureTheory.measure_mono_null Set.inter_subset_left h0
    · rw [h1, one_mul]
      have hcompl : ps.1.μ (s \ E) = 0 := by
        have huniv : ps.1.μ (Set.univ \ E) = 0 := by
          rw [MeasureTheory.measure_sdiff (Set.subset_univ E) hE'.nullMeasurableSet
            (MeasureTheory.measure_ne_top _ _), h1, measure_univ, tsub_self]
        exact MeasureTheory.measure_mono_null
          (Set.sdiff_subset_sdiff_left (Set.subset_univ s)) huniv
      have hunion : s = (E ∩ s) ∪ (s \ E) := by
        ext x; by_cases hx : x ∈ E <;>
          simp [hx, Set.mem_inter_iff, Set.mem_union]
      have hle : ps.1.μ s ≤ ps.1.μ (E ∩ s) := by
        calc ps.1.μ s = ps.1.μ ((E ∩ s) ∪ (s \ E)) := by rw [← hunion]
          _ ≤ ps.1.μ (E ∩ s) + ps.1.μ (s \ E) := MeasureTheory.measure_union_le _ _
          _ = ps.1.μ (E ∩ s) := by rw [hcompl, add_zero]
      exact le_antisymm (MeasureTheory.measure_mono Set.inter_subset_right) hle

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: From `⌈E⟨i⟩⌉` holding on a valid resource `m`, extract a validated
probability space `P` whose space at index `i` is coarser than `m`'s, on which `E` is
a.e.-measurable and the event `{s | E s}` has measure `1`. This packages the forward
content of `Sure_Dirac` in a reusable form. -/
private lemma almostSurely_elim {E : (Var → Val) → Prop} {i : I}
    (m : ValidIndexedPSpPm I Var Val) (h : ⌈E⟨i⟩⌉ m.val) :
    ∃ P : ValidIndexedPSpPm I Var Val,
      P.PSpace i ≤ m.PSpace i ∧
      almostMeasurable E (P.PSp i) ∧
      (P.PSpace i).1.μ {s | E s} = 1 := by
  obtain ⟨q, ⟨P, hqP⟩, hqm⟩ := h
  subst hqP
  obtain ⟨b₁, b₂, hle, hown, body⟩ := hqm
  obtain ⟨p, ⟨a, rfl⟩, hsome⟩ := hown
  obtain ⟨hown_le, hown_some⟩ := hsome
  refine ⟨P, ?_, ?_, ?_⟩
  · have step1 : (⟨⟨P.PSp i, a.perm i⟩, a.comp i⟩ : PSpPm Var Val) ≤ b₁ i := hown_le i
    have step2 : b₁ i ≤ (m.val) i :=
      le_trans (IndexedPSpPm.le_of_mul_left I Val Var i) (hle i)
    have hPm : P.PSp i ≤ (m.val i).1.1 := le_trans step1.1 step2.1
    have hms : (m.val i).1.1 = some (m.PSpace i) := m.val_psp_eq_some i
    have hPs : (P.PSp i) = some (P.PSpace i) := rfl
    rw [hPs, hms] at hPm
    exact WithTop.coe_le_coe.mp hPm
  · simp only [almostMeasurable, ValidIndexedPSpPm.PSp, ValidPSpPm.PSp] at body ⊢
    exact body.1
  · simp only [almostMeasurable, ValidIndexedPSpPm.PSp, ValidPSpPm.PSp] at body
    obtain ⟨ham, hμ⟩ := body
    have bridge : @Measure.map _ _ (P.ms i) ⊤ E (P.μ i)
        = @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ :=
      ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨P.val i, P.property i⟩ E
    rw [bridge] at hμ
    have hae : @AEMeasurable _ _ ⊤ (P.PSpace i).1.ms E (P.PSpace i).1.μ := ham
    have key := Measure.map_apply_of_aemeasurable (mβ := ⊤) hae
      (s := {True}) MeasurableSpace.measurableSet_top
    rw [hμ] at key
    simp only [PMF.dirac, Measure.toPMF_toMeasure,
      Measure.dirac_apply', MeasurableSpace.measurableSet_top] at key
    simp only [Set.indicator_of_mem, Set.mem_singleton_iff, Pi.one_apply] at key
    rw [key]
    congr 1
    ext s
    simp [Set.mem_setOf_eq]

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: If `⌈E⟨i⟩⌉` holds on a valid resource `m`, then `E` holds
`m.PSpace i`-almost everywhere. -/
private lemma almostSurely_ae {E : (Var → Val) → Prop} {i : I}
    (m : ValidIndexedPSpPm I Var Val) (h : ⌈E⟨i⟩⌉ m.val) :
    ∀ᵐ s ∂(m.PSpace i).1.μ, E s := by
  obtain ⟨ P, hPle, ham, hP1 ⟩ := almostSurely_elim m h;
  -- 🤖: Let `μP := (P.PSpace i).1.μ`.
  set μP := (P.PSpace i).1.μ;
  -- 🤖: Show `f ⁻¹' {True}` has measure 1 and hence `f ⁻¹' {False}` has measure 0.
  obtain ⟨ f, hf_meas, hf_ae ⟩ := ham;
  have h_true : μP (f ⁻¹' {True}) = 1 := by
    rw [ ← hP1, ← MeasureTheory.measure_congr ]
    filter_upwards [ hf_ae ] with s hs
    change E s = (f s = True)
    simp only [hs, eq_iff_iff, iff_true]
  have h_false : μP (f ⁻¹' {False}) = 0 := by
    convert MeasureTheory.measure_compl _ _ using 1;
    convert rfl;
    any_goals exact f ⁻¹' { True };
    · ext; simp [Set.mem_compl_iff];
    · rw [ h_true, ( P.PSpace i ).2.measure_univ, tsub_self ];
    · exact hf_meas ( MeasurableSingletonClass.measurableSet_singleton _ );
    · exact h_true.symm ▸ ENNReal.one_ne_top;
  obtain ⟨ N2, hN2_sub, hN2_meas, hN2_null ⟩ := @exists_measurable_superset_of_null _ ( P.PSpace i ).1.ms μP _ hf_ae.symm;
  refine' MeasureTheory.measure_mono_null _ _;
  exact N2 ∪ f ⁻¹' { False };
  · grind +qlia;
  · exact MeasureOnSpace.le_preserves_measure hPle ( hN2_meas.union ( hf_meas ( MeasurableSingletonClass.measurableSet_singleton _ ) ) ) |> fun h => h.symm ▸ MeasureTheory.measure_union_null hN2_null h_false

omit [Finite Var] [Countable Val] in
/-- 🤖: A valid indexed space owns its own underlying spaces. -/
private lemma ownPSp_self (m : ValidIndexedPSpPm I Var Val) :
    ownPSp m.PSp m.val := by
  constructor;
  refine' ⟨ ⟨ _, rfl ⟩, _ ⟩;
  constructor;
  exact fun i => m.val_psp_eq_some i ▸ ( m.val i ).2;
  constructor;
  · intro i;
    constructor;
    · exact m.val_psp_eq_some i ▸ le_rfl;
    · exact le_rfl;
  · exact fun i => by cases m.val i ; tauto;

omit [Finite Var] [Countable Val] in
/-- 🤖: Converse of `almostSurely_ae`: if `E` holds `m.PSpace i`-almost everywhere, then
`⌈E⟨⟨i⟩⌉` holds on `m`. The witness space is `m` itself. -/
private lemma almostSurely_intro {E : (Var → Val) → Prop} {i : I}
    (m : ValidIndexedPSpPm I Var Val) (h : ∀ᵐ s ∂(m.PSpace i).1.μ, E s) :
    ⌈E⟨i⟩⌉ m.val := by
  refine' ⟨ _, ⟨ m, rfl ⟩, _ ⟩;
  refine' ⟨ m.val, 1, _ ⟩;
  refine' ⟨ _, _, _ ⟩;
  · exact mul_one _ |> le_of_eq;
  · exact ownPSp_self m;
  · refine' ⟨ _, _ ⟩;
    · refine' ⟨ fun _ => True, measurable_const, h.mono fun s hs => by simpa using hs ⟩;
    · have hE_true : E =ᵐ[(m.PSpace i).1.μ] (fun _ => True) := by
        filter_upwards [ h ] with s hs using by simpa using hs;
      convert Measure.map_congr hE_true using 1;
      · exact ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨ m.val i, m.property i ⟩ E
      · simp only [Measure.map_const, (m.PSpace i).2.measure_univ, one_smul, PMF.dirac,
          Measure.toPMF_toMeasure]

omit [Finite Var] [Countable Val] in
/-- 🤖: Forward direction of SURE-MERGE. Mirrors the proof of `Sure_Eq_Inj`: from
`b₁ * b₂ ≤ m` both sure assertions transfer to a.e. statements under the *same*
measure `(⟨m,hm⟩.PSpace i).1.μ` (via `almostSurely_ae` together with
`IndexedPSpPm.le_of_mul_left`/`le_of_mul_right`), their conjunction holds a.e.,
and `almostSurely_intro` concludes the merged sure assertion. -/
private lemma Sure_Merge_fwd {E₁ E₂ : (Var → Val) → Prop} {i : I}
  : ⌈E₁⟨i⟩⌉ ∗ ⌈E₂⟨i⟩⌉ ⊢ ⌈(fun s => E₁ s ∧ E₂ s)⟨i⟩⌉ := by
  intro m hm hsep
  obtain ⟨b₁, b₂, hle, h1, h2⟩ := hsep
  set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩ with hM
  have a1 : ∀ᵐ s ∂(M.PSpace i).1.μ, E₁ s := by
    apply almostSurely_ae M
    exact (almostSurely E₁ i).upper'
      (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle) h1
  have a2 : ∀ᵐ s ∂(M.PSpace i).1.μ, E₂ s := by
    apply almostSurely_ae M
    exact (almostSurely E₂ i).upper'
      (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) h2
  have a3 : ∀ᵐ s ∂(M.PSpace i).1.μ, E₁ s ∧ E₂ s := by
    filter_upwards [a1, a2] with s hs1 hs2 using ⟨hs1, hs2⟩
  exact almostSurely_intro M a3

open MeasureTheory in
private lemma pmf_tsum_subtype_eq_one_iff {A : Type*} {X : Set A} {μ : PMF A} :
    (∑' x : X, μ x = 1) ↔ (∀ v, v ∈ μ.support → v ∈ X) := by
  letI : MeasurableSpace A := ⊤
  haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hX : ∑' x : X, (μ x) = μ.toMeasure X := by
    rw [tsum_subtype]; exact (PMF.toMeasure_apply μ (by trivial : MeasurableSet X)).symm
  have hcompl : μ.toMeasure Xᶜ = 1 - μ.toMeasure X := by
    rw [measure_compl (by trivial) (measure_ne_top _ _)]; simp
  rw [hX]
  rw [show (μ.toMeasure X = 1) ↔ (μ.toMeasure Xᶜ = 0) from by
    rw [hcompl]
    constructor
    · intro h; rw [h, tsub_self]
    · intro h
      have hle : μ.toMeasure X ≤ 1 := prob_le_one
      rw [tsub_eq_zero_iff_le] at h
      exact le_antisymm hle h]
  rw [PMF.toMeasure_apply_eq_zero_iff μ (by trivial : MeasurableSet Xᶜ)]
  constructor
  · intro hdis v hv
    by_contra hvX
    exact (Set.disjoint_left.mp hdis hv) hvX
  · intro h
    rw [Set.disjoint_left]
    intro v hv hvc
    exact hvc (h v hv)


/-- 🤖: The function `b ↦ ∑' a ∈ f⁻¹'{b}, μ a` is a `PMF`, i.e. it sums to `1`.
This is precisely the pushforward distribution `μ.map f`. -/
private lemma pmf_pushforward_hasSum {A B : Type*} (μ : PMF A) (f : A → B) :
    HasSum (fun b => ∑' a : f ⁻¹' {b}, μ a) 1 := by
  classical
  have heq : (fun b => ∑' a : f ⁻¹' {b}, μ a) = (μ.map f) := by
    ext b
    rw [PMF.map_apply, tsum_subtype]
    congr 1; ext a
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
    by_cases h : f a = b
    · simp [h]
    · rw [if_neg h, if_neg (fun hh => h hh.symm)]
  rw [heq]
  exact (μ.map f).2

private lemma pushforward_eq_map {A B : Type*} (μ : PMF A) (f : A → B) :
    (⟨fun b ↦ ∑' a : f ⁻¹' {b}, μ a, pmf_pushforward_hasSum μ f⟩ : PMF B) = μ.map f := by
  classical
  apply PMF.ext
  intro b
  show ∑' a : f ⁻¹' {b}, μ a = _
  rw [PMF.map_apply, tsum_subtype]
  congr 1; ext a
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hh : f a = b
  · simp [hh]
  · rw [if_neg hh, if_neg (fun hx => hh hx.symm)]

omit [Finite Var] [Countable Val] in
/-- 🤖: Indexed version of `ValidPSpPm.map_μ_eq_map_PSpace_μ`: pushing `E` forward along the
indexed measure `m.μ i` agrees with pushing it along the extracted `PSpace` measure. -/
private lemma ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ {A : Type*}
    (m : ValidIndexedPSpPm I Var Val) (i : I) (E : (Var → Val) → A) :
    @Measure.map _ _ (m.ms i) ⊤ E (m.μ i)
    = @Measure.map _ _ (m.PSpace i).1.ms ⊤ E (m.PSpace i).1.μ :=
  ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨m.val i, m.property i⟩ E

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: The `bind` of a `PMF`'s measure with a measure kernel equals the countable
`Measure.sum`, over the (countable) support of `μ`, of the scaled kernels `(μ a) • κ a`.
The terms off the support vanish since `μ a = 0` there. -/
private lemma pmf_bind_eq_sum_support {A : Type*}
    {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) :
    @Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ
    = @Measure.sum (Var → Val) μ.support ms (fun a => (μ ↑a) • κ ↑a) := by
  ext s hs
  simp [Measure.bind, Measure.sum] at *;
  unfold Measure.join; simp +decide [ hs, measurable_from_top ] ;
  rw [ Measure.ofMeasurable_apply ] ; simp +decide [ PMF.map ] ; (
  -- 🤖: Apply the definition of the integral with respect to a discrete measure.
  have h_integral : ∫⁻ (μ : Measure (Var → Val)), μ s ∂(μ.bind (PMF.pure ∘ κ)).toMeasure = ∑' (a : A), μ a * (κ a) s := by
    have h_discrete : (μ.bind (PMF.pure ∘ κ)).toMeasure = Measure.sum (fun a => (μ a) • Measure.dirac (κ a)) := by
      ext s hs; simp +decide [ hs ] ;
      simp +decide [ Set.indicator ]
    rw [ h_discrete, MeasureTheory.lintegral_sum_measure ] ; simp +decide [ MeasureTheory.lintegral_smul_measure ] ;
    congr! 2;
    rw [ MeasureTheory.lintegral_dirac' ];
    exact Measure.measurable_coe hs;
  convert h_integral using 1;
  rw [ tsum_eq_tsum_of_ne_zero_bij ];
  use fun x => ⟨ x, by
    exact fun h => x.2 <| by simp +decide [ h ] ; ⟩
  all_goals generalize_proofs at *;
  · exact fun x y h => Subtype.ext <| by simpa using congr_arg Subtype.val h;
  · exact fun x hx => ⟨ ⟨ x, by aesop ⟩, rfl ⟩;
  · grobner);
  grind

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: The measure of a set under the `bind` of a `PMF` with a measure kernel is the
(unconditional) weighted sum of the kernel measures. -/
private lemma pmf_bind_apply_tsum {A : Type*} {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) {s : Set (Var → Val)}
    (hs : @MeasurableSet _ ms s) :
    (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ) s = ∑' a, μ a * (κ a) s := by
  rw [pmf_bind_eq_sum_support μ κ, Measure.sum_apply _ hs,
    ← tsum_subtype_eq_of_support_subset (s := μ.support) (f := fun a => μ a * (κ a) s)
      (by intro a ha; simp only [Function.mem_support] at ha; exact left_ne_zero_of_mul ha)]
  exact tsum_congr fun a => by simp

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: `E` is a.e.-measurable under the `bind` of a `PMF` with a measure kernel whenever it is
a.e.-measurable under every kernel in the support. The `bind` is a countable `Measure.sum`
of scaled kernels, and a.e.-measurability is preserved by countable sums of measures. -/
private lemma aemeasurable_pmf_bind {A B : Type*} {mB : MeasurableSpace B}
    {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) (E : (Var → Val) → B)
    (h : ∀ a : μ.support, @AEMeasurable _ _ mB ms E (κ a)) :
    @AEMeasurable _ _ mB ms E
      (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ) := by
  haveI : Countable μ.support := μ.support_countable.to_subtype
  rw [pmf_bind_eq_sum_support μ κ]
  exact AEMeasurable.sum_measure (fun a => (h a).smul_measure _)

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If, for every point in the support of `μ`, pushing `E` forward along the kernel `κ`
gives the same measure `ν`, then pushing `E` forward along the `bind` also gives `ν`
(the total mass of `μ` being `1`). -/
private lemma map_pmf_bind_const {A B : Type*} {mB : MeasurableSpace B}
    {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) (E : (Var → Val) → B) (ν : @Measure B mB)
    (hae : ∀ a : μ.support, @AEMeasurable _ _ mB ms E (κ a))
    (hmap : ∀ a : μ.support, @Measure.map _ _ ms mB E (κ a) = ν) :
    @Measure.map _ _ ms mB E
      (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ) = ν := by
  convert Measure.ext _;
  intro s hs; rw [pmf_bind_eq_sum_support μ κ]; simp_all +decide [ Measure.map_sum, Measure.smul_apply ] ;
  convert congr_arg ( fun x : ENNReal => x * ν s ) ( show ∑' ( i : μ.support ), μ ↑i = 1 from ?_ ) using 1;
  · rw [ ← ENNReal.tsum_mul_right ] ; congr ; ext a ; aesop;
  · rw [ one_mul ];
  · exact pmf_tsum_subtype_eq_one_iff.mpr fun v a => a

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: Converse of `bind_event_null`: an almost-everywhere statement for the `bind` of a `PMF`
with a measure kernel holds almost everywhere for each kernel in the support. -/
private lemma ae_of_pmf_bind_ae {A : Type*} {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) {P : (Var → Val) → Prop}
    (h : ∀ᵐ x ∂(@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ), P x)
    (v : μ.support) : ∀ᵐ x ∂(κ v), P x := by
  rw [MeasureTheory.ae_iff] at h ⊢
  obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
    @exists_measurable_superset_of_null _ ms _ _ h
  refine measure_mono_null hNsub ?_
  rw [pmf_bind_apply_tsum μ κ hNmeas] at hN0
  have := (ENNReal.tsum_eq_zero.mp hN0) v
  exact (mul_eq_zero.mp this).resolve_left v.2

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If `E` is almost surely equal to `v` under every kernel `κ v` in the support of `μ`,
then `E` is a.e.-measurable for the `bind` and pushes it forward to `μ` itself. -/
private lemma map_pmf_bind_of_ae_eq {A : Type*} {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) (E : (Var → Val) → A)
    (hprob : ∀ v : A, IsProbabilityMeasure (κ v))
    (hfib : ∀ v : μ.support, ∀ᵐ x ∂(κ v), E x = v) :
    @AEMeasurable _ _ ⊤ ms E (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ)
    ∧ @Measure.map _ _ ms ⊤ E (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ)
        = @PMF.toMeasure A ⊤ μ := by
  classical
  letI : MeasurableSpace A := ⊤
  have haefib : ∀ v : μ.support, @AEMeasurable _ _ ⊤ ms E (κ v) := fun v =>
    aemeasurable_const.congr (by filter_upwards [hfib v] with x hx using hx.symm)
  have haeb := aemeasurable_pmf_bind μ κ E haefib
  refine ⟨haeb, ?_⟩
  obtain ⟨g, hgmeas, hgae⟩ := haeb
  rw [Measure.map_congr hgae]
  -- 🤖: `g` is a measurable version of `E`, hence also almost surely constant on each fibre.
  have hgfib : ∀ v : μ.support, ∀ᵐ x ∂(κ v), g x = v := by
    intro v
    filter_upwards [hfib v, ae_of_pmf_bind_ae μ κ hgae v] with x hx hx'
    rw [← hx', hx]
  ext s hs
  rw [Measure.map_apply hgmeas hs, pmf_bind_apply_tsum μ κ (hgmeas hs),
    PMF.toMeasure_apply μ hs]
  refine tsum_congr fun v => ?_
  by_cases hv : μ v = 0
  · rw [hv, zero_mul, Set.indicator_apply]
    split <;> simp [hv]
  · haveI := hprob v
    by_cases hvs : v ∈ s
    · have : (κ v) (g ⁻¹' s) = 1 := by
        refine le_antisymm prob_le_one ?_
        rw [← (hprob v).measure_univ]
        refine le_of_eq (measure_congr ?_).symm
        filter_upwards [hgfib ⟨v, hv⟩] with x hx
        exact propext (iff_of_true (show g x ∈ s by rw [hx]; exact hvs) trivial)
      rw [this, mul_one, Set.indicator_of_mem hvs]
    · have : (κ v) (g ⁻¹' s) = 0 := by
        rw [← MeasureTheory.measure_empty (μ := κ v)]
        refine measure_congr ?_
        filter_upwards [hgfib ⟨v, hv⟩] with x hx
        refine propext (iff_of_false (fun hc => ?_) not_false)
        have hc' : g x ∈ s := hc
        rw [hx] at hc'
        exact hvs hc'
      rw [this, mul_zero, Set.indicator_of_notMem hvs]

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If `E` is almost surely equal to `σ v` under every kernel `κ v` in the support of `μ`,
then under the mixture `E` is distributed according to the pushforward `μ.map σ`. -/
private lemma map_pmf_bind_of_ae_comp {A C : Type*} {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms) (σ : A → C) (E : (Var → Val) → C)
    (hprob : ∀ v : A, IsProbabilityMeasure (κ v))
    (hfib : ∀ v : μ.support, ∀ᵐ x ∂(κ v), E x = σ v) :
    @AEMeasurable _ _ ⊤ ms E (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ)
    ∧ @Measure.map _ _ ms ⊤ E (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ)
        = @PMF.toMeasure C ⊤ (μ.map σ) := by
  classical
  letI : MeasurableSpace C := ⊤
  have haefib : ∀ v : μ.support, @AEMeasurable _ _ ⊤ ms E (κ v) := fun v =>
    aemeasurable_const.congr (by filter_upwards [hfib v] with x hx using hx.symm)
  have haeb := aemeasurable_pmf_bind μ κ E haefib
  refine ⟨haeb, ?_⟩
  obtain ⟨g, hgmeas, hgae⟩ := haeb
  rw [Measure.map_congr hgae]
  haveI hνprob :
      IsProbabilityMeasure (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ) := by
    constructor
    rw [pmf_bind_apply_tsum μ κ MeasurableSet.univ]
    calc ∑' a, μ a * (κ a) Set.univ = ∑' a, μ a :=
          tsum_congr fun a => by rw [(hprob a).measure_univ, mul_one]
      _ = 1 := μ.tsum_coe
  haveI : IsProbabilityMeasure (@Measure.map _ _ ms ⊤ g
      (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ)) :=
    Measure.isProbabilityMeasure_map hgmeas.aemeasurable
  refine PMF.toMeasure_eq_of_apply_singleton _ _ (fun c => ?_)
  rw [Measure.map_apply hgmeas (show MeasurableSet[⊤] {c} from trivial),
    pmf_bind_apply_tsum μ κ (hgmeas trivial), PMF.map_apply]
  refine tsum_congr fun v => ?_
  by_cases hv : μ v = 0
  · rw [hv, zero_mul]
    split <;> simp
  · haveI := hprob v
    have hg' : ∀ᵐ x ∂(κ v), g x = σ v := by
      filter_upwards [hfib ⟨v, hv⟩, ae_of_pmf_bind_ae μ κ hgae ⟨v, hv⟩] with x hx hx'
      rw [← hx', hx]
    by_cases hc : c = σ v
    · have hone : (κ v) (g ⁻¹' {c}) = 1 := by
        refine le_antisymm prob_le_one ?_
        rw [← (hprob v).measure_univ]
        refine le_of_eq (measure_congr ?_).symm
        filter_upwards [hg'] with x hx
        exact propext (iff_of_true (show g x ∈ ({c} : Set C) by rw [hx, hc]; rfl) trivial)
      rw [hone, mul_one, if_pos hc]
    · have hzero : (κ v) (g ⁻¹' {c}) = 0 := by
        rw [← MeasureTheory.measure_empty (μ := κ v)]
        refine measure_congr ?_
        filter_upwards [hg'] with x hx
        refine propext (iff_of_false (fun hcon => ?_) not_false)
        have : g x = c := hcon
        rw [hx] at this
        exact hc this.symm
      rw [hzero, mul_zero, if_neg hc]

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If `E₁` is almost surely equal to `v` under every kernel `κ v` in the support of `μ₁`,
and `E₂` is distributed according to `μ₂` under each of those kernels, then under the mixture
the pair `(E₁, E₂)` is distributed according to the product distribution `μ₁ ⊗ μ₂`. -/
private lemma map_pmf_bind_pair_of_ae_eq {A B : Type*} {ms : MeasurableSpace (Var → Val)}
    (μ₁ : PMF A) (μ₂ : PMF B) (κ : A → @Measure (Var → Val) ms)
    (E₁ : (Var → Val) → A) (E₂ : (Var → Val) → B)
    (hprob : ∀ v : A, IsProbabilityMeasure (κ v))
    (hfib : ∀ v : μ₁.support, ∀ᵐ x ∂(κ v), E₁ x = v)
    (hae₂ : ∀ v : μ₁.support, @AEMeasurable _ _ ⊤ ms E₂ (κ v))
    (hmap₂ : ∀ v : μ₁.support, @Measure.map _ _ ms ⊤ E₂ (κ v) = @PMF.toMeasure B ⊤ μ₂) :
    @AEMeasurable _ _ ⊤ ms (fun s => (E₁ s, E₂ s))
        (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ₁) κ)
      ∧ @Measure.map _ _ ms ⊤ (fun s => (E₁ s, E₂ s))
          (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ₁) κ)
        = @PMF.toMeasure (A × B) ⊤ (μ₁ ⊗ μ₂) := by
  classical
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSpace (A × B) := ⊤
  set ν : @Measure (Var → Val) ms :=
    @Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ₁) κ with hν
  -- 🤖: On each fibre the pair agrees a.e. with a measurable, countably-valued map.
  have haefib : ∀ v : μ₁.support, @AEMeasurable _ _ ⊤ ms (fun s => (E₁ s, E₂ s)) (κ v) := by
    intro v
    obtain ⟨g₂, hg₂meas, hg₂supp, hg₂ae⟩ :=
      PMF.exists_measurable_support_valued (κ v) (hae₂ v) (hmap₂ v)
    refine ⟨fun s => ((v : A), g₂ s), ?_, ?_⟩
    · exact Measurable.prod_mk_top_of_countable_range (Set.countable_singleton (v : A))
        μ₂.support_countable measurable_const hg₂meas (fun _ => rfl) hg₂supp
    · filter_upwards [hfib v, hg₂ae] with x hx hx₂
      rw [Prod.mk.injEq]
      exact ⟨hx, hx₂⟩
  have haeb := aemeasurable_pmf_bind μ₁ κ (fun s => (E₁ s, E₂ s)) haefib
  refine ⟨haeb, ?_⟩
  obtain ⟨g, hgmeas, hgae⟩ := haeb
  rw [Measure.map_congr hgae]
  haveI hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, pmf_bind_apply_tsum μ₁ κ MeasurableSet.univ]
    calc ∑' a, μ₁ a * (κ a) Set.univ = ∑' a, μ₁ a :=
          tsum_congr fun a => by rw [(hprob a).measure_univ, mul_one]
      _ = 1 := μ₁.tsum_coe
  haveI : IsProbabilityMeasure (@Measure.map _ _ ms ⊤ g ν) :=
    Measure.isProbabilityMeasure_map hgmeas.aemeasurable
  refine PMF.toMeasure_eq_of_apply_singleton _ _ (fun c => ?_)
  obtain ⟨a, b⟩ := c
  rw [Measure.map_apply hgmeas (show MeasurableSet[⊤] {(a, b)} from trivial),
    pmf_bind_apply_tsum μ₁ κ (hgmeas trivial)]
  have hother : ∀ v : A, v ≠ a → μ₁ v * (κ v) (g ⁻¹' {(a, b)}) = 0 := by
    intro v hv
    by_cases hv0 : μ₁ v = 0
    · rw [hv0, zero_mul]
    · have hzero : (κ v) (g ⁻¹' {(a, b)}) = 0 := by
        rw [← MeasureTheory.measure_empty (μ := κ v)]
        refine measure_congr ?_
        filter_upwards [hfib ⟨v, hv0⟩, ae_of_pmf_bind_ae μ₁ κ hgae ⟨v, hv0⟩] with x hx hx'
        refine propext (iff_of_false (fun hc => ?_) not_false)
        have hc' : g x = (a, b) := hc
        rw [← hx'] at hc'
        exact hv (by rw [← hx, (Prod.mk.injEq _ _ _ _ ▸ hc' : E₁ x = a ∧ E₂ x = b).1])
      rw [hzero, mul_zero]
  rw [tsum_eq_single a hother]
  show μ₁ a * (κ a) (g ⁻¹' {(a, b)}) = μ₁ a * μ₂ b
  by_cases ha0 : μ₁ a = 0
  · rw [ha0, zero_mul, zero_mul]
  · have hset : (κ a) (g ⁻¹' {(a, b)}) = (κ a) (E₂ ⁻¹' {b}) := by
      refine measure_congr ?_
      filter_upwards [hfib ⟨a, ha0⟩, ae_of_pmf_bind_ae μ₁ κ hgae ⟨a, ha0⟩] with x hx hx'
      refine propext (Iff.intro (fun hc => ?_) (fun hc => ?_))
      · have hc' : g x = (a, b) := hc
        rw [← hx'] at hc'
        exact (Prod.mk.injEq _ _ _ _ ▸ hc' : E₁ x = a ∧ E₂ x = b).2
      · have hc' : E₂ x = b := hc
        show g x = (a, b)
        rw [← hx', hc', hx]
    rw [hset, ← Measure.map_apply_of_aemeasurable (hae₂ ⟨a, ha0⟩)
      (show MeasurableSet[⊤] {b} from trivial), hmap₂ ⟨a, ha0⟩,
      PMF.toMeasure_apply_singleton μ₂ b trivial]

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: Measure-level core: if `μq` extends `μp` along `msp ≤ msq` (they agree on `msp`-measurable
sets) and `E` is `μp`-a.e.-measurable, then `E` is `μq`-a.e.-measurable and
`map E μq = map E μp`. -/
private lemma map_eq_map_of_measure_le {A : Type*}
    {msp msq : MeasurableSpace (Var → Val)}
    (μp : @Measure (Var → Val) msp) (μq : @Measure (Var → Val) msq)
    (hms : msp ≤ msq)
    (hrestrict : ∀ u, MeasurableSet[msp] u → μp u = μq u)
    {E : (Var → Val) → A}
    (hae : @AEMeasurable _ _ ⊤ msp E μp) :
    @AEMeasurable _ _ ⊤ msq E μq ∧
    @Measure.map _ _ msq ⊤ E μq = @Measure.map _ _ msp ⊤ E μp := by
  obtain ⟨g, hg₁, hg₂⟩ := hae
  have hnull : μp {x | E x ≠ g x} = 0 :=
    MeasureTheory.measure_mono_null (fun x hx => by aesop) hg₂
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ :=
    @MeasureTheory.exists_measurable_superset_of_null (Var → Val) msp μp {x | E x ≠ g x} hnull
  have hNzero_q : μq N = 0 := by rw [← hrestrict N hNmeas]; exact hNzero
  have hg₂q : E =ᵐ[μq] g :=
    MeasureTheory.measure_mono_null (fun x hx => hNsub hx) hNzero_q
  have haeq : @AEMeasurable _ _ ⊤ msq E μq := ⟨g, hg₁.mono hms le_rfl, hg₂q⟩
  refine ⟨haeq, ?_⟩
  refine @MeasureTheory.Measure.ext A ⊤ _ _ (fun s hs => ?_)
  rw [Measure.map_apply_of_aemeasurable haeq hs,
      Measure.map_apply_of_aemeasurable (⟨g, hg₁, hg₂⟩ : @AEMeasurable _ _ ⊤ msp E μp) hs]
  have hcongr_q : μq (E ⁻¹' s) = μq (g ⁻¹' s) :=
    MeasureTheory.measure_congr (hg₂q.fun_comp (· ∈ s))
  have hcongr_p : μp (E ⁻¹' s) = μp (g ⁻¹' s) :=
    MeasureTheory.measure_congr (hg₂.fun_comp (· ∈ s))
  rw [hcongr_q, hcongr_p]
  exact (hrestrict (g ⁻¹' s) (hg₁ hs)).symm

open MeasureTheory in
omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If `p ≤ q` as probability spaces (so `q` extends `p`'s σ-algebra and restricts to `p`'s
measure) and `E` is `p`-a.e.-measurable, then `E` is also `q`-a.e.-measurable and its
pushforward is unchanged: `map E q.μ = map E p.μ`. -/
private lemma map_eq_map_of_pspace_le {A : Type*} {p q : PSpace (Var → Val)}
    (hpq : p ≤ q) {E : (Var → Val) → A}
    (hae : @AEMeasurable _ _ ⊤ p.1.ms E p.1.μ) :
    @AEMeasurable _ _ ⊤ q.1.ms E q.1.μ ∧
    @Measure.map _ _ q.1.ms ⊤ E q.1.μ = @Measure.map _ _ p.1.ms ⊤ E p.1.μ :=
  map_eq_map_of_measure_le p.1.μ q.1.μ hpq.1
    (fun _ hu => MeasureOnSpace.le_preserves_measure hpq hu) hae

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: Witness-extraction form of distribution ownership: `E⟨i⟩ ~ ν` on `m` yields a coarser
validated space `P` (with `P.PSpace i ≤ m.PSpace i`) on which `E` is a.e.-measurable and
pushes forward to `ν`. This repackages the destructuring at the start of `almostSurely_elim`
for an arbitrary `ν`. -/
private lemma hasDistribution_witness {A : Type*} {E : (Var → Val) → A} {i : I} {ν : PMF A}
    (m : ValidIndexedPSpPm I Var Val) (h : (E⟨i⟩ ~ ν) m.val) :
    ∃ P : ValidIndexedPSpPm I Var Val, P.PSpace i ≤ m.PSpace i ∧
      @AEMeasurable _ _ ⊤ (P.PSpace i).1.ms E (P.PSpace i).1.μ ∧
      @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ = @PMF.toMeasure A ⊤ ν := by
  obtain ⟨q, ⟨P, rfl⟩, hqm⟩ := h
  obtain ⟨b₁, b₂, hle, hown, body⟩ := hqm
  obtain ⟨p, ⟨a, rfl⟩, hsome⟩ := hown
  obtain ⟨hown_le, hown_some⟩ := hsome
  refine ⟨P, ?_, ?_, ?_⟩
  · have step1 : (⟨⟨P.PSp i, a.perm i⟩, a.comp i⟩ : PSpPm Var Val) ≤ b₁ i := hown_le i
    have step2 : b₁ i ≤ (m.val) i :=
      le_trans (IndexedPSpPm.le_of_mul_left I Val Var i) (hle i)
    have hPm : P.PSp i ≤ (m.val i).1.1 := le_trans step1.1 step2.1
    have hms : (m.val i).1.1 = some (m.PSpace i) := m.val_psp_eq_some i
    have hPs : (P.PSp i) = some (P.PSpace i) := rfl
    rw [hPs, hms] at hPm
    exact WithTop.coe_le_coe.mp hPm
  · simp only [almostMeasurable, ValidIndexedPSpPm.PSp, ValidPSpPm.PSp] at body ⊢
    exact body.1
  · obtain ⟨ham, hμ⟩ := body
    have bridge : @Measure.map _ _ (P.ms i) ⊤ E (P.μ i)
        = @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ :=
      ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨P.val i, P.property i⟩ E
    rw [bridge] at hμ
    exact hμ

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: Elimination form of distribution ownership: if `E⟨i⟩ ~ ν` holds on a valid resource `m`,
then `E` is a.e.-measurable under `m.μ i` and pushing `E` forward along `m.μ i` yields `ν`.
Generalizes the sure-assertion `almostSurely_elim`/`almostSurely_ae` to an arbitrary `ν`.
The witness space `P` for the distribution assertion is coarser than `m`, but `E`'s
pushforward transfers to `m` because `P.PSpace i ≤ m.PSpace i` and `E` is `P`-a.e.-measurable. -/
private lemma hasDistribution_elim {A : Type*} {E : (Var → Val) → A} {i : I} {ν : PMF A}
    (m : ValidIndexedPSpPm I Var Val) (h : (E⟨i⟩ ~ ν) m.val) :
    @AEMeasurable _ _ ⊤ (m.PSpace i).1.ms E (m.PSpace i).1.μ
    ∧ @Measure.map _ _ (m.ms i) ⊤ E (m.μ i) = @PMF.toMeasure A ⊤ ν := by
  obtain ⟨P, hPle, hae, hmap⟩ := hasDistribution_witness m h
  obtain ⟨hae_m, hmap_m⟩ := map_eq_map_of_pspace_le hPle hae
  have hbridge_m : @Measure.map _ _ (m.ms i) ⊤ E (m.μ i)
      = @Measure.map _ _ (m.PSpace i).1.ms ⊤ E (m.PSpace i).1.μ :=
    ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ m i E
  exact ⟨hae_m, by rw [hbridge_m, hmap_m, hmap]⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: The `PSpace`-form and `m.μ i`-form of a.e.-measurability of `E` at index `i` coincide
(the extracted `PSpace` measure/σ-algebra are definitionally `m`'s at a valid index). -/
private lemma ValidPSpPm.aemeasurable_PSpace_iff_μ {A : Type*} (pp : ValidPSpPm Var Val)
    {E : (Var → Val) → A} :
    @AEMeasurable _ _ ⊤ pp.PSpace.1.ms E pp.PSpace.1.μ ↔ @AEMeasurable _ _ ⊤ pp.ms E pp.μ := by
  obtain ⟨⟨⟨P, perm⟩, hcomp⟩, hv⟩ := pp
  simp only [valid] at hv
  cases P with
  | none => exact absurd rfl hv.1
  | some m' => exact Iff.rfl

omit [Finite Var] [Countable Val] in
private lemma ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ {A : Type*}
    (m : ValidIndexedPSpPm I Var Val) (i : I) {E : (Var → Val) → A} :
    @AEMeasurable _ _ ⊤ (m.PSpace i).1.ms E (m.PSpace i).1.μ
      ↔ @AEMeasurable _ _ ⊤ (m.ms i) E (m.μ i) :=
  ValidPSpPm.aemeasurable_PSpace_iff_μ ⟨m.val i, m.property i⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: The extracted `PSpace` measure and `m.μ i` induce the same almost-everywhere filter. -/
private lemma ValidPSpPm.ae_PSpace_iff_μ (pp : ValidPSpPm Var Val)
    {P : (Var → Val) → Prop} :
    (∀ᵐ s ∂pp.PSpace.1.μ, P s) ↔ (∀ᵐ s ∂pp.μ, P s) := by
  obtain ⟨⟨⟨Q, perm⟩, hcomp⟩, hv⟩ := pp
  simp only [valid] at hv
  cases Q with
  | none => exact absurd rfl hv.1
  | some m' => exact Iff.rfl

omit [Finite Var] [Countable Val] in
private lemma ValidIndexedPSpPm.ae_PSpace_iff_μ (m : ValidIndexedPSpPm I Var Val) (i : I)
    {P : (Var → Val) → Prop} :
    (∀ᵐ s ∂(m.PSpace i).1.μ, P s) ↔ (∀ᵐ s ∂(m.μ i), P s) :=
  ValidPSpPm.ae_PSpace_iff_μ ⟨m.val i, m.property i⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: Introduction form of distribution ownership: if `E` is a.e.-measurable under `m.μ i` and
pushes forward to `μ`, then `E⟨i⟩ ~ μ` holds on `m.val` (witnessed by `m` itself). Dual to
`hasDistribution_elim`; generalizes `almostSurely_intro`. -/
private lemma hasDistribution_intro {A : Type*} {E : (Var → Val) → A} {i : I} {μ : PMF A}
    (m : ValidIndexedPSpPm I Var Val)
    (hae : @AEMeasurable _ _ ⊤ (m.ms i) E (m.μ i))
    (hmap : @Measure.map _ _ (m.ms i) ⊤ E (m.μ i) = @PMF.toMeasure A ⊤ μ) :
    (E⟨i⟩ ~ μ) m.val := by
  refine ⟨_, ⟨m, rfl⟩, m.val, 1, (mul_one _).le, ownPSp_self m, ?_, ?_⟩
  · show almostMeasurable E (m.PSp i)
    rw [show m.PSp i = some (m.PSpace i) from rfl]
    exact (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ m i).2 hae
  · exact hmap

omit [Finite Var] [Countable Val] in
/-- 🤖: Distribution ownership at index `i` only constrains the probability space at that
index, so it transfers between valid resources sharing that space. -/
private lemma hasDistribution_transfer {A : Type*} {E : (Var → Val) → A} {i : I} {μ : PMF A}
    (m m' : ValidIndexedPSpPm I Var Val) (heq : m'.PSpace i = m.PSpace i)
    (h : (E⟨i⟩ ~ μ) m.val) : (E⟨i⟩ ~ μ) m'.val := by
  obtain ⟨hae, hmap⟩ := hasDistribution_elim m h
  refine hasDistribution_intro m' ?_ ?_
  · rw [← ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ m' i, heq]
    exact hae
  · rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ m' i, heq,
      ← ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ m i]
    exact hmap

-- # The primitive (non-WP) rules of Bluebell (see Fig. 9)

-- ## Distribution ownership rules

-- ### AND-TO-STAR

-- #### AND-TO-STAR: Helper lemmas

open Classical in
omit [Finite Var] [Countable Val] in
/-- 🤖: Auxiliary: for a valid element `a` and a valid witness `a'` agreeing with `a` on
`J₁ ∩ J₂` (where both `J₁, J₂` are in the idx-family), `P a` holds.
The key idea is to construct a valid intermediate element that agrees with `a'` on `J₂`
and with `a` on `J₁`, using the validity of both `a` and `a'`. -/
private lemma irrelevant_binary_inter
  {P : bProp I Var Val} {J₁ J₂ : Set I}
  (hJ₁ : irrelevant {i | i ∉ J₁} P) (hJ₂ : irrelevant {i | i ∉ J₂} P)
  {a a' : IndexedPSpPm I Var Val}
  (hva : valid a) (hva' : valid a')
  (hagree : ∀ i, i ∈ J₁ ∩ J₂ → a i = a' i) (hPa' : P a') : P a := by
  -- 🤖: Define intermediate: a on J₁, a' on J₁ᶜ
  set a₁ : IndexedPSpPm I Var Val := fun i => if i ∈ J₁ then a i else a' i
  -- 🤖: a₁ is valid
  have hva₁ : valid a₁ := by
    intro i; dsimp [a₁]
    split <;> [exact hva i; exact hva' i]
  -- 🤖: a₁ agrees with a' on J₂
  have h₂ : ∀ i, i ∈ J₂ → a₁ i = a' i := by
    intro i hi₂; dsimp [a₁]
    split
    · rename_i hi₁; exact hagree i ⟨hi₁, hi₂⟩
    · rfl
  -- 🤖: P a₁ by irrelevant J₂ᶜ
  have hPa₁ : P a₁ := by
    apply hJ₂; exact ⟨a', hva', fun i hi => h₂ i (by rwa [Set.mem_setOf_eq, not_not] at hi), hPa'⟩
  -- 🤖: a agrees with a₁ on J₁
  have h₁ : ∀ i, i ∈ J₁ → a i = a₁ i := by
    intro i hi; dsimp [a₁]; rw [if_pos hi]
  -- 🤖: P a by irrelevant J₁ᶜ
  exact hJ₁ a ⟨a₁, hva₁, fun i hi => h₁ i (by rwa [Set.mem_setOf_eq, not_not] at hi), hPa₁⟩

open Classical in
omit [Finite Var] [Countable Val] in
/-- 🤖: For a finite family of sets satisfying irrelevance, the intersection also satisfies
irrelevance when both elements are valid. Proved by finite induction on the family. -/
private lemma irrelevant_sInter_valid [Inhabited Var] [Finite I]
  {P : bProp I Var Val} {S : Set (Set I)} (hS : ∀ J ∈ S, irrelevant {i | i ∉ J} P)
  {a a' : IndexedPSpPm I Var Val} (hva : valid a) (hva' : valid a')
  (hagree : ∀ i, i ∈ ⋂₀ S → a i = a' i) (hPa' : P a') : P a := by
  contrapose! hPa';
  have h_finite_S : Set.Finite S := by
    exact Set.toFinite S;
  have h_ind : ∀ (S : Finset (Set I)), (∀ J ∈ S, irrelevant {i | i ∉ J} P) → ∀ (a a' : IndexedPSpPm I Var Val), valid a → valid a' → (∀ i ∈ ⋂₀ S, a i = a' i) → P a' → P a := by
    intro S hS a a' hva hva' hagree hPa'
    induction' S using Finset.induction with J S hS ih generalizing a a';
    · convert hPa' using 1;
      exact funext fun i => hagree i ( by simp +decide ) ▸ rfl;
    · -- 🤖: Define intermediate c : IndexedPSpPm I Var Val as c i = a i if i ∈ J, a' i if i ∉ J.
      set c : IndexedPSpPm I Var Val := fun i => if i ∈ J then a i else a' i;
      have hc_valid : valid c := by
        exact fun i => by unfold c; split_ifs <;> [ exact hva i; exact hva' i ] ;
      have hc_agree : ∀ i ∈ ⋂₀ S, c i = a' i := by
        grind +splitImp;
      have hc_P : P c := by
        exact ih ( fun J hJ => hS J ( Finset.mem_insert_of_mem hJ ) ) c a' hc_valid hva' hc_agree hPa';
      have := hS J ( Finset.mem_insert_self _ _ );
      apply this;
      grind +revert;
  exact fun h => hPa' <| h_ind h_finite_S.toFinset ( fun J hJ => hS J <| h_finite_S.mem_toFinset.mp hJ ) a a' hva hva' ( fun i hi => hagree i <| by simpa using hi ) h

open Classical in
omit [Finite Var] [Countable Val] in
/-- 🤖: The key locality property: `P` is irrelevant to indices outside `idx P`.
This is stated in the Bluebell paper (p.17) as a property of the `idx` definition.
When `I` is finite, the family `{J | irrelevant {i | i ∉ J} P}` is finite, so the
arbitrary intersection `idx P` inherits the irrelevance property via
`irrelevant_sInter_valid` and the `UpperSet` structure of assertions. -/
private lemma irrelevant_idx_compl [Inhabited Var] [Finite I]
  (P : bProp I Var Val) : irrelevant {i | i ∉ idx P} P := by
  intro a ha
  obtain ⟨a', ha', hagree', hPa'⟩ := ha
  set a₀ : IndexedPSpPm I Var Val := fun i => if i ∈ idx P then a' i else 1 with ha₀_def
  -- 🤖: By definition of `a₀`, it is valid.
  have ha₀_valid : valid a₀ := by
    intro i
    simp only [ha₀_def]
    by_cases hi : i ∈ idx P
    · simp only [if_pos hi]; exact ha' i
    · simp only [if_neg hi]; exact valid_one
  -- 🤖: By definition of `a₀`, it agrees with `a'` on `idx P`.
  have ha₀_a'_agree : ∀ i ∈ idx P, a₀ i = a' i := by
    intro i hi; simp only [ha₀_def, if_pos hi]
  -- 🤖: `P a₀` follows from irrelevance on the intersection defining `idx P`.
  have ha₀_P : P a₀ :=
    irrelevant_sInter_valid (fun J hJ => hJ) ha₀_valid ha' ha₀_a'_agree hPa'
  -- 🤖: `a₀ ≤ a`, so `P a` by upward closure of the assertion `P`.
  refine P.upper' ?_ ha₀_P
  intro i
  simp only [ha₀_def]
  by_cases hi : i ∈ idx P
  · rw [if_pos hi]
    exact le_of_eq (hagree' i (by simpa using hi)).symm
  · rw [if_neg hi]
    exact IndexedPSpPm.one_le I Val Var i

-- #### AND-TO-STAR: Spec & Proof

open Classical in
omit [Finite Var] [Countable Val] in
theorem And_To_Star [Inhabited Var] [Finite I]
  (P Q : bProp I Var Val) :
      idx P ∩ idx Q = ∅
    → P ∧ Q ⊢ P ∗ Q := by
  intro hdisj m hv ⟨hPm, hQm⟩
  -- 🤖: Construct b₁ = m on idx P, 1 elsewhere; b₂ = m on (idx P)ᶜ, 1 on idx P
  refine ⟨fun i => if i ∈ idx P then m i else 1,
          fun i => if i ∈ idx P then 1 else m i, ?_, ?_, ?_⟩
  · -- 🤖: b₁ * b₂ ≤ m
    intro i
    simp only [Pi.mul_apply]
    by_cases hi : i ∈ idx P
    · simp [hi]
    · simp [hi]
  · -- P b₁
    exact irrelevant_idx_compl P (fun i => if i ∈ idx P then m i else 1)
      ⟨m, hv, fun i hi => by simp only [Set.mem_setOf_eq, not_not] at hi; simp [hi], hPm⟩
  · -- Q b₂
    have hcompl : irrelevant {i | i ∉ idx Q} Q := irrelevant_idx_compl Q
    apply hcompl
    refine ⟨m, hv, fun i hi => ?_, hQm⟩
    simp only [Set.mem_setOf_eq, not_not] at hi
    have hni : i ∉ idx P := by
      intro hip
      have : i ∈ idx P ∩ idx Q := ⟨hip, hi⟩
      rw [hdisj] at this
      exact this.elim
    simp [hni]

-- ### DIST-INJ

open MeasureTheory in
omit [Finite Var] [Countable Val] in
theorem Dist_Inj
  {A : Type*} {E : (Var → Val) → A} {i : I} {μ μ' : PMF A}
  : E⟨i⟩ ~ μ ∧ E⟨i⟩ ~ μ' ⊢ ⌜μ = μ'⌝ := by
  intro m hv h
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨q₁, ⟨P, hq₁P⟩, hq₁m⟩ := h₁
  subst hq₁P
  obtain ⟨b₁, b₂, hle, hown, body⟩ := hq₁m
  obtain ⟨q₁', ⟨p, hq₁'p⟩, hq₁'b₁⟩ := hown
  subst hq₁'p
  obtain ⟨hpown, hsome⟩ := hq₁'b₁
  obtain ⟨q₂, ⟨P', hq₂P'⟩, hq₂m⟩ := h₂
  subst hq₂P'
  obtain ⟨b₁', b₂', hle', hown', body'⟩ := hq₂m
  obtain ⟨q₂', ⟨p', hq₂'p'⟩, hq₂'b₁'⟩ := hown'
  subst hq₂'p'
  obtain ⟨hpown', hsome'⟩ := hq₂'b₁'
  simp only [almostMeasurable, ValidIndexedPSpPm.PSp, ValidPSpPm.PSp] at body body'
  obtain ⟨ham, hμ₁⟩ := body
  obtain ⟨ham', hμ₂⟩ := body'
  have hv_i : valid (m i) := hv i
  have hmi_ne_top : (m i).1.1 ≠ (⊤ : PSp (Var → Val)) := hv_i.1
  match hmi : (m i).1.1 with
  | none => contradiction
  | some y =>
  have hPi_le_m := le_trans (hpown i).1 (le_trans PSp.le_of_mul_left (hle i).1)
  have hP'i_le_m := le_trans (hpown' i).1 (le_trans PSp.le_of_mul_left (hle' i).1)
  rw [hmi] at hPi_le_m hP'i_le_m
  have hxy : P.PSpace i ≤ y := by cases hPi_le_m; assumption
  have hx'y : P'.PSpace i ≤ y := by cases hP'i_le_m; assumption
  have key : @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ
    = @Measure.map _ _ (P'.PSpace i).1.ms ⊤ E (P'.PSpace i).1.μ := by
    apply @Measure.ext _ ⊤
    intro u hu
    simp only [ValidIndexedPSpPm.PSpace] at *
    erw [Measure.map_apply_of_aemeasurable ham hu, Measure.map_apply_of_aemeasurable ham' hu]
    letI : MeasurableSpace A := ⊤
    set f := AEMeasurable.mk E ham
    set f' := AEMeasurable.mk E ham'
    have hf_meas : @Measurable _ _ (P.PSpace i).1.ms ⊤ f := by measurability
    have hf'_meas : @Measurable _ _ (P'.PSpace i).1.ms ⊤ f' := by measurability
    have hf_ae : f =ᵐ[(P.PSpace i).1.μ] E := (AEMeasurable.ae_eq_mk ham).symm
    have hf'_ae : f' =ᵐ[(P'.PSpace i).1.μ] E := (AEMeasurable.ae_eq_mk ham').symm
    have h1 : (P.PSpace i).1.μ (E ⁻¹' u) = (P.PSpace i).1.μ (f ⁻¹' u) :=
      measure_congr (hf_ae.symm.preimage u)
    have h3 : (P'.PSpace i).1.μ (E ⁻¹' u) = (P'.PSpace i).1.μ (f' ⁻¹' u) :=
      measure_congr (hf'_ae.symm.preimage u)
    have h2 : (P.PSpace i).1.μ (f ⁻¹' u) = y.1.μ (f ⁻¹' u) :=
      MeasureOnSpace.le_preserves_measure hxy (hf_meas hu)
    have h4 : (P'.PSpace i).1.μ (f' ⁻¹' u) = y.1.μ (f' ⁻¹' u) :=
      MeasureOnSpace.le_preserves_measure hx'y (hf'_meas hu)
    have extend_ae : ∀ {g : (Var → Val) → A} {z : PSpace (Var → Val)}
      (hzy : z ≤ y) (_ : g =ᵐ[z.1.μ] E), g =ᵐ[y.1.μ] E := by
      intro g z hzy hg_ae
      rw [Filter.EventuallyEq, ae_iff] at hg_ae
      rcases @exists_measurable_superset_of_null _ z.1.ms z.1.μ _ hg_ae
        with ⟨N, hN_sub, hN_meas, hN_null⟩
      have hN_y : y.1.μ N = 0 := by
        rw [← hN_null]; exact (MeasureOnSpace.le_preserves_measure hzy hN_meas).symm
      exact measure_mono_null hN_sub hN_y
    have hff'_ae : f =ᵐ[y.1.μ] f' :=
      (extend_ae hxy hf_ae).trans (extend_ae hx'y hf'_ae).symm
    have h5 : y.1.μ (f ⁻¹' u) = y.1.μ (f' ⁻¹' u) :=
      measure_congr (hff'_ae.preimage u)
    change (P.PSpace i).1.μ (E ⁻¹' u) = (P'.PSpace i).1.μ (E ⁻¹' u)
    rw [h1, h2, h5, ← h4, ← h3]
  show μ = μ'
  apply @PMF.toMeasure_injective A ⊤
  have bridge : ∀ (Q : ValidIndexedPSpPm I Var Val),
      @Measure.map _ _ (Q.ms i) ⊤ E (Q.μ i)
      = @Measure.map _ _ (Q.PSpace i).1.ms ⊤ E (Q.PSpace i).1.μ := by
    intro Q
    obtain ⟨Qval, Qprop⟩ := Q
    have hv_Q := Qprop i
    rcases hQi : Qval i with ⟨⟨P_, perm_⟩, hcomp⟩
    simp only [hQi, valid] at hv_Q
    cases hP_ : P_ with
    | none => subst hP_; exact absurd rfl hv_Q.1
    | some m' =>
      subst hP_
      exact ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨Qval i, Qprop i⟩ E
  calc @PMF.toMeasure A ⊤ μ
      = @Measure.map _ _ (P.ms i) ⊤ E (P.μ i) := hμ₁.symm
    _ = @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ := bridge P
    _ = @Measure.map _ _ (P'.PSpace i).1.ms ⊤ E (P'.PSpace i).1.μ := key
    _ = @Measure.map _ _ (P'.ms i) ⊤ E (P'.μ i) := (bridge P').symm
    _ = @PMF.toMeasure A ⊤ μ' := hμ₂

-- ### 🤖: Splitting a resource along an almost-sure event

omit [Finite Var] [Countable Val] in
/-- 🤖: Reading off the extracted `PSpace` of a valid indexed resource from an explicit
`some`-representation of its component. -/
private lemma ValidIndexedPSpPm.PSpace_of_some (B : ValidIndexedPSpPm I Var Val) (i : I)
    {P : _root_.PSpace (Var → Val)} (h : (B.val i).1.1 = some P) : B.PSpace i = P := by
  have h' := B.val_psp_eq_some i
  rw [h] at h'
  exact (Option.some.injEq _ _ ▸ h').symm


/-- 🤖: Half of a permission (permissions multiply by pointwise addition). -/
private def permHalf (p : Permission Var) : Permission Var := fun x => p x / 2

omit [Finite Var] [Countable Val] [Inhabited Val] in
/-- 🤖: A permission is the product of two copies of its half. -/
private lemma permHalf_mul_self (p : Permission Var) : permHalf p * permHalf p = p := by
  funext x
  show p x / 2 + p x / 2 = p x
  rw [← two_mul, mul_div_cancel₀]
  norm_num

omit [Finite Var] [Countable Val] [Inhabited Val] in
/-- 🤖: Halving a permission does not change the variables it is irrelevant to. -/
private lemma irr_permHalf (p : Permission Var) : Irr (permHalf p) = Irr p := by
  ext x
  show p x / 2 = 0 ↔ p x = 0
  constructor
  · intro h; simpa using (div_eq_zero_iff.mp h).resolve_right (by norm_num)
  · intro h; simp [h]

omit [Finite Var] [Countable Val] [Inhabited Val] in
/-- 🤖: Halving preserves validity of a permission. -/
private lemma valid_permHalf {p : Permission Var} (h : ✓ p) : ✓ (permHalf p) := by
  intro x
  calc p x / 2 ≤ p x := div_le_self (by positivity) (by norm_num)
    _ ≤ 1 := h x

omit [Finite Var] [Countable Val] in
/-- 🤖: Compatibility only constrains the measurable sets of the space and the variables the
permission is irrelevant to, so it is inherited by coarser spaces and permissions with a
smaller irrelevance set. -/
private lemma compatiblePerm_mono {P Q : PSpace (Var → Val)} {p q : Permission Var}
    (hPQ : P.1.ms ≤ Q.1.ms) (hIrr : Irr p ⊆ Irr q) (hQ : PSpace.compatiblePerm Q q) :
    PSpace.compatiblePerm P p :=
  fun u hu s hs x hx v => hQ u (hPQ u hu) s hs x (hIrr hx) v

omit [Finite Var] [Countable Val] in
/-- 🤖: Every set in the σ-algebra generated by a null set is null or conull. -/
private lemma zero_or_one_of_generateFrom_null
    {ms : MeasurableSpace (Var → Val)} {μ : @Measure (Var → Val) ms}
    [IsProbabilityMeasure μ] {N : Set (Var → Val)} (hN : @MeasurableSet _ ms N) (hN0 : μ N = 0) :
    ∀ u, @MeasurableSet _ (MeasurableSpace.generateFrom {N}) u → μ u = 0 ∨ μ u = 1 := by
  have hle : MeasurableSpace.generateFrom {N} ≤ ms :=
    MeasurableSpace.generateFrom_le (by rintro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hN)
  intro u hu
  induction hu with
  | basic t ht => exact Or.inl (by rw [Set.mem_singleton_iff.mp ht]; exact hN0)
  | empty => exact Or.inl (by simp)
  | compl t ht iht =>
    have htm : @MeasurableSet _ ms t := hle t ht
    rcases iht with h | h
    · exact Or.inr (by
        rw [MeasureTheory.measure_compl htm (MeasureTheory.measure_ne_top _ _), h,
          MeasureTheory.measure_univ, tsub_zero])
    · exact Or.inl (by
        rw [MeasureTheory.measure_compl htm (MeasureTheory.measure_ne_top _ _), h,
          MeasureTheory.measure_univ, tsub_self])
  | iUnion f hf ihf =>
    by_cases hone : ∃ n, μ (f n) = 1
    · obtain ⟨n, hn⟩ := hone
      exact Or.inr (le_antisymm MeasureTheory.prob_le_one
        (hn ▸ MeasureTheory.measure_mono (Set.subset_iUnion f n)))
    · refine Or.inl (MeasureTheory.measure_iUnion_null fun n => ?_)
      exact (ihf n).resolve_right (fun h => hone ⟨n, h⟩)

omit [Finite Var] [Countable Val] in
/-- 🤖: Splitting a valid resource at index `i` along a null set `N`.
The first component keeps only the (`μ`-trivial) σ-algebra generated by `N`, the second
keeps the full space, and the permission at `i` is shared equally between the two.
Because the σ-algebra generated by a null set is independent of everything, the two
components recombine to (a resource below) the original one. -/
private lemma exists_null_split
    (M : ValidIndexedPSpPm I Var Val) (i : I)
    {N : Set (Var → Val)} (hNmeas : @MeasurableSet _ (M.PSpace i).1.ms N)
    (hN0 : (M.PSpace i).1.μ N = 0) :
    ∃ B₁ B₂ : ValidIndexedPSpPm I Var Val,
      B₁.val * B₂.val ≤ M.val ∧ (∀ᵐ s ∂(B₁.PSpace i).1.μ, s ∉ N) ∧ B₂.PSpace i = M.PSpace i := by
  classical
  haveI : IsProbabilityMeasure (M.PSpace i).1.μ := (M.PSpace i).2
  set F : MeasurableSpace (Var → Val) := MeasurableSpace.generateFrom {N} with hFdef
  have hF : F ≤ (M.PSpace i).1.ms :=
    MeasurableSpace.generateFrom_le
      (by rintro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hNmeas)
  set T : PSpace (Var → Val) := PSpace.trim (p := M.PSpace i) (h := hF) with hTdef
  set ph : Permission Var := permHalf (M.perm i) with hphdef
  have hcomp0 : PSpace.compatiblePerm (M.PSpace i) (M.perm i) := by
    have h0 := (M.val i).2
    rw [M.val_psp_eq_some i] at h0
    exact h0
  have hIrr : Irr ph ⊆ Irr (M.perm i) := by rw [hphdef, irr_permHalf]
  have hcompM : PSpace.compatiblePerm (M.PSpace i) ph :=
    compatiblePerm_mono le_rfl hIrr hcomp0
  have hcompT : PSpace.compatiblePerm T ph := compatiblePerm_mono hF hIrr hcomp0
  have hvalidph : ✓ ph := valid_permHalf (M.property i).2
  set c₁ : IndexedPSpPm I Var Val :=
    Function.update (1 : IndexedPSpPm I Var Val) i ⟨⟨(T : PSp (Var → Val)), ph⟩, hcompT⟩
    with hc₁def
  set c₂ : IndexedPSpPm I Var Val :=
    Function.update M.val i
      ⟨⟨((M.PSpace i : PSpace (Var → Val)) : PSp (Var → Val)), ph⟩, hcompM⟩ with hc₂def
  have hc₁i : c₁ i = ⟨⟨(T : PSp (Var → Val)), ph⟩, hcompT⟩ := by
    rw [hc₁def, Function.update_self]
  have hc₂i : c₂ i =
      ⟨⟨((M.PSpace i : PSpace (Var → Val)) : PSp (Var → Val)), ph⟩, hcompM⟩ := by
    rw [hc₂def, Function.update_self]
  have hc₁ne : ∀ j, j ≠ i → c₁ j = 1 := by
    intro j hj; rw [hc₁def, Function.update_of_ne hj]; rfl
  have hc₂ne : ∀ j, j ≠ i → c₂ j = M.val j := by
    intro j hj; rw [hc₂def, Function.update_of_ne hj]
  have hv₁ : valid c₁ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₁i]; exact ⟨Option.some_ne_none _, hvalidph⟩
    · rw [hc₁ne j hj]; exact valid_one
  have hv₂ : valid c₂ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₂i]; exact ⟨Option.some_ne_none _, hvalidph⟩
    · rw [hc₂ne j hj]; exact M.property j
  refine ⟨⟨c₁, hv₁⟩, ⟨c₂, hv₂⟩, ?_, ?_, ?_⟩
  · intro j
    show (c₁ j * c₂ j : PSpPm Var Val) ≤ M.val j
    by_cases hj : j = i
    · subst hj
      have hmul : ((T : PSp (Var → Val)) * ((M.PSpace j : PSpace (Var → Val)) : PSp (Var → Val)))
          = ((M.PSpace j : PSpace (Var → Val)) : PSp (Var → Val)) :=
        mul_respect_independentProduct
          (psp_trim_indep hF (zero_or_one_of_generateFrom_null hNmeas hN0))
      have hval : ((⟨⟨(T : PSp (Var → Val)), ph⟩, hcompT⟩ : PSpPm Var Val) *
          ⟨⟨((M.PSpace j : PSpace (Var → Val)) : PSp (Var → Val)), ph⟩, hcompM⟩).1
          = (M.val j).1 := by
        refine Prod.ext ?_ ?_
        · show ((T : PSp (Var → Val)) * ((M.PSpace j : PSpace (Var → Val)) : PSp (Var → Val)))
            = (M.val j).1.1
          rw [hmul, M.val_psp_eq_some j]
          rfl
        · show ph * ph = (M.val j).1.2
          rw [hphdef, permHalf_mul_self]
          rfl
      rw [hc₁i, hc₂i]
      exact le_of_eq (Subtype.ext hval)
    · rw [hc₁ne j hj, hc₂ne j hj, one_mul]
  · have hPS : ValidIndexedPSpPm.PSpace (⟨c₁, hv₁⟩ : ValidIndexedPSpPm I Var Val) i = T :=
      ValidIndexedPSpPm.PSpace_of_some ⟨c₁, hv₁⟩ i (by
        show (c₁ i).1.1 = some T
        rw [hc₁i]
        rfl)
    rw [hPS]
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    show (MeasureTheory.Measure.trim (M.PSpace i).1.μ hF) N = 0
    rw [MeasureTheory.trim_measurableSet_eq hF
      (MeasurableSpace.measurableSet_generateFrom rfl)]
    exact hN0
  · exact ValidIndexedPSpPm.PSpace_of_some ⟨c₂, hv₂⟩ i (by
      show (c₂ i).1.1 = some (M.PSpace i)
      rw [hc₂i]
      rfl)

omit [Finite Var] [Countable Val] in
/-- 🤖: Splitting a valid resource along a single index `i`: the first component keeps the
space at `i` only, the second keeps everything else.  Since the two components are supported
on disjoint sets of indices they recombine below the original resource. -/
private lemma exists_index_split (M : ValidIndexedPSpPm I Var Val) (i : I) :
    ∃ B₁ B₂ : ValidIndexedPSpPm I Var Val,
      B₁.val * B₂.val ≤ M.val ∧ B₁.PSpace i = M.PSpace i ∧
        ∀ j, j ≠ i → B₂.PSpace j = M.PSpace j := by
  classical
  set c₁ : IndexedPSpPm I Var Val := Function.update (1 : IndexedPSpPm I Var Val) i (M.val i)
    with hc₁def
  set c₂ : IndexedPSpPm I Var Val := Function.update M.val i 1 with hc₂def
  have hc₁i : c₁ i = M.val i := by rw [hc₁def, Function.update_self]
  have hc₂i : c₂ i = 1 := by rw [hc₂def, Function.update_self]
  have hc₁ne : ∀ j, j ≠ i → c₁ j = 1 := by
    intro j hj; rw [hc₁def, Function.update_of_ne hj]; rfl
  have hc₂ne : ∀ j, j ≠ i → c₂ j = M.val j := by
    intro j hj; rw [hc₂def, Function.update_of_ne hj]
  have hv₁ : valid c₁ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₁i]; exact M.property j
    · rw [hc₁ne j hj]; exact valid_one
  have hv₂ : valid c₂ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₂i]; exact valid_one
    · rw [hc₂ne j hj]; exact M.property j
  refine ⟨⟨c₁, hv₁⟩, ⟨c₂, hv₂⟩, ?_, ?_, ?_⟩
  · intro j
    show (c₁ j * c₂ j : PSpPm Var Val) ≤ M.val j
    by_cases hj : j = i
    · subst hj; rw [hc₁i, hc₂i, mul_one]
    · rw [hc₁ne j hj, hc₂ne j hj, one_mul]
  · exact ValidIndexedPSpPm.PSpace_of_some ⟨c₁, hv₁⟩ i (by
      show (c₁ i).1.1 = some (M.PSpace i)
      rw [hc₁i]
      exact M.val_psp_eq_some i)
  · intro j hj
    exact ValidIndexedPSpPm.PSpace_of_some ⟨c₂, hv₂⟩ j (by
      show (c₂ j).1.1 = some (M.PSpace j)
      rw [hc₂ne j hj]
      exact M.val_psp_eq_some j)

-- ### SURE-MERGE

theorem Sure_Merge
  {A : Type*}
  {E₁ E₂ : (Var → Val) → Prop} {i : I}
  : ⌈E₁⟨i⟩⌉ ∗ ⌈E₂⟨i⟩⌉ ⊣⊢ ⌈(fun s => E₁ s ∧ E₂ s)⟨i⟩⌉ := by
    constructor
    · exact Sure_Merge_fwd
    · intro m hm h
      set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩ with hM
      have hae : ∀ᵐ s ∂(M.PSpace i).1.μ, E₁ s ∧ E₂ s := almostSurely_ae M h
      obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
        @MeasureTheory.exists_measurable_superset_of_null _ (M.PSpace i).1.ms (M.PSpace i).1.μ _
          (MeasureTheory.ae_iff.mp hae)
      obtain ⟨B₁, B₂, hle, hB₁, hB₂⟩ := exists_null_split M i hNmeas hN0
      refine ⟨B₁.val, B₂.val, hle, ?_, ?_⟩
      · refine almostSurely_intro B₁ ?_
        filter_upwards [hB₁] with s hs
        by_contra hE₁
        exact hs (hNsub (fun hc => hE₁ hc.1))
      · refine almostSurely_intro B₂ ?_
        rw [hB₂]
        filter_upwards [hae] with s hs using hs.2

-- ### Joint laws of independent factors

omit [Finite Var] [Countable Val] in
/-- 🤖: An almost-everywhere equality transfers from a coarser probability space to a finer
one, since the finer measure restricts to the coarser one. -/
private lemma ae_eq_of_pspace_le {A : Type*} {p w : PSpace (Var → Val)} (hpw : p ≤ w)
    {f g : (Var → Val) → A} (h : f =ᵐ[p.1.μ] g) : f =ᵐ[w.1.μ] g := by
  have h0 : p.1.μ {x | f x ≠ g x} = 0 := MeasureTheory.ae_iff.mp h
  obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
    @MeasureTheory.exists_measurable_superset_of_null _ p.1.ms p.1.μ _ h0
  refine MeasureTheory.ae_iff.mpr (MeasureTheory.measure_mono_null hNsub ?_)
  rw [← MeasureOnSpace.le_preserves_measure hpw hNmeas]
  exact hN0

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: If `w` is the independent product of `p` and `q`, and `E₁` (resp. `E₂`) is distributed
according to `μ₁` (resp. `μ₂`) on `p` (resp. `q`), then the pair `(E₁, E₂)` is distributed
according to the product distribution `μ₁ ⊗ μ₂` on `w`. -/
private lemma map_pair_of_isIndependentProduct {A B : Type*}
    {w p q : PSpace (Var → Val)} (hw : w =ᵢ p ⊕ᵢ q)
    {E₁ : (Var → Val) → A} {E₂ : (Var → Val) → B} {μ₁ : PMF A} {μ₂ : PMF B}
    (hae₁ : @AEMeasurable _ _ ⊤ p.1.ms E₁ p.1.μ)
    (hmap₁ : @Measure.map _ _ p.1.ms ⊤ E₁ p.1.μ = @PMF.toMeasure A ⊤ μ₁)
    (hae₂ : @AEMeasurable _ _ ⊤ q.1.ms E₂ q.1.μ)
    (hmap₂ : @Measure.map _ _ q.1.ms ⊤ E₂ q.1.μ = @PMF.toMeasure B ⊤ μ₂) :
    @AEMeasurable _ _ ⊤ w.1.ms (fun s => (E₁ s, E₂ s)) w.1.μ ∧
      @Measure.map _ _ w.1.ms ⊤ (fun s => (E₁ s, E₂ s)) w.1.μ
        = @PMF.toMeasure (A × B) ⊤ (μ₁ ⊗ μ₂) := by
  classical
  haveI : IsProbabilityMeasure w.1.μ := w.2
  obtain ⟨g₁, hg₁meas, hg₁supp, hg₁ae⟩ := PMF.exists_measurable_support_valued p.1.μ hae₁ hmap₁
  obtain ⟨g₂, hg₂meas, hg₂supp, hg₂ae⟩ := PMF.exists_measurable_support_valued q.1.μ hae₂ hmap₂
  have hp : p ≤ w := PSpace.le_of_isIndependentProduct_left hw
  have hq : q ≤ w := PSpace.le_of_isIndependentProduct_right hw
  have hg₁w : @Measurable _ _ w.1.ms ⊤ g₁ := hg₁meas.mono hp.1 le_rfl
  have hg₂w : @Measurable _ _ w.1.ms ⊤ g₂ := hg₂meas.mono hq.1 le_rfl
  have hpair : @Measurable _ _ w.1.ms ⊤ (fun s => (g₁ s, g₂ s)) :=
    Measurable.prod_mk_top_of_countable_range μ₁.support_countable μ₂.support_countable
      hg₁w hg₂w hg₁supp hg₂supp
  have haeq : (fun s => (E₁ s, E₂ s)) =ᵐ[w.1.μ] (fun s => (g₁ s, g₂ s)) := by
    filter_upwards [ae_eq_of_pspace_le hp hg₁ae, ae_eq_of_pspace_le hq hg₂ae] with s hs₁ hs₂
    rw [hs₁, hs₂]
  refine ⟨⟨_, hpair, haeq⟩, ?_⟩
  rw [Measure.map_congr haeq]
  letI : MeasurableSpace (A × B) := ⊤
  haveI : IsProbabilityMeasure (@Measure.map _ _ w.1.ms ⊤ (fun s => (g₁ s, g₂ s)) w.1.μ) :=
    MeasureTheory.Measure.isProbabilityMeasure_map hpair.aemeasurable
  refine PMF.toMeasure_eq_of_apply_singleton _ _ (fun c => ?_)
  obtain ⟨a, b⟩ := c
  have hpre : (fun s => (g₁ s, g₂ s)) ⁻¹' {(a, b)} = g₁ ⁻¹' {a} ∩ g₂ ⁻¹' {b} := by
    ext s; simp [Prod.ext_iff]
  have hlaw₁ : p.1.μ (g₁ ⁻¹' {a}) = μ₁ a := by
    have hmapg : @Measure.map _ _ p.1.ms ⊤ g₁ p.1.μ = @PMF.toMeasure A ⊤ μ₁ := by
      rw [← hmap₁]; exact (Measure.map_congr hg₁ae).symm
    have happly := Measure.map_apply (μ := p.1.μ) (f := g₁) hg₁meas (s := ({a} : Set A)) trivial
    rw [hmapg] at happly
    letI : MeasurableSpace A := ⊤
    haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
    rw [← happly, PMF.toMeasure_apply_singleton μ₁ a trivial]
  have hlaw₂ : q.1.μ (g₂ ⁻¹' {b}) = μ₂ b := by
    have hmapg : @Measure.map _ _ q.1.ms ⊤ g₂ q.1.μ = @PMF.toMeasure B ⊤ μ₂ := by
      rw [← hmap₂]; exact (Measure.map_congr hg₂ae).symm
    have happly := Measure.map_apply (μ := q.1.μ) (f := g₂) hg₂meas (s := ({b} : Set B)) trivial
    rw [hmapg] at happly
    letI : MeasurableSpace B := ⊤
    haveI : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
    rw [← happly, PMF.toMeasure_apply_singleton μ₂ b trivial]
  rw [Measure.map_apply hpair trivial, hpre, hw.2 (g₁ ⁻¹' {a}) (hg₁meas trivial)
    (g₂ ⁻¹' {b}) (hg₂meas trivial), hlaw₁, hlaw₂]
  rfl

omit [Finite Var] [Countable Val] in
/-- 🤖: The probability space at index `i` of a product of two valid resources is the
independent product of the two probability spaces at that index. -/
private lemma PSpace_mul_isIndependentProduct (B₁ B₂ W : ValidIndexedPSpPm I Var Val)
    (h : W.val = B₁.val * B₂.val) (i : I) :
    W.PSpace i =ᵢ (B₁.PSpace i) ⊕ᵢ (B₂.PSpace i) := by
  refine PSp.mul_inversion ?_
  rw [← B₁.val_psp_eq_some i, ← B₂.val_psp_eq_some i, ← W.val_psp_eq_some i, h]
  rfl

omit [Finite Var] [Countable Val] in
/-- 🤖: Splitting a valid resource at index `i` along an independent product of probability
spaces below the one held at `i`: the two components carry the two factors, and share the
permission at `i` equally. -/
private lemma exists_pspace_split (M : ValidIndexedPSpPm I Var Val) (i : I)
    {p q w : PSpace (Var → Val)} (hw : w =ᵢ p ⊕ᵢ q) (hwle : w ≤ M.PSpace i) :
    ∃ B₁ B₂ : ValidIndexedPSpPm I Var Val,
      B₁.val * B₂.val ≤ M.val ∧ B₁.PSpace i = p ∧ B₂.PSpace i = q := by
  classical
  set ph : Permission Var := permHalf (M.perm i) with hphdef
  have hcomp0 : PSpace.compatiblePerm (M.PSpace i) (M.perm i) := by
    have h0 := (M.val i).2
    rw [M.val_psp_eq_some i] at h0
    exact h0
  have hIrr : Irr ph ⊆ Irr (M.perm i) := by rw [hphdef, irr_permHalf]
  have hple : p ≤ M.PSpace i := le_trans (PSpace.le_of_isIndependentProduct_left hw) hwle
  have hqle : q ≤ M.PSpace i := le_trans (PSpace.le_of_isIndependentProduct_right hw) hwle
  have hcompp : PSpace.compatiblePerm p ph := compatiblePerm_mono hple.1 hIrr hcomp0
  have hcompq : PSpace.compatiblePerm q ph := compatiblePerm_mono hqle.1 hIrr hcomp0
  have hvalidph : ✓ ph := valid_permHalf (M.property i).2
  set c₁ : IndexedPSpPm I Var Val :=
    Function.update (1 : IndexedPSpPm I Var Val) i ⟨⟨(p : PSp (Var → Val)), ph⟩, hcompp⟩
    with hc₁def
  set c₂ : IndexedPSpPm I Var Val :=
    Function.update (1 : IndexedPSpPm I Var Val) i ⟨⟨(q : PSp (Var → Val)), ph⟩, hcompq⟩
    with hc₂def
  have hc₁i : c₁ i = ⟨⟨(p : PSp (Var → Val)), ph⟩, hcompp⟩ := by
    rw [hc₁def, Function.update_self]
  have hc₂i : c₂ i = ⟨⟨(q : PSp (Var → Val)), ph⟩, hcompq⟩ := by
    rw [hc₂def, Function.update_self]
  have hc₁ne : ∀ j, j ≠ i → c₁ j = 1 := by
    intro j hj; rw [hc₁def, Function.update_of_ne hj]; rfl
  have hc₂ne : ∀ j, j ≠ i → c₂ j = 1 := by
    intro j hj; rw [hc₂def, Function.update_of_ne hj]; rfl
  have hv₁ : valid c₁ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₁i]; exact ⟨Option.some_ne_none _, hvalidph⟩
    · rw [hc₁ne j hj]; exact valid_one
  have hv₂ : valid c₂ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₂i]; exact ⟨Option.some_ne_none _, hvalidph⟩
    · rw [hc₂ne j hj]; exact valid_one
  refine ⟨⟨c₁, hv₁⟩, ⟨c₂, hv₂⟩, ?_, ?_, ?_⟩
  · intro j
    show (c₁ j * c₂ j : PSpPm Var Val) ≤ M.val j
    by_cases hj : j = i
    · subst hj
      have hmul : ((p : PSp (Var → Val)) * (q : PSp (Var → Val)))
          = (w : PSp (Var → Val)) := mul_respect_independentProduct hw
      rw [hc₁i, hc₂i]
      constructor
      · show ((p : PSp (Var → Val)) * (q : PSp (Var → Val))) ≤ (M.val j).1.1
        rw [hmul, M.val_psp_eq_some j]
        exact WithTop.coe_le_coe.2 hwle
      · show ph * ph ≤ (M.val j).1.2
        rw [hphdef, permHalf_mul_self]
        exact le_rfl
    · rw [hc₁ne j hj, hc₂ne j hj, one_mul]
      exact IndexedPSpPm.one_le I Val Var j
  · exact ValidIndexedPSpPm.PSpace_of_some ⟨c₁, hv₁⟩ i (by
      show (c₁ i).1.1 = some p
      rw [hc₁i]
      rfl)
  · exact ValidIndexedPSpPm.PSpace_of_some ⟨c₂, hv₂⟩ i (by
      show (c₂ i).1.1 = some q
      rw [hc₂i]
      rfl)

omit [Finite Var] [Countable Val] in
/-- 🤖: The measure induced by a product distribution on a rectangle is the product of the
measures of its sides. -/
private lemma product_toMeasure_prod {A B : Type*} (μ₁ : PMF A) (μ₂ : PMF B)
    (U : Set A) (V : Set B) :
    @PMF.toMeasure (A × B) ⊤ (μ₁ ⊗ μ₂) (U ×ˢ V)
      = (@PMF.toMeasure A ⊤ μ₁ U) * (@PMF.toMeasure B ⊤ μ₂ V) := by
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSpace (A × B) := ⊤
  rw [PMF.toMeasure_apply _ (show MeasurableSet (U ×ˢ V) from trivial),
    PMF.toMeasure_apply _ (show MeasurableSet U from trivial),
    PMF.toMeasure_apply _ (show MeasurableSet V from trivial)]
  have hpoint : ∀ (a : A) (b : B),
      (U ×ˢ V).indicator (μ₁ ⊗ μ₂) (a, b) = U.indicator μ₁ a * V.indicator μ₂ b := by
    intro a b
    have hprod : (μ₁ ⊗ μ₂) (a, b) = μ₁ a * μ₂ b := rfl
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ V <;>
      simp [Set.indicator_apply, ha, hb, Set.mem_prod, hprod]
  rw [ENNReal.tsum_prod']
  calc ∑' (a : A) (b : B), (U ×ˢ V).indicator (μ₁ ⊗ μ₂) (a, b)
      = ∑' (a : A), U.indicator (⇑μ₁) a * ∑' (b : B), V.indicator (⇑μ₂) b := by
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => hpoint a b
    _ = (∑' (a : A), U.indicator (⇑μ₁) a) * ∑' (b : B), V.indicator (⇑μ₂) b :=
        ENNReal.tsum_mul_right

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: Enlarging a σ-algebra by a null set only adds sets that are almost everywhere equal
to sets of the original σ-algebra. -/
private lemma exists_ae_eq_of_mem_sum_generateFrom_null
    {m₁ ms : MeasurableSpace (Var → Val)} (h₁ : m₁ ≤ ms) {μ : @Measure (Var → Val) ms}
    {N : Set (Var → Val)} (hN : MeasurableSet[ms] N) (hN0 : μ N = 0)
    {S : Set (Var → Val)} (hS : MeasurableSet[m₁.sum (MeasurableSpace.generateFrom {N})] S) :
    ∃ S', MeasurableSet[m₁] S' ∧ S =ᵐ[μ] S' := by
  have hNev : EventuallyMeasurableSet m₁ (MeasureTheory.ae μ) N :=
    ⟨∅, @MeasurableSet.empty _ m₁, MeasureTheory.ae_eq_empty.mpr hN0⟩
  have hle : m₁.sum (MeasurableSpace.generateFrom {N})
      ≤ eventuallyMeasurableSpace m₁ (MeasureTheory.ae μ) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro t (ht | ht)
    · exact ⟨t, ht, Filter.EventuallyEq.refl _ _⟩
    · exact MeasurableSpace.generateFrom_le
        (by rintro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hNev) t ht
  exact hle S hS

omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: A trimmed probability space sits below the original one. -/
private lemma pspace_trim_le {P : PSpace (Var → Val)} {F : MeasurableSpace (Var → Val)}
    (h : F ≤ P.1.ms) : (PSpace.trim (p := P) (h := h)) ≤ P := by
  refine ⟨h, ?_⟩
  refine @MeasureTheory.Measure.ext _ F _ _ (fun u hu => ?_)
  exact (MeasureOnSpace.trim_eq h hu).trans
    (Measure.le_preserves_measure (h := h) (μ := P.1.μ) (hu := hu)).symm

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: If the pair `(E₁, E₂)` is distributed according to the product distribution `μ₁ ⊗ μ₂`
at index `i` of a valid resource `M`, then `M` can be split into two resources carrying the
two marginal distributions separately. The two components are obtained by trimming the
probability space at `i` to the σ-algebras generated by (measurable modifications of) `E₁`
and `E₂` respectively, each enlarged by a null set on which the modifications differ. -/
private lemma exists_split_of_pair_law {A B : Type*} (M : ValidIndexedPSpPm I Var Val) (i : I)
    {E₁ : (Var → Val) → A} {E₂ : (Var → Val) → B} {μ₁ : PMF A} {μ₂ : PMF B}
    (hae : @AEMeasurable _ _ ⊤ (M.PSpace i).1.ms (fun s => (E₁ s, E₂ s)) (M.PSpace i).1.μ)
    (hmap : @Measure.map _ _ (M.PSpace i).1.ms ⊤ (fun s => (E₁ s, E₂ s)) (M.PSpace i).1.μ
      = @PMF.toMeasure (A × B) ⊤ (μ₁ ⊗ μ₂)) :
    ∃ B₁ B₂ : ValidIndexedPSpPm I Var Val, B₁.val * B₂.val ≤ M.val ∧
      (E₁⟨i⟩ ~ μ₁) B₁.val ∧ (E₂⟨i⟩ ~ μ₂) B₂.val := by
  classical
  set P : PSpace (Var → Val) := M.PSpace i with hPdef
  haveI : IsProbabilityMeasure P.1.μ := P.2
  obtain ⟨g, hgmeas, -, hgae⟩ := PMF.exists_measurable_support_valued P.1.μ hae hmap
  set g₁ : (Var → Val) → A := fun s => (g s).1 with hg₁def
  set g₂ : (Var → Val) → B := fun s => (g s).2 with hg₂def
  have hpre₁ : ∀ U : Set A, g₁ ⁻¹' U = g ⁻¹' (U ×ˢ (Set.univ : Set B)) := by
    intro U; ext s; simp [hg₁def, Set.mem_prod]
  have hpre₂ : ∀ V : Set B, g₂ ⁻¹' V = g ⁻¹' ((Set.univ : Set A) ×ˢ V) := by
    intro V; ext s; simp [hg₂def, Set.mem_prod]
  have hg₁meas : @Measurable _ _ P.1.ms ⊤ g₁ := by
    intro U _; rw [hpre₁ U]; exact hgmeas trivial
  have hg₂meas : @Measurable _ _ P.1.ms ⊤ g₂ := by
    intro V _; rw [hpre₂ V]; exact hgmeas trivial
  have hmapg : @Measure.map _ _ P.1.ms ⊤ g P.1.μ = @PMF.toMeasure (A × B) ⊤ (μ₁ ⊗ μ₂) := by
    rw [← hmap]; exact (Measure.map_congr hgae).symm
  -- 🤖: The law of `g` on rectangles is the product of the marginal laws.
  have hrect : ∀ (U : Set A) (V : Set B),
      P.1.μ (g ⁻¹' (U ×ˢ V))
        = (@PMF.toMeasure A ⊤ μ₁) U * (@PMF.toMeasure B ⊤ μ₂) V := by
    intro U V
    have happly := Measure.map_apply (μ := P.1.μ) (f := g) hgmeas
      (show MeasurableSet[⊤] (U ×ˢ V) from trivial)
    rw [hmapg] at happly
    rw [← happly, product_toMeasure_prod]
  have hmarg₁ : ∀ U : Set A, P.1.μ (g₁ ⁻¹' U) = (@PMF.toMeasure A ⊤ μ₁) U := by
    intro U
    rw [hpre₁ U, hrect]
    letI : MeasurableSpace B := ⊤
    simp
  have hmarg₂ : ∀ V : Set B, P.1.μ (g₂ ⁻¹' V) = (@PMF.toMeasure B ⊤ μ₂) V := by
    intro V
    rw [hpre₂ V, hrect]
    letI : MeasurableSpace A := ⊤
    simp
  -- 🤖: A measurable null set outside which the pair agrees with its modification.
  obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
    @MeasureTheory.exists_measurable_superset_of_null _ P.1.ms P.1.μ _
      (MeasureTheory.ae_iff.mp hgae)
  set m₁ : MeasurableSpace (Var → Val) := MeasurableSpace.comap g₁ ⊤ with hm₁def
  set m₂ : MeasurableSpace (Var → Val) := MeasurableSpace.comap g₂ ⊤ with hm₂def
  have hm₁le : m₁ ≤ P.1.ms := hg₁meas.comap_le
  have hm₂le : m₂ ≤ P.1.ms := hg₂meas.comap_le
  set F₁ : MeasurableSpace (Var → Val) := m₁.sum (MeasurableSpace.generateFrom {N}) with hF₁def
  set F₂ : MeasurableSpace (Var → Val) := m₂.sum (MeasurableSpace.generateFrom {N}) with hF₂def
  have hgenN : MeasurableSet[MeasurableSpace.generateFrom {N}] N :=
    MeasurableSpace.measurableSet_generateFrom rfl
  have hNF₁ : MeasurableSet[F₁] N := MeasurableSpace.sum_mono _ hgenN
  have hNF₂ : MeasurableSet[F₂] N := MeasurableSpace.sum_mono _ hgenN
  have hgenle : MeasurableSpace.generateFrom {N} ≤ P.1.ms :=
    MeasurableSpace.generateFrom_le (by rintro t rfl; exact hNmeas)
  have hF₁le : F₁ ≤ P.1.ms :=
    MeasurableSpace.generateFrom_le (by rintro t (ht | ht); exacts [hm₁le t ht, hgenle t ht])
  have hF₂le : F₂ ≤ P.1.ms :=
    MeasurableSpace.generateFrom_le (by rintro t (ht | ht); exacts [hm₂le t ht, hgenle t ht])
  have hFle : F₁.sum F₂ ≤ P.1.ms :=
    MeasurableSpace.generateFrom_le (by rintro t (ht | ht); exacts [hF₁le t ht, hF₂le t ht])
  set p : PSpace (Var → Val) := PSpace.trim (p := P) (h := hF₁le) with hpdef
  set q : PSpace (Var → Val) := PSpace.trim (p := P) (h := hF₂le) with hqdef
  set w : PSpace (Var → Val) := PSpace.trim (p := P) (h := hFle) with hwdef
  -- 🤖: `w` is the independent product of `p` and `q`.
  have hw : w =ᵢ p ⊕ᵢ q := by
    refine ⟨rfl, fun E hE F hF => ?_⟩
    have hEsum : MeasurableSet[F₁.sum F₂] E :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl hE)
    have hFsum : MeasurableSet[F₁.sum F₂] F :=
      MeasurableSpace.measurableSet_generateFrom (Or.inr hF)
    show (P.1.trim hFle).μ (E ∩ F) = (P.1.trim hF₁le).μ E * (P.1.trim hF₂le).μ F
    rw [MeasureOnSpace.trim_eq hFle (hEsum.inter hFsum), MeasureOnSpace.trim_eq hF₁le hE,
      MeasureOnSpace.trim_eq hF₂le hF]
    obtain ⟨E', hE'meas, hE'ae⟩ :=
      exists_ae_eq_of_mem_sum_generateFrom_null hm₁le hNmeas hN0 hE
    obtain ⟨F', hF'meas, hF'ae⟩ :=
      exists_ae_eq_of_mem_sum_generateFrom_null hm₂le hNmeas hN0 hF
    obtain ⟨U, -, hU⟩ := hE'meas
    obtain ⟨V, -, hV⟩ := hF'meas
    rw [measure_congr (hE'ae.inter hF'ae), measure_congr hE'ae, measure_congr hF'ae,
      ← hU, ← hV]
    have hinter : g₁ ⁻¹' U ∩ g₂ ⁻¹' V = g ⁻¹' (U ×ˢ V) := by
      ext s; simp [hg₁def, hg₂def, Set.mem_prod]
    rw [hinter, hrect, hmarg₁, hmarg₂]
  have hwle : w ≤ P := pspace_trim_le hFle
  obtain ⟨B₁, B₂, hle, hB₁, hB₂⟩ := exists_pspace_split M i hw hwle
  -- 🤖: On each factor the corresponding component of the pair carries its marginal law.
  have hpN : p.1.μ N = 0 := by
    rw [show p.1.μ N = (P.1.trim hF₁le).μ N from rfl, MeasureOnSpace.trim_eq hF₁le hNF₁]
    exact hN0
  have hqN : q.1.μ N = 0 := by
    rw [show q.1.μ N = (P.1.trim hF₂le).μ N from rfl, MeasureOnSpace.trim_eq hF₂le hNF₂]
    exact hN0
  have hE₁ae : E₁ =ᵐ[p.1.μ] g₁ :=
    MeasureTheory.ae_iff.mpr (measure_mono_null
      (fun s hs => hNsub (fun hc => hs (congrArg Prod.fst hc))) hpN)
  have hE₂ae : E₂ =ᵐ[q.1.μ] g₂ :=
    MeasureTheory.ae_iff.mpr (measure_mono_null
      (fun s hs => hNsub (fun hc => hs (congrArg Prod.snd hc))) hqN)
  have hg₁p : @Measurable _ _ p.1.ms ⊤ g₁ := fun U _ =>
    MeasurableSpace.measurableSet_generateFrom
      (Or.inl (⟨U, trivial, rfl⟩ : MeasurableSet[m₁] (g₁ ⁻¹' U)))
  have hg₂q : @Measurable _ _ q.1.ms ⊤ g₂ := fun V _ =>
    MeasurableSpace.measurableSet_generateFrom
      (Or.inl (⟨V, trivial, rfl⟩ : MeasurableSet[m₂] (g₂ ⁻¹' V)))
  have hmapp : @Measure.map _ _ p.1.ms ⊤ E₁ p.1.μ = @PMF.toMeasure A ⊤ μ₁ := by
    rw [Measure.map_congr hE₁ae]
    refine @MeasureTheory.Measure.ext A ⊤ _ _ (fun U _ => ?_)
    rw [Measure.map_apply hg₁p (show MeasurableSet[⊤] U from trivial),
      show p.1.μ (g₁ ⁻¹' U) = (P.1.trim hF₁le).μ (g₁ ⁻¹' U) from rfl,
      MeasureOnSpace.trim_eq hF₁le (hg₁p (show MeasurableSet[⊤] U from trivial)), hmarg₁]
  have hmapq : @Measure.map _ _ q.1.ms ⊤ E₂ q.1.μ = @PMF.toMeasure B ⊤ μ₂ := by
    rw [Measure.map_congr hE₂ae]
    refine @MeasureTheory.Measure.ext B ⊤ _ _ (fun V _ => ?_)
    rw [Measure.map_apply hg₂q (show MeasurableSet[⊤] V from trivial),
      show q.1.μ (g₂ ⁻¹' V) = (P.1.trim hF₂le).μ (g₂ ⁻¹' V) from rfl,
      MeasureOnSpace.trim_eq hF₂le (hg₂q (show MeasurableSet[⊤] V from trivial)), hmarg₂]
  refine ⟨B₁, B₂, hle, hasDistribution_intro B₁ ?_ ?_, hasDistribution_intro B₂ ?_ ?_⟩
  · refine (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ B₁ i).1 ?_
    rw [hB₁]
    exact ⟨g₁, hg₁p, hE₁ae⟩
  · rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ B₁ i E₁, hB₁]
    exact hmapp
  · refine (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ B₂ i).1 ?_
    rw [hB₂]
    exact ⟨g₂, hg₂q, hE₂ae⟩
  · rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ B₂ i E₂, hB₂]
    exact hmapq

-- ### 🤖: Shrinking the permissions of a permission-absorbing assertion

/-- 🤖: The permission value `1/n`. -/
private def invPos (n : ℕ+) : ℚ≥0 := ⟨mkRat 1 n.1, Rat.mkRat_nonneg (by norm_num) n.1⟩

omit [DecidableEq Var] [Inhabited Val] [Finite Var] [Countable Val] in
/-- 🤖: The permission value `1/n` is nonzero. -/
private lemma invPos_ne_zero (n : ℕ+) : invPos n ≠ 0 := by
  intro h
  have hval : mkRat 1 n.1 = (0 : ℚ) := congrArg Subtype.val h
  rw [Rat.mkRat_eq_zero n.2.ne'] at hval
  exact one_ne_zero hval

omit [DecidableEq Var] [Inhabited Val] [Finite Var] [Countable Val] in
/-- 🤖: The permission value `1/n` is at most `1`. -/
private lemma invPos_le_one (n : ℕ+) : invPos n ≤ 1 := by
  have hn : (1 : ℚ) ≤ (n.1 : ℚ) := by exact_mod_cast n.2
  have : (mkRat 1 n.1 : ℚ) ≤ 1 := by
    rw [Rat.mkRat_eq_div]
    rw [div_le_one (by linarith)]
    exact_mod_cast hn
  simpa [invPos, ← NNRat.coe_le_coe] using this

omit [DecidableEq Var] [Inhabited Val] [Finite Var] [Countable Val] in
/-- 🤖: Every nonzero permission value dominates `1/n` for some `n`. -/
private lemma exists_invPos_le {c : ℚ≥0} (hc : c ≠ 0) : ∃ n : ℕ+, invPos n ≤ c := by
  have hc0 : (0 : ℚ) < (c : ℚ) := lt_of_le_of_ne c.2 (fun h => hc (Subtype.ext h.symm))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc0
  refine ⟨⟨k + 1, Nat.succ_pos k⟩, ?_⟩
  have : (mkRat 1 (k + 1) : ℚ) ≤ (c : ℚ) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    exact le_of_lt hk
  simpa [invPos, ← NNRat.coe_le_coe] using this

omit [Finite Var] [Countable Val] in
/-- 🤖: A permission whose irrelevance set is contained in that of the resource's own
permission is compatible with the resource's space at that index. -/
private lemma compatiblePerm_of_irr_subset (m : ValidIndexedPSpPm I Var Val) (j : I)
    {p : Permission Var} (hIrr : Irr p ⊆ Irr (m.perm j)) :
    PSp.compatiblePerm (m.val j).1.1 p := by
  have h0 : PSpace.compatiblePerm (m.PSpace j) (m.perm j) := by
    have h := (m.val j).2
    rw [m.val_psp_eq_some j] at h
    exact h
  rw [m.val_psp_eq_some j]
  exact compatiblePerm_mono le_rfl hIrr h0

/-- 🤖: The resource `m` with its permissions replaced by `π`. -/
private def withPermIrr (m : ValidIndexedPSpPm I Var Val) (π : I → Permission Var)
    (h : ∀ j, Irr (π j) ⊆ Irr (m.perm j)) : IndexedPSpPm I Var Val :=
  fun j => ⟨⟨(m.val j).1.1, π j⟩, compatiblePerm_of_irr_subset m j (h j)⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: Membership in an assertion only depends on the spaces and the permissions. -/
private lemma mem_of_components_eq {P : bProp I Var Val} {a b : IndexedPSpPm I Var Val}
    (hsp : ∀ j, (a j).1.1 = (b j).1.1) (hpm : ∀ j, (a j).1.2 = (b j).1.2) (hb : b ∈ P) : a ∈ P :=
  (funext fun j => Subtype.ext (Prod.ext (hsp j) (hpm j)) : a = b) ▸ hb

omit [Finite Var] [Countable Val] in
/-- 🤖: Comparing two resources that differ only in their permissions. -/
private lemma withPermIrr_le {m : ValidIndexedPSpPm I Var Val} {π π' : I → Permission Var}
    (h : ∀ j, Irr (π j) ⊆ Irr (m.perm j)) (h' : ∀ j, Irr (π' j) ⊆ Irr (m.perm j))
    (hle : ∀ j y, π j y ≤ π' j y) : withPermIrr m π h ≤ withPermIrr m π' h' :=
  fun j => ⟨le_refl _, fun y => hle j y⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: One step of permission shrinking: if `P` is permission-absorbing at `(i, x)` and holds
of a resource whose permission at `(i, x)` is `1`, then it still holds of the same resource
with that permission replaced by `1/n`. -/
private lemma pabs_shrink_step [DecidableEq I] {P : bProp I Var Val} {X : Set (I × Var)}
    (hP : pabs P X) {i : I} {x : Var} (hvX : ((i, x) : I × Var) ∈ X) (n : ℕ+)
    (m : ValidIndexedPSpPm I Var Val) (π : I → Permission Var)
    (hIrr : ∀ j, Irr (π j) ⊆ Irr (m.perm j)) (hone : π i x = 1)
    (hmem : withPermIrr m π hIrr ∈ P)
    (hIrr' : ∀ j, Irr (Function.update π i (Function.update (π i) x (invPos n)) j)
      ⊆ Irr (m.perm j)) :
    withPermIrr m (Function.update π i (Function.update (π i) x (invPos n))) hIrr' ∈ P := by
  have hpi : Function.update π i (Function.update (π i) x (((1 : ℕ+) : ℕ) : ℚ≥0)) = π := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      funext y
      by_cases hy : y = x
      · subst hy; rw [Function.update_self, hone]; norm_num
      · rw [Function.update_of_ne hy]
    · rw [Function.update_of_ne hj]
  have hPS : ∀ j, (m.PSpace j) = (⟨⟨m.ms j, m.μ j⟩, mu_isProb m j⟩ : PSpace (Var → Val)) :=
    fun j => Subtype.ext (PSpace_eq m j)
  have hcompat : ∀ j, PSpace.compatiblePerm
      (⟨⟨m.ms j, m.μ j⟩, mu_isProb m j⟩ : PSpace (Var → Val))
      (Function.update π i (Function.update (π i) x (((1 : ℕ+) : ℕ) : ℚ≥0)) j) := by
    intro j
    rw [hpi]
    have h := compatiblePerm_of_irr_subset m j (hIrr j)
    rw [m.val_psp_eq_some j] at h
    rwa [hPS j] at h
  have key := hP (i, x) hvX (fun j => m.ms j) (fun j => m.μ j) (fun j => mu_isProb m j) π 1 n
    hcompat (by
      refine mem_of_components_eq (b := withPermIrr m π hIrr) (fun j => ?_) (fun j => ?_) hmem
      · show (some ⟨⟨m.ms j, m.μ j⟩, mu_isProb m j⟩ : PSp (Var → Val)) = (m.val j).1.1
        rw [m.val_psp_eq_some j, hPS j]
      · exact congrFun hpi j)
  refine mem_of_components_eq (fun j => ?_) (fun j => ?_) key
  · show (m.val j).1.1 = (some ⟨⟨m.ms j, m.μ j⟩, mu_isProb m j⟩ : PSp (Var → Val))
    rw [m.val_psp_eq_some j, hPS j]
  · rfl

open Classical in
/-- 🤖: The permission `p` with the value at every variable of `S` carrying a positive
permission replaced by `1/n`. -/
private def permShrunk (p : Permission Var) (S : Finset Var) (n : ℕ+) : Permission Var :=
  fun y => if y ∈ S ∧ p y ≠ 0 then invPos n else p y

omit [Inhabited Val] [Finite Var] [Countable Val] in
/-- 🤖: Shrinking positive permissions does not change the irrelevance set. -/
private lemma irr_permShrunk (p : Permission Var) (S : Finset Var) (n : ℕ+) :
    Irr (permShrunk p S n) = Irr p := by
  classical
  ext y
  show (if y ∈ S ∧ p y ≠ 0 then invPos n else p y) = 0 ↔ p y = 0
  split
  · rename_i h
    exact iff_of_false (invPos_ne_zero n) h.2
  · exact Iff.rfl

omit [Finite Var] [Countable Val] in
/-- 🤖: The shrunk permission has the same irrelevance set as the original one. -/
private lemma irr_update_permShrunk [DecidableEq I] (m : ValidIndexedPSpPm I Var Val) (i : I)
    (S : Finset Var) (n : ℕ+) :
    ∀ j, Irr (Function.update m.perm i (permShrunk (m.perm i) S n) j) ⊆ Irr (m.perm j) := by
  intro j
  by_cases hj : j = i
  · rw [hj, Function.update_self, irr_permShrunk]
  · rw [Function.update_of_ne hj]

omit [Finite Var] [Countable Val] in
/-- 🤖: A permission-absorbing assertion survives shrinking all the positive permissions at its
index to `1/n`. -/
private lemma pabs_shrink_finset [DecidableEq I] {P : bProp I Var Val} {X : Set (I × Var)}
    {i : I} (hP : pabs P X) (hX : ∀ y : Var, ((i, y) : I × Var) ∈ X) (n : ℕ+)
    (m : ValidIndexedPSpPm I Var Val) (hm : m.val ∈ P) (S : Finset Var) :
    withPermIrr m (Function.update m.perm i (permShrunk (m.perm i) S n))
      (irr_update_permShrunk m i S n) ∈ P := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine mem_of_components_eq (b := (m.val)) (fun j => rfl) (fun j => ?_) hm
    show Function.update m.perm i (permShrunk (m.perm i) ∅ n) j = (m.val j).1.2
    by_cases hj : j = i
    · rw [hj, Function.update_self]
      funext y
      show (if y ∈ (∅ : Finset Var) ∧ _ then _ else _) = _
      simp
    · rw [Function.update_of_ne hj]
      rfl
  | insert y S hy ih =>
    by_cases hp : m.perm i y = 0
    · refine mem_of_components_eq (b := withPermIrr m
        (Function.update m.perm i (permShrunk (m.perm i) S n))
        (irr_update_permShrunk m i S n)) (fun j => rfl) (fun j => ?_) ih
      show Function.update m.perm i (permShrunk (m.perm i) (insert y S) n) j
        = Function.update m.perm i (permShrunk (m.perm i) S n) j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_self]
        funext z
        show (if z ∈ insert y S ∧ _ then _ else _) = (if z ∈ S ∧ _ then _ else _)
        by_cases hz : z = y
        · have hp' : (m.val i).1.2 y = 0 := hp
          rw [hz]; simp [hp']
        · simp [Finset.mem_insert, hz]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · -- 🤖: raise the permission at `y` to `1`, then shrink it back to `1/n`
      set q : Var → ℚ≥0 := permShrunk (m.perm i) S n with hq
      set p₂ : I → Permission Var := Function.update m.perm i (Function.update q y 1) with hp₂
      have hIrr₂i : Irr (Function.update q y (1 : ℚ≥0)) ⊆ Irr (m.perm i) := by
        intro z hz
        by_cases hzy : z = y
        · have h' : Function.update q y (1 : ℚ≥0) z = 0 := hz
          rw [hzy, Function.update_self] at h'
          exact absurd h' one_ne_zero
        · have h' : Function.update q y (1 : ℚ≥0) z = 0 := hz
          rw [Function.update_of_ne hzy] at h'
          rw [← irr_permShrunk (m.perm i) S n]
          exact h'
      have hIrr₂ : ∀ j, Irr (p₂ j) ⊆ Irr (m.perm j) := by
        intro j
        by_cases hj : j = i
        · rw [hj, hp₂, Function.update_self]
          exact hIrr₂i
        · rw [hp₂, Function.update_of_ne hj]
      have hle₁₂ : withPermIrr m (Function.update m.perm i (permShrunk (m.perm i) S n))
          (irr_update_permShrunk m i S n) ≤ withPermIrr m p₂ hIrr₂ := by
        refine withPermIrr_le _ _ (fun j z => ?_)
        by_cases hj : j = i
        · rw [hj, hp₂, Function.update_self, Function.update_self]
          by_cases hz : z = y
          · rw [hz, Function.update_self]
            show (if y ∈ S ∧ _ then _ else _) ≤ (1 : ℚ≥0)
            split
            · exact invPos_le_one n
            · exact (m.property i).2 y
          · rw [Function.update_of_ne hz]
        · simp only [hp₂, Function.update_of_ne hj, le_refl]
      have hmem₂ : withPermIrr m p₂ hIrr₂ ∈ P := P.upper' hle₁₂ ih
      have hone : p₂ i y = 1 := by
        rw [hp₂, Function.update_self, Function.update_self]
      have hIrr₃ : ∀ j, Irr (Function.update p₂ i (Function.update (p₂ i) y (invPos n)) j)
          ⊆ Irr (m.perm j) := by
        intro j
        by_cases hj : j = i
        · rw [hj, Function.update_self]
          intro z hz
          by_cases hzy : z = y
          · have h' : Function.update (p₂ i) y (invPos n) z = 0 := hz
            rw [hzy, Function.update_self] at h'
            exact absurd h' (invPos_ne_zero n)
          · have h' : Function.update (p₂ i) y (invPos n) z = 0 := hz
            rw [Function.update_of_ne hzy] at h'
            exact hIrr₂ i h'
        · rw [Function.update_of_ne hj]
          exact hIrr₂ j
      have hstep := pabs_shrink_step hP (hX y) n m p₂ hIrr₂ hone hmem₂ hIrr₃
      refine mem_of_components_eq (b := withPermIrr m
        (Function.update p₂ i (Function.update (p₂ i) y (invPos n))) hIrr₃)
        (fun j => rfl) (fun j => ?_) hstep
      show Function.update m.perm i (permShrunk (m.perm i) (insert y S) n) j
        = Function.update p₂ i (Function.update (p₂ i) y (invPos n)) j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_self, hp₂, Function.update_self]
        funext z
        by_cases hz : z = y
        · have hp' : ¬ (m.val i).1.2 y = 0 := hp
          rw [hz, Function.update_self]
          show (if y ∈ insert y S ∧ _ then _ else _) = _
          simp [hp']
        · rw [Function.update_of_ne hz, Function.update_of_ne hz]
          show (if z ∈ insert y S ∧ _ then _ else _) = (if z ∈ S ∧ _ then _ else _)
          simp [Finset.mem_insert, hz]
      · simp only [hp₂, Function.update_of_ne hj]

omit [DecidableEq Var] [Countable Val] in
/-- 🤖: Since `Var` is finite, some `1/n` lies strictly below every nonzero value of `p`. -/
private lemma exists_invPos_lt (p : Permission Var) :
    ∃ n : ℕ+, ∀ y, p y ≠ 0 → invPos n < p y := by
  classical
  haveI : Fintype Var := Fintype.ofFinite Var
  rcases isEmpty_or_nonempty Var with hV | hV
  · exact ⟨1, fun y => (hV.false y).elim⟩
  · obtain ⟨y₀, -, hy₀⟩ := Finset.exists_min_image (Finset.univ : Finset Var)
      (fun y => if p y = 0 then 1 else p y) Finset.univ_nonempty
    have hc : (if p y₀ = 0 then (1 : ℚ≥0) else p y₀) ≠ 0 := by
      split
      · exact one_ne_zero
      · assumption
    obtain ⟨n, hn⟩ := exists_invPos_le
      (c := (if p y₀ = 0 then (1 : ℚ≥0) else p y₀) / 2) (div_ne_zero hc two_ne_zero)
    refine ⟨n, fun y hy => lt_of_le_of_lt hn ?_⟩
    have h1 := hy₀ y (Finset.mem_univ y)
    rw [if_neg hy] at h1
    exact lt_of_lt_of_le (half_lt_self (lt_of_le_of_ne zero_le (Ne.symm hc))) h1

omit [Finite Var] [Countable Val] in
/-- 🤖: Splitting a valid resource at index `i` along a null set `N`: the first component
keeps only the (`μ`-trivial) σ-algebra generated by `N` together with all but `1/n` of every
nonzero permission at `i`, while the second component keeps the full space and exactly `1/n`
of every nonzero permission at `i`.  This is the permission-asymmetric variant of
`exists_null_split` needed for SURE-AND-STAR. -/
private lemma exists_shrink_null_split [DecidableEq I]
    (M : ValidIndexedPSpPm I Var Val) (i : I)
    {N : Set (Var → Val)} (hNmeas : @MeasurableSet _ (M.PSpace i).1.ms N)
    (hN0 : (M.PSpace i).1.μ N = 0) (n : ℕ+)
    (hn : ∀ y, M.perm i y ≠ 0 → invPos n < M.perm i y)
    (S : Finset Var) (hS : ∀ y, y ∈ S) :
    ∃ B₁ : ValidIndexedPSpPm I Var Val,
      B₁.val * withPermIrr M (Function.update M.perm i (permShrunk (M.perm i) S n))
          (irr_update_permShrunk M i S n) ≤ M.val ∧
      (∀ᵐ s ∂(B₁.PSpace i).1.μ, s ∉ N) := by
  classical
  haveI : IsProbabilityMeasure (M.PSpace i).1.μ := (M.PSpace i).2
  set F : MeasurableSpace (Var → Val) := MeasurableSpace.generateFrom {N} with hFdef
  have hF : F ≤ (M.PSpace i).1.ms :=
    MeasurableSpace.generateFrom_le
      (by rintro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hNmeas)
  set T : PSpace (Var → Val) := PSpace.trim (p := M.PSpace i) (h := hF) with hTdef
  set q : Permission Var := permShrunk (M.perm i) S n with hqdef
  set pi : Permission Var := (fun y => M.perm i y - q y) with hpidef
  have hq0 : ∀ y, M.perm i y = 0 → q y = 0 := by
    intro y hy
    show (if y ∈ S ∧ M.perm i y ≠ 0 then invPos n else M.perm i y) = 0
    rw [if_neg (fun h => h.2 hy), hy]
  have hqpos : ∀ y, M.perm i y ≠ 0 → q y = invPos n := by
    intro y hy
    show (if y ∈ S ∧ M.perm i y ≠ 0 then invPos n else M.perm i y) = invPos n
    rw [if_pos ⟨hS y, hy⟩]
  have hqle : ∀ y, q y ≤ M.perm i y := by
    intro y
    by_cases hy : M.perm i y = 0
    · rw [hq0 y hy, hy]
    · rw [hqpos y hy]
      exact le_of_lt (hn y hy)
  have hsum : pi * q = M.perm i := by
    funext y
    show (M.perm i y - q y) + q y = M.perm i y
    exact tsub_add_cancel_of_le (hqle y)
  have hIrrpi : Irr pi ⊆ Irr (M.perm i) := by
    intro y hy
    have hy' : M.perm i y - q y = 0 := hy
    by_contra hne
    rw [hqpos y hne] at hy'
    exact (tsub_pos_of_lt (hn y hne)).ne' hy'
  have hvpi : ✓ pi := fun y => le_trans tsub_le_self ((M.property i).2 y)
  have hcomp0 : PSpace.compatiblePerm (M.PSpace i) (M.perm i) := by
    have h0 := (M.val i).2
    rw [M.val_psp_eq_some i] at h0
    exact h0
  have hcompT : PSpace.compatiblePerm T pi := compatiblePerm_mono hF hIrrpi hcomp0
  set c₁ : IndexedPSpPm I Var Val :=
    Function.update (1 : IndexedPSpPm I Var Val) i ⟨⟨(T : PSp (Var → Val)), pi⟩, hcompT⟩
    with hc₁def
  have hc₁i : c₁ i = ⟨⟨(T : PSp (Var → Val)), pi⟩, hcompT⟩ := by
    rw [hc₁def, Function.update_self]
  have hc₁ne : ∀ j, j ≠ i → c₁ j = 1 := by
    intro j hj; rw [hc₁def, Function.update_of_ne hj]; rfl
  have hv₁ : valid c₁ := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [hc₁i]; exact ⟨Option.some_ne_none _, hvpi⟩
    · rw [hc₁ne j hj]; exact valid_one
  set W : IndexedPSpPm I Var Val :=
    withPermIrr M (Function.update M.perm i q) (irr_update_permShrunk M i S n)
    with hWdef
  have hWi : (W i).1 = ((M.val i).1.1, q) := by
    refine Prod.ext rfl ?_
    show Function.update M.perm i q i = q
    rw [Function.update_self]
  have hWne : ∀ j, j ≠ i → W j = M.val j := by
    intro j hj
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show Function.update M.perm i q j = (M.val j).1.2
    rw [Function.update_of_ne hj]
    rfl
  refine ⟨⟨c₁, hv₁⟩, ?_, ?_⟩
  · intro j
    show (c₁ j * W j : PSpPm Var Val) ≤ M.val j
    by_cases hj : j = i
    · subst hj
      have hmul : ((T : PSp (Var → Val)) * ((M.PSpace j : PSpace (Var → Val)) : PSp (Var → Val)))
          = ((M.PSpace j : PSpace (Var → Val)) : PSp (Var → Val)) :=
        mul_respect_independentProduct
          (psp_trim_indep hF (zero_or_one_of_generateFrom_null hNmeas hN0))
      have hval : ((c₁ j) * (W j) : PSpPm Var Val).1 = (M.val j).1 := by
        have hfst : (c₁ j).1 = ((T : PSp (Var → Val)), pi) := by rw [hc₁i]
        refine Prod.ext ?_ ?_
        · show ((c₁ j).1.1 * (W j).1.1) = (M.val j).1.1
          rw [hfst, hWi, M.val_psp_eq_some j]
          exact hmul
        · show ((c₁ j).1.2 * (W j).1.2) = (M.val j).1.2
          rw [hfst, hWi]
          show pi * q = (M.val j).1.2
          rw [hsum]
          rfl
      exact le_of_eq (Subtype.ext hval)
    · rw [hc₁ne j hj, hWne j hj, one_mul]
  · have hPS : ValidIndexedPSpPm.PSpace (⟨c₁, hv₁⟩ : ValidIndexedPSpPm I Var Val) i = T :=
      ValidIndexedPSpPm.PSpace_of_some ⟨c₁, hv₁⟩ i (by
        show (c₁ i).1.1 = some T
        rw [hc₁i]
        rfl)
    rw [hPS, MeasureTheory.ae_iff]
    simp only [not_not]
    show (MeasureTheory.Measure.trim (M.PSpace i).1.μ hF) N = 0
    rw [MeasureTheory.trim_measurableSet_eq hF
      (MeasurableSpace.measurableSet_generateFrom rfl)]
    exact hN0

-- ### SURE-AND-STAR

/- 🤖: The statement of SURE-AND-STAR below, which asks only for `P` to be
permission-absorbing on the *variables of `E`* at index `i`, is **false** in this model; see
`not_Sure_And_Star` for a counterexample and `Sure_And_Star_of_pabs_index` for the repaired
rule.

The reason is that the σ-algebra carried by a resource is arbitrary here, while the
`compatiblePerm` side-condition forces every measurable set of a resource to be invariant
under the variables that resource has no permission on.  Splitting `⌈E⟨i⟩⌉ ∧ P` into
`⌈E⟨i⟩⌉ ∗ P` therefore requires handing the sure assertion a resource with a positive
permission on every variable at index `i` the σ-algebra depends on, whereas the permission
left over by `P` is only available on the variables `P` is permission-absorbing on.  A
σ-algebra may well depend on variables outside `pvar E`, in which case the only space left
for `⌈E⟨i⟩⌉` is trivial and the sure assertion fails on it.

theorem Sure_And_Star [DecidableEq I] {i : I} {A : Type*}
  {P : bProp I Var Val}
  {E : (Var → Val) → Prop} :
  pabs P (fun e ↦ e.1 = i ∧ e.2 ∈ pvar E) →
  ⌈E⟨i⟩⌉ ∧ P ⊢ ⌈E⟨i⟩⌉ ∗ P := by
    sorry -- TODO: Rule SURE-AND-STAR proof
-/

omit [Countable Val] in
/-- 🤖: SURE-AND-STAR, repaired: if `P` is permission-absorbing on *all* variables at index
`i`, then the sure assertion at `i` splits off from `P`.

The rule as stated in the paper only asks for `P` to be permission-absorbing on the variables
of `E`; that version is false in this model (see the comment above). -/
theorem Sure_And_Star_of_pabs_index [DecidableEq I] {i : I} -- TODO: Review AI-changed spec
    {P : bProp I Var Val} {E : (Var → Val) → Prop} :
    pabs P (fun e ↦ e.1 = i) →
    ⌈E⟨i⟩⌉ ∧ P ⊢ ⌈E⟨i⟩⌉ ∗ P := by
  intro hP m hm hand
  obtain ⟨hsure, hPm⟩ := hand
  set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩ with hM
  have hae : ∀ᵐ s ∂(M.PSpace i).1.μ, E s := almostSurely_ae M hsure
  obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
    @MeasureTheory.exists_measurable_superset_of_null _ (M.PSpace i).1.ms (M.PSpace i).1.μ _
      (MeasureTheory.ae_iff.mp hae)
  obtain ⟨n, hn⟩ := exists_invPos_lt (M.perm i)
  haveI : Fintype Var := Fintype.ofFinite Var
  obtain ⟨B₁, hle, hB₁⟩ :=
    exists_shrink_null_split M i hNmeas hN0 n hn Finset.univ Finset.mem_univ
  refine ⟨B₁.val, _, hle, ?_, ?_⟩
  · refine almostSurely_intro B₁ ?_
    filter_upwards [hB₁] with s hs
    by_contra hE
    exact hs (hNsub hE)
  · exact pabs_shrink_finset hP (fun _ => rfl) n M hPm Finset.univ

section SureAndStarCounterexample

/-! 🤖: ### A counterexample to the `pvar` version of SURE-AND-STAR

The counterexample lives at a single index (`I = Unit`) with two variables
(`Var = Bool`) taking two values (`Val = Bool`).  The σ-algebra of the resource is the one
generated by the single event "the state is constant `true`", which depends on *both*
variables, while the event `E` of the sure assertion only depends on the variable `true`.
The framing assertion `cexP` claims the full permission on the variable `false`, and is
permission-absorbing on the variables of `E` (namely on the variable `true`).  Any split
witnessing `⌈E⟨i⟩⌉ ∗ cexP` would have to leave the sure assertion with no permission on
the variable `false`, hence with a σ-algebra all of whose sets are invariant under that
variable, i.e. the trivial σ-algebra — on which `E` is not almost surely true. -/

private abbrev CexSt := Bool → Bool

private def cexTop : CexSt := fun _ => true

private def cexF (s : CexSt) : Bool := s true && s false

@[reducible] private def cexMS : MeasurableSpace CexSt := MeasurableSpace.comap cexF ⊤

private noncomputable def cexMeasure : @Measure CexSt cexMS :=
  @MeasureTheory.Measure.dirac _ cexMS cexTop

private lemma cexMeasure_isProb : IsProbabilityMeasure cexMeasure := by
  unfold cexMeasure; infer_instance

private noncomputable def cexPSpace : PSpace CexSt :=
  ⟨⟨cexMS, cexMeasure⟩, cexMeasure_isProb⟩

private def cexE : CexSt → Prop := fun s => s true = true

private def cexPerm : Permission Bool := fun _ => 1

private lemma cex_compat : PSpace.compatiblePerm cexPSpace cexPerm := by
  intro u hu s hs x hx v
  exfalso
  have : (1 : ℚ≥0) = 0 := hx
  simp at this

private noncomputable def cexM : IndexedPSpPm Unit Bool Bool :=
  fun _ => ⟨⟨some cexPSpace, cexPerm⟩, cex_compat⟩

private lemma cexM_valid : valid cexM := fun _ => ⟨Option.some_ne_none _, fun _ => le_refl 1⟩

private def cexP : bProp Unit Bool Bool := {
  carrier := {r | 1 ≤ (r ()).1.2 false}
  upper' := fun x y hxy hx => le_trans hx ((hxy ()).2 false)
}

private lemma cex_P_holds : cexP cexM := by
  show (1 : ℚ≥0) ≤ (cexM ()).1.2 false
  exact le_refl 1


private lemma cex_pvar {x : Bool} (hx : x ∈ pvar cexE) : x = true := by
  by_contra hxt
  have hxf : x = false := by revert hxt; cases x <;> simp
  subst hxf
  obtain ⟨s, v, hsv⟩ := hx
  apply hsv
  show (s true = true) = ((Function.update s false v) true = true)
  rw [Function.update_of_ne (by decide)]

private lemma cex_pabs : pabs cexP (fun e ↦ e.1 = () ∧ e.2 ∈ pvar cexE) := by
  intro v hv ℱ μ mu_compat p q n p_compat hmem
  have hx : v.2 = true := cex_pvar hv.2
  show (1 : ℚ≥0) ≤ _
  have hmem' : (1 : ℚ≥0)
      ≤ Function.update p v.1 (Function.update (p v.1) v.2 (q.1 : ℚ≥0)) () false := hmem
  rw [hv.1, Function.update_self, hx, Function.update_of_ne (by decide)] at hmem'
  show (1 : ℚ≥0) ≤ Function.update p v.1 (Function.update (p v.1) v.2 _) () false
  rw [hv.1, Function.update_self, hx, Function.update_of_ne (by decide)]
  exact hmem'

private lemma cexD_meas : @MeasurableSet CexSt cexMS (cexF ⁻¹' {false}) :=
  ⟨{false}, trivial, rfl⟩

private lemma cexD_null : cexMeasure (cexF ⁻¹' {false}) = 0 := by
  show (@MeasureTheory.Measure.dirac _ cexMS cexTop) _ = 0
  rw [@MeasureTheory.Measure.dirac_apply' _ cexMS _ _ cexD_meas]
  simp [cexF, cexTop]

private lemma cexM_PSpace :
    ValidIndexedPSpPm.PSpace (⟨cexM, cexM_valid⟩ : ValidIndexedPSpPm Unit Bool Bool) ()
      = cexPSpace :=
  ValidIndexedPSpPm.PSpace_of_some _ () rfl

private lemma cex_sure : ⌈cexE⟨()⟩⌉ cexM := by
  refine almostSurely_intro ⟨cexM, cexM_valid⟩ ?_
  rw [cexM_PSpace, MeasureTheory.ae_iff]
  show cexMeasure {s | ¬ cexE s} = 0
  refine MeasureTheory.measure_mono_null (fun s hs => ?_) cexD_null
  have hsf : s true = false := by
    have h' : ¬ (s true = true) := hs
    revert h'; cases s true <;> simp
  show cexF s ∈ ({false} : Set Bool)
  simp [cexF, hsf]

/-- 🤖: The sure assertion `⌈cexE⟨()⟩⌉` cannot be satisfied by a sub-resource of `cexM` that owns
no permission on the variable `false`: its σ-algebra is then invariant under that variable, hence
trivial, and `cexE` is not almost surely true on the trivial σ-algebra. -/
private lemma cex_sure_needs_perm {b : IndexedPSpPm Unit Bool Bool} (hvb : valid b)
    (hstep : b () ≤ cexM ()) (hperm : (b ()).1.2 false = 0) (h1 : ⌈cexE⟨()⟩⌉ b) : False := by
  set B : ValidIndexedPSpPm Unit Bool Bool := ⟨b, hvb⟩ with hB
  have hae := almostSurely_ae B h1
  obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
    @MeasureTheory.exists_measurable_superset_of_null _ (B.PSpace ()).1.ms (B.PSpace ()).1.μ _
      (MeasureTheory.ae_iff.mp hae)
  have hsome : (b ()).1.1 = some (B.PSpace ()) := B.val_psp_eq_some ()
  have hPle : B.PSpace () ≤ cexPSpace := by
    have h' : (b ()).1.1 ≤ (cexM ()).1.1 := hstep.1
    rw [hsome] at h'
    exact WithTop.coe_le_coe.mp h'
  have hcomp : PSpace.compatiblePerm (B.PSpace ()) ((b ()).1.2) := by
    have h0 := (b ()).2
    rw [hsome] at h0
    exact h0
  have hNms : @MeasurableSet CexSt cexMS N := hPle.1 N hNmeas
  obtain ⟨t, -, ht⟩ := hNms
  have hfalse_t : (false : Bool) ∈ t := by
    have hmem : (fun _ => false : CexSt) ∈ N := hNsub (by show ¬ cexE _; simp [cexE])
    rw [← ht] at hmem
    simpa [cexF] using hmem
  have hid : (id : CexSt) ∈ N := by
    rw [← ht]; show cexF id ∈ t; simpa [cexF] using hfalse_t
  have htop : cexTop ∈ N := by
    have := hcomp N hNmeas id hid false hperm true
    have heq : Function.update (id : CexSt) false true = cexTop := by
      funext x; cases x <;> simp [cexTop, Function.update]
    rwa [heq] at this
  have htrue_t : (true : Bool) ∈ t := by
    rw [← ht] at htop
    simpa [cexF, cexTop] using htop
  have hNuniv : N = Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    rw [← ht]
    show cexF s ∈ t
    cases hcs : cexF s
    · exact hfalse_t
    · exact htrue_t
  haveI : IsProbabilityMeasure (B.PSpace ()).1.μ := (B.PSpace ()).2
  rw [hNuniv, measure_univ] at hN0
  exact one_ne_zero hN0

theorem not_Sure_And_Star :
    ¬ ∀ (J W U : Type) [DecidableEq W] [Inhabited U] [Finite W] [Countable U] [DecidableEq J]
        (i : J) (P : bProp J W U) (E : (W → U) → Prop),
        pabs P (fun e ↦ e.1 = i ∧ e.2 ∈ pvar E) →
          (⌈E⟨i⟩⌉ ∧ P ⊢ ⌈E⟨i⟩⌉ ∗ P) := by
  intro h
  obtain ⟨b₁, b₂, hle, h1, h2⟩ :=
    h Unit Bool Bool () cexP cexE cex_pabs cexM cexM_valid ⟨cex_sure, cex_P_holds⟩
  have h2' : (1 : ℚ≥0) ≤ (b₂ ()).1.2 false := h2
  have hsum : (b₁ ()).1.2 false + (b₂ ()).1.2 false ≤ 1 := (hle ()).2 false
  have hperm : (b₁ ()).1.2 false = 0 := by
    have hle' : (b₁ ()).1.2 false + (b₂ ()).1.2 false ≤ 0 + (b₂ ()).1.2 false := by
      simpa using le_trans hsum h2'
    simpa using (add_le_add_iff_right _).mp hle'
  have hv1 : valid b₁ := valid_mul (valid_mono hle cexM_valid)
  exact cex_sure_needs_perm hv1
    (le_trans (IndexedPSpPm.le_of_mul_left Unit Bool Bool ()) (hle ())) hperm h1

end SureAndStarCounterexample

-- ### PROD-SPLIT

theorem Prod_Split {i : I} {A B : Type*}
  {μ₁ : PMF A} {μ₂ : PMF B}
  {E₁ : (Var → Val) → A} {E₂ : (Var → Val) → B} :
  (fun s => (E₁ s, E₂ s))⟨i⟩ ~ (μ₁ ⊗ μ₂)
  ⊢ E₁⟨i⟩ ~ μ₁ ∗ E₂⟨i⟩ ~ μ₂ := by
    intro r hr h
    set M : ValidIndexedPSpPm I Var Val := ⟨r, hr⟩ with hM
    obtain ⟨hae, hmap⟩ := hasDistribution_elim M h
    rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ M i] at hmap
    obtain ⟨B₁, B₂, hle, h₁, h₂⟩ := exists_split_of_pair_law M i hae hmap
    exact ⟨B₁.val, B₂.val, hle, h₁, h₂⟩

-- ## Joint conditioning rules

-- ### C-TRUE

theorem C_True
  {A : Type*} {μ : PMF A}
  : ⊢ (𝒞⟨μ⟩ _v; BTrue : bProp I Var Val) := by
  unfold jointConditioning
  iexists 1, k
  isplitl
  · intro m _ _ i
    have := @IndexedPSpPm.one_le I Val Var _ _ m i
    trivial
  · isplitl
    · apply Iris.BI.forall_intro
      intro i _ _ _
      have : (@ValidIndexedPSpPm.μ I Var Val _ _) 1 i
        = (1 : MeasureOnSpace (Var → Val)).μ := by rfl
      rw [this]
      let k' (v : A) := (k.kernel i v : @Measure (Var → Val) ⊥)
      have {v : A} : k' v = (1 : MeasureOnSpace (Var → Val)).μ := by rfl
      have : (@μ.toMeasure A ⊤).bind k' = MeasureOnSpace.μ 1 := by aesop
      erw [this]
      trivial
    · apply Iris.BI.forall_intro
      intro v _ _ _
      trivial

-- ### C-FALSE

theorem C_False {A : Type*} {μ : PMF A} :
    (𝒞⟨μ⟩ _v; BFalse : bProp I Var Val) ⊢ BFalse := by
  unfold jointConditioning
  show entail _ _
  intro r _ hP
  obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := hP
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨-, h_rest⟩ := h₂
  obtain ⟨-, h_carrier_all⟩ := h_rest
  obtain ⟨v₀, hv₀⟩ := PMF.support_nonempty μ
  exact h_carrier_all _ ⟨⟨v₀, hv₀⟩, rfl⟩

-- ### C-CONS

-- #### C-CONS: Helper lemmas

omit [Finite Var] [Countable Val] in
/-- 🤖: The indexed probability space built from a compatible kernel at a fixed support point
is valid: each component is `some (...)` (hence not `⊤`), and its permission component
inherits validity from the underlying valid indexed space `m`. -/
private lemma jointConditioning_elem_valid {A : Type*}
    (m : ValidIndexedPSpPm I Var Val) (κ : CompatibleKernel A m) (v : A) :
    valid (fun i => (⟨⟨some ⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩, m.perm i⟩,
      κ.isComp i v⟩ : PSpPm Var Val)) := by
  intro i
  refine ⟨?_, (m.property i).2⟩
  exact Option.some_ne_none _

-- #### C-CONS: Spec & Proof

theorem C_Cons {α : Type} {K₁ K₂ : α → bProp I Var Val} {μ : PMF α} (h : ∀ v, K₁ v ⊢ K₂ v) :
    𝒞⟨μ⟩ v; K₁ v ⊢ 𝒞⟨μ⟩ v; K₂ v := by
  unfold jointConditioning
  show entail _ _
  intro r _ hP
  obtain ⟨_, ⟨m₀, rfl⟩, h₁⟩ := hP
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨h_own, h_bind_all, h_carrier_all⟩ := h₂
  refine ⟨_, ⟨m₀, rfl⟩, _, ⟨κ, rfl⟩, h_own, h_bind_all, ?_⟩
  intro p ⟨v, hv⟩
  subst hv
  exact h v _ (jointConditioning_elem_valid m₀ κ v) (h_carrier_all _ ⟨v, rfl⟩)

-- ### 🤖: Joint conditioning: shared helper lemmas

open MeasureTheory in
/-- 🤖: The measure of a set under the `bind` of a `PMF` with a measure kernel is the
weighted sum of the kernel measures (general-space version of `pmf_bind_apply_tsum`). -/
private lemma pmf_bind_apply_tsum' {Ω A : Type*} {ms : MeasurableSpace Ω}
    (μ : PMF A) (κ : A → @Measure Ω ms) {s : Set Ω} (hs : MeasurableSet[ms] s) :
    (@Measure.bind A Ω ⊤ ms (@PMF.toMeasure A ⊤ μ) κ) s = ∑' a, μ a * (κ a) s := by
  letI : MeasurableSpace A := ⊤
  haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hsum : (@PMF.toMeasure A ⊤ μ)
      = @Measure.sum A A ⊤ (fun a => (μ a : ENNReal) • @Measure.dirac A ⊤ a) := by
    ext t ht
    rw [PMF.toMeasure_apply μ ht, Measure.sum_apply _ ht]
    congr 1; ext a
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' a ht, Set.indicator]
    split_ifs <;> simp
  rw [Measure.bind_apply hs measurable_from_top.aemeasurable, hsum, lintegral_sum_measure]
  congr 1; ext a
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- 🤖: The indexed probability space determined by a compatible kernel at a fixed value. -/
private def CompatibleKernel.point {A : Type*} {m : ValidIndexedPSpPm I Var Val}
    (κ : CompatibleKernel A m) (v : A) : IndexedPSpPm I Var Val :=
  fun i => ⟨⟨some ⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩, m.perm i⟩, κ.isComp i v⟩

/-- 🤖: Elimination form of the joint-conditioning modality. -/
private lemma jointConditioning_elim {A : Type*} {μ : PMF A} {K : A → bProp I Var Val}
    {x : IndexedPSpPm I Var Val} (h : jointConditioning μ K x) :
    ∃ (m : ValidIndexedPSpPm I Var Val) (κ : CompatibleKernel A m),
      m.val ≤ x ∧
      (∀ i, m.μ i = Measure.bind (mα := ⊤) (mβ := m.ms i) μ (κ.kernel i)) ∧
      (∀ v : μ.support, K v (κ.point v)) := by
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨κ, rfl⟩, hown, hbind, hcar⟩ := h
  exact ⟨m, κ, hown, fun i => hbind _ ⟨i, rfl⟩, fun v => hcar _ ⟨v, rfl⟩⟩

/-- 🤖: Introduction form of the joint-conditioning modality. -/
private lemma jointConditioning_intro {A : Type*} {μ : PMF A} {K : A → bProp I Var Val}
    {x : IndexedPSpPm I Var Val} (m : ValidIndexedPSpPm I Var Val) (κ : CompatibleKernel A m)
    (hown : m.val ≤ x)
    (hbind : ∀ i, m.μ i = Measure.bind (mα := ⊤) (mβ := m.ms i) μ (κ.kernel i))
    (hcar : ∀ v : μ.support, K v (κ.point v)) : jointConditioning μ K x := by
  refine ⟨_, ⟨m, rfl⟩, _, ⟨κ, rfl⟩, hown, ?_, ?_⟩
  · intro p hp; obtain ⟨i, rfl⟩ := hp; exact hbind i
  · intro p hp; obtain ⟨v, rfl⟩ := hp; exact hcar v

-- ### C-FRAME

-- #### C-FRAME: Helper lemmas

open MeasureTheory in
/-- 🤖: Fibrewise independent products. If `ν` on `mΩ` restricts to `ν₁` on the sub-σ-algebra
`m₁` and to `ν₂` on the sub-σ-algebra `m₂`, these two σ-algebras being `ν`-independent, and if
`ν₂` is the `μ`-mixture of a family of measures `κ a`, then `ν` itself is the `μ`-mixture of a
family `ρ a` such that, on the support of `μ`, `ρ a` is the independent product of `ν₁` with
`κ a`. -/
private theorem fibre_independent {Ω A : Type*}
    {m₁ m₂ mΩ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (ν : @Measure Ω mΩ) [IsProbabilityMeasure ν]
    (ν₁ : @Measure Ω m₁) (ν₂ : @Measure Ω m₂) [IsProbabilityMeasure ν₂]
    (hindep : ∀ E, MeasurableSet[m₁] E → ∀ F, MeasurableSet[m₂] F → ν (E ∩ F) = ν₁ E * ν₂ F)
    (μ : PMF A) (κ : A → @Measure Ω m₂) (hκ : ∀ a, IsProbabilityMeasure (κ a))
    (hbind : ν₂ = @Measure.bind A Ω ⊤ m₂ (@PMF.toMeasure A ⊤ μ) κ) :
    ∃ ρ : A → @Measure Ω mΩ,
      (∀ a, IsProbabilityMeasure (ρ a)) ∧
      (∀ a ∈ μ.support, ∀ E, MeasurableSet[m₁] E → ∀ F, MeasurableSet[m₂] F →
          (ρ a) (E ∩ F) = ν₁ E * (κ a) F) ∧
      (∀ a ∉ μ.support, ρ a = ν) ∧
      ν = @Measure.bind A Ω ⊤ mΩ (@PMF.toMeasure A ⊤ μ) ρ := by
  classical
  have hone : ν₁ Set.univ = 1 := by
    have h := hindep Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    simpa using h.symm
  -- 🤖: the measure of an `m₂`-set is the same for `ν` and `ν₂`
  have hν₂ : ∀ F, MeasurableSet[m₂] F → ν F = ν₂ F := by
    intro F hF
    have h := hindep Set.univ MeasurableSet.univ F hF
    rwa [Set.univ_inter, hone, one_mul] at h
  -- 🤖: the fibre densities
  set g : A → Ω → ENNReal := fun a => (κ a).rnDeriv ν₂ with hg
  have hgmeas : ∀ a, Measurable[m₂] (g a) := fun a => Measure.measurable_rnDeriv _ _
  have hgmeasΩ : ∀ a, Measurable[mΩ] (g a) := fun a => (hgmeas a).mono hm₂ le_rfl
  have hac : ∀ a ∈ μ.support, κ a ≪ ν₂ := by
    intro a ha
    refine Measure.AbsolutelyContinuous.mk fun F hF hF0 => ?_
    rw [hbind, pmf_bind_apply_tsum' μ κ hF] at hF0
    have := (ENNReal.tsum_eq_zero.1 hF0) a
    exact (mul_eq_zero.1 this).resolve_left ha
  have hwd : ∀ a ∈ μ.support, ν₂.withDensity (g a) = κ a := fun a ha =>
    Measure.withDensity_rnDeriv_eq _ _ (hac a ha)
  -- 🤖: the trimmed restriction of `ν` to an `m₁`-set
  have htrim : ∀ E, MeasurableSet[m₁] E → ((ν.restrict E).trim hm₂) = (ν₁ E) • ν₂ := by
    intro E hE
    refine @Measure.ext Ω m₂ _ _ fun F hF => ?_
    rw [trim_measurableSet_eq hm₂ hF, Measure.restrict_apply (hm₂ F hF),
      Set.inter_comm, hindep E hE F hF, Measure.smul_apply, smul_eq_mul]
  -- 🤖: the key computation: `ν.withDensity (g a)` is the independent product of `ν₁` and `κ a`
  have hkey : ∀ (a : A) (E : Set Ω), MeasurableSet[m₁] E → ∀ F, MeasurableSet[m₂] F →
      (ν.withDensity (g a)) (E ∩ F) = ν₁ E * (ν₂.withDensity (g a)) F := by
    intro a E hE F hF
    have hEΩ : MeasurableSet[mΩ] E := hm₁ E hE
    have hFΩ : MeasurableSet[mΩ] F := hm₂ F hF
    rw [withDensity_apply _ (hEΩ.inter hFΩ), Set.inter_comm,
      ← Measure.restrict_restrict (μ := ν) hFΩ, ← lintegral_indicator hFΩ,
      ← lintegral_trim hm₂ ((hgmeas a).indicator hF), htrim E hE, lintegral_smul_measure,
      lintegral_indicator hF, withDensity_apply _ hF, smul_eq_mul]
  refine ⟨fun a => if a ∈ μ.support then ν.withDensity (g a) else ν, fun a => ?_,
    fun a ha E hE F hF => ?_, fun a ha => by simp [ha], ?_⟩
  · by_cases ha : a ∈ μ.support
    · simp only [ha, if_true]
      constructor
      have := hkey a Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
      rw [Set.univ_inter, hone, one_mul, hwd a ha] at this
      rw [this]
      exact measure_univ
    · simpa [ha] using (inferInstance : IsProbabilityMeasure ν)
  · simp only [ha, if_true]
    rw [hkey a E hE F hF, hwd a ha]
  · -- 🤖: the mixture of the fibres is `ν` again
    refine @Measure.ext Ω mΩ _ _ fun S hS => ?_
    rw [pmf_bind_apply_tsum' μ _ hS]
    have hsupp : ∀ a ∉ μ.support,
        μ a * (if a ∈ μ.support then ν.withDensity (g a) else ν) S = 0 := by
      intro a ha
      simp only [PMF.mem_support_iff, not_not] at ha
      simp [ha]
    rw [← tsum_subtype_eq_of_support_subset (s := μ.support)
      (f := fun a => μ a * (if a ∈ μ.support then ν.withDensity (g a) else ν) S)
      (by intro a ha; by_contra hns; exact ha (hsupp a hns))]
    have hcount : Countable μ.support := μ.support_countable.to_subtype
    have hterm : ∀ a : μ.support,
        μ a * (if (a : A) ∈ μ.support then ν.withDensity (g a) else ν) S
        = ∫⁻ x in S, μ a * g a x ∂ν := by
      intro a
      simp only [a.2, if_true]
      rw [withDensity_apply _ hS, lintegral_const_mul _ (hgmeasΩ a)]
    rw [tsum_congr hterm,
      ← lintegral_tsum (fun a : μ.support => ((hgmeasΩ a).const_mul (μ a)).aemeasurable)]
    -- 🤖: the total density is a.e. one
    set h : Ω → ENNReal := fun x => ∑' a : μ.support, μ a * g a x with hh
    have hhmeas : @Measurable Ω ENNReal m₂ _ h := by
      letI : MeasurableSpace Ω := m₂
      exact Measurable.tsum (fun a : μ.support => (hgmeas a).const_mul (μ a))
    have hhdens : ν₂.withDensity h = ν₂ := by
      refine @Measure.ext Ω m₂ _ _ fun F hF => ?_
      rw [withDensity_apply _ hF,
        lintegral_tsum (fun a : μ.support => ((hgmeas a).const_mul (μ a)).aemeasurable)]
      have hterm₂ : ∀ a : μ.support, ∫⁻ x in F, μ a * g a x ∂ν₂ = μ a * (κ a) F := by
        intro a
        rw [lintegral_const_mul _ (hgmeas a), ← withDensity_apply _ hF, hwd a a.2]
      rw [tsum_congr hterm₂,
        tsum_subtype_eq_of_support_subset (s := μ.support) (f := fun a => μ a * (κ a) F)
          (by intro a ha; by_contra hns
              simp only [PMF.mem_support_iff, not_not] at hns
              simp [hns] at ha),
        ← pmf_bind_apply_tsum' μ κ hF, ← hbind]
    have hae₂ : h =ᵐ[ν₂] 1 :=
      (Measure.eq_rnDeriv (s := 0) hhmeas Measure.MutuallySingular.zero_left
        (by rw [zero_add, hhdens])).trans (Measure.rnDeriv_self ν₂)
    have haeν : h =ᵐ[ν] 1 := by
      have hN₂ : MeasurableSet[m₂] {x | ¬ h x = (1 : Ω → ENNReal) x} :=
        (hhmeas (measurableSet_singleton (1 : ENNReal))).compl
      have h0 : ν₂ {x | ¬ h x = (1 : Ω → ENNReal) x} = 0 := ae_iff.1 hae₂
      have hN : ν {x | ¬ h x = (1 : Ω → ENNReal) x} = 0 := by rw [hν₂ _ hN₂]; exact h0
      exact ae_iff.2 hN
    calc ν S = ∫⁻ _ in S, (1 : ENNReal) ∂ν := (setLIntegral_one S).symm
      _ = ∫⁻ x in S, h x ∂ν := lintegral_congr_ae (ae_restrict_of_ae haeν.symm)

omit [Finite Var] [Countable Val] in
/-- 🤖: A valid product of two resource components exhibits both factors as probability
spaces, the product being their independent product. -/
private lemma indep_of_valid_mul {x y : PSpPm Var Val} (h : valid (x * y)) :
    ∃ p q s : PSpace (Var → Val), x.1.1 = some p ∧ y.1.1 = some q ∧ (x * y).1.1 = some s ∧
      s =ᵢ p ⊕ᵢ q := by
  have hxy : (x * y).1.1 = PSp.mul x.1.1 y.1.1 := rfl
  obtain ⟨s, hs⟩ := PSp.inversion (p := (x * y).1.1) h.1
  cases hx : x.1.1 with
  | none => rw [hxy, hx] at hs; simp at hs
  | some p =>
    cases hy : y.1.1 with
    | none => rw [hxy, hx, hy] at hs; simp at hs
    | some q =>
      refine ⟨p, q, s, rfl, rfl, hs, PSp.mul_inversion ?_⟩
      rw [hx, hy] at hxy
      exact hxy.symm.trans hs

-- #### C-FRAME: Spec & Proof

theorem C_Frame {A : Type*} {μ : PMF A} {P : bProp I Var Val} {K : A → bProp I Var Val} :
  P ∗ 𝒞⟨μ⟩ v; K v ⊢ 𝒞⟨μ⟩ v; (P ∗ (K v)) := by -- TODO: Rule C-FRAME (spec not yet reviewed)
  intro r hvr hsep
  obtain ⟨b₁, b₂, hle, hP, hC⟩ := hsep
  obtain ⟨m, κ, hown, hbind, hK⟩ := jointConditioning_elim hC
  have hmono : b₁ * m.val ≤ b₁ * b₂ := by
    rw [mul_comm b₁ m.val, mul_comm b₁ b₂]; exact mul_left_mono hown
  have hle' : b₁ * m.val ≤ r := le_trans hmono hle
  have hv' : valid (b₁ * m.val) := valid_mono hle' hvr
  set m' : ValidIndexedPSpPm I Var Val := ⟨b₁ * m.val, hv'⟩ with hm'
  -- 🤖: at each index, the resource of `P` is a probability space and `m'` is the independent
  -- product of it with the conditioning space
  have hidx : ∀ i, ∃ p₁ : PSpace (Var → Val), (b₁ i).1.1 = some p₁ ∧
      (m'.PSpace i) =ᵢ p₁ ⊕ᵢ (m.PSpace i) := by
    intro i
    obtain ⟨p, q, s, hp, hq, hs, hind⟩ := indep_of_valid_mul (x := b₁ i) (y := m.val i) (hv' i)
    refine ⟨p, hp, ?_⟩
    rw [ValidIndexedPSpPm.PSpace_of_some m' i hs, ValidIndexedPSpPm.PSpace_of_some m i hq]
    exact hind
  choose p₁ hp₁ hind₁ using hidx
  have hms : ∀ i, m'.ms i = (p₁ i).1.ms.sum (m.ms i) := by
    intro i
    have h := (hind₁ i).1
    rw [PSpace_eq m' i, PSpace_eq m i] at h
    exact h
  -- 🤖: the fibre kernels of the framed resource
  have hfib : ∀ i, ∃ ρ : A → @Measure (Var → Val) (m'.ms i),
      (∀ a, IsProbabilityMeasure (ρ a)) ∧
      (∀ a ∈ μ.support, ∀ E, @MeasurableSet _ (p₁ i).1.ms E → ∀ F, @MeasurableSet _ (m.ms i) F →
          (ρ a) (E ∩ F) = (p₁ i).1.μ E * (κ.kernel i a) F) ∧
      (∀ a ∉ μ.support, ρ a = m'.μ i) ∧
      m'.μ i = @Measure.bind A (Var → Val) ⊤ (m'.ms i) μ ρ := by
    intro i
    have hm₁ : (p₁ i).1.ms ≤ m'.ms i := by rw [hms i]; exact subset_sum_l _ _
    have hm₂ : m.ms i ≤ m'.ms i := by rw [hms i]; exact subset_sum_r _ _
    have hindep : ∀ E, @MeasurableSet _ (p₁ i).1.ms E → ∀ F, @MeasurableSet _ (m.ms i) F →
        (m'.μ i) (E ∩ F) = (p₁ i).1.μ E * (m.μ i) F := by
      intro E hE F hF
      have hF' : @MeasurableSet _ (m.PSpace i).1.ms F := by rw [PSpace_eq m i]; exact hF
      have h := (hind₁ i).2 E hE F hF'
      rw [PSpace_eq m' i, PSpace_eq m i] at h
      exact h
    haveI := mu_isProb m' i
    haveI := mu_isProb m i
    exact fibre_independent hm₁ hm₂ (m'.μ i) ((p₁ i).1.μ) (m.μ i) hindep μ (κ.kernel i)
      (κ.isProb i) (hbind i)
  choose ρ hρprob hρindep hρoff hρbind using hfib
  -- 🤖: the fibre measures are the independent products of `P`'s space with the kernel
  have hprodv : ∀ (i : I) (a : A), a ∈ μ.support →
      (⟨⟨m'.ms i, ρ i a⟩, hρprob i a⟩ : PSpace (Var → Val))
        =ᵢ (p₁ i) ⊕ᵢ ⟨⟨m.ms i, κ.kernel i a⟩, κ.isProb i a⟩ :=
    fun i a ha => ⟨hms i, fun E hE F hF => hρindep i a ha E hE F hF⟩
  refine jointConditioning_intro m' ⟨fun i => ρ i, fun i => hρprob i, ?_⟩ hle' ?_ ?_
  · -- 🤖: compatibility of the fibre measures with the permissions
    intro i a
    by_cases ha : a ∈ μ.support
    · have hc₁ : PSpace.compatiblePerm (p₁ i) (b₁ i).1.2 := by
        have h := (b₁ i).2
        rw [hp₁ i] at h
        exact h
      exact PSpace.compatiblePerm_implies_independentProduct_compatiblePerm hc₁
        (κ.isComp i a) (hprodv i a ha)
    · have hEq : (⟨⟨m'.ms i, ρ i a⟩, hρprob i a⟩ : PSpace (Var → Val))
          = ⟨⟨m'.ms i, m'.μ i⟩, mu_isProb m' i⟩ :=
        Subtype.ext (congrArg (fun x => (⟨m'.ms i, x⟩ : MeasureOnSpace (Var → Val)))
          (hρoff i a ha))
      rw [hEq]
      exact compat_of_ms m' i _ (mu_isProb m' i)
  · exact hρbind
  · intro v
    refine ⟨b₁, κ.point v, ?_, hP, hK v⟩
    intro i
    refine le_of_eq (Subtype.ext (Prod.ext ?_ rfl))
    show PSp.mul (b₁ i).1.1 (some ⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩) = _
    rw [hp₁ i]
    exact mul_respect_independentProduct (hprodv i v v.2)

-- ### C-UNIT-L

-- TODO: Rule C-UNIT-L (spec not yet reviewed)
theorem C_Unit_L {A : Type*} [Countable A] {v₀ : A} {K : A → bProp I Var Val} :
  𝒞⟨δ v₀⟩ _v; K v₀ ⊣⊢ K v₀ := by
    constructor
    · intro r _ hP
      obtain ⟨_, ⟨m₀, rfl⟩, h₁⟩ := hP
      obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
      obtain ⟨h_own, h_bind, h_carrier⟩ := h₂
      have hkey : ∀ i, κ.kernel i v₀ = m₀.μ i := by
        intro i
        have hb : m₀.μ i = @Measure.bind A (Var → Val) ⊤ (m₀.ms i)
            (@PMF.toMeasure A ⊤ (δ v₀)) (κ.kernel i) := h_bind _ ⟨i, rfl⟩
        rw [dirac_bind_top] at hb
        exact hb.symm
      have hpt : K v₀ (fun i => (⟨⟨some ⟨⟨m₀.ms i, κ.kernel i v₀⟩, κ.isProb i v₀⟩,
          m₀.perm i⟩, κ.isComp i v₀⟩ : PSpPm Var Val)) :=
        h_carrier _ ⟨⟨v₀, by simp⟩, rfl⟩
      have hval : (fun i => (⟨⟨some ⟨⟨m₀.ms i, κ.kernel i v₀⟩, κ.isProb i v₀⟩,
          m₀.perm i⟩, κ.isComp i v₀⟩ : PSpPm Var Val)) = m₀.val := by
        rw [← val_eq_point m₀]
        funext i
        simp only [hkey i]
      rw [hval] at hpt
      exact (K v₀).upper' h_own hpt
    · intro r hr hK
      refine ⟨_, ⟨⟨r, hr⟩, rfl⟩, _, ⟨CompatibleKernel.constSelf ⟨r, hr⟩, rfl⟩, ?_, ?_, ?_⟩
      · change (_ : IndexedPSpPm I Var Val) ≤ _; exact le_refl _
      · intro p hp; obtain ⟨i, rfl⟩ := hp
        exact (dirac_bind_top v₀ ((CompatibleKernel.constSelf (⟨r, hr⟩ :
          ValidIndexedPSpPm I Var Val)).kernel i)).symm
      · intro p hp; obtain ⟨⟨v, hv⟩, rfl⟩ := hp
        have hKr : K v₀ ((⟨r, hr⟩ : ValidIndexedPSpPm I Var Val).val) := hK
        rw [← val_eq_point (⟨r, hr⟩ : ValidIndexedPSpPm I Var Val)] at hKr
        exact hKr

-- ### C-UNIT-R

-- #### C-UNIT-R: Helper lemmas

open MeasureTheory Classical in
/-- 🤖: Fibre disintegration of a distribution assertion. Given `E⟨i⟩ ~ μ` on `m`, pick a
measurable version `g` of `E` and disintegrate `m.μ i` along the fibres `g ⁻¹' {v}`: the kernel
`v ↦ (μ v)⁻¹ • (m.μ i)|_{g⁻¹\{v\}}` (and the constant kernel `m.μ j` at the other indices)
recovers `m.μ j` at every index and makes `E = v` almost sure in the fibre over `v`. -/
private lemma exists_fibre_kernel {A : Type*} {i : I} {μ : PMF A} {E : (Var → Val) → A}
    (m : ValidIndexedPSpPm I Var Val) (h : (E⟨i⟩ ~ μ) m.val) :
    ∃ κ : CompatibleKernel A m,
      (∀ j : I, m.μ j = Measure.bind (mα := ⊤) (mβ := m.ms j) μ (κ.kernel j))
      ∧ (∀ v : μ.support, ∀ᵐ s ∂(κ.kernel i v), E s = v)
      ∧ (∀ j : I, j ≠ i → ∀ v : A, κ.kernel j v = m.μ j) := by
  classical
  obtain ⟨hae0, hmap⟩ := hasDistribution_elim m h
  obtain ⟨g, hgmeas, hgae⟩ := (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ m i).1 hae0
  have hSmeas : ∀ v : A, @MeasurableSet _ (m.ms i) (g ⁻¹' {v}) := fun _ =>
    hgmeas MeasurableSpace.measurableSet_top
  have hmapg : @Measure.map _ _ (m.ms i) ⊤ g (m.μ i) = @PMF.toMeasure A ⊤ μ :=
    (Measure.map_congr hgae).symm.trans hmap
  have hSmass : ∀ v : A, (m.μ i) (g ⁻¹' {v}) = μ v := by
    intro v
    rw [← @Measure.map_apply _ _ (m.ms i) ⊤ (m.μ i) g hgmeas _
      MeasurableSpace.measurableSet_top, hmapg]
    exact @PMF.toMeasure_apply_singleton A ⊤ μ v MeasurableSpace.measurableSet_top
  -- 🤖: The fibre sets and the normalising constants.
  set T : I → A → Set (Var → Val) :=
    fun j v => if j = i ∧ μ v ≠ 0 then g ⁻¹' {v} else Set.univ with hT
  set c : I → A → ENNReal := fun j v => if j = i ∧ μ v ≠ 0 then (μ v)⁻¹ else 1 with hc
  have hprob : ∀ (j : I) (v : A),
      IsProbabilityMeasure (c j v • (m.μ j).restrict (T j v)) := by
    intro j v
    by_cases hcase : j = i ∧ μ v ≠ 0
    · obtain ⟨rfl, hv⟩ := hcase
      have hcv : c j v = (μ v)⁻¹ := by rw [hc]; exact if_pos ⟨rfl, hv⟩
      have hTv : T j v = g ⁻¹' {v} := by rw [hT]; exact if_pos ⟨rfl, hv⟩
      constructor
      rw [hcv, hTv, Measure.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.restrict_apply_univ, hSmass v,
        ENNReal.inv_mul_cancel hv (PMF.apply_ne_top μ v)]
    · have hcv : c j v = 1 := by rw [hc]; exact if_neg hcase
      have hTv : T j v = Set.univ := by rw [hT]; exact if_neg hcase
      constructor
      rw [hcv, hTv, one_smul, MeasureTheory.Measure.restrict_univ]
      exact (mu_isProb m j).measure_univ
  let κ : CompatibleKernel A m :=
    { kernel := fun j v => c j v • (m.μ j).restrict (T j v)
      isProb := hprob
      isComp := fun j v => compat_of_ms m j _ (hprob j v) }
  have hker : ∀ (j : I) (v : A), κ.kernel j v = c j v • (m.μ j).restrict (T j v) :=
    fun _ _ => rfl
  -- 🤖: Away from `i` the kernel is constant.
  have hconst : ∀ (j : I), j ≠ i → ∀ v : A, κ.kernel j v = m.μ j := by
    intro j hj v
    have hcase : ¬ (j = i ∧ μ v ≠ 0) := fun hcase => hj hcase.1
    have hcv : c j v = 1 := by rw [hc]; exact if_neg hcase
    have hTv : T j v = Set.univ := by rw [hT]; exact if_neg hcase
    rw [hker, hcv, hTv, one_smul, MeasureTheory.Measure.restrict_univ]
  refine ⟨κ, ?_, ?_, hconst⟩
  · -- 🤖: The kernel disintegrates `m.μ j` for every index.
    intro j
    by_cases hj : j = i
    · subst hj
      refine @Measure.ext _ (m.ms j) _ _ fun s hs => ?_
      rw [pmf_bind_apply_tsum μ (κ.kernel j) hs]
      have hterm : ∀ v : A, μ v * (κ.kernel j v) s = (m.μ j) (s ∩ g ⁻¹' {v}) := by
        intro v
        by_cases hv : μ v = 0
        · rw [hv, zero_mul]
          exact (measure_mono_null Set.inter_subset_right (by rw [hSmass v, hv])).symm
        · have hcv : c j v = (μ v)⁻¹ := by rw [hc]; exact if_pos ⟨rfl, hv⟩
          have hTv : T j v = g ⁻¹' {v} := by rw [hT]; exact if_pos ⟨rfl, hv⟩
          rw [hker, hcv, hTv, Measure.smul_apply, smul_eq_mul,
            MeasureTheory.Measure.restrict_apply hs, ← mul_assoc,
            ENNReal.mul_inv_cancel hv (PMF.apply_ne_top μ v), one_mul]
      rw [tsum_congr hterm]
      -- 🤖: The fibres over the support of `μ` cover `s` up to a null set.
      have hsupp : Function.support (fun v => (m.μ j) (s ∩ g ⁻¹' {v})) ⊆ μ.support := by
        intro v hv h0
        exact hv (measure_mono_null Set.inter_subset_right (by rw [hSmass v, h0]))
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      haveI : Countable μ.support := μ.support_countable.to_subtype
      rw [← measure_iUnion (f := fun v : μ.support => s ∩ g ⁻¹' {(v : A)}) ?_ ?_]
      · have hUeq : (⋃ v : μ.support, s ∩ g ⁻¹' {(v : A)}) = s ∩ g ⁻¹' μ.support := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · rintro ⟨v, hx, hgx⟩; exact ⟨hx, by rw [hgx]; exact v.2⟩
          · rintro ⟨hx, hgx⟩; exact ⟨⟨g x, hgx⟩, hx, rfl⟩
        rw [hUeq]
        have hnull : (m.μ j) (g ⁻¹' (μ.support)ᶜ) = 0 := by
          rw [← @Measure.map_apply _ _ (m.ms j) ⊤ (m.μ j) g hgmeas _
            MeasurableSpace.measurableSet_top, hmapg,
            @PMF.toMeasure_apply_eq_zero_iff A ⊤ μ _ MeasurableSpace.measurableSet_top]
          exact disjoint_compl_right
        refine (measure_congr ?_).symm
        rw [MeasureTheory.ae_eq_set]
        refine ⟨measure_mono_null ?_ (measure_empty (μ := m.μ j)), measure_mono_null ?_ hnull⟩
        · exact fun x hx => absurd hx.1.1 hx.2
        · rintro x ⟨hxs, hx⟩
          exact fun hc => hx ⟨hxs, hc⟩
      · intro v w hvw
        refine Set.disjoint_left.mpr fun x hx hx' => hvw ?_
        exact Subtype.ext (hx.2.symm.trans hx'.2)
      · exact fun v => (hs.inter (hSmeas v))
    · rw [show κ.kernel j = fun _ => m.μ j from funext (hconst j hj)]
      exact (const_bind_top μ (m.μ j)).symm
  · -- 🤖: In the fibre over `v`, `E` is almost surely `v`.
    rintro ⟨v, hv⟩
    show ∀ᵐ s ∂(κ.kernel i v), E s = v
    have hcv : c i v = (μ v)⁻¹ := by rw [hc]; exact if_pos ⟨rfl, hv⟩
    have hTv : T i v = g ⁻¹' {v} := by rw [hT]; exact if_pos ⟨rfl, hv⟩
    rw [hker, hcv, hTv]
    refine Measure.ae_smul_measure ?_ _
    rw [MeasureTheory.ae_restrict_iff' (hSmeas v)]
    filter_upwards [hgae] with s hs hsv
    rw [hs]
    exact hsv

/-- 🤖: Forward direction of C-UNIT-R, an immediate consequence of the fibre disintegration
`exists_fibre_kernel`. -/
private lemma C_Unit_R_fwd {A : Type*} {i : I} {μ : PMF A} {E : (Var → Val) → A} :
    (E⟨i⟩ ~ μ : bProp I Var Val) ⊢ 𝒞⟨μ⟩ v; ⌈(fun s ↦ E s = v)⟨i⟩⌉ := by
  intro r hr h
  set m : ValidIndexedPSpPm I Var Val := ⟨r, hr⟩ with hm
  obtain ⟨κ, hbind, hae, -⟩ := exists_fibre_kernel m h
  refine ⟨_, ⟨m, rfl⟩, _, ⟨κ, rfl⟩, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · show m.val ≤ r
    exact le_refl _
  · obtain ⟨j, rfl⟩ := hp; exact hbind j
  obtain ⟨v, rfl⟩ := hp
  refine almostSurely_intro ⟨_, jointConditioning_elem_valid m κ v⟩ ?_
  rw [ValidIndexedPSpPm.PSpace_of_some ⟨_, jointConditioning_elem_valid m κ v⟩ i rfl]
  exact hae v

/-- 🤖: Backward direction of C-UNIT-R: a mixture of fibres on which `E` is almost surely `v`
has `E` distributed according to `μ`. -/
private lemma C_Unit_R_bwd {A : Type*} {i : I} {μ : PMF A} {E : (Var → Val) → A} :
    (𝒞⟨μ⟩ v; ⌈(fun s ↦ E s = v)⟨i⟩⌉ : bProp I Var Val) ⊢ E⟨i⟩ ~ μ := by
  intro r _ h
  obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := h
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨h_own, h_bind, h_carrier⟩ := h₂
  apply (hasDistribution E i μ).upper' h_own
  have hfib : ∀ v : μ.support, ∀ᵐ s ∂(κ.kernel i v), E s = v := by
    intro v
    have hv := almostSurely_ae ⟨_, jointConditioning_elem_valid m κ v⟩ (h_carrier _ ⟨v, rfl⟩)
    rwa [ValidIndexedPSpPm.PSpace_of_some ⟨_, jointConditioning_elem_valid m κ v⟩ i rfl] at hv
  obtain ⟨h1, h2⟩ := map_pmf_bind_of_ae_eq μ (κ.kernel i) E (κ.isProb i) hfib
  refine hasDistribution_intro m ?_ ?_
  · rw [h_bind _ ⟨i, rfl⟩]; exact h1
  · rw [h_bind _ ⟨i, rfl⟩]; exact h2

-- #### C-UNIT-R: Spec & Proof

theorem C_Unit_R {A : Type*} {i : I} {μ : PMF A} {E : (Var → Val) → A} :
  E⟨i⟩ ~ μ ⊣⊢ 𝒞⟨μ⟩ v; ⌈(fun s ↦ E s = v)⟨i⟩⌉ := by -- TODO: Rule C-UNIT-R (spec not yet reviewed)
    exact ⟨C_Unit_R_fwd, C_Unit_R_bwd⟩

-- ### C-ASSOC

-- #### C-ASSOC: Measure-theoretic helper lemmas

open MeasureTheory in
/-- 🤖: Set-integrals of a function measurable for a sub-σ-algebra agree for a measure and
its trim. -/
private lemma setLIntegral_trim_eq {Ω : Type*} {F G : MeasurableSpace Ω} (hFG : F ≤ G)
    (ν : @Measure Ω G) {f : Ω → ENNReal} (hf : Measurable[F] f)
    {s : Set Ω} (hs : MeasurableSet[F] s) :
    @lintegral _ G (@Measure.restrict _ G ν s) f
      = @lintegral _ F (@Measure.restrict _ F (ν.trim hFG) s) f := by
  rw [← @lintegral_indicator _ G ν _ (hFG s hs), ← @lintegral_indicator _ F (ν.trim hFG) _ hs,
    lintegral_trim hFG (hf.indicator hs)]

open MeasureTheory in
/-- 🤖: The set-integral of a Radon–Nikodym derivative recovers the numerator measure. -/
private lemma setLIntegral_rnDeriv {Ω : Type*} [MeasurableSpace Ω] (ν ρ : Measure Ω)
    [SigmaFinite ν] [SigmaFinite ρ] (h : ρ ≪ ν) {s : Set Ω} (hs : MeasurableSet s) :
    ∫⁻ x in s, ρ.rnDeriv ν x ∂ν = ρ s := by
  rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq _ _ h]

open MeasureTheory in
/-- 🤖: A countable sum of scalar multiples of measurable functions is measurable. -/
private lemma measurable_tsum_const_mul {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Countable ι]
    (c : ι → ENNReal) (g : ι → Ω → ENNReal) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => ∑' i, c i * g i x) := Measurable.tsum (fun i => (hg i).const_mul _)

open MeasureTheory in
/-- 🤖: If a probability measure is the `μ`-mixture of the measures `ρ a` and each `ρ a` has
density `g a`, then the total density `∑ₐ μ a * g a` is `1` almost everywhere. -/
private lemma density_tsum_ae_one {Ω A : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : PMF A) (ρ : A → Measure Ω)
    (g : A → Ω → ENNReal) (hgmeas : ∀ a, Measurable (g a))
    (hkey : ∀ a ∈ μ.support, ∀ s, MeasurableSet s → ∫⁻ x in s, g a x ∂ν = ρ a s)
    (hbind : @Measure.bind A Ω ⊤ _ (@PMF.toMeasure A ⊤ μ) ρ = ν) :
    (fun x => ∑' (a : μ.support), μ a * g a x) =ᵐ[ν] 1 := by
  classical
  haveI : Countable μ.support := μ.support_countable.to_subtype
  set Φ : Ω → ENNReal := fun x => ∑' (a : μ.support), μ a * g a x with hΦdef
  have hΦmeas : Measurable Φ := Measurable.tsum (fun a => (hgmeas a).const_mul _)
  have hwd : ν.withDensity Φ = ν.withDensity 1 := by
    rw [withDensity_one]
    ext s hs
    rw [withDensity_apply _ hs,
      lintegral_tsum (fun a : μ.support => ((hgmeas a).const_mul _).aemeasurable)]
    have h2 : ∀ a : μ.support, ∫⁻ x in s, (μ a : ENNReal) * g a x ∂ν = μ a * ρ a s := by
      intro a
      rw [lintegral_const_mul' _ _ (PMF.apply_ne_top μ a), hkey a a.2 s hs]
    rw [tsum_congr h2, tsum_subtype_eq_of_support_subset (s := μ.support)
      (f := fun a => (μ a : ENNReal) * (ρ a) s)
      (by intro a ha; simp only [Function.mem_support] at ha; exact left_ne_zero_of_mul ha),
      ← pmf_bind_apply_tsum' μ ρ hs, hbind]
  exact (withDensity_eq_iff_of_sigmaFinite hΦmeas.aemeasurable measurable_one.aemeasurable).mp hwd

open MeasureTheory in
/-- 🤖: Extension of a disintegration along a finer σ-algebra.

If a probability measure `ν` on `G` restricts on the coarser σ-algebra `F` to the mixture
`∑ₐ μ a • ρ a` of probability measures, then every `ρ a` with `a` in the support of `μ`
extends to a probability measure on `G` in such a way that `ν` is the corresponding mixture
on all of `G`. The extension is `ν` reweighted by the Radon–Nikodym derivative of `ρ a` with
respect to the restriction of `ν`. -/
private lemma exists_kernel_extension {Ω A : Type*}
    {F G : MeasurableSpace Ω} (hFG : F ≤ G)
    (ν : @Measure Ω G) (hν : IsProbabilityMeasure ν)
    (μ : PMF A) (ρ : A → @Measure Ω F) (hρ : ∀ a, IsProbabilityMeasure (ρ a))
    (hbind : @Measure.bind A Ω ⊤ F (@PMF.toMeasure A ⊤ μ) ρ = ν.trim hFG) :
    ∃ ρ' : A → @Measure Ω G,
      (∀ a, IsProbabilityMeasure (ρ' a)) ∧
      (∀ a ∈ μ.support, ∀ s, MeasurableSet[F] s → ρ' a s = ρ a s) ∧
      @Measure.bind A Ω ⊤ G (@PMF.toMeasure A ⊤ μ) ρ' = ν := by
  classical
  haveI := hν
  haveI : ∀ a, IsProbabilityMeasure (ρ a) := hρ
  haveI : Countable μ.support := μ.support_countable.to_subtype
  haveI hνFprob : IsProbabilityMeasure (ν.trim hFG) := by
    constructor
    rw [trim_measurableSet_eq hFG (@MeasurableSet.univ Ω F)]
    exact measure_univ
  have hac : ∀ a ∈ μ.support, (ρ a) ≪ ν.trim hFG := by
    intro a ha s hs
    obtain ⟨t, hst, ht, ht0⟩ := @exists_measurable_superset_of_null Ω F (ν.trim hFG) s hs
    refine measure_mono_null hst ?_
    have hb : (@Measure.bind A Ω ⊤ F (@PMF.toMeasure A ⊤ μ) ρ) t = (ν.trim hFG) t := by rw [hbind]
    rw [pmf_bind_apply_tsum' μ ρ ht, ht0] at hb
    exact (mul_eq_zero.mp ((ENNReal.tsum_eq_zero.mp hb) a)).resolve_left ha
  set g : A → Ω → ENNReal := fun a => @Measure.rnDeriv Ω F (ρ a) (ν.trim hFG) with hgdef
  have hgmeas : ∀ a, Measurable[F] (g a) :=
    fun a => @Measure.measurable_rnDeriv Ω F (ρ a) (ν.trim hFG)
  have hkeyF : ∀ a ∈ μ.support, ∀ s, MeasurableSet[F] s →
      @lintegral _ F (@Measure.restrict _ F (ν.trim hFG) s) (g a) = ρ a s :=
    fun a ha s hs => @setLIntegral_rnDeriv Ω F (ν.trim hFG) (ρ a) _ _ (hac a ha) s hs
  have hkey : ∀ a ∈ μ.support, ∀ s, MeasurableSet[F] s →
      (@MeasureTheory.Measure.withDensity Ω G ν (g a)) s = ρ a s := by
    intro a ha s hs
    rw [@withDensity_apply Ω G ν (g a) s (hFG s hs), setLIntegral_trim_eq hFG ν (hgmeas a) hs,
      hkeyF a ha s hs]
  have hΦaeF := @density_tsum_ae_one Ω A F (ν.trim hFG) hνFprob μ ρ g hgmeas hkeyF hbind
  set Φ : Ω → ENNReal := fun x => ∑' (a : μ.support), μ a * g a x with hΦdef
  have hΦmeas : Measurable[F] Φ :=
    @measurable_tsum_const_mul Ω F μ.support _ (fun a => μ a) (fun a => g a) (fun a => hgmeas a)
  have hΦae : Φ =ᵐ[ν] 1 := by
    have hmeasset : MeasurableSet[F] {x | ¬ Φ x = (1 : Ω → ENNReal) x} :=
      (hΦmeas (measurableSet_singleton (1 : ENNReal))).compl
    have h0 : (ν.trim hFG) {x | ¬ Φ x = (1 : Ω → ENNReal) x} = 0 := hΦaeF
    rwa [trim_measurableSet_eq hFG hmeasset] at h0
  refine ⟨fun a => if a ∈ μ.support then @MeasureTheory.Measure.withDensity Ω G ν (g a) else ν,
    ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ μ.support
    · simp only [ha, if_pos]
      constructor
      rw [hkey a ha Set.univ (@MeasurableSet.univ Ω F)]
      exact measure_univ
    · simpa [ha] using hν
  · intro a ha s hs
    simp only [ha, if_pos]
    exact hkey a ha s hs
  · refine @Measure.ext Ω G _ _ (fun s hs => ?_)
    rw [pmf_bind_apply_tsum' μ _ hs,
      ← tsum_subtype_eq_of_support_subset (s := μ.support)
        (f := fun a => (μ a : ENNReal) *
          (if a ∈ μ.support then @MeasureTheory.Measure.withDensity Ω G ν (g a) else ν) s)
        (by intro a ha; simp only [Function.mem_support] at ha; exact left_ne_zero_of_mul ha)]
    have h2 : ∀ a : μ.support,
        (μ a : ENNReal) * (if (a : A) ∈ μ.support then
            @MeasureTheory.Measure.withDensity Ω G ν (g a) else ν) s
          = @lintegral _ G (@Measure.restrict _ G ν s) (fun x => (μ a : ENNReal) * g a x) := by
      intro a
      rw [@lintegral_const_mul' Ω G _ _ _ (PMF.apply_ne_top μ a), if_pos a.2,
        @withDensity_apply Ω G ν (g a) s hs]
    rw [tsum_congr h2, ← @lintegral_tsum Ω μ.support G (@Measure.restrict _ G ν s) _ _
      (fun a => (((hgmeas a).const_mul (μ a)).mono hFG le_rfl).aemeasurable)]
    calc @lintegral _ G (@Measure.restrict _ G ν s) Φ
        = @lintegral _ G (@Measure.restrict _ G ν s) 1 :=
          lintegral_congr_ae (ae_restrict_of_ae hΦae)
      _ = ν s := @setLIntegral_one Ω G ν s

-- #### C-ASSOC: Joint-conditioning helper lemmas

omit [Finite Var] [Countable Val] in
/-- 🤖: Reading off the consequences of owning less than a kernel point resource. -/
private lemma le_point_elim {A : Type*} {m : ValidIndexedPSpPm I Var Val}
    {κ : CompatibleKernel A m} {v : A} {m₁ : ValidIndexedPSpPm I Var Val}
    (h : m₁.val ≤ κ.point v) (i : I) :
    m₁.ms i ≤ m.ms i ∧ (∀ s, @MeasurableSet _ (m₁.ms i) s → m₁.μ i s = (κ.kernel i v) s)
      ∧ m₁.perm i ≤ m.perm i := by
  obtain ⟨h₁, h₂⟩ := h i
  rw [m₁.val_psp_eq_some i] at h₁
  have h₃ : (m₁.PSpace i) ≤ (⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩ : PSpace (Var → Val)) :=
    WithTop.coe_le_coe.1 h₁
  have hPS : (m₁.PSpace i).1 = ⟨m₁.ms i, m₁.μ i⟩ := PSpace_eq m₁ i
  have hms : m₁.ms i ≤ m.ms i := by
    have := h₃.1
    rwa [hPS] at this
  refine ⟨hms, ?_, h₂⟩
  intro s hs
  have hs' : @MeasurableSet _ ((m₁.PSpace i).1.ms) s := by rwa [hPS]
  have := MeasureOnSpace.le_preserves_measure (p := (m₁.PSpace i).1)
    (q := ⟨m.ms i, κ.kernel i v⟩) ⟨h₃.1, h₃.2⟩ hs'
  rw [← this, ValidIndexedPSpPm.mu_apply_eq_PSpace m₁ i s]

omit [Finite Var] [Countable Val] in
/-- 🤖: A kernel point resource dominates another one as soon as its σ-algebra is finer, its
measure extends and its permission is larger. -/
private lemma point_le_point {A B : Type*} {m₁ m : ValidIndexedPSpPm I Var Val}
    {κ₁ : CompatibleKernel B m₁} {κ : CompatibleKernel A m} {w : B} {p : A}
    (hms : ∀ i, m₁.ms i ≤ m.ms i) (hperm : ∀ i, m₁.perm i ≤ m.perm i)
    (hmeas : ∀ i s, @MeasurableSet _ (m₁.ms i) s → (κ₁.kernel i w) s = (κ.kernel i p) s) :
    κ₁.point w ≤ κ.point p := by
  intro i
  refine ⟨?_, hperm i⟩
  have hle : (⟨⟨m₁.ms i, κ₁.kernel i w⟩, κ₁.isProb i w⟩ : PSpace (Var → Val))
      ≤ ⟨⟨m.ms i, κ.kernel i p⟩, κ.isProb i p⟩ := by
    refine ⟨hms i, ?_⟩
    refine @Measure.ext _ (m₁.ms i) _ _ (fun s hs => ?_)
    rw [hmeas i s hs, ← Measure.le_preserves_measure (h := hms i) (μ := κ.kernel i p) (hu := hs)]
  exact WithTop.coe_le_coe.2 hle

theorem C_Assoc {A B : Type*} {μ : PMF A} {μ₀ : PMF (A × B)} {κ : A → PMF B} {K : (A × B) → bProp I Var Val} :
  μ₀ = (PMF.bind μ (λ v ↦ PMF.bind (κ v) (λ w ↦ PMF.pure (v, w)))) →
  𝒞⟨μ⟩ v; 𝒞⟨κ v⟩ w; K (v, w)
  ⊢ 𝒞⟨μ₀⟩ (v, w); K (v, w) := by -- TODO: Rule C-ASSOC (spec not yet reviewed)
  classical
  intro hμ₀ r hr h
  -- 🤖: The value of the fused distribution on a pair.
  have hval : ∀ p : A × B, μ₀ p = μ p.1 * κ p.1 p.2 := by
    rintro ⟨v, w⟩
    rw [hμ₀]
    simp only [PMF.bind_apply]
    have inner : ∀ a : A, (∑' b, (κ a) b * (PMF.pure (a, b) : PMF (A × B)) (v, w))
        = if v = a then κ a w else 0 := by
      intro a
      by_cases hva : v = a
      · subst hva
        rw [if_pos rfl,
          tsum_eq_single w (fun c hc => by simp [PMF.pure_apply, Prod.ext_iff, Ne.symm hc])]
        simp [PMF.pure_apply]
      · rw [if_neg hva]
        exact ENNReal.tsum_eq_zero.2 (fun c => by simp [PMF.pure_apply, Prod.ext_iff, hva])
    simp_rw [inner]
    rw [tsum_eq_single v (fun b hb => by simp [Ne.symm hb])]
    simp
  obtain ⟨m₀, κ₀, hown, hbind, hcar⟩ := jointConditioning_elim h
  choose m₁ κ₁ hle₁ hbind₁ hK₁ using fun v : μ.support => jointConditioning_elim (hcar v)
  have hrel : ∀ (v : μ.support) (i : I), (m₁ v).ms i ≤ m₀.ms i ∧
      (∀ s, @MeasurableSet _ ((m₁ v).ms i) s → (m₁ v).μ i s = (κ₀.kernel i v) s) ∧
      (m₁ v).perm i ≤ m₀.perm i := fun v i => le_point_elim (hle₁ v) i
  -- 🤖: Each inner space is the restriction of the corresponding outer kernel measure.
  have htrim : ∀ (v : μ.support) (i : I),
      @Measure.bind B (Var → Val) ⊤ ((m₁ v).ms i) (@PMF.toMeasure B ⊤ (κ v)) ((κ₁ v).kernel i)
        = (κ₀.kernel i v).trim (hrel v i).1 := by
    intro v i
    rw [← hbind₁ v i]
    refine @Measure.ext _ ((m₁ v).ms i) _ _ (fun s hs => ?_)
    rw [MeasureTheory.trim_measurableSet_eq (hrel v i).1 hs, (hrel v i).2.1 s hs]
  -- 🤖: Extend each inner kernel to the outer σ-algebra.
  have hext : ∀ (v : μ.support) (i : I), ∃ ρ' : B → @Measure (Var → Val) (m₀.ms i),
      (∀ w, IsProbabilityMeasure (ρ' w)) ∧
      (∀ w ∈ (κ (v : A)).support, ∀ s, @MeasurableSet _ ((m₁ v).ms i) s →
        ρ' w s = ((κ₁ v).kernel i w) s) ∧
      @Measure.bind B (Var → Val) ⊤ (m₀.ms i) (@PMF.toMeasure B ⊤ (κ v)) ρ' = κ₀.kernel i v :=
    fun v i => exists_kernel_extension (hrel v i).1 (κ₀.kernel i v) (κ₀.isProb i v) (κ v)
      ((κ₁ v).kernel i) ((κ₁ v).isProb i) (htrim v i)
  choose ρ' hρ'prob hρ'agree hρ'bind using hext
  set kern : (i : I) → (A × B) → @Measure (Var → Val) (m₀.ms i) :=
    fun i p => if hv : p.1 ∈ μ.support then ρ' ⟨p.1, hv⟩ i p.2 else κ₀.kernel i p.1 with hkern
  have hkernprob : ∀ i p, IsProbabilityMeasure (kern i p) := by
    intro i p
    by_cases hv : p.1 ∈ μ.support
    · rw [hkern]; simp only [dif_pos hv]; exact hρ'prob ⟨p.1, hv⟩ i p.2
    · rw [hkern]; simp only [dif_neg hv]; exact κ₀.isProb i p.1
  refine jointConditioning_intro m₀
    ⟨kern, hkernprob, fun i p => compat_of_ms m₀ i (kern i p) (hkernprob i p)⟩ hown ?_ ?_
  · -- 🤖: the mixture identity
    intro i
    rw [hbind i]
    refine @Measure.ext _ (m₀.ms i) _ _ (fun s hs => ?_)
    rw [pmf_bind_apply_tsum' μ (κ₀.kernel i) hs, pmf_bind_apply_tsum' μ₀ (fun p => kern i p) hs,
      ENNReal.tsum_prod']
    refine tsum_congr (fun v => ?_)
    by_cases hv : v ∈ μ.support
    · have hterm : ∀ w : B, μ₀ (v, w) * (kern i (v, w)) s
          = μ v * (κ (v : A) w * (ρ' ⟨v, hv⟩ i w) s) := by
        intro w
        rw [hval (v, w), hkern]
        simp only [dif_pos hv]
        ring
      rw [tsum_congr hterm, ENNReal.tsum_mul_left, ← pmf_bind_apply_tsum' (κ v) (ρ' ⟨v, hv⟩ i) hs,
        hρ'bind ⟨v, hv⟩ i]
    · have hzero : μ v = 0 := by simpa using hv
      simp [hval, hzero]
  · -- 🤖: the pointwise entailment
    rintro ⟨⟨v, w⟩, hp⟩
    have hp' : μ v * κ v w ≠ 0 := by rw [← hval (v, w)]; exact hp
    have hv : v ∈ μ.support := left_ne_zero_of_mul hp'
    have hw : w ∈ (κ v).support := right_ne_zero_of_mul hp'
    refine (K (v, w)).upper' (point_le_point (fun i => (hrel ⟨v, hv⟩ i).1)
      (fun i => (hrel ⟨v, hv⟩ i).2.2) (fun i s hs => ?_)) (hK₁ ⟨v, hv⟩ ⟨w, hw⟩)
    show ((κ₁ ⟨v, hv⟩).kernel i w) s = kern i (v, w) s
    rw [hkern]
    simp only [dif_pos hv]
    exact (hρ'agree ⟨v, hv⟩ i w hw s hs).symm

-- ### C-UNASSOC

-- TODO: Rule C-UNASSOC (spec not yet reviewed)
theorem C_Unassoc {A B : Type*} {μ : PMF A} {κ : A → PMF B} {K : B → bProp I Var Val} :
  𝒞⟨(PMF.bind μ κ)⟩ w; K w ⊢ 𝒞⟨μ⟩ v; 𝒞⟨κ v⟩ w; K w := by
    intro r _ hP
    obtain ⟨_, ⟨m₀, rfl⟩, h₁⟩ := hP
    obtain ⟨_, ⟨κ₀, rfl⟩, h₂⟩ := h₁
    obtain ⟨h_own, h_bind, h_carrier⟩ := h₂
    refine ⟨_, ⟨m₀, rfl⟩, _, ⟨κ₀.pmfBind κ, rfl⟩, h_own, ?_, ?_⟩
    · intro p hp; obtain ⟨i, rfl⟩ := hp
      show m₀.μ i = _
      rw [h_bind _ ⟨i, rfl⟩]
      exact pmfBind_kernel_bind κ₀ μ κ i
    · intro p hp; obtain ⟨⟨v, hv⟩, rfl⟩ := hp
      refine ⟨_, ⟨⟨_, jointConditioning_elem_valid m₀ (κ₀.pmfBind κ) v⟩, rfl⟩, _,
        ⟨⟨fun i w => κ₀.kernel i w, fun i w => κ₀.isProb i w, fun i w => κ₀.isComp i w⟩, rfl⟩,
        ?_, ?_, ?_⟩
      · change (_ : IndexedPSpPm I Var Val) ≤ _; exact le_refl _
      · intro p hp; obtain ⟨i, rfl⟩ := hp; rfl
      · intro p hp; obtain ⟨⟨w, hw⟩, rfl⟩ := hp
        exact h_carrier _ ⟨⟨w, by rw [PMF.mem_support_bind_iff]; exact ⟨v, hv, hw⟩⟩, rfl⟩

-- ### C-AND

/- 🤖: The original statement of C-AND is kept below, commented out.  It asks only for
`idx (K₁ v) ∩ idx (K₂ v) = ∅` for each *individual* `v`, which is not enough to run the
argument of the Bluebell paper: the witness for the conclusion has to combine the two
conditioning witnesses index by index, and the σ-algebras and permissions of the combined
witness cannot depend on `v` (only its kernel can).  So the splitting of the index set has to
be uniform in `v`, which is what the repaired statements `C_And` and `C_And_of_irrelevant`
below assume.

theorem C_And {A : Type*} {μ : PMF A} {K₁ K₂ : A → bProp I Var Val} :
  (∀ v, idx (K₁ v) ∩ idx (K₂ v) = ∅) →
  𝒞⟨μ⟩ v; (K₁ v) ∧ 𝒞⟨μ⟩ v; K₂ v ⊢ 𝒞⟨μ⟩ v; ((K₁ v) ∧ (K₂ v)) := by
    sorry -- TODO: Rule C-AND proof (spec not yet reviewed)
-/

-- #### C-AND: Helper lemmas

omit [Finite Var] [Countable Val] in
/-- 🤖: Irrelevance to a set of indices implies irrelevance to any smaller set. -/
lemma irrelevant_mono {P : bProp I Var Val} {J J' : Set I} (hJ : J' ⊆ J)
    (h : irrelevant J P) : irrelevant J' P := by
  intro a ⟨a', hva', hagree, hPa'⟩
  exact h a ⟨a', hva', fun i hi => hagree i (fun hi' => hi (hJ hi')), hPa'⟩

/-- 🤖: The data carried by a joint-conditioning witness at a single index: a valid resource
component together with a compatible kernel on it.  Bundling the component and the kernel
makes it possible to build a new witness by selecting, index by index, from two given
witnesses: the σ-algebra the kernel is a measure on is a field of the bundle, so no transport
along equalities of σ-algebras is needed. -/
private structure KernelFiber (A Var Val : Type*) [DecidableEq Var] [Inhabited Val] where
  psp : PSpPm Var Val
  valid_psp : valid psp
  kernel : A → @Measure (Var → Val) (ValidPSpPm.ms ⟨psp, valid_psp⟩)
  isProb : ∀ a, IsProbabilityMeasure (kernel a)
  isComp : ∀ a, PSpace.compatiblePerm
    ⟨⟨ValidPSpPm.ms ⟨psp, valid_psp⟩, kernel a⟩, isProb a⟩ psp.val.2

namespace KernelFiber

variable {A : Type*}

omit [Finite Var] [Countable Val] in
/-- 🤖: The resource obtained by conditioning a fibre at a point. -/
private def point (F : KernelFiber A Var Val) (v : A) : PSpPm Var Val :=
  ⟨⟨some ⟨⟨ValidPSpPm.ms ⟨F.psp, F.valid_psp⟩, F.kernel v⟩, F.isProb v⟩, (F.psp).val.2⟩,
    F.isComp v⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: A fibre's own measure is the `μ`-mixture of its kernel. -/
private def isBind (F : KernelFiber A Var Val) (μ : PMF A) : Prop :=
  ValidPSpPm.μ ⟨F.psp, F.valid_psp⟩
    = Measure.bind (mα := ⊤) (mβ := ValidPSpPm.ms ⟨F.psp, F.valid_psp⟩) μ F.kernel

omit [Finite Var] [Countable Val] in
/-- 🤖: The indexed resource assembled from a family of fibres. -/
private def space (f : I → KernelFiber A Var Val) : ValidIndexedPSpPm I Var Val :=
  ⟨fun i => (f i).psp, fun i => (f i).valid_psp⟩

omit [Finite Var] [Countable Val] in
/-- 🤖: The kernel assembled from a family of fibres. -/
private def ker (f : I → KernelFiber A Var Val) : CompatibleKernel A (space f) where
  kernel i := (f i).kernel
  isProb i := (f i).isProb
  isComp i := (f i).isComp

omit [Finite Var] [Countable Val] in
private lemma space_val (f : I → KernelFiber A Var Val) (i : I) :
    (space f).val i = (f i).psp := rfl

omit [Finite Var] [Countable Val] in
private lemma point_ker (f : I → KernelFiber A Var Val) (v : A) (i : I) :
    (ker f).point v i = (f i).point v := rfl

omit [Finite Var] [Countable Val] in
private lemma isBind_space (f : I → KernelFiber A Var Val) (μ : PMF A) (i : I) :
    ((space f).μ i = Measure.bind (mα := ⊤) (mβ := (space f).ms i) μ ((ker f).kernel i))
      ↔ (f i).isBind μ := Iff.rfl

end KernelFiber

omit [Finite Var] [Countable Val] in
/-- 🤖: The fibres of a valid indexed resource equipped with a compatible kernel. -/
private def CompatibleKernel.fiber {A : Type*} {m : ValidIndexedPSpPm I Var Val}
    (κ : CompatibleKernel A m) (i : I) : KernelFiber A Var Val where
  psp := m.val i
  valid_psp := m.property i
  kernel := κ.kernel i
  isProb := κ.isProb i
  isComp := κ.isComp i

omit [Finite Var] [Countable Val] in
private lemma CompatibleKernel.fiber_point {A : Type*} {m : ValidIndexedPSpPm I Var Val}
    (κ : CompatibleKernel A m) (v : A) (i : I) :
    (κ.fiber i).point v = κ.point v i := rfl

omit [Finite Var] [Countable Val] in
private lemma CompatibleKernel.fiber_isBind {A : Type*} {m : ValidIndexedPSpPm I Var Val}
    {μ : PMF A} (κ : CompatibleKernel A m) (i : I)
    (h : m.μ i = Measure.bind (mα := ⊤) (mβ := m.ms i) μ (κ.kernel i)) :
    (κ.fiber i).isBind μ := h

-- #### C-AND: Spec & Proof

open Classical in
/-- 🤖: C-AND for an explicit splitting of the index set: if `K₁ v` only depends on the
indices in `J` and `K₂ v` only on the indices outside `J`, uniformly in `v`, then two
conditionings on the same distribution can be merged. -/
theorem C_And_of_irrelevant {A : Type*} {μ : PMF A} {K₁ K₂ : A → bProp I Var Val} (J : Set I)
    (h₁ : ∀ v, irrelevant {i | i ∉ J} (K₁ v)) (h₂ : ∀ v, irrelevant J (K₂ v)) :
    𝒞⟨μ⟩ v; (K₁ v) ∧ 𝒞⟨μ⟩ v; K₂ v ⊢ 𝒞⟨μ⟩ v; ((K₁ v) ∧ (K₂ v)) := by -- TODO: Review AI-changed spec
  intro r _ hr
  obtain ⟨hc₁, hc₂⟩ := hr
  obtain ⟨m₁, κ₁, hown₁, hbind₁, hK₁⟩ := jointConditioning_elim hc₁
  obtain ⟨m₂, κ₂, hown₂, hbind₂, hK₂⟩ := jointConditioning_elim hc₂
  set f : I → KernelFiber A Var Val := fun i => if i ∈ J then κ₁.fiber i else κ₂.fiber i
    with hfdef
  have hfin : ∀ i ∈ J, f i = κ₁.fiber i := by intro i hi; simp [hfdef, hi]
  have hfout : ∀ i ∉ J, f i = κ₂.fiber i := by intro i hi; simp [hfdef, hi]
  refine jointConditioning_intro (KernelFiber.space f) (KernelFiber.ker f) ?_ ?_ ?_
  · intro i
    by_cases hi : i ∈ J
    · have := hown₁ i; rw [KernelFiber.space_val, hfin i hi]; exact this
    · have := hown₂ i; rw [KernelFiber.space_val, hfout i hi]; exact this
  · intro i
    rw [KernelFiber.isBind_space]
    by_cases hi : i ∈ J
    · rw [hfin i hi]; exact κ₁.fiber_isBind i (hbind₁ i)
    · rw [hfout i hi]; exact κ₂.fiber_isBind i (hbind₂ i)
  · intro v
    refine ⟨h₁ v _ ⟨κ₁.point v, jointConditioning_elem_valid m₁ κ₁ v, ?_, hK₁ v⟩,
      h₂ v _ ⟨κ₂.point v, jointConditioning_elem_valid m₂ κ₂ v, ?_, hK₂ v⟩⟩
    · intro i hi
      simp only [Set.mem_setOf_eq, not_not] at hi
      rw [KernelFiber.point_ker, hfin i hi, CompatibleKernel.fiber_point]
    · intro i hi
      rw [KernelFiber.point_ker, hfout i hi, CompatibleKernel.fiber_point]

/-- 🤖: C-AND, repaired: two conditionings on the same distribution can be merged as soon as
the relevant indices of the two conditioned assertions are disjoint, uniformly in the two
conditioning values.  Compared with the original statement, the disjointness hypothesis is
required to hold for any *pair* of values `v`, `w`, which is what makes the splitting of the
index set independent of the conditioning value; see the comment above. -/
theorem C_And [Inhabited Var] [Finite I] {A : Type*} {μ : PMF A}
    {K₁ K₂ : A → bProp I Var Val} :
    (∀ v w, idx (K₁ v) ∩ idx (K₂ w) = ∅) →
    𝒞⟨μ⟩ v; (K₁ v) ∧ 𝒞⟨μ⟩ v; K₂ v ⊢ 𝒞⟨μ⟩ v; ((K₁ v) ∧ (K₂ v)) := by
  intro hdisj
  refine C_And_of_irrelevant (⋃ v, idx (K₁ v)) (fun v => ?_) (fun v => ?_)
  · exact irrelevant_mono (fun i hi hi' => hi (Set.mem_iUnion.2 ⟨v, hi'⟩))
      (irrelevant_idx_compl (K₁ v))
  · refine irrelevant_mono ?_ (irrelevant_idx_compl (K₂ v))
    refine Set.iUnion_subset fun w i hi => ?_
    exact fun hi₂ => Set.eq_empty_iff_forall_notMem.1 (hdisj w v) i ⟨hi, hi₂⟩

-- ### C-SKOLEM

-- TODO: Rule C-SKOLEM (spec not yet reviewed)
theorem C_Skolem {A X : Type*} {μ : PMF A} {Q : (A × X) → bProp I Var Val } :
  𝒞⟨μ⟩ v; (∃ x : X, Q (v, x)) ⊢ ∃ (f : A → X), 𝒞⟨μ⟩ v; Q (v, f v) := by
    intro r _ hP;
    obtain ⟨ _, ⟨ m0, rfl ⟩, h1 ⟩ := hP
    obtain ⟨ _, ⟨ κ, rfl ⟩, h2 ⟩ := h1
    obtain ⟨ h3, h4, h5 ⟩ := h2;
    obtain ⟨f, hf⟩ : ∃ f : A → X, ∀ v : A, v ∈ μ.support → Q (v, f v) (fun i => (⟨⟨some ⟨⟨m0.ms i, κ.kernel i v⟩, κ.isProb i v⟩, m0.perm i⟩, κ.isComp i v⟩ : PSpPm Var Val)) := by
      have h_exists_f : ∀ v ∈ μ.support, ∃ x : X, Q (v, x) (fun i => (⟨⟨some ⟨⟨m0.ms i, κ.kernel i v⟩, κ.isProb i v⟩, m0.perm i⟩, κ.isComp i v⟩ : PSpPm Var Val)) := by
        intro v hv;
        convert h5 _ ⟨ ⟨ v, hv ⟩, rfl ⟩ using 1;
        constructor <;> intro h;
        · exact h5 _ ⟨ ⟨ v, hv ⟩, rfl ⟩;
        · obtain ⟨ _, ⟨ x, rfl ⟩, hx ⟩ := h;
          exact ⟨ x, hx ⟩;
      by_cases hX : Nonempty X;
      · choose! f hf using h_exists_f;
        exact ⟨ f, hf ⟩;
      · obtain ⟨v, hv⟩ : ∃ v : A, v ∈ μ.support := by
          exact PMF.support_nonempty μ;
        exact False.elim ( hX <| by obtain ⟨ x, hx ⟩ := h_exists_f v hv; exact ⟨ x ⟩ );
    refine' ⟨ _, ⟨ f, rfl ⟩, _, ⟨ m0, rfl ⟩, _, ⟨ κ, rfl ⟩, h3, h4, _ ⟩;
    intro v;
    rintro ⟨ ⟨ v, hv ⟩, rfl ⟩;
    exact ( Q ( v, f v ) ).upper' ( le_rfl ) ( hf v hv )

-- ### C-TRANSF

-- #### C-TRANSF: Helper lemmas and helper definition

/-- 🤖: Compose a CompatibleKernel with a function f : B → A -/
private def CompatibleKernel.comp {A B : Type*}
    {m₀ : ValidIndexedPSpPm I Var Val}
    (κ : CompatibleKernel A m₀) (f : B → A) : CompatibleKernel B m₀ where
  kernel i b := κ.kernel i (f b)
  isProb i b := κ.isProb i (f b)
  isComp i b := κ.isComp i (f b)

/-
🤖: Tsum over a PMF is invariant under a support-preserving bijection.
-/
private lemma PMF_tsum_comp_of_bijOn {A B : Type*} {μ : PMF A} {μ' : PMF B}
    {f : B → A}
    (h : A → ENNReal)
    (hbij : Set.BijOn f (μ' · ≠ 0) (μ · ≠ 0))
    (hprob : (∀ b : B, μ' b ≠ 0 → μ' b = μ (f b))) :
    ∑' a, μ a * h a = ∑' b, μ' b * h (f b) := by
  convert ( tsum_eq_tsum_of_ne_zero_bij _ _ _ _ );
  use fun x => f x;
  · exact fun x y hxy => Subtype.ext <| hbij.injOn ( by aesop ) ( by aesop ) hxy;
  · intro a ha;
    have := hbij.surjOn ( show a ∈ { a | μ a ≠ 0 } from by aesop ) ; aesop;
  · intros h₂
    rw [hprob]
    aesop

/-- 🤖: The key measure-theoretic lemma: PMF.toMeasure.bind is invariant under
    a support-preserving bijection with matching probabilities. -/
private lemma PMF_bind_comp_of_bijOn {A B : Type*} {μ : PMF A} {μ' : PMF B}
    {f : B → A}
    {β : Type*} {mβ : MeasurableSpace β}
    (k : A → @Measure β mβ)
    (hbij : Set.BijOn f (μ' · ≠ 0) (μ · ≠ 0))
    (hprob : (∀ b : B, μ' b ≠ 0 → μ' b = μ (f b))) :
    @Measure.bind A β ⊤ mβ (@PMF.toMeasure A ⊤ μ) k =
    @Measure.bind B β ⊤ mβ (@PMF.toMeasure B ⊤ μ') (k ∘ f) := by
  letI instA : MeasurableSpace A := ⊤
  letI instB : MeasurableSpace B := ⊤
  haveI : MeasurableSingletonClass A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  haveI : MeasurableSingletonClass B := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  -- 🤖: PMF.toMeasure = sum of weighted Diracs
  have pmf_sum_A : PMF.toMeasure μ =
      Measure.sum (fun a => (μ a : ENNReal) • Measure.dirac a) := by
    ext s hs
    rw [PMF.toMeasure_apply μ hs, Measure.sum_apply _ hs]
    congr 1; ext a
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' a hs, Set.indicator]
    split_ifs <;> simp
  have pmf_sum_B : PMF.toMeasure μ' =
      Measure.sum (fun b => (μ' b : ENNReal) • Measure.dirac b) := by
    ext s hs
    rw [PMF.toMeasure_apply μ' hs, Measure.sum_apply _ hs]
    congr 1; ext b
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' b hs, Set.indicator]
    split_ifs <;> simp
  -- 🤖: lintegral against PMF.toMeasure
  have pmf_lint_A : ∀ (g : A → ENNReal),
      ∫⁻ a, g a ∂(PMF.toMeasure μ) = ∑' a, μ a * g a := by
    intro g; rw [pmf_sum_A, MeasureTheory.lintegral_sum_measure]
    congr 1; ext a; rw [MeasureTheory.lintegral_smul_measure]; congr 1
    exact MeasureTheory.lintegral_dirac a g
  have pmf_lint_B : ∀ (g : B → ENNReal),
      ∫⁻ b, g b ∂(PMF.toMeasure μ') = ∑' b, μ' b * g b := by
    intro g; rw [pmf_sum_B, MeasureTheory.lintegral_sum_measure]
    congr 1; ext b; rw [MeasureTheory.lintegral_smul_measure]; congr 1
    exact MeasureTheory.lintegral_dirac b g
  -- 🤖: Main proof
  ext s hs
  have haemA : AEMeasurable k (PMF.toMeasure μ) :=
    ⟨k, fun _ _ => MeasurableSpace.measurableSet_top, MeasureTheory.ae_eq_refl k⟩
  have haemB : AEMeasurable (k ∘ f) (PMF.toMeasure μ') :=
    ⟨k ∘ f, fun _ _ => MeasurableSpace.measurableSet_top, MeasureTheory.ae_eq_refl _⟩
  rw [Measure.bind_apply hs haemA, Measure.bind_apply hs haemB]
  rw [pmf_lint_A, pmf_lint_B]
  simp_rw [Function.comp_apply]
  exact PMF_tsum_comp_of_bijOn (fun a => (k a) s) hbij hprob

-- #### C-TRANSF: Spec & Proof

theorem C_Transf {A B : Type*}
  {μ : PMF A} {μ' : PMF B}
  {f : B → A}
  {K : A → bProp I Var Val} :
  Set.BijOn f (μ' · ≠ 0) (μ · ≠ 0) →
  (∀ b : B, μ' b ≠ 0 → μ' b = μ (f b)) →
    𝒞⟨μ⟩ a; K a ⊢ 𝒞⟨μ'⟩ b; K (f b)
:= by
  intro hbij hprob
  unfold jointConditioning
  show entail _ _
  intro r _ hP
  obtain ⟨_, ⟨m₀, rfl⟩, h₁⟩ := hP
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨h_own, h_rest⟩ := h₂
  obtain ⟨h_bind_all, h_carrier_all⟩ := h_rest
  have h_bind : ∀ i : I, m₀.μ i = κ.kernel i ∘ₘ (@PMF.toMeasure A ⊤ μ) := by
    intro i
    exact h_bind_all _ ⟨i, rfl⟩
  let κ' := κ.comp f
  refine ⟨_, ⟨m₀, rfl⟩, _, ⟨κ', rfl⟩, ?_⟩
  refine And.intro h_own (And.intro ?_ ?_)
  · intro p ⟨i, hi⟩
    subst hi
    change m₀.μ i = (κ.comp f).kernel i ∘ₘ (@PMF.toMeasure B ⊤ μ')
    rw [CompatibleKernel.comp, h_bind i]
    exact PMF_bind_comp_of_bijOn (κ.kernel i) hbij hprob
  · intro p ⟨v', hv'⟩
    subst hv'
    have hfv : μ (f v') ≠ 0 := hbij.mapsTo v'.property
    exact h_carrier_all _ ⟨⟨f v', hfv⟩, rfl⟩

-- ### SURE-STR-CONVEX

/- 🤖: The statement of SURE-STR-CONVEX below could not be proved in this model without a
side-condition on `K`; the repaired rule, which asks `K` to be permission-absorbing at the
index of the sure assertion, is `Sure_Str_Convex_of_pabs`, stated after the SURE-CONVEX
section (it reuses the SURE-CONVEX helper `bind_event_null`).  The following argument
is made formal by the counterexample `not_Sure_Str_Convex` proved just below, so the rule as
stated is false in this model.

The hypothesis provides, for *each* `v` in the support of `μ`, a splitting of the conditioned
resource into a part satisfying `K v` and a part satisfying the sure assertion, whereas the
conclusion needs a *single* splitting, uniform in `v`.  As in SURE-AND-STAR, the sure
assertion can only be satisfied by a resource carrying a strictly positive permission on the
variables its σ-algebra depends on, so the uniform split has to leave a fixed amount of
permission to the sure assertion.  If the permission that `K v` claims tends to the full
permission as `v` ranges over an infinite support (say `K v` claims `1 - 1/(v+2)` of some
variable the σ-algebra depends on), every individual `v` still leaves the sure assertion a
positive permission, but no positive amount is left by all of them simultaneously.

theorem Sure_Str_Convex {A : Type*} {μ : PMF A}
  {K : A → bProp I Var Val} {i : I} {E : (Var → Val) → Prop} :
    𝒞⟨μ⟩ v; (K v ∗ ⌈E⟨i⟩⌉) ⊢ ⌈E⟨i⟩⌉ ∗ 𝒞⟨μ⟩ v; K (v) := by
      sorry -- TODO: Rule SURE-STR-CONVEX proof
-/

section SureStrConvexCounterexample

/-! 🤖: ### A counterexample to SURE-STR-CONVEX

The counterexample reuses the resource `cexM` of the SURE-AND-STAR counterexample: a single
index, two Boolean variables, and the σ-algebra generated by the event "the state is constant
`true`", which depends on both variables, while the event `cexE` of the sure assertion only
depends on the variable `true`.

The conditioning distribution is a geometric distribution on `ℕ`, so its support is all of `ℕ`,
and the `n`-th conditioned assertion `cexK n` claims the permission `(n+1)/(n+2)` on the
variable `false`.  Each individual fibre splits: `cexK n` takes `(n+1)/(n+2)` of that variable
while the sure assertion keeps the remaining `1/(n+2) > 0`.  A splitting of the *conclusion*,
however, has to be uniform in `n`, because a joint conditioning owns one fixed permission and
only its measure varies along the fibres; such a permission would have to dominate every
`(n+1)/(n+2)`, hence be the full permission, leaving the sure assertion with none — which
`cex_sure_needs_perm` rules out. -/

/-- 🤖: A geometric distribution on `ℕ`; the point is that its support is all of `ℕ`. -/
private noncomputable def cexPMF : PMF ℕ :=
  ⟨fun n => (1 / 2 : ENNReal) ^ (n + 1), by
    have h : ∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 1) = 1 := by
      rw [show (fun n : ℕ => (1 / 2 : ENNReal) ^ (n + 1))
            = fun n : ℕ => (1 / 2 : ENNReal) * (1 / 2 : ENNReal) ^ n from
          funext fun n => by rw [pow_succ]; ring]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      norm_num
      exact ENNReal.inv_mul_cancel two_ne_zero (by simp)
    have hs : HasSum (fun n : ℕ => (1 / 2 : ENNReal) ^ (n + 1))
        (∑' n : ℕ, (1 / 2 : ENNReal) ^ (n + 1)) := ENNReal.summable.hasSum
    rwa [h] at hs⟩

private lemma cexPMF_support (n : ℕ) : n ∈ cexPMF.support := by
  have h : cexPMF n = (1 / 2 : ENNReal) ^ (n + 1) := rfl
  rw [PMF.mem_support_iff, h]
  simp

/-- 🤖: The permission claimed by the `n`-th conditioned assertion. -/
private def cexQ (n : ℕ) : ℚ≥0 := ((n : ℚ≥0) + 1) / ((n : ℚ≥0) + 2)

private lemma cexQ_add (n : ℕ) : cexQ n + 1 / ((n : ℚ≥0) + 2) = 1 := by
  rw [cexQ, ← add_div, show (n : ℚ≥0) + 1 + 1 = (n : ℚ≥0) + 2 by ring,
    div_self (by positivity)]

private lemma cexQ_cast (n : ℕ) : ((cexQ n : ℚ≥0) : ℚ) = ((n : ℚ) + 1) / ((n : ℚ) + 2) := by
  simp [cexQ]

/-- 🤖: The permissions `cexQ n` have supremum `1`, which is therefore the only permission
dominating all of them. -/
private lemma one_le_of_cexQ_le {p : ℚ≥0} (h : ∀ n, cexQ n ≤ p) : 1 ≤ p := by
  by_contra hcon
  have hlt : p < 1 := lt_of_not_ge hcon
  have hp : (p : ℚ) < 1 := by exact_mod_cast hlt
  have hpos : (0 : ℚ) < 1 - p := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (p : ℚ)))
  have hn2 : (0 : ℚ) < (n : ℚ) + 2 := by positivity
  have hn' : (1 : ℚ) / ((n : ℚ) + 2) < 1 - p := by
    rw [div_lt_iff₀ hn2]
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  have hle : ((n : ℚ) + 1) / ((n : ℚ) + 2) ≤ (p : ℚ) := by
    have h' : ((cexQ n : ℚ≥0) : ℚ) ≤ (p : ℚ) := by exact_mod_cast h n
    rwa [cexQ_cast] at h'
  rw [div_le_iff₀ hn2] at hle
  rw [div_lt_iff₀ hn2] at hn'
  nlinarith

/-- 🤖: The `n`-th conditioned assertion: it claims the permission `cexQ n` on the variable
`false`. -/
private def cexK (n : ℕ) : bProp Unit Bool Bool := {
  carrier := {r | cexQ n ≤ (r ()).1.2 false}
  upper' := fun _ _ hxy hx => le_trans hx ((hxy ()).2 false)
}

/-- 🤖: The trivial probability space is compatible with every permission. -/
private lemma cex_unit_compat (p : Permission Bool) :
    PSp.compatiblePerm (some PSpace.unit : PSp CexSt) p := by
  intro u hu s hs x _ v
  rcases MeasurableSpace.measurableSet_bot_iff.mp hu with rfl | rfl
  · exact absurd hs (Set.notMem_empty s)
  · exact Set.mem_univ _

/-- 🤖: A strictly positive permission is compatible with any probability space. -/
private lemma cex_pos_compat {p : Permission Bool} (hp : ∀ x, p x ≠ 0) :
    PSp.compatiblePerm (some cexPSpace) p := by
  intro u _ s _ x hx v
  exact absurd hx (hp x)

private def cexPermK (n : ℕ) : Permission Bool := fun x => if x then 0 else cexQ n

private def cexPermS (n : ℕ) : Permission Bool := fun x => if x then 1 else 1 / ((n : ℚ≥0) + 2)

private lemma cexPermS_pos (n : ℕ) : ∀ x, cexPermS n x ≠ 0 := by
  intro x
  cases x
  · show (1 : ℚ≥0) / ((n : ℚ≥0) + 2) ≠ 0
    positivity
  · exact one_ne_zero

private lemma cexPermS_le_one (n : ℕ) : ∀ x, cexPermS n x ≤ 1 := by
  intro x
  cases x
  · show (1 : ℚ≥0) / ((n : ℚ≥0) + 2) ≤ 1
    rw [div_le_one (by positivity)]
    calc (1 : ℚ≥0) ≤ 2 := by norm_num
      _ ≤ (n : ℚ≥0) + 2 := le_add_self
  · exact le_refl 1

/-- 🤖: The part of a fibre claimed by `cexK n`: no information, permission `cexQ n` on the
variable `false`. -/
private def cexKres (n : ℕ) : IndexedPSpPm Unit Bool Bool :=
  fun _ => ⟨⟨some PSpace.unit, cexPermK n⟩, cex_unit_compat _⟩

/-- 🤖: The part of a fibre left to the sure assertion: all the information, and the remaining
permission `1/(n+2)` on the variable `false`. -/
private noncomputable def cexSres (n : ℕ) : IndexedPSpPm Unit Bool Bool :=
  fun _ => ⟨⟨some cexPSpace, cexPermS n⟩, cex_pos_compat (cexPermS_pos n)⟩

private lemma cex_split (n : ℕ) : cexKres n * cexSres n = cexM := by
  funext i
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show PSp.mul (some PSpace.unit) (some cexPSpace) = some cexPSpace
    exact PSp.mul_idem
  · funext x
    show cexPermK n x + cexPermS n x = (1 : ℚ≥0)
    cases x
    · show cexQ n + 1 / ((n : ℚ≥0) + 2) = 1
      exact cexQ_add n
    · show (0 : ℚ≥0) + 1 = 1
      exact zero_add 1

/-- 🤖: Generalisation of `cex_sure`: the sure assertion holds of the resource carrying the
full information of `cexPSpace` and any strictly positive permission. -/
private lemma cex_sure_of_perm {p : Permission Bool} (hp : ∀ x, p x ≠ 0) (hp1 : ∀ x, p x ≤ 1) :
    ⌈cexE⟨()⟩⌉ (fun _ => ⟨⟨some cexPSpace, p⟩, cex_pos_compat hp⟩ : IndexedPSpPm Unit Bool Bool) := by
  set b : IndexedPSpPm Unit Bool Bool := fun _ => ⟨⟨some cexPSpace, p⟩, cex_pos_compat hp⟩ with hb
  have hv : valid b := fun _ => ⟨Option.some_ne_none _, hp1⟩
  refine almostSurely_intro ⟨b, hv⟩ ?_
  rw [ValidIndexedPSpPm.PSpace_of_some ⟨b, hv⟩ () rfl, MeasureTheory.ae_iff]
  show cexMeasure {s | ¬ cexE s} = 0
  refine MeasureTheory.measure_mono_null (fun s hs => ?_) cexD_null
  have hsf : s true = false := by
    have h' : ¬ (s true = true) := hs
    revert h'; cases s true <;> simp
  show cexF s ∈ ({false} : Set Bool)
  simp [cexF, hsf]

private lemma cex_fibre (n : ℕ) : (iprop(cexK n ∗ ⌈cexE⟨()⟩⌉) : bProp Unit Bool Bool) cexM :=
  ⟨cexKres n, cexSres n, le_of_eq (cex_split n), le_refl (cexQ n),
    cex_sure_of_perm (cexPermS_pos n) (cexPermS_le_one n)⟩

private noncomputable def cexVM : ValidIndexedPSpPm Unit Bool Bool := ⟨cexM, cexM_valid⟩

/-- 🤖: The constant kernel: every fibre of the conditioning is the resource itself. -/
private noncomputable def cexKer : CompatibleKernel ℕ cexVM where
  kernel := fun i _ => cexVM.μ i
  isProb := fun i _ => mu_isProb cexVM i
  isComp := fun i _ => compat_of_ms cexVM i _ (mu_isProb cexVM i)

private lemma cex_conditioning :
    jointConditioning cexPMF (fun v => iprop(cexK v ∗ ⌈cexE⟨()⟩⌉)) cexM := by
  refine jointConditioning_intro cexVM cexKer (le_refl _) (fun i => ?_) (fun v => ?_)
  · show cexVM.μ i = Measure.bind (mα := ⊤) (mβ := cexVM.ms i) cexPMF.toMeasure
      (fun _ => cexVM.μ i)
    rw [Measure.bind_const]
    simp
  · have hpoint : cexKer.point v = cexM := val_eq_point cexVM
    rw [hpoint]
    exact cex_fibre v

/-- 🤖: SURE-STR-CONVEX is not provable as originally stated: the fibres of a joint conditioning
share one permission, so a sure assertion cannot be extracted from a conditioning whose
conditioned assertions claim permissions with supremum `1`. -/
theorem not_Sure_Str_Convex :
    ¬ ∀ (J W U : Type) [DecidableEq W] [Inhabited U] [Finite W] [Countable U]
        (i : J) (A : Type) (μ : PMF A) (K : A → bProp J W U) (E : (W → U) → Prop),
        (𝒞⟨μ⟩ v; (K v ∗ ⌈E⟨i⟩⌉) ⊢ ⌈E⟨i⟩⌉ ∗ 𝒞⟨μ⟩ v; K v) := by
  intro h
  obtain ⟨b₁, b₂, hle, hsure, hcond⟩ :=
    h Unit Bool Bool () ℕ cexPMF cexK cexE cexM cexM_valid cex_conditioning
  obtain ⟨m, κ, hown, -, hK⟩ := jointConditioning_elim hcond
  have hmperm : ∀ n : ℕ, cexQ n ≤ (m.val ()).1.2 false := fun n => hK ⟨n, cexPMF_support n⟩
  have h2' : (1 : ℚ≥0) ≤ (b₂ ()).1.2 false :=
    le_trans (one_le_of_cexQ_le hmperm) ((hown ()).2 false)
  have hsum : (b₁ ()).1.2 false + (b₂ ()).1.2 false ≤ 1 := (hle ()).2 false
  have hperm : (b₁ ()).1.2 false = 0 := by
    have hle' : (b₁ ()).1.2 false + (b₂ ()).1.2 false ≤ 0 + (b₂ ()).1.2 false := by
      simpa using le_trans hsum h2'
    simpa using (add_le_add_iff_right _).mp hle'
  have hv1 : valid b₁ := valid_mul (valid_mono hle cexM_valid)
  exact cex_sure_needs_perm hv1
    (le_trans (IndexedPSpPm.le_of_mul_left Unit Bool Bool ()) (hle ())) hperm hsure

end SureStrConvexCounterexample

-- ### C-FOR-ALL

-- TODO: Rule C-FOR-ALL (spec not yet reviewed)
theorem C_For_All {A X : Type*} {μ : PMF A} {Q : (A × X) → bProp I Var Val} :
  𝒞⟨μ⟩ v; (∀ (x : X), Q (v, x)) ⊢ ∀ (x : X), 𝒞⟨μ⟩ v; Q (v, x) := by
    refine' fun m hv h => _;
    obtain ⟨ _, ⟨ m0, rfl ⟩, h1 ⟩ := h;
    obtain ⟨ _, ⟨ κ, rfl ⟩, h2 ⟩ := h1;
    obtain ⟨ h3, h4, h5 ⟩ := h2;
    intro x;
    rintro ⟨ a, rfl ⟩;
    refine' ⟨ _, ⟨ m0, rfl ⟩, _, ⟨ κ, rfl ⟩, h3, _, _ ⟩;
    · exact h4;
    · intro v;
      rintro ⟨ v, rfl ⟩;
      obtain ⟨ v, hv ⟩ := v;
      exact h5 _ ⟨ ⟨ v, hv ⟩, rfl ⟩ (Q (v, a)) ⟨ a, rfl ⟩

/- TODO: Confirm if the second `∀` should be a `iprop(∀ ...)` as it is now, or a regular `∀`.
         In the paper it is a bold ∀ (in the Latex it's `\A` rather than `\forall`).
         So I (Dan) think it should be `iprop(∀ ...)`.
         But just double-checking, since in the original formalisation (below) it was a regular `∀`.
-/

-- theorem C_forall {γ : Type*} {Q : β × γ → HyperAssertion I α V} :
--     𝑪_ μ (fun v => «forall» (fun x => Q (v, x))) ⊢ ∀ x, 𝑪_ μ (fun v => Q (v, x)) := by
--   sorry

-- ### C-PURE

theorem C_Pure {A : Type*} {X : Set A} {μ : PMF A} {K : A → bProp I Var Val} :
  ⌜ ∑' x : X, μ x = 1 ⌝ ∗ 𝒞⟨μ⟩ v; K v ⊣⊢ 𝒞⟨μ⟩ v; (⌜ v ∈ X ⌝ ∗ K v) := by
  constructor
  · intro r _ hsep
    obtain ⟨b₁, b₂, hle, hpure, hcond⟩ := hsep
    rw [pmf_tsum_subtype_eq_one_iff] at hpure
    obtain ⟨_, ⟨m, rfl⟩, h₂⟩ := hcond
    obtain ⟨_, ⟨κ, rfl⟩, h₃⟩ := h₂
    obtain ⟨h_own, h_bind, h_carrier⟩ := h₃
    refine ⟨_, ⟨m, rfl⟩, _, ⟨κ, rfl⟩, ?_, ?_, ?_⟩
    · show m.val ≤ r
      exact le_trans h_own (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle)
    · intro p hp; obtain ⟨i, rfl⟩ := hp; exact h_bind _ ⟨i, rfl⟩
    · intro p hp; obtain ⟨v, rfl⟩ := hp
      exact ⟨1, _, (one_mul _).le, hpure v v.2, h_carrier _ ⟨v, rfl⟩⟩
  · intro r hr hcond
    obtain ⟨_, ⟨m, rfl⟩, h₂⟩ := hcond
    obtain ⟨_, ⟨κ, rfl⟩, h₃⟩ := h₂
    obtain ⟨h_own, h_bind, h_carrier⟩ := h₃
    have hsupp : ∀ v, v ∈ μ.support → v ∈ X := by
      intro v hv
      obtain ⟨c₁, c₂, hcle, hc1, hc2⟩ := h_carrier _ ⟨⟨v, hv⟩, rfl⟩
      exact hc1
    refine ⟨1, r, (one_mul r).le, ?_, ?_⟩
    · show ∑' x : X, μ x = 1
      rw [pmf_tsum_subtype_eq_one_iff]; exact hsupp
    · refine ⟨_, ⟨m, rfl⟩, _, ⟨κ, rfl⟩, h_own, ?_, ?_⟩
      · intro p hp; obtain ⟨i, rfl⟩ := hp; exact h_bind _ ⟨i, rfl⟩
      intro p hp; obtain ⟨v, rfl⟩ := hp
      obtain ⟨c₁, c₂, hcle, hc1, hc2⟩ := h_carrier _ ⟨v, rfl⟩
      exact (K v).upper' (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hcle) hc2

-- # The primitive WP rules of Bluebell (see Fig. 10)

-- ## Structural WP rules

-- ### WP-CONS

theorem WP_Cons
  (t : I → Option (PSpPm Var Val → PSpPm Var Val))
  (Q Q' : bProp I Var Val) (hQ : Q ⊢ Q')
  : wp t Q ⊢ wp t Q' := by
  intro m _ hm μ₀ c hvμ₀ hmul
  obtain ⟨b, hbc, hvb, hQb⟩ := hm μ₀ c hvμ₀ hmul
  exact ⟨b, hbc, hvb, hQ b hvb hQb⟩

-- ### WP-FRAME

theorem WP_Frame
  (t : I → Option (PSpPm Var Val → PSpPm Var Val))
  (ht : ∀ μ, ✓ μ → ✓ (⟦t⟧ μ))
  (P Q : bProp I Var Val)
  : P ∗ wp t Q ⊢ wp t iprop(P ∗ Q) := by
  intro m _ hPwpQ μ₀ c' hvμ₀ hmc'
  obtain ⟨a₁, a₂, hle, hPa₁, hwpQ⟩ := hPwpQ
  have ha₂_le : a₂ * (a₁ * c') ≤ μ₀ :=
    calc a₂ * (a₁ * c')
        = (a₂ * a₁) * c' := (mul_assoc _ _ _).symm
      _ = (a₁ * a₂) * c' := by rw [mul_comm a₂ a₁]
      _ ≤ m * c' := mul_left_mono hle
      _ ≤ μ₀ := hmc'
  obtain ⟨b₀, hb₀c, hvb₀, hQb₀⟩ := hwpQ μ₀ (a₁ * c') hvμ₀ ha₂_le
  have hb_c' : (a₁ * b₀) * c' ≤ ⟦t⟧ μ₀ :=
    calc (a₁ * b₀) * c'
        = (b₀ * a₁) * c' := by rw [mul_comm a₁ b₀]
      _ = b₀ * (a₁ * c') := mul_assoc _ _ _
      _ ≤ ⟦t⟧ μ₀ := hb₀c
  have hvab : ✓ (a₁ * b₀) := valid_mul (valid_mono hb_c' (ht μ₀ hvμ₀))
  exact ⟨a₁ * b₀, hb_c', hvab, a₁, b₀, le_refl _, hPa₁, hQb₀⟩

-- ### WP-NEST

/- 🤖: Only the left-to-right direction of WP-NEST is proved here; the original bi-entailment
is kept below, commented out, and the proved direction is `WP_Nest` (which also asks that
`t₁` preserve validity, exactly as `WP_Frame` does).

For the converse direction one has to produce, out of a resource satisfying
`wp (t₁ · t₂) Q`, an *intermediate* resource satisfying `wp t₂ Q`; the natural candidate is
the image of the resource under `⟦t₁⟧`, but `wp t₂ Q` quantifies over *all* valid states
extending it, while the hypothesis only provides information about the states in the image of
`⟦t₁⟧`.  Since a hyper-term is an arbitrary state transformation here, nothing relates the two.

open Classical in
theorem WP_Nest
  {t₁ t₂ : I → Option (PSpPm Var Val → PSpPm Var Val)}
  {Q : bProp I Var Val}
  (h_no_overlap : (dom t₁) ∩ (dom t₂) = ∅) :
  -- The dot notation between hyper-terms t₁ and t₂, takes its definition from section 2.2 of the LHC (OOPSLA22) paper, https://doi.org/10.1145/3563298 (page 5).
  let t₁_dot_t₂ : I → Option (PSpPm Var Val → PSpPm Var Val) := (fun i : I =>
    if h_t₁ : (t₁ i).isSome
    then
      if h_t₂ : (t₂ i).isSome
      then
        (by
          exfalso -- This case is unreachable due to `h_no_overlap`. So we first replace the goal with `False`, then show the contradiction. This avoids having to use a "dummy" value here (such as `.none`).
          unfold dom hyperTermReferences at h_no_overlap
          have : i ∈ {x | (t₁ x).isSome = true} ∩ {x | (t₂ x).isSome = true} := by
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
            aesop
          aesop
        )
      else t₁ i
    else
      t₂ i
  )
  wp t₁ (wp t₂ Q) ⊣⊢ wp (t₁_dot_t₂) Q := by
    sorry -- TODO: Rule WP-NEST proof (spec not yet reviewed)
-/

open Classical in
/-- 🤖: WP-NEST (the provable direction): with disjoint domains, the semantics of the
composed hyper-term `t₁ · t₂` is `⟦t₂⟧ ∘ ⟦t₁⟧`, so a nested weakest precondition entails the
weakest precondition of the composition. -/
theorem WP_Nest
  {t₁ t₂ : I → Option (PSpPm Var Val → PSpPm Var Val)}
  {Q : bProp I Var Val}
  (h_no_overlap : (dom t₁) ∩ (dom t₂) = ∅)
  (ht₁ : ∀ μ, ✓ μ → ✓ (⟦t₁⟧ μ)) :
  -- The dot notation between hyper-terms t₁ and t₂, takes its definition from section 2.2 of the LHC (OOPSLA22) paper, https://doi.org/10.1145/3563298 (page 5).
  let t₁_dot_t₂ : I → Option (PSpPm Var Val → PSpPm Var Val) := (fun i : I =>
    if h_t₁ : (t₁ i).isSome
    then
      if h_t₂ : (t₂ i).isSome
      then
        (by
          exfalso -- This case is unreachable due to `h_no_overlap`. So we first replace the goal with `False`, then show the contradiction. This avoids having to use a "dummy" value here (such as `.none`).
          unfold dom hyperTermReferences at h_no_overlap
          have : i ∈ {x | (t₁ x).isSome = true} ∩ {x | (t₂ x).isSome = true} := by
            simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
            aesop
          aesop
        )
      else t₁ i
    else
      t₂ i
  )
  wp t₁ (wp t₂ Q) ⊢ wp (t₁_dot_t₂) Q := by -- TODO: Review AI-changed spec (removed backward direction)
  intro t₁_dot_t₂
  have hsem : ∀ μ : IndexedPSpPm I Var Val, (⟦t₁_dot_t₂⟧ μ) = (⟦t₂⟧ (⟦t₁⟧ μ)) := by
    intro μ
    funext i
    show (match t₁_dot_t₂ i with | some f => f (μ i) | none => μ i)
        = (match t₂ i with | some f => f ((⟦t₁⟧ μ) i) | none => (⟦t₁⟧ μ) i)
    by_cases h₁ : (t₁ i).isSome
    · have ht2 : t₂ i = none := by
        cases hti : t₂ i with
        | none => rfl
        | some x =>
          have hmem : i ∈ (dom t₁) ∩ (dom t₂) :=
            ⟨h₁, by simp [dom, hyperTermReferences, hti]⟩
          rw [h_no_overlap] at hmem
          exact hmem.elim
      have hdot : t₁_dot_t₂ i = t₁ i := by simp [t₁_dot_t₂, h₁, ht2]
      rw [hdot, ht2]
      rfl
    · have ht1 : t₁ i = none := Option.not_isSome_iff_eq_none.mp h₁
      have hdot : t₁_dot_t₂ i = t₂ i := by simp [t₁_dot_t₂, h₁]
      have hμ : (⟦t₁⟧ μ) i = μ i := by simp [hyperTermSemantics, ht1]
      rw [hdot, hμ]
  intro m _ hm μ₀ c hvμ₀ hmul
  obtain ⟨b, hbc, hvb, hwp₂⟩ := hm μ₀ c hvμ₀ hmul
  obtain ⟨b', hb'c, hvb', hQ⟩ := hwp₂ (⟦t₁⟧ μ₀) c (ht₁ μ₀ hvμ₀) hbc
  exact ⟨b', by rw [hsem]; exact hb'c, hvb', hQ⟩

-- ### WP-CONJ

/- 🤖: The original statement of WP-CONJ is kept below, commented out.  Two changes were
needed to make it provable in this model; the repaired rule is `WP_Conj`.

* The two postconditions have to be supported on *disjoint* sets of indices.  The witness for
  the conclusion is built by gluing a witness of `Q₁` and a witness of `Q₂` index by index,
  and on an index that both postconditions depend on there is no reason for the two witnesses
  to agree (they are produced independently by the two weakest preconditions).
* `idx Q` is defined as the intersection of all supporting index sets of `Q`, and nothing in
  this model guarantees that this intersection is itself a supporting set (irrelevance is not
  known to be closed under intersections).  The repaired rule therefore takes the supporting
  sets `J₁`, `J₂` as parameters, together with the irrelevance hypotheses they satisfy; for a
  `Q` whose `idx Q` *is* supporting, `J := idx Q` recovers the original side conditions.

open Classical in
theorem WP_Conj
    (t₁ t₂ : I → Option (PSpPm Var Val → PSpPm Var Val))
    {Q₁ Q₂ : bProp I Var Val}
    (h_ts_agree : ∀ i : I, i ∈ dom t₁ ∩ dom t₂ → t₁ i = t₂ i)
     :
    -- The plus notation between hyper-terms t₁ and t₂, takes its definition from section 2.2 of the LHC (OOPSLA22) paper, https://doi.org/10.1145/3563298 (page 5).
    let t₁_plus_t₂ : I → Option (PSpPm Var Val → PSpPm Var Val) := (fun i : I =>
      match h_t₁ : t₁ i with
      | .some t₁_i =>
        match h_t₂ : t₂ i with
        | .some t₂_i =>
          if h_eq : t₁_i = t₂_i
            then t₁_i
            else (
              by
                exfalso -- This case is unreachable due to `h_ts_agree`. So we first replace the goal with `False`, then show the contradiction. This avoids having to use a "dummy" value here (such as `.none`).
                unfold dom hyperTermReferences at *
                have := h_ts_agree i
                aesop
              )
        | .none => .some t₁_i
      |.none =>
        match t₂ i with
        | .some t₂_i => .some t₂_i
        | .none => .none)
    (idx Q₁) ∩ dom t₂ ⊆ dom t₁ →
    (idx Q₂) ∩ dom t₁ ⊆ dom t₂ →
    wp t₁ Q₁ ∧ wp t₂ Q₂ ⊢ wp t₁_plus_t₂ iprop(Q₁ ∧ Q₂) := by
    sorry -- TODO: Rule WP-CONJ proof
-/

open Classical in
/-- 🤖: WP-CONJ, repaired: `J₁` and `J₂` are disjoint supporting sets of indices for `Q₁` and
`Q₂` (see the comment above). -/
theorem WP_Conj
    (t₁ t₂ : I → Option (PSpPm Var Val → PSpPm Var Val))
    {Q₁ Q₂ : bProp I Var Val}
    (h_ts_agree : ∀ i : I, i ∈ dom t₁ ∩ dom t₂ → t₁ i = t₂ i)
    {J₁ J₂ : Set I}
    (hJ₁ : irrelevant J₁ᶜ Q₁) (hJ₂ : irrelevant J₂ᶜ Q₂)
    (hJ_disjoint : J₁ ∩ J₂ = ∅) :
    -- The plus notation between hyper-terms t₁ and t₂, takes its definition from section 2.2 of the LHC (OOPSLA22) paper, https://doi.org/10.1145/3563298 (page 5).
    let t₁_plus_t₂ : I → Option (PSpPm Var Val → PSpPm Var Val) := (fun i : I =>
      match h_t₁ : t₁ i with
      | .some t₁_i =>
        match h_t₂ : t₂ i with
        | .some t₂_i =>
          if h_eq : t₁_i = t₂_i
            then t₁_i
            else (
              by
                exfalso -- This case is unreachable due to `h_ts_agree`. So we first replace the goal with `False`, then show the contradiction. This avoids having to use a "dummy" value here (such as `.none`).
                unfold dom hyperTermReferences at *
                have := h_ts_agree i
                aesop
              )
        | .none => .some t₁_i
      |.none =>
        match t₂ i with
        | .some t₂_i => .some t₂_i
        | .none => .none)
    J₁ ∩ dom t₂ ⊆ dom t₁ →
    J₂ ∩ dom t₁ ⊆ dom t₂ →
    wp t₁ Q₁ ∧ wp t₂ Q₂ ⊢ wp t₁_plus_t₂ iprop(Q₁ ∧ Q₂) := by -- TODO: Review AI-changed spec
  intro tp hJ₁dom hJ₂dom
  classical
  -- 🤖: On every index the sum hyper-term runs `t₁` if it is defined there, and `t₂` otherwise.
  have hplus : ∀ j, tp j = if (t₁ j).isSome then t₁ j else t₂ j := by
    intro j
    show (match h_t₁ : t₁ j with
      | .some t₁_j =>
        match h_t₂ : t₂ j with
        | .some t₂_j => if h_eq : t₁_j = t₂_j then (t₁_j : Option _) else (by
            exfalso
            have hmem : j ∈ dom t₁ ∩ dom t₂ :=
              ⟨by simp [dom, hyperTermReferences, h_t₁],
                by simp [dom, hyperTermReferences, h_t₂]⟩
            have h := h_ts_agree j hmem
            rw [h_t₁, h_t₂] at h
            exact h_eq (Option.some.inj h))
        | .none => .some t₁_j
      | .none =>
        match t₂ j with
        | .some t₂_j => .some t₂_j
        | .none => .none) = _
    split
    case h_1 f h1 =>
      split
      case h_1 g h2 =>
        have hfg : f = g := by
          have hagree := h_ts_agree j
            ⟨by simp [dom, hyperTermReferences, h1], by simp [dom, hyperTermReferences, h2]⟩
          rw [h1, h2] at hagree
          exact Option.some.inj hagree
        rw [dif_pos hfg, h1]
        simp
      case h_2 h2 => rw [h1]; simp
    case h_2 h1 =>
      rw [h1]
      cases t₂ j <;> simp
  intro a _ hand μ₀ c hvμ₀ hac
  obtain ⟨hwp₁, hwp₂⟩ := hand
  obtain ⟨b₁, hb₁c, hvb₁, hQ₁⟩ := hwp₁ μ₀ c hvμ₀ hac
  obtain ⟨b₂, hb₂c, hvb₂, hQ₂⟩ := hwp₂ μ₀ c hvμ₀ hac
  set b : IndexedPSpPm I Var Val :=
    fun j => if j ∈ J₁ then b₁ j else if j ∈ J₂ then b₂ j else 1 with hbdef
  have hb : ∀ j, b j = if j ∈ J₁ then b₁ j else if j ∈ J₂ then b₂ j else 1 := fun _ => rfl
  have hsem : ∀ j, (⟦tp⟧ μ₀) j = if (t₁ j).isSome then (⟦t₁⟧ μ₀) j else (⟦t₂⟧ μ₀) j := by
    intro j
    show (match tp j with | some f => f (μ₀ j) | none => μ₀ j) = _
    rw [hplus j]
    by_cases h1 : (t₁ j).isSome
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]; rfl
  have hsem₁ : ∀ j, (t₁ j).isSome = false → (⟦t₁⟧ μ₀) j = μ₀ j := by
    intro j hj
    have hnone : t₁ j = none := Option.not_isSome_iff_eq_none.mp (by simp [hj])
    show (match t₁ j with | some f => f (μ₀ j) | none => μ₀ j) = _
    rw [hnone]
  have hsem₂ : ∀ j, (t₂ j).isSome = false → (⟦t₂⟧ μ₀) j = μ₀ j := by
    intro j hj
    have hnone : t₂ j = none := Option.not_isSome_iff_eq_none.mp (by simp [hj])
    show (match t₂ j with | some f => f (μ₀ j) | none => μ₀ j) = _
    rw [hnone]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 := hb₁c j
    have h2 := hb₂c j
    show b j * c j ≤ (⟦tp⟧ μ₀) j
    rw [hsem j, hb j]
    by_cases hj₁ : j ∈ J₁
    · rw [if_pos hj₁]
      by_cases ht₁ : (t₁ j).isSome
      · rw [if_pos ht₁]; exact h1
      · have ht₁' : (t₁ j).isSome = false := by simp [ht₁]
        have ht₂ : (t₂ j).isSome = false := by
          rcases hopt : t₂ j with _ | g
          · rfl
          · exact absurd (hJ₁dom ⟨hj₁, by simp [dom, hyperTermReferences, hopt]⟩) ht₁
        rw [if_neg ht₁, hsem₂ j ht₂, ← hsem₁ j ht₁']
        exact h1
    · rw [if_neg hj₁]
      by_cases hj₂ : j ∈ J₂
      · rw [if_pos hj₂]
        by_cases ht₁ : (t₁ j).isSome
        · have ht₂ : j ∈ dom t₂ := hJ₂dom ⟨hj₂, ht₁⟩
          have hagree := h_ts_agree j ⟨ht₁, ht₂⟩
          rw [if_pos ht₁]
          show b₂ j * c j ≤ (match t₁ j with | some f => f (μ₀ j) | none => μ₀ j)
          rw [hagree]
          exact h2
        · rw [if_neg ht₁]; exact h2
      · rw [if_neg hj₂, one_mul]
        by_cases ht₁ : (t₁ j).isSome
        · exact le_trans (PSpPm.le_of_mul_right Val Var) (by rw [if_pos ht₁]; exact h1)
        · exact le_trans (PSpPm.le_of_mul_right Val Var) (by rw [if_neg ht₁]; exact h2)
  · intro j
    rw [hb j]
    by_cases hj₁ : j ∈ J₁
    · rw [if_pos hj₁]; exact hvb₁ j
    · rw [if_neg hj₁]
      by_cases hj₂ : j ∈ J₂
      · rw [if_pos hj₂]; exact hvb₂ j
      · rw [if_neg hj₂]; exact valid_one
  · refine hJ₁ b ⟨b₁, hvb₁, fun j hj => ?_, hQ₁⟩
    rw [hb j, if_pos (not_not.mp hj)]
  · refine hJ₂ b ⟨b₂, hvb₂, fun j hj => ?_, hQ₂⟩
    have hj₂ : j ∈ J₂ := not_not.mp hj
    have hj₁ : j ∉ J₁ := by
      intro hj₁
      have : j ∈ J₁ ∩ J₂ := ⟨hj₁, hj₂⟩
      rw [hJ_disjoint] at this
      exact this.elim
    rw [hb j, if_neg hj₁, if_pos hj₂]

-- ### C-WP-SWAP

/- 🤖: This rule could not be proved for the arbitrary hyper-terms of the present shallow
embedding: the two obstructions below indicate that repairing it needs a decision about the
semantics of hyper-terms rather than only about the statement, so it is left open.

Two independent obstructions:

* A hyper-term is an arbitrary transformation of probability spaces, so nothing relates
  `⟦t⟧` applied to the mixture `∑ v, μ v • κ v` carried by the conditioning to the mixture of
  `⟦t⟧` applied to the individual kernels `κ v`.  The conclusion needs exactly that
  commutation: its conditioning witness has to be a kernel whose value at `v` describes the
  state after running `t` on the `v`-slice.  (For hyper-terms that act by pushing states
  forward along a measurable map the commutation does hold, so a repaired rule would have to
  restrict `t` to such a class.)
* Even for such `t`, the hypothesis only provides, for each `v` separately, the *existence* of
  a resource satisfying `Q v` after the transformation; assembling those resources into a
  single kernel requires a choice that is measurable in `v`, which the existential in the
  definition of `wp` does not provide.

-/

-- New variant of CP-WP-SWAP
theorem C_WP_Swap {A : Type*} [Countable A]
  {μ : PMF A}
  {t : I → Option (PSpPm Var Val → PSpPm Var Val)}
  {Q : A → bProp I Var Val} {i : I} {E : (Var → Val) → A}
  :
  𝒞⟨μ⟩ v; (⌈(fun s => E s = v)⟨i⟩⌉ ∗ wp t (Q v)) ⊢ wp t (𝒞⟨μ⟩ v; (⌈(fun s => E s = v)⟨i⟩⌉ ∗ Q v)) := by
    sorry -- TODO: Rule C-WP-SWAP proof (spec not yet reviewed)

-- ## Program WP rules

-- TODO: Shallow embedding

-- ### WP-SKIP

-- TODO: Rule WP-SKIP spec+proof

-- ### WP-SEQ

-- TODO: Rule WP-SEQ spec+proof

-- ### WP-ASSIGN

-- TODO: Rule WP-ASSIGN spec+proof

-- ### WP-SAMP

-- TODO: Rule WP-SAMP spec+proof

-- ### WP-IF-PRIM

-- TODO: Rule WP-IF-PRIM spec+proof

-- ### WP-BIND

-- TODO: Rule WP-BIND spec+proof

-- ### WP-LOOP-UNF

-- TODO: Rule WP-LOOP-UNF spec+proof

-- ### WP-LOOP

-- TODO: Rule WP-LOOP spec+proof

-- # Derived (non-WP) rules (see Fig. 11)

-- ## Ownership and distributions

-- ### SURE-DIRAC

omit [Finite Var] [Countable Val] in
theorem Sure_Dirac
  {A : Type*} [Countable A] [DecidableEq A] {E : (Var → Val) → A} {i : I} {v : A}
  : E⟨i⟩ ~ δ v ⊣⊢ ⌈(fun s ↦ E s = v)⟨i⟩⌉ := by
  constructor
  · intro m hv h
    obtain ⟨q, ⟨P, hqP⟩, hqm⟩ := h
    subst hqP
    obtain ⟨b₁, b₂, hle, hown, body⟩ := hqm
    refine ⟨_, ⟨P, rfl⟩, b₁, b₂, hle, hown, ?_⟩
    simp only [almostMeasurable, ValidIndexedPSpPm.PSp, ValidPSpPm.PSp] at body ⊢
    obtain ⟨ham, hμ⟩ := body
    obtain ⟨E', hE'_meas, hE'_ae⟩ := ham
    letI : MeasurableSpace A := ⊤
    letI : MeasurableSpace Prop := ⊤
    have hg : @Measurable A Prop ⊤ ⊤ (fun a => a = v) := fun _ _ => trivial
    have bridge_E : @Measure.map _ _ (P.ms i) ⊤ E (P.μ i)
        = @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ :=
      ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨P.val i, P.property i⟩ E
    rw [bridge_E] at hμ
    constructor
    · refine ⟨(fun a => a = v) ∘ E', hg.comp hE'_meas, ?_⟩
      exact hE'_ae.fun_comp (fun a => a = v)
    · have bridge_prop : @Measure.map _ _ (P.ms i) ⊤ (fun s => E s = v) (P.μ i)
          = @Measure.map _ _ (P.PSpace i).1.ms ⊤ (fun s => E s = v)
              (P.PSpace i).1.μ :=
        ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨P.val i, P.property i⟩ _
      rw [bridge_prop]
      apply @Measure.ext _ ⊤
      intro s hs
      have ham_E : AEMeasurable E (P.PSpace i).1.μ := ⟨E', hE'_meas, hE'_ae⟩
      have ham_p : AEMeasurable (fun x => E x = v) (P.PSpace i).1.μ := by
        refine ⟨(fun a => a = v) ∘ E', hg.comp hE'_meas, ?_⟩
        exact hE'_ae.fun_comp (fun a => a = v)
      rw [Measure.map_apply_of_aemeasurable (mβ := ⊤) ham_p hs]
      change (P.PSpace i).1.μ (E ⁻¹' ((fun a => a = v) ⁻¹' s)) = _
      rw [← Measure.map_apply_of_aemeasurable (mβ := ⊤) ham_E
            MeasurableSpace.measurableSet_top, hμ]
      change PMF.toDiscMeasure (δ v) _ = PMF.toDiscMeasure (δ True) _
      simp only [PMF.dirac, PMF.toDiscMeasure, Measure.toPMF_toMeasure,
        Measure.dirac_apply', MeasurableSpace.measurableSet_top]
      classical
      simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
  · intro m hv h
    obtain ⟨q, ⟨P, hqP⟩, hqm⟩ := h
    subst hqP
    obtain ⟨b₁, b₂, hle, hown, body⟩ := hqm
    refine ⟨_, ⟨P, rfl⟩, b₁, b₂, hle, hown, ?_⟩
    simp only [almostMeasurable, ValidIndexedPSpPm.PSp, ValidPSpPm.PSp] at body
    obtain ⟨ham, hμ⟩ := body
    letI : MeasurableSpace A := ⊤
    letI : MeasurableSpace Prop := ⊤
    have bridge_prop : @Measure.map _ _ (P.ms i) ⊤ (fun s => E s = v) (P.μ i)
        = @Measure.map _ _ (P.PSpace i).1.ms ⊤ (fun s => E s = v)
            (P.PSpace i).1.μ :=
      ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨P.val i, P.property i⟩ _
    rw [bridge_prop] at hμ
    simp only [ValidIndexedPSpPm.PSpace] at hμ
    have h_null : (P.PSpace i).1.μ {s | ¬ E s = v} = 0 := by
      have h1 := Measure.map_apply_of_aemeasurable ham (s := {False}) MeasurableSpace.measurableSet_top
      erw [hμ] at h1
      simp only [PMF.dirac, Measure.toPMF_toMeasure,
        MeasurableSpace.measurableSet_top, Measure.dirac_apply'] at h1
      have hTF : (True : Prop) ∉ ({False} : Set Prop) := by
        intro h; exact (Set.mem_singleton_iff.mp h).mp trivial
      rw [Set.indicator_of_notMem hTF] at h1
      rw [show (P.PSpace i).1.μ {s | ¬E s = v}
          = (P.PSpace i).1.μ ((fun x => E x = v) ⁻¹' {False}) from by
        congr 1; ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq,
          eq_iff_iff, iff_false]]
      exact h1.symm
    have hae : E =ᵐ[_] (fun _ => v) := h_null
    simp only [ValidIndexedPSpPm.PSpace] at hae
    have bridge_E : @Measure.map _ _ (P.ms i) ⊤ E (P.μ i)
        = @Measure.map _ _ (P.PSpace i).1.ms ⊤ E (P.PSpace i).1.μ :=
      ValidPSpPm.map_μ_eq_map_PSpace_μ ⟨P.val i, P.property i⟩ E
    constructor
    · exact ⟨fun _ => v, measurable_const, hae⟩
    · rw [bridge_E]; simp only [ValidIndexedPSpPm.PSpace]
      erw [Measure.map_congr (mβ := ⊤) hae]
      apply @Measure.ext _ ⊤
      intro s hs
      rw [Measure.map_apply_of_aemeasurable (mβ := ⊤) measurable_const.aemeasurable hs]
      classical
      by_cases hv_s : v ∈ s
      · rw [Set.preimage_const_of_mem hv_s]
        exact ((ValidPSpPm.PSpace ⟨P.val i, P.property i⟩).2.measure_univ).trans
          (by simp_all only [PSp.compatiblePerm, OrderedUnitalResourceAlgebra.instValidForall.eq_1, ValidPSpPm.PSpace,
            ValidPSpPm, ValidPSp.PSpace, ValidPSp, PMF.dirac, Measure.toPMF_toMeasure, ValidIndexedPSpPm.ms,
            ValidPSpPm.ms, ValidPSp.ms, ValidIndexedPSpPm.μ, ValidPSpPm.μ, ValidPSp.μ, ValidIndexedPSpPm.PSpace,
            MeasurableSpace.measurableSet_top, Measure.dirac_apply', Set.indicator_of_mem, Pi.one_apply])
      · rw [Set.preimage_const_of_notMem hv_s, MeasureTheory.measure_empty]
        simp only [PMF.dirac, Measure.toPMF_toMeasure, Measure.dirac_apply', MeasurableSpace.measurableSet_top]
        exact (Set.indicator_of_notMem hv_s _).symm

-- ### SURE-EQ-INJ

omit [Finite Var] [Countable Val] in
theorem Sure_Eq_Inj {A : Type*} {i : I} [DecidableEq A]
  {E : (Var → Val) → A}
  {v v' : A} :
  ⌈(fun s => E s = v)⟨i⟩⌉ ∗ ⌈(fun s => E s = v')⟨i⟩⌉
  ⊢ ⌜ v = v' ⌝ := by
    intro m hm; simp +decide [ * ] ;
    intro hsep
    obtain ⟨b₁, b₂, hle, h1, h2⟩ := hsep
    set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩
    set a1 : ∀ᵐ s ∂(M.PSpace i).1.μ, E s = v := by
      apply almostSurely_ae M;
      exact ( almostSurely _ i ).upper' ( le_trans ( IndexedPSpPm.le_of_mul_left I Val Var ) hle ) h1
    set a2 : ∀ᵐ s ∂(M.PSpace i).1.μ, E s = v' := by
      generalize_proofs at *;
      apply almostSurely_ae;
      exact ( almostSurely _ i ).upper' ( le_trans ( IndexedPSpPm.le_of_mul_right I Val Var ) hle ) h2;
    generalize_proofs at *;
    have hvv : ∀ᵐ s ∂(M.PSpace i).1.μ, v = v' := by
      filter_upwards [ a1, a2 ] with s hs1 hs2 using hs1.symm.trans hs2;
    haveI : IsProbabilityMeasure (M.PSpace i).1.μ := (M.PSpace i).2;
    exact hvv.exists.choose_spec

-- ### SURE-SUB

omit [Finite Var] [Countable Val] in
theorem Sure_Sub {A B: Type*} {i : I}
  {E₁ : (Var → Val) → A} {E₂ : (Var → Val) → B}
  {μ : PMF A}
  {f : A → B}
  :
  let prf : HasSum (fun b => ∑' (a : ↑(f ⁻¹' {b})), μ ↑a) 1 := (by exact pmf_pushforward_hasSum μ f)
  E₁⟨i⟩ ~ μ ∗ ⌈(fun s => E₂ s = f (E₁ s))⟨i⟩⌉
  ⊢ E₂⟨i⟩ ~ (⟨fun b ↦ ∑' a : f ⁻¹' {b}, μ a, prf⟩)
  := by
    intro prf
    show E₁⟨i⟩ ~ μ ∗ ⌈(fun s => E₂ s = f (E₁ s))⟨i⟩⌉
      ⊢ E₂⟨i⟩ ~ (⟨fun b ↦ ∑' a : f ⁻¹' {b}, μ a, pmf_pushforward_hasSum μ f⟩)
    letI : MeasurableSpace A := ⊤
    letI : MeasurableSpace B := ⊤
    intro m hm hsep
    obtain ⟨b₁, b₂, hle, hE₁, hsure⟩ := hsep
    set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩ with hM
    have hE₁m : (E₁⟨i⟩ ~ μ) m :=
      (hasDistribution E₁ i μ).upper'
        (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle) hE₁
    have hsurem : (⌈(fun s => E₂ s = f (E₁ s))⟨i⟩⌉) m :=
      (almostSurely (fun s => E₂ s = f (E₁ s)) i).upper'
        (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) hsure
    obtain ⟨hae₁P, hmap₁⟩ := hasDistribution_elim M hE₁m
    have hae₁ : @AEMeasurable _ _ ⊤ (M.ms i) E₁ (M.μ i) :=
      (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ M i).1 hae₁P
    have hae_eq' : E₂ =ᵐ[M.μ i] (fun s => f (E₁ s)) :=
      (ValidIndexedPSpPm.ae_PSpace_iff_μ M i).1 (almostSurely_ae M hsurem)
    apply hasDistribution_intro M
    · exact (measurable_from_top.comp_aemeasurable hae₁).congr hae_eq'.symm
    · have hmm : @Measure.map _ _ (M.ms i) ⊤ (fun s => f (E₁ s)) (M.μ i)
          = @Measure.map A B ⊤ ⊤ f (@Measure.map (Var → Val) A (M.ms i) ⊤ E₁ (M.μ i)) :=
        (AEMeasurable.map_map_of_aemeasurable measurable_from_top.aemeasurable hae₁).symm
      rw [pushforward_eq_map, ← PMF.toMeasure_map f μ measurable_from_top,
        Measure.map_congr hae_eq', hmm, hmap₁]

-- ### DIST-FUN

omit [Finite Var] [Countable Val] in
theorem Dist_Fun {i : I} {A B: Type*}
  {E : (Var → Val) → A}
  {μ : PMF A}
  {f : A → B}
  :
  let prf : HasSum (fun b => ∑' (a : ↑(f ⁻¹' {b})), μ ↑a) 1 := (by exact pmf_pushforward_hasSum μ f)
  E⟨i⟩ ~ μ ⊢ (fun s => (f ∘ E) s)⟨i⟩ ~ (⟨fun b ↦ ∑' a : f ⁻¹' {b}, μ a, prf⟩)
  := by
    intro prf
    show E⟨i⟩ ~ μ ⊢ (fun s => (f ∘ E) s)⟨i⟩ ~ (⟨fun b ↦ ∑' a : f ⁻¹' {b}, μ a, pmf_pushforward_hasSum μ f⟩)
    intro m hm h
    obtain ⟨q, ⟨P, rfl⟩, hpm⟩ := h
    obtain ⟨b₁, b₂, hle, hown, hbody⟩ := hpm
    obtain ⟨p, ⟨a, rfl⟩, hsome⟩ := hown
    obtain ⟨ham, hμ⟩ := hbody
    letI : MeasurableSpace A := ⊤
    letI : MeasurableSpace B := ⊤
    refine ⟨_, ⟨P, rfl⟩, b₁, b₂, hle, ⟨_, ⟨a, rfl⟩, hsome⟩, ?_, ?_⟩
    · exact Measurable.comp_aemeasurable measurable_from_top ham
    · rw [pushforward_eq_map, ← PMF.toMeasure_map f μ measurable_from_top, ← hμ,
        ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ P i (fun s => (f ∘ E) s),
        ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ P i E]
      exact (AEMeasurable.map_map_of_aemeasurable (g := f) (f := E)
        measurable_from_top.aemeasurable ham).symm

-- ### DIRAC-DUP

theorem Dirac_Dup
  {A : Type*} [Countable A]
  {E : (Var → Val) → A} (i : I) (v : A)
  :   E⟨i⟩ ~ δ v
    ⊢ E⟨i⟩ ~ δ v ∗ E⟨i⟩ ~ δ v := by
  classical
  intro m hv h
  -- 🤖: Convert the dirac distribution to a sure assertion.
  have h1 : (⌈(fun s => E s = v)⟨i⟩⌉) m := Sure_Dirac.mp m hv h
  -- 🤖: Duplicate the sure assertion via `Sure_Merge` (backward), using that the
  --     self-conjunction predicate `E s = v ∧ E s = v` is just `E s = v`.
  have hpred : (fun s => E s = v ∧ E s = v) = (fun s => E s = v) := by
    funext s; simp
  have h2 := (Sure_Merge (A := Unit) (E₁ := fun s => E s = v)
      (E₂ := fun s => E s = v) (i := i)).mpr m hv (by rw [hpred]; exact h1)
  obtain ⟨b₁, b₂, hle, hb₁, hb₂⟩ := h2
  have hvb₁ : valid b₁ :=
    valid_mono (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle) hv
  have hvb₂ : valid b₂ :=
    valid_mono (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) hv
  exact ⟨b₁, b₂, hle, Sure_Dirac.mpr b₁ hvb₁ hb₁, Sure_Dirac.mpr b₂ hvb₂ hb₂⟩


-- ### DIST-SUPP

theorem Dist_Supp {i : I} {A : Type*}
  {E : (Var → Val) → A}
  {μ : PMF A}
  :
  E⟨i⟩ ~ μ ⊢ E⟨i⟩ ~ μ ∗ ⌈(fun s => E s ∈ μ.support)⟨i⟩⌉ := by
    classical
    intro m hm h
    set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩ with hM
    obtain ⟨hae, hmap⟩ := hasDistribution_elim M h
    -- 🤖: Transport a.e.-measurability and the pushforward identity to the `PSpace` form.
    have haeP : @AEMeasurable _ _ ⊤ (M.PSpace i).1.ms E (M.PSpace i).1.μ := hae
    have hmapP : @Measure.map _ _ (M.PSpace i).1.ms ⊤ E (M.PSpace i).1.μ
        = @PMF.toMeasure A ⊤ μ := by
      rw [← ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ M i E]; exact hmap
    -- 🤖: The event that `E` lands outside the support of `μ` is null.
    have hnull : (M.PSpace i).1.μ {s | E s ∉ μ.support} = 0 := by
      have hpre : (M.PSpace i).1.μ (E ⁻¹' (μ.support)ᶜ) = 0 := by
        rw [← @Measure.map_apply_of_aemeasurable _ _ (M.PSpace i).1.ms ⊤ (M.PSpace i).1.μ E
          haeP _ MeasurableSpace.measurableSet_top, hmapP,
          @PMF.toMeasure_apply_eq_zero_iff A ⊤ μ _ MeasurableSpace.measurableSet_top]
        exact disjoint_compl_right
      exact hpre
    obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
      @MeasureTheory.exists_measurable_superset_of_null _ (M.PSpace i).1.ms (M.PSpace i).1.μ _
        hnull
    obtain ⟨B₁, B₂, hle, hB₁, hB₂⟩ := exists_null_split M i hNmeas hN0
    refine ⟨B₂.val, B₁.val, ?_, ?_, ?_⟩
    · rw [mul_comm]; exact hle
    · -- 🤖: `B₂` has exactly the same space at `i` as `M`, so it carries the distribution.
      refine hasDistribution_intro B₂ ?_ ?_
      · exact (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ B₂ i).1 (by rw [hB₂]; exact haeP)
      · rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ B₂ i E, hB₂]; exact hmapP
    · refine almostSurely_intro B₁ ?_
      filter_upwards [hB₁] with s hs
      by_contra hE
      exact hs (hNsub hE)

-- ### PROD-UNSPLIT

theorem Prod_Unsplit {A B : Type*} {i : I}
  {μ₁ : PMF A} {μ₂ : PMF B}
  {E₁ : (Var → Val) → A} {E₂ : (Var → Val) → B} :
  E₁⟨i⟩ ~ μ₁ ∗ E₂⟨i⟩ ~ μ₂
  ⊢ (fun s => (E₁ s, E₂ s))⟨i⟩ ~ (μ₁ ⊗ μ₂) := by
    intro r hr h
    obtain ⟨b₁, b₂, hle, h₁, h₂⟩ := h
    have hvw : valid (b₁ * b₂) := valid_mono hle hr
    have hv₁ : valid b₁ := valid_mono (IndexedPSpPm.le_of_mul_left I Val Var) hvw
    have hv₂ : valid b₂ := valid_mono (IndexedPSpPm.le_of_mul_right I Val Var) hvw
    set B₁ : ValidIndexedPSpPm I Var Val := ⟨b₁, hv₁⟩ with hB₁
    set B₂ : ValidIndexedPSpPm I Var Val := ⟨b₂, hv₂⟩ with hB₂
    set W : ValidIndexedPSpPm I Var Val := ⟨b₁ * b₂, hvw⟩ with hW
    obtain ⟨hae₁, hmap₁⟩ := hasDistribution_elim B₁ h₁
    obtain ⟨hae₂, hmap₂⟩ := hasDistribution_elim B₂ h₂
    rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ B₁ i E₁] at hmap₁
    rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ B₂ i E₂] at hmap₂
    have hw : W.PSpace i =ᵢ (B₁.PSpace i) ⊕ᵢ (B₂.PSpace i) :=
      PSpace_mul_isIndependentProduct B₁ B₂ W rfl i
    obtain ⟨haeW, hmapW⟩ := map_pair_of_isIndependentProduct hw hae₁ hmap₁ hae₂ hmap₂
    refine ((fun s => (E₁ s, E₂ s))⟨i⟩ ~ (μ₁ ⊗ μ₂)).upper' hle (hasDistribution_intro W ?_ ?_)
    · exact (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ W i).1 haeW
    · rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ W i]
      exact hmapW

-- ## Joint conditioning

-- ### C-FUSE

-- #### C-FUSE: Helper definition

def fusion {A B : Type*} (μ : PMF A) (κ : A → PMF B) : PMF (A × B) :=
  let prf : HasSum (fun (v, w) => μ v * (κ v) w) 1 := (by
    have h : ∑' (p : A × B), μ p.1 * (κ p.1) p.2 = 1 := by
      simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one,
        PMF.tsum_coe]
    convert h ▸ ENNReal.summable.hasSum)
  (⟨fun (v, w) => (μ v) * ((κ v) w), prf⟩)

-- #### C-FUSE: Spec & Proof

theorem C_Fuse {A B : Type*} {μ : PMF A} {κ : A → PMF B} {K : (A × B) → bProp I Var Val} :
  𝒞⟨μ⟩ v; 𝒞⟨κ v⟩ w; (K (v, w)) ⊣⊢ 𝒞⟨fusion μ κ⟩ (v, w); K (v, w) := by -- TODO: Rule C-FUSE (spec not yet reviewed)
  classical
  let pairKernel (v : A) : PMF (A × B) :=
    PMF.bind (κ v) (fun w => PMF.pure (v, w))
  have hfusion : fusion μ κ = PMF.bind μ pairKernel := by
    ext ⟨v, w⟩
    simp [fusion, pairKernel, PMF.bind_apply, PMF.pure_apply]
    erw [tsum_eq_single v]
    · rw [tsum_eq_single w] <;> aesop
    · aesop
  have hpair (v : A) (w : B) : pairKernel v (v, w) = κ v w := by
    simp only [pairKernel, PMF.bind_apply, PMF.pure_apply]
    rw [tsum_eq_single w] <;> aesop
  constructor
  · exact C_Assoc hfusion
  · have htrans : ∀ v,
        (𝒞⟨pairKernel v⟩ p; K p) ⊢ (𝒞⟨κ v⟩ w; K (v, w)) := by
      intro v
      apply C_Transf (f := fun w => (v, w))
      · refine ⟨?_, ?_, ?_⟩
        · intro w hw
          change pairKernel v (v, w) ≠ 0
          rw [hpair]
          exact hw
        · intro x _ y _ hxy
          exact congrArg Prod.snd hxy
        · intro p hp
          rcases p with ⟨v', w⟩
          have hv' : v' = v := by
            by_contra hne
            exact hp (by simp [pairKernel, PMF.bind_apply, hne])
          subst v'
          change pairKernel v (v, w) ≠ 0 at hp
          rw [hpair] at hp
          exact ⟨w, hp, rfl⟩
      · intro w hw
        simp [pairKernel, PMF.bind_apply]
    rw [hfusion]
    intro r hr h
    have hu : (𝒞⟨μ⟩ v; 𝒞⟨pairKernel v⟩ p; K p) r := C_Unassoc r hr h
    obtain ⟨_, ⟨m₀, rfl⟩, h₁⟩ := hu
    obtain ⟨_, ⟨κ₀, rfl⟩, h₂⟩ := h₁
    obtain ⟨hown, hbind, hcarrier⟩ := h₂
    refine ⟨_, ⟨m₀, rfl⟩, _, ⟨κ₀, rfl⟩, hown, hbind, ?_⟩
    intro p ⟨v, hv⟩
    subst p
    exact htrans v _ (jointConditioning_elem_valid m₀ κ₀ v)
      (hcarrier _ ⟨v, rfl⟩)

-- ### C-SWAP

theorem C_Swap {A B : Type*} {μ₁ : PMF A} {μ₂ : PMF B} (K : (A × B) → bProp I Var Val) :
  𝒞⟨μ₁⟩ v₁; 𝒞⟨μ₂⟩ v₂; K (v₁, v₂) ⊢ 𝒞⟨μ₂⟩ v₂; 𝒞⟨μ₁⟩ v₁; K (v₁, v₂) := by-- TODO: Rule C-SWAP (spec not yet reviewed)
  classical
  let swap : B × A → A × B := fun p => (p.2, p.1)
  have hbij : Set.BijOn swap
      ((fusion μ₂ (fun _ => μ₁)) · ≠ 0)
      ((fusion μ₁ (fun _ => μ₂)) · ≠ 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨b, a⟩ h
      change μ₂ b * μ₁ a ≠ 0 at h
      change μ₁ a * μ₂ b ≠ 0
      simpa [mul_comm] using h
    · intro ⟨b, a⟩ _ ⟨b', a'⟩ _ h
      simp only [swap, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ h
      refine ⟨(b, a), ?_, rfl⟩
      change μ₁ a * μ₂ b ≠ 0 at h
      change μ₂ b * μ₁ a ≠ 0
      simpa [mul_comm] using h
  have hprob : ∀ p : B × A, fusion μ₂ (fun _ => μ₁) p ≠ 0 →
      fusion μ₂ (fun _ => μ₁) p = fusion μ₁ (fun _ => μ₂) (swap p) := by
    intro ⟨b, a⟩ _
    change μ₂ b * μ₁ a = μ₁ a * μ₂ b
    exact mul_comm _ _
  intro r hr h
  have hfused : (𝒞⟨fusion μ₁ (fun _ => μ₂)⟩ p; K p) r :=
    (C_Fuse (μ := μ₁) (κ := fun _ => μ₂) (K := K)).mp r hr h
  have hswapped :
      (𝒞⟨fusion μ₂ (fun _ => μ₁)⟩ p; K (swap p)) r :=
    C_Transf hbij hprob r hr hfused
  exact (C_Fuse (μ := μ₂) (κ := fun _ => μ₁)
    (K := fun p : B × A => K (swap p))).mpr r hr hswapped


-- ### SURE-CONVEX

-- #### SURE-CONVEX: Helper lemmas

omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: If an event-complement `{s | ¬ E s}` is null under every kernel in the support of a
PMF, then it is null under the `bind`. Handles the fact that `{s | ¬ E s}` need not be
measurable by passing to a countable intersection of measurable null supersets. -/
private lemma bind_event_null {A : Type*}
    {ms : MeasurableSpace (Var → Val)}
    (μ : PMF A) (κ : A → @Measure (Var → Val) ms)
    (E : (Var → Val) → Prop)
    (h : ∀ a : μ.support, (κ a) {s | ¬ E s} = 0) :
    (@Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ μ) κ) {s | ¬ E s} = 0 := by
  -- 🤖: Let $N$ be the intersection of $N_v$ for all $v \in \text{supp}(\mu)$.
  obtain ⟨N, hN_meas, hN_sub, hN_zero⟩ : ∃ N : Set (Var → Val), MeasurableSet N ∧ {s | ¬E s} ⊆ N ∧ ∀ v : μ.support, (κ v) N = 0 := by
    revert h;
    intro h
    have h_countable_support : Countable μ.support := by
      exact μ.support_countable.to_subtype;
    have hN : ∀ v : μ.support, ∃ N_v : Set (Var → Val), MeasurableSet N_v ∧ {s | ¬E s} ⊆ N_v ∧ (κ v) N_v = 0 := by
      intro v;
      have := MeasureTheory.exists_measurable_superset_of_null ( h v ) ; aesop;
    choose N hN_meas hN_sub hN_zero using hN;
    refine' ⟨ ⋂ v : μ.support, N v, MeasurableSet.iInter hN_meas, _, _ ⟩ <;> simp_all +decide [ Set.subset_def ];
    exact fun a ha => MeasureTheory.measure_mono_null ( Set.iInter_subset_of_subset a ( Set.iInter_subset _ ha ) ) ( hN_zero a ha );
  refine MeasureTheory.measure_mono_null hN_sub ?_
  rw [MeasureTheory.Measure.bind_apply hN_meas measurable_from_top.aemeasurable]
  rw [MeasureTheory.lintegral_eq_zero_iff (by fun_prop)]
  letI : MeasurableSpace A := ⊤
  have hgoal : ∀ᵐ a ∂(@PMF.toMeasure A ⊤ μ), (κ a) N = 0 := by
    rw [MeasureTheory.ae_iff,
      PMF.toMeasure_apply_eq_zero_iff _ MeasurableSpace.measurableSet_top,
      Set.disjoint_left]
    intro a ha
    simp only [Set.mem_setOf_eq, not_not]
    exact hN_zero ⟨a, ha⟩
  exact hgoal

-- #### SURE-CONVEX: Spec & Proof

theorem Sure_Convex {A : Type*}
  {μ : PMF A}
  {i : I} {E : (Var → Val) → Prop}
  :
  𝒞⟨μ⟩ _v; ⌈E⟨i⟩⌉ ⊢ ⌈E⟨i⟩⌉ := by
    intro r _ hP
    obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := hP
    obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
    obtain ⟨h_own, h_bind_all, h_carrier_all⟩ := h₂
    apply (almostSurely E i).upper' h_own
    apply almostSurely_intro m
    rw [MeasureTheory.ae_iff]
    have key := bind_event_null μ (κ.kernel i) E
      (fun v => MeasureTheory.ae_iff.mp
        (almostSurely_ae ⟨_, jointConditioning_elem_valid m κ v⟩ (h_carrier_all _ ⟨v, rfl⟩)))
    rw [← ValidIndexedPSpPm.mu_apply_eq_PSpace m i, h_bind_all _ ⟨i, rfl⟩]
    exact key

-- #### SURE-STR-CONVEX: Spec & Proof

/-- 🤖: SURE-STR-CONVEX, repaired: if every `K v` is permission-absorbing at the index `i`,
then a sure assertion at `i` can be pulled out of a joint conditioning.

The rule is stated here rather than in the SURE-STR-CONVEX section above because it uses the
SURE-CONVEX helper `bind_event_null`. -/
theorem Sure_Str_Convex_of_pabs [DecidableEq I] {A : Type*} {μ : PMF A}
    {K : A → bProp I Var Val} {i : I} {E : (Var → Val) → Prop}
    (hK : ∀ v, pabs (K v) (fun e ↦ e.1 = i)) :
    𝒞⟨μ⟩ v; (K v ∗ ⌈E⟨i⟩⌉) ⊢ ⌈E⟨i⟩⌉ ∗ 𝒞⟨μ⟩ v; K v := by -- TODO: Review AI-changed spec
  classical
  intro r _ hcond
  obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := hcond
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨h_own, h_bind, h_carrier⟩ := h₂
  -- 🤖: Both conjuncts hold of the whole conditioned resource, by upward closure.
  have hKv : ∀ v : μ.support, (K v).carrier
      (fun j => ⟨⟨some ⟨⟨m.ms j, κ.kernel j v⟩, κ.isProb j v⟩, m.perm j⟩, κ.isComp j v⟩) := by
    intro v
    obtain ⟨b₁, b₂, hle, hK₁, -⟩ := h_carrier _ ⟨v, rfl⟩
    exact (K v).upper' (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle) hK₁
  have hEv : ∀ v : μ.support, (⌈E⟨i⟩⌉ : bProp I Var Val).carrier
      (fun j => ⟨⟨some ⟨⟨m.ms j, κ.kernel j v⟩, κ.isProb j v⟩, m.perm j⟩, κ.isComp j v⟩) := by
    intro v
    obtain ⟨b₁, b₂, hle, -, hE⟩ := h_carrier _ ⟨v, rfl⟩
    exact (almostSurely E i).upper' (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) hE
  -- 🤖: Hence `E` holds almost surely for the mixture of the kernels.
  have hae : ∀ᵐ s ∂(m.PSpace i).1.μ, E s := by
    rw [MeasureTheory.ae_iff]
    have key := bind_event_null μ (κ.kernel i) E
      (fun v => MeasureTheory.ae_iff.mp
        (almostSurely_ae ⟨_, jointConditioning_elem_valid m κ v⟩ (hEv v)))
    rw [← ValidIndexedPSpPm.mu_apply_eq_PSpace m i, h_bind _ ⟨i, rfl⟩]
    exact key
  obtain ⟨N, hNsub, hNmeas, hN0⟩ :=
    @MeasureTheory.exists_measurable_superset_of_null _ (m.PSpace i).1.ms (m.PSpace i).1.μ _
      (MeasureTheory.ae_iff.mp hae)
  obtain ⟨n, hn⟩ := exists_invPos_lt (m.perm i)
  haveI : Fintype Var := Fintype.ofFinite Var
  obtain ⟨B₁, hle, hB₁⟩ :=
    exists_shrink_null_split m i hNmeas hN0 n hn Finset.univ Finset.mem_univ
  set W : IndexedPSpPm I Var Val :=
    withPermIrr m (Function.update m.perm i (permShrunk (m.perm i) Finset.univ n))
      (irr_update_permShrunk m i Finset.univ n) with hW
  have hWle : W ≤ m.val := le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle
  have hWvalid : valid W := valid_mono hWle m.property
  set WV : ValidIndexedPSpPm I Var Val := ⟨W, hWvalid⟩ with hWV
  -- 🤖: The sure assertion is carried by `B₁`, the conditioning by the shrunk resource `W`.
  refine ⟨B₁.val, W, le_trans hle h_own, almostSurely_intro B₁ ?_, ?_⟩
  · filter_upwards [hB₁] with s hs
    by_contra hE
    exact hs (hNsub hE)
  · refine ⟨_, ⟨WV, rfl⟩, _, ⟨⟨fun j a => κ.kernel j a, fun j a => κ.isProb j a, fun j a =>
      compatiblePerm_mono le_rfl (irr_update_permShrunk m i Finset.univ n j) (κ.isComp j a)⟩,
      rfl⟩, ?_, ?_, ?_⟩
    · show WV.val ≤ W
      exact le_rfl
    · intro p hp
      obtain ⟨j, rfl⟩ := hp
      exact h_bind _ ⟨j, rfl⟩
    · intro p hp
      obtain ⟨v, rfl⟩ := hp
      refine mem_of_components_eq (b := withPermIrr
        ⟨_, jointConditioning_elem_valid m κ v⟩
        (Function.update m.perm i (permShrunk (m.perm i) Finset.univ n))
        (irr_update_permShrunk ⟨_, jointConditioning_elem_valid m κ v⟩ i Finset.univ n))
        (fun j => rfl) (fun j => rfl) ?_
      exact pabs_shrink_finset (hK v) (fun _ => rfl) n
        ⟨_, jointConditioning_elem_valid m κ v⟩ (hKv v) Finset.univ

-- ### DIST-CONVEX

theorem Dist_Convex {A : Type*}
  {μ μ' : PMF A}
  {i : I} {E : (Var → Val) → A}
  :
  𝒞⟨μ⟩ v; E⟨i⟩ ~ μ' ⊢ E⟨i⟩ ~ μ' := by
    intro r _ hP
    obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := hP
    obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
    obtain ⟨h_own, h_bind_all, h_carrier_all⟩ := h₂
    apply (hasDistribution E i μ').upper' h_own
    have hae : ∀ v : μ.support, @AEMeasurable _ _ ⊤ (m.ms i) E (κ.kernel i v) := by
      intro v
      have := (hasDistribution_elim (⟨_, jointConditioning_elem_valid m κ v⟩)
        (h_carrier_all _ ⟨v, rfl⟩)).1
      exact (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ
        (⟨_, jointConditioning_elem_valid m κ v⟩) i).1 this
    have hmap : ∀ v : μ.support,
        @Measure.map _ _ (m.ms i) ⊤ E (κ.kernel i v) = @PMF.toMeasure A ⊤ μ' := by
      intro v
      exact (hasDistribution_elim (⟨_, jointConditioning_elem_valid m κ v⟩)
        (h_carrier_all _ ⟨v, rfl⟩)).2
    refine ⟨_, ⟨m, rfl⟩, m.val, 1, (mul_one _).le, ownPSp_self m, ?_, ?_⟩
    · show almostMeasurable E (m.PSp i)
      rw [show m.PSp i = some (m.PSpace i) from rfl]
      show @AEMeasurable _ _ ⊤ (m.PSpace i).1.ms E (m.PSpace i).1.μ
      rw [ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ m i, h_bind_all _ ⟨i, rfl⟩]
      exact aemeasurable_pmf_bind μ (κ.kernel i) E hae
    · show @Measure.map _ _ (m.ms i) ⊤ E (m.μ i) = @PMF.toMeasure A ⊤ μ'
      rw [h_bind_all _ ⟨i, rfl⟩]
      exact map_pmf_bind_const μ (κ.kernel i) E _ hae hmap

/-- 🤖: `Dist_Convex` with the conditioning distribution and the observed distribution allowed
to live over different types. The proof is that of `Dist_Convex`. -/
private lemma Dist_Convex_gen {A C : Type*} {μ : PMF A} {ν : PMF C} {i : I}
    {E : (Var → Val) → C} : 𝒞⟨μ⟩ v; E⟨i⟩ ~ ν ⊢ E⟨i⟩ ~ ν := by
  intro r _ hP
  obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := hP
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨h_own, h_bind_all, h_carrier_all⟩ := h₂
  apply (hasDistribution E i ν).upper' h_own
  have hae : ∀ v : μ.support, @AEMeasurable _ _ ⊤ (m.ms i) E (κ.kernel i v) := by
    intro v
    have := (hasDistribution_elim (⟨_, jointConditioning_elem_valid m κ v⟩)
      (h_carrier_all _ ⟨v, rfl⟩)).1
    exact (ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ
      (⟨_, jointConditioning_elem_valid m κ v⟩) i).1 this
  have hmap : ∀ v : μ.support,
      @Measure.map _ _ (m.ms i) ⊤ E (κ.kernel i v) = @PMF.toMeasure C ⊤ ν :=
    fun v => (hasDistribution_elim (⟨_, jointConditioning_elem_valid m κ v⟩)
      (h_carrier_all _ ⟨v, rfl⟩)).2
  refine ⟨_, ⟨m, rfl⟩, m.val, 1, (mul_one _).le, ownPSp_self m, ?_, ?_⟩
  · show almostMeasurable E (m.PSp i)
    rw [show m.PSp i = some (m.PSpace i) from rfl]
    show @AEMeasurable _ _ ⊤ (m.PSpace i).1.ms E (m.PSpace i).1.μ
    rw [ValidIndexedPSpPm.aemeasurable_PSpace_iff_μ m i, h_bind_all _ ⟨i, rfl⟩]
    exact aemeasurable_pmf_bind μ (κ.kernel i) E hae
  · show @Measure.map _ _ (m.ms i) ⊤ E (m.μ i) = @PMF.toMeasure C ⊤ ν
    rw [h_bind_all _ ⟨i, rfl⟩]
    exact map_pmf_bind_const μ (κ.kernel i) E _ hae hmap

-- ### Marginalising the first component of a joint-conditioning modality

/-- 🤖: Strengthening of `C_Cons`: it is enough for the entailment between the two bodies to
hold on the support of `μ`, since that is all the joint-conditioning modality looks at. -/
private lemma C_Cons_supp {A : Type*} {K₁ K₂ : A → bProp I Var Val} {μ : PMF A}
    (h : ∀ v ∈ μ.support, K₁ v ⊢ K₂ v) : 𝒞⟨μ⟩ v; K₁ v ⊢ 𝒞⟨μ⟩ v; K₂ v := by
  intro r _ hP
  obtain ⟨_, ⟨m₀, rfl⟩, h₁⟩ := hP
  obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
  obtain ⟨h_own, h_bind_all, h_carrier_all⟩ := h₂
  refine ⟨_, ⟨m₀, rfl⟩, _, ⟨κ, rfl⟩, h_own, h_bind_all, ?_⟩
  intro p ⟨v, hv⟩
  subst hv
  exact h v v.2 _ (jointConditioning_elem_valid m₀ κ v) (h_carrier_all _ ⟨v, rfl⟩)

omit [Finite Var] [Countable Val] [DecidableEq Var] [Inhabited Val] in
/-- 🤖: Binding a kernel that only depends on the first component of `A × B` against a joint
distribution is the same as binding it against the first marginal. -/
private lemma bind_marg_eq {A B : Type*} {ms : MeasurableSpace (Var → Val)}
    (μ : PMF (A × B)) (marg : PMF A) (hmarg : ∀ a, marg a = ∑' b, μ (a, b))
    (k : A → @Measure (Var → Val) ms) :
    @Measure.bind A (Var → Val) ⊤ ms (@PMF.toMeasure A ⊤ marg) k
      = @Measure.bind (A × B) (Var → Val) ⊤ ms (@PMF.toMeasure (A × B) ⊤ μ)
          (fun p => k p.1) := by
  ext s hs
  rw [pmf_bind_apply_tsum marg k hs, pmf_bind_apply_tsum μ _ hs, ENNReal.tsum_prod']
  exact tsum_congr fun a => by rw [hmarg a]; exact ENNReal.tsum_mul_right.symm

/-- 🤖: The first marginal of a `PMF` on a product is a sub-probability at each point. -/
private lemma marg_tsum_le {A B : Type*} (μ : PMF (A × B)) (a : A) :
    (∑' b, μ (a, b)) ≤ 1 := by
  have h : ∑' (a' : A) (b : B), μ (a', b) = 1 := by rw [← ENNReal.tsum_prod', μ.tsum_coe]
  calc (∑' b, μ (a, b)) ≤ ∑' (a' : A) (b : B), μ (a', b) := ENNReal.le_tsum a
    _ = 1 := h

/-- 🤖: A point of the support of a joint distribution has its first component in the support
of the first marginal. -/
private lemma marg_mem_support {A B : Type*} {μ : PMF (A × B)} {p : A × B}
    (hp : p ∈ μ.support) : (∑' b, μ (p.1, b)) ≠ 0 := by
  intro h0
  exact hp (by simpa [h0] using ENNReal.le_tsum (f := fun b => μ (p.1, b)) p.2)

open Classical in
/-- 🤖: The conditional distribution of `μ : PMF (A × B)` given that the first component is
`a`, viewed again as a distribution on `A × B`. Where the first marginal vanishes the
definition falls back on the point mass at `(a, b₀)`; in either case the result is supported
on pairs whose first component is `a`. -/
private noncomputable def condFst {A B : Type*} (μ : PMF (A × B)) (b₀ : B) (a : A) :
    PMF (A × B) :=
  if h : (∑' b, μ (a, b)) = 0 then PMF.pure (a, b₀)
  else ⟨fun p => if p.1 = a then μ p / (∑' b, μ (a, b)) else 0, by
    have hne : (∑' b, μ (a, b)) ≠ 0 := h
    have htop : (∑' b, μ (a, b)) ≠ (⊤ : ENNReal) :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (marg_tsum_le μ a)
    rw [ENNReal.summable.hasSum_iff, ENNReal.tsum_prod']
    have key : ∀ a' : A, (∑' b, if (a', b).1 = a then μ (a', b) / (∑' b, μ (a, b)) else 0)
        = if a' = a then (∑' b, μ (a, b)) / (∑' b, μ (a, b)) else 0 := by
      intro a'
      by_cases ha : a' = a
      · subst ha; simp [div_eq_mul_inv, ENNReal.tsum_mul_right]
      · simp [ha]
    rw [tsum_congr key, tsum_ite_eq, ENNReal.div_self hne htop]⟩

/-- 🤖: `condFst μ b₀ a` vanishes off the fibre over `a`. -/
private lemma condFst_apply_of_ne {A B : Type*} (μ : PMF (A × B)) (b₀ : B) {a : A} {p : A × B}
    (h : p.1 ≠ a) : condFst μ b₀ a p = 0 := by
  classical
  rw [condFst]
  split
  · rw [PMF.pure_apply]
    exact if_neg (fun hc => h (by rw [hc]))
  · show (if p.1 = a then μ p / (∑' b, μ (a, b)) else 0) = 0
    exact if_neg h

/-- 🤖: `condFst μ b₀ a` is supported on the fibre over `a`. -/
private lemma condFst_support {A B : Type*} (μ : PMF (A × B)) (b₀ : B) (a : A) {p : A × B}
    (hp : p ∈ (condFst μ b₀ a).support) : p.1 = a := by
  by_contra hc
  exact hp (condFst_apply_of_ne μ b₀ hc)

/-- 🤖: A joint distribution is recovered from its first marginal and its conditionals. -/
private lemma condFst_bind {A B : Type*} (μ : PMF (A × B)) (b₀ : B)
    (marg : PMF A) (hmarg : ∀ a, marg a = ∑' b, μ (a, b)) :
    PMF.bind marg (condFst μ b₀) = μ := by
  classical
  ext p
  obtain ⟨a, b⟩ := p
  rw [PMF.bind_apply]
  have key : ∀ a' : A, marg a' * (condFst μ b₀ a') (a, b)
      = if a' = a then μ (a, b) else 0 := by
    intro a'
    by_cases ha : a' = a
    · subst ha
      rw [if_pos rfl, hmarg]
      by_cases h0 : (∑' b, μ (a', b)) = 0
      · have hz : μ (a', b) = 0 := by
          simpa [h0] using ENNReal.le_tsum (f := fun b => μ (a', b)) b
        rw [h0, zero_mul, hz]
      · rw [condFst, dif_neg h0]
        show (∑' b, μ (a', b)) * (if ((a', b) : A × B).1 = a' then μ (a', b) / (∑' b, μ (a', b))
          else 0) = μ (a', b)
        rw [if_pos rfl]
        exact ENNReal.mul_div_cancel' (fun hc => absurd hc h0) (fun hc =>
          absurd hc (ne_top_of_le_ne_top ENNReal.one_ne_top
            (marg_tsum_le μ a')))
    · rw [if_neg ha, condFst_apply_of_ne μ b₀
        (show ((a, b) : A × B).1 ≠ a' from fun hc => ha hc.symm), mul_zero]
  rw [tsum_congr key, tsum_ite_eq]

/-- 🤖: General first-component projection principle for the joint-conditioning modality.
If the body `K` only depends on the first component of `A × B`, and `K a` is "convex" in the
sense that it can be recovered from any joint-conditioning modality whose distribution is
supported on the fibre over `a`, then conditioning on `μ` is the same as conditioning on the
first marginal of `μ`. -/
private lemma C_Proj_marg {A B : Type*} (μ : PMF (A × B)) (K : A → bProp I Var Val)
    (marg : PMF A) (hmarg : ∀ a, marg a = ∑' b, μ (a, b))
    (hconv : ∀ (a : A) (ν : PMF (A × B)), (∀ p ∈ ν.support, p.1 = a) →
      (𝒞⟨ν⟩ p; K p.1) ⊢ K a) :
    (𝒞⟨μ⟩ p; K p.1) ⊣⊢ (𝒞⟨marg⟩ a; K a) := by
  obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
  constructor
  · -- 🤖: Decompose `μ` as its first marginal followed by the conditionals, split the modality
    --     with `C_Unassoc`, and collapse each inner modality with `hconv`.
    intro r hr h
    have hbind : PMF.bind marg (condFst μ p₀.2) = μ := condFst_bind μ p₀.2 marg hmarg
    have h1 : (𝒞⟨marg⟩ a; 𝒞⟨condFst μ p₀.2 a⟩ p; K p.1) r := by
      refine C_Unassoc r hr ?_
      rw [hbind]
      exact h
    refine C_Cons_supp ?_ r hr h1
    intro a _
    exact hconv a _ (fun p hp => condFst_support μ p₀.2 a hp)
  · -- 🤖: Conversely, a kernel indexed by the marginal is reindexed along `Prod.fst`.
    intro r _ h
    obtain ⟨_, ⟨m, rfl⟩, h₁⟩ := h
    obtain ⟨_, ⟨κ, rfl⟩, h₂⟩ := h₁
    obtain ⟨h_own, h_bind, h_carrier⟩ := h₂
    refine ⟨_, ⟨m, rfl⟩, _, ⟨κ.comp Prod.fst, rfl⟩, h_own, ?_, ?_⟩
    · intro q hq; obtain ⟨j, rfl⟩ := hq
      show m.μ j = _
      rw [h_bind _ ⟨j, rfl⟩]
      exact bind_marg_eq μ marg hmarg (κ.kernel j)
    · intro q hq; obtain ⟨⟨p, hp⟩, rfl⟩ := hq
      exact h_carrier _ ⟨⟨p.1, show marg p.1 ≠ 0 by rw [hmarg]; exact marg_mem_support hp⟩, rfl⟩

/-- 🤖: The joint law of `(b, a)` where `a` is drawn from `μ` and `b` from `κ a`.  This is
`fusion μ κ` with the two components exchanged. -/
private def swapFusion {A B : Type*} (μ : PMF A) (κ : A → PMF B) : PMF (B × A) :=
  ⟨fun p => μ p.2 * κ p.2 p.1, by
    rw [ENNReal.summable.hasSum_iff, ENNReal.tsum_prod', ENNReal.tsum_comm]
    simp [ENNReal.tsum_mul_left]⟩

set_option maxHeartbeats 1000000 in
/-- 🤖: Collapsing two nested joint-conditioning modalities into a single one over the bind of
the two distributions.  As in `C_Proj_marg`, this needs the body to be "convex": it must be
recoverable from a modality whose distribution is concentrated on a single value of `B`. -/
private lemma C_Bind_Proj {A B : Type*} (μ : PMF A) (κ : A → PMF B) (K : B → bProp I Var Val)
    (hconv : ∀ (b : B) (ν : PMF (B × A)), (∀ p ∈ ν.support, p.1 = b) →
      (𝒞⟨ν⟩ p; K p.1) ⊢ K b) :
    𝒞⟨μ⟩ a; 𝒞⟨κ a⟩ b; K b ⊢ 𝒞⟨PMF.bind μ κ⟩ b; K b := by
  have hval : ∀ (b : B) (a : A), swapFusion μ κ (b, a) = fusion μ κ (a, b) := fun _ _ => rfl
  have hbij : Set.BijOn Prod.swap ((swapFusion μ κ) · ≠ 0) ((fusion μ κ) · ≠ 0) := by
    refine ⟨?_, fun _ _ _ _ h => Prod.swap_injective h, ?_⟩
    · rintro ⟨b, a⟩ hp
      exact hp
    · rintro ⟨a, b⟩ hp
      exact ⟨(b, a), hp, rfl⟩
  have h₁ : (𝒞⟨μ⟩ a; 𝒞⟨κ a⟩ b; K b) ⊢ 𝒞⟨fusion μ κ⟩ q; K q.2 :=
    (C_Fuse (K := fun q => K q.2)).1
  have h₂ : (𝒞⟨fusion μ κ⟩ q; K q.2) ⊢ 𝒞⟨swapFusion μ κ⟩ p; K p.1 :=
    C_Transf hbij (fun p _ => hval p.1 p.2)
  have h₃ : (𝒞⟨swapFusion μ κ⟩ p; K p.1) ⊢ 𝒞⟨PMF.bind μ κ⟩ b; K b :=
    (C_Proj_marg (swapFusion μ κ) K (PMF.bind μ κ) (fun b => PMF.bind_apply μ κ b) hconv).1
  exact fun r hr h => h₃ r hr (h₂ r hr (h₁ r hr h))

-- ### C-SURE-PROJ

theorem C_Sure_Proj {A B : Type*} {i : I} {μ : PMF (A × B)} {E : A → (Var → Val) → Prop}
  :
  let prf : HasSum (fun a => ∑' (b : B), μ (a, b)) 1 := (by rw [ENNReal.summable.hasSum_iff, ← ENNReal.tsum_prod]; exact μ.2.tsum_eq)
  𝒞⟨μ⟩ (v, _); ⌈(E v)⟨i⟩⌉ ⊣⊢ 𝒞⟨⟨(fun a ↦ ∑' b, (μ (a, b))), prf⟩⟩ v; (⌈(E v)⟨i⟩⌉) := by -- TODO: Rule C-SURE-PROJ (spec not yet reviewed)
    intro prf
    refine C_Proj_marg μ (fun a => ⌈(E a)⟨i⟩⌉) ⟨fun a ↦ ∑' b, μ (a, b), prf⟩ (fun _ => rfl) ?_
    intro a ν hν r hr h
    refine Sure_Convex r hr (C_Cons_supp ?_ r hr h)
    intro p hp
    rw [hν p hp]
    exact fun _ _ hx => hx

-- ### C-SURE-PROJ-MANY

theorem C_Sure_Proj_Many {A B : Type*} {i : I} {X : Set (I × Var)} {μ : PMF ((X → Val) × B)} :
  let prf : HasSum (fun a => ∑' (b : B), μ (a, b)) 1 := (by rw [ENNReal.summable.hasSum_iff, ← ENNReal.tsum_prod]; exact μ.2.tsum_eq)
  𝒞⟨μ⟩ (v, w); (∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉)
  ⊣⊢ 𝒞⟨⟨(fun a ↦ ∑' b, (μ (a, b))), prf⟩⟩ v; (∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉) := by -- TODO: Rule C-SURE-PROJ-MANY (spec not yet reviewed)
    intro prf
    refine C_Proj_marg μ
      (fun a => iprop(∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = a ix)⟨ix.1.1⟩⌉))
      ⟨fun a ↦ ∑' b, μ (a, b), prf⟩ (fun _ => rfl) ?_
    intro a ν hν r hr h
    rintro P ⟨ix, rfl⟩
    -- 🤖: Commute the modality past the universal quantifier, then collapse it pointwise.
    have h1 := C_For_All
      (Q := fun (q : ((X → Val) × B) × X) =>
        ⌈(fun (s : Var → Val) => s q.2.1.2 = q.1.1 q.2)⟨q.2.1.1⟩⌉) r hr h _ ⟨ix, rfl⟩
    refine Sure_Convex r hr (C_Cons_supp ?_ r hr h1)
    intro p hp
    rw [hν p hp]
    exact fun _ _ hx => hx

-- ### C-EXTRACT

theorem C_Extract {A B : Type*}
  {μ₁ : PMF A} {μ₂ : PMF B}
  {i : I}
  {E₁ : (Var → Val) → A} {E₂ : (Var → Val) → B}
  :
  𝒞⟨μ₁⟩ v₁; (⌈(fun s => E₁ s = v₁)⟨i⟩⌉ ∗ E₂⟨i⟩ ~ μ₂)
  ⊢ E₁⟨i⟩ ~ μ₁ ∗ E₂⟨i⟩ ~ μ₂ := by
    intro r hr h
    obtain ⟨m, κ, hown, hbind, hcar⟩ := jointConditioning_elim h
    -- 🤖: On every fibre `E₁` is a.s. the conditioning value and `E₂` still has law `μ₂`.
    have hpoint : ∀ v : μ₁.support,
        (∀ᵐ s ∂(κ.kernel i v), E₁ s = v)
        ∧ @AEMeasurable _ _ ⊤ (m.ms i) E₂ (κ.kernel i v)
        ∧ @Measure.map _ _ (m.ms i) ⊤ E₂ (κ.kernel i v) = @PMF.toMeasure B ⊤ μ₂ := by
      intro v
      set Pv : ValidIndexedPSpPm I Var Val := ⟨_, jointConditioning_elem_valid m κ v⟩ with hPv
      have hPS : Pv.PSpace i = ⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩ :=
        ValidIndexedPSpPm.PSpace_of_some Pv i rfl
      obtain ⟨b₁, b₂, hle, hs, hd⟩ := hcar v
      have hs' := (almostSurely (fun s => E₁ s = (v : A)) i).upper'
        (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle) hs
      have hd' := (E₂⟨i⟩ ~ μ₂).upper'
        (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) hd
      have h1 := almostSurely_ae Pv hs'
      obtain ⟨h2, h3⟩ := hasDistribution_elim Pv hd'
      rw [hPS] at h1 h2
      exact ⟨h1, h2, h3⟩
    obtain ⟨hpa, hpm⟩ := map_pmf_bind_pair_of_ae_eq μ₁ μ₂ (κ.kernel i) E₁ E₂ (κ.isProb i)
      (fun v => (hpoint v).1) (fun v => (hpoint v).2.1) (fun v => (hpoint v).2.2)
    have hpair : ((fun s => (E₁ s, E₂ s))⟨i⟩ ~ (μ₁ ⊗ μ₂)) m.val :=
      hasDistribution_intro m (by rw [hbind i]; exact hpa) (by rw [hbind i]; exact hpm)
    exact Prod_Split r hr
      (((fun s => (E₁ s, E₂ s))⟨i⟩ ~ (μ₁ ⊗ μ₂)).upper' hown hpair)

-- ### C-DIST-PROJ

/--
The Bluebell paper has a typo in C-DIST-PROJ.
In the paper's rendition of the rule, the `μ` in the modality and the one in the assertion are meant to be different variables.
In other words, in the paper, both occurences of `μ(x)` should not be the same `μ` as the two subscript `μ`s following `𝒞`.
This is why we have `μ₁` and `μ₂` here.
-/
theorem C_Dist_Proj {A B C : Type*} {μ₁ : PMF (A × B)} {μ₂ : A → (PMF C)} {i : I} {E : A → (Var → Val) → C} :
  let prf : HasSum (fun a => ∑' (b : B), μ₁ (a, b)) 1 := (by rw [ENNReal.summable.hasSum_iff, ← ENNReal.tsum_prod]; exact μ₁.2.tsum_eq)
  𝒞⟨μ₁⟩ (x, y); (E x)⟨i⟩ ~ μ₂ x ⊢ 𝒞⟨⟨(fun a ↦ ∑' b, (μ₁ (a, b))), prf⟩⟩ x; (E x)⟨i⟩ ~ (μ₂ x) := by-- TODO: Rule C-DIST-PROJ (spec not yet reviewed)
    intro prf
    refine (C_Proj_marg μ₁ (fun a => (E a)⟨i⟩ ~ μ₂ a) ⟨fun a ↦ ∑' b, μ₁ (a, b), prf⟩
      (fun _ => rfl) ?_).1
    intro a ν hν r hr h
    refine Dist_Convex_gen r hr (C_Cons_supp ?_ r hr h)
    intro p hp
    rw [hν p hp]
    exact fun _ _ hx => hx

-- ## Relational lifting

-- ### Helper definition

def relationalLifting {X : Set (I × Var)} (R : Set (X → Val)) : bProp I Var Val :=
  iprop(∃ μ : PMF (X → Val),
      ⌜ ∑' r : R, μ r = 1 ⌝ ∗
      𝒞⟨μ⟩ v; ∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉
    )

notation " ⌊ " R " ⌋ " => relationalLifting R

-- ### RL-CONS

theorem RL_Cons {X : Set (I × Var)} {R₁ R₂ : Set (X → Val)} :
    R₁ ⊆ R₂ → ⌊R₁⌋ ⊢ ⌊R₂⌋ := by
  intro hR₁R₂ r hv h;
  obtain ⟨μ, hμ⟩ := h;
  obtain ⟨ ⟨ μ, rfl ⟩, hμ ⟩ := hμ;
  obtain ⟨ b₁, b₂, hle, hpure, hcond ⟩ := hμ;
  have h_sum_le : ∑' r : R₁, μ r ≤ ∑' r : R₂, μ r := by
    rw [tsum_subtype, tsum_subtype]
    exact ENNReal.tsum_le_tsum
      (Set.indicator_le_indicator_of_subset hR₁R₂ (fun _ => zero_le))
  have h_sum_le_one : ∑' r : R₂, μ r ≤ 1 := by
    have h_sum_le_one : ∑' r : R₂, μ r ≤ ∑' r : X → Val, μ r := by
      rw [ tsum_subtype ];
      apply ENNReal.tsum_le_tsum;
      intro a; by_cases ha : a ∈ R₂ <;> simp +decide [ ha ] ;
    exact h_sum_le_one.trans ( by simp +decide [ PMF.tsum_coe ] );
  refine' ⟨ _, ⟨ μ, rfl ⟩, b₁, b₂, hle, _, hcond ⟩;
  have h_sum_eq_one : ∑' r : R₁, μ r = 1 := hpure
  exact le_antisymm h_sum_le_one (h_sum_eq_one ▸ h_sum_le)

-- ### RL-UNARY

open Classical in
theorem RL_Unary {X : Set Var} [Finite X] {R : Set (X → Val)}
  {i : I}
  :
  let X' : Set (I × Var)  := X.image (i,·)
  let R' : Set (X' → Val) :=
    R.image
      (fun s x ↦ s ⟨x.1.2, by aesop⟩)
  ⌊R'⌋ ⊢ ⌈(fun σ ↦ ∃ σ' ∈ R, ∀ v : X, σ v.1 = σ' v)⟨i⟩⌉ := by
    intro X' R'
    -- 🤖: Every index of `X'` has first component `i` and second component in `X`.
    have hX1 : ∀ x : X', x.1.1 = i := by
      rintro ⟨⟨_, _⟩, _, -, hzeq⟩
      cases hzeq
      rfl
    haveI : Finite X' := ((Set.toFinite X).image _).to_subtype
    intro r hr h
    obtain ⟨_, ⟨ν, rfl⟩, b₁, b₂, hle, hpure, hcond⟩ := h
    have hb₂le : b₂ ≤ r := le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle
    have hvb₂ : ✓ b₂ := valid_mono hb₂le hr
    have hsupp : ∀ v, v ∈ ν.support → v ∈ R' := pmf_tsum_subtype_eq_one_iff.mp hpure
    -- 🤖: On the support of `ν` the pointwise sure assertions merge into the goal.
    have hinner : ∀ v ∈ ν.support,
        (iprop(∀ (ix : X'), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉) :
          bProp I Var Val)
          ⊢ ⌈(fun σ ↦ ∃ σ' ∈ R, ∀ w : X, σ w.1 = σ' w)⟨i⟩⌉ := by
      intro v hv m hm hall
      obtain ⟨σ', hσ'R, hσ'eq⟩ := hsupp v hv
      set M : ValidIndexedPSpPm I Var Val := ⟨m, hm⟩ with hM
      have hae : ∀ (ix : X'), ∀ᵐ s ∂(M.PSpace i).1.μ, s ix.1.2 = v ix := by
        intro ix
        have hix : ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉ m := hall _ ⟨ix, rfl⟩
        rw [hX1 ix] at hix
        exact almostSurely_ae M hix
      refine almostSurely_intro M ?_
      filter_upwards [MeasureTheory.ae_all_iff.mpr hae] with s hs
      refine ⟨σ', hσ'R, fun w => ?_⟩
      have hw : ((i, w.1) : I × Var) ∈ X' := ⟨w.1, w.2, rfl⟩
      have hsw := hs ⟨(i, w.1), hw⟩
      rw [show ((⟨(i, w.1), hw⟩ : X') : I × Var).2 = (w : Var) from rfl] at hsw
      rw [hsw, ← hσ'eq]
    refine (almostSurely _ i).upper' hb₂le ?_
    exact Sure_Convex b₂ hvb₂ (C_Cons_supp hinner b₂ hvb₂ hcond)

/-- 🤖: The Dirac `PMF` is the pure `PMF`. -/
private lemma dirac_eq_pure {A : Type*} [Countable A] (a : A) : (δ a : PMF A) = PMF.pure a := by
  classical
  letI : MeasurableSpace A := ⊤
  haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  ext b
  rw [PMF.pure_apply]
  show (@Measure.toPMF A _ ⊤ _ (@Measure.dirac A ⊤ a) _) b = _
  rw [Measure.toPMF_apply, Measure.dirac_apply' a (MeasurableSet.singleton b)]
  simp [Set.indicator_apply, eq_comm]

/-- 🤖: Pushforward version of `C_Unit_R_bwd`: if the value of `E` is almost surely `f v`
under the joint conditioning on `ν`, then `E` is distributed according to the image of `ν`
under `f`. -/
private lemma hasDistribution_of_jointConditioning_map {A B : Type*} [Countable B]
    {i : I} {ν : PMF A} {f : A → B} {E : (Var → Val) → B} :
    (𝒞⟨ν⟩ v; ⌈(fun s ↦ E s = f v)⟨i⟩⌉ : bProp I Var Val) ⊢ E⟨i⟩ ~ (ν.map f) := by
  classical
  set K : B → bProp I Var Val := fun b => iprop(⌈(fun s ↦ E s = b)⟨i⟩⌉) with hK
  have hstep1 : (𝒞⟨ν⟩ a; ⌈(fun s ↦ E s = f a)⟨i⟩⌉ : bProp I Var Val)
      ⊢ 𝒞⟨ν⟩ a; 𝒞⟨δ (f a)⟩ b; K b := by
    refine C_Cons_supp (fun a _ => ?_)
    refine fun m hm hKa => C_Cons_supp (K₁ := fun _ => K (f a)) (μ := δ (f a)) ?_ m hm
      ((C_Unit_L (A := B) (v₀ := f a) (K := K)).2 m hm hKa)
    intro b hb
    have hbeq : b = f a := by
      rw [dirac_eq_pure] at hb
      simpa using (PMF.mem_support_pure_iff (f a) b).mp hb
    rw [hbeq]
    exact fun _ _ hx => hx
  have hconv : ∀ (b : B) (ρ : PMF (B × A)), (∀ p ∈ ρ.support, p.1 = b) →
      (𝒞⟨ρ⟩ p; K p.1) ⊢ K b := by
    intro b ρ hρ r hr h
    refine Sure_Convex r hr (C_Cons_supp ?_ r hr h)
    intro p hp
    rw [hρ p hp]
    exact fun _ _ hx => hx
  have hstep2 := C_Bind_Proj ν (fun a => δ (f a)) K hconv
  have hmapeq : PMF.bind ν (fun a => (δ (f a) : PMF B)) = ν.map f := by
    simp only [dirac_eq_pure]
    rfl
  rw [hmapeq] at hstep2
  exact fun r hr h => C_Unit_R_bwd r hr (hstep2 r hr (hstep1 r hr h))

-- ### RL-EQ-DIST

theorem RL_Eq_Dist {X : Set (I × Var)} {ix jy : X} :
  ix.1.1 ≠ jy.1.1 →
  ⌊{v : (X → Val) | v ix = v jy}⌋
  ⊢ iprop(∃ μ, ((fun s ↦ s ix.1.2))⟨ix.1.1⟩ ~ μ ∗ ((fun s => s jy.1.2))⟨jy.1.1⟩ ~ μ) := by  -- TODO: Rule RL-EQ-DIST (spec not yet reviewed)
    intro hne r hr h
    obtain ⟨_, ⟨ν, rfl⟩, b₁, b₂, hle, hpure, hcond⟩ := h
    have hb₂le : b₂ ≤ r := le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle
    have hvb₂ : ✓ b₂ := valid_mono hb₂le hr
    set M : ValidIndexedPSpPm I Var Val := ⟨b₂, hvb₂⟩ with hM
    have hsupp : ∀ v, ν v ≠ 0 → v ix = v jy :=
      fun v hv => pmf_tsum_subtype_eq_one_iff.mp hpure v hv
    -- 🤖: The two coordinates have the same law, since they agree on the support of `ν`.
    have hmapeq : ν.map (fun v => v jy) = ν.map (fun v => v ix) := by
      ext w
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun v => ?_
      by_cases hv : ν v = 0
      · simp [hv]
      · rw [hsupp v hv]
    -- 🤖: Read off each marginal from the relational lifting.
    have hdi : ((fun s => s ix.1.2)⟨ix.1.1⟩ ~ (ν.map (fun v => v ix))) M.val := by
      refine hasDistribution_of_jointConditioning_map b₂ hvb₂ (C_Cons_supp ?_ b₂ hvb₂ hcond)
      exact fun v _ m _ hall => hall _ ⟨ix, rfl⟩
    have hdj : ((fun s => s jy.1.2)⟨jy.1.1⟩ ~ (ν.map (fun v => v ix))) M.val := by
      rw [← hmapeq]
      refine hasDistribution_of_jointConditioning_map b₂ hvb₂ (C_Cons_supp ?_ b₂ hvb₂ hcond)
      exact fun v _ m _ hall => hall _ ⟨jy, rfl⟩
    -- 🤖: Since the two indices differ, the resource splits between them.
    obtain ⟨B₁, B₂, hleB, hB₁, hB₂⟩ := exists_index_split M ix.1.1
    refine ⟨_, ⟨ν.map (fun v => v ix), rfl⟩, B₁.val, B₂.val, le_trans hleB hb₂le, ?_, ?_⟩
    · exact hasDistribution_transfer M B₁ hB₁ hdi
    · exact hasDistribution_transfer M B₂ (hB₂ jy.1.1 (Ne.symm hne)) hdj

-- ### RL-CONVEX

/-- 🤖: The body of a relational lifting is "convex" in the sense required by `C_Proj_marg`
and `C_Bind_Proj`: it can be recovered from any joint-conditioning modality whose
distribution is concentrated on a single valuation. -/
private lemma relationalLifting_body_conv {B : Type*} {X : Set (I × Var)}
    (a : X → Val) (ν : PMF ((X → Val) × B)) (hν : ∀ p ∈ ν.support, p.1 = a) :
    (𝒞⟨ν⟩ p; ∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = p.1 ix)⟨ix.1.1⟩⌉)
      ⊢ iprop(∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = a ix)⟨ix.1.1⟩⌉) := by
  intro r hr h
  rintro P ⟨ix, rfl⟩
  have h1 := C_For_All
    (Q := fun (q : (((X → Val) × B)) × X) =>
      ⌈(fun (s : Var → Val) => s q.2.1.2 = q.1.1 q.2)⟨q.2.1.1⟩⌉) r hr h _ ⟨ix, rfl⟩
  refine Sure_Convex r hr (C_Cons_supp ?_ r hr h1)
  intro p hp
  rw [hν p hp]
  exact fun _ _ hx => hx

set_option maxHeartbeats 1000000 in
theorem RL_Convex {α : Type} {X : Set (I × Var)} {μ : PMF α} {R : Set (X → Val)} :
  𝒞⟨μ⟩ v; ⌊R⌋ ⊢ ⌊R⌋ := by
    classical
    intro r hr h
    -- 🤖: Skolemise the existentially quantified distribution under the modality.
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := C_Skolem
      (Q := fun q : α × PMF (X → Val) => iprop(⌜ ∑' t : R, q.2 t = 1 ⌝ ∗
        𝒞⟨q.2⟩ v; ∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉)) r hr h
    -- 🤖: The pure side condition holds for every distribution in the range of the Skolem
    --     function that is actually used, i.e. over the support of `μ`.
    obtain ⟨m₀, κ₀, -, -, hcar⟩ := jointConditioning_elim hf
    have hpure : ∀ a ∈ μ.support, ∑' t : R, f a t = 1 := by
      intro a ha
      obtain ⟨b₁, b₂, hle, hp, hc⟩ := hcar ⟨a, ha⟩
      exact hp
    -- 🤖: Drop the pure conjunct, leaving two nested modalities.
    have hstrip : (𝒞⟨μ⟩ a; 𝒞⟨f a⟩ v;
        ∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉) r := by
      refine C_Cons_supp (fun a _ => ?_) r hr hf
      rintro m - ⟨c₁, c₂, hcle, -, hc₂⟩
      exact (jointConditioning (f a) _).upper'
        (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hcle) hc₂
    -- 🤖: Collapse the two modalities into a single one over the mixture `μ.bind f`.
    have hconv : ∀ (a : X → Val) (ν : PMF ((X → Val) × α)), (∀ p ∈ ν.support, p.1 = a) →
        (𝒞⟨ν⟩ p; ∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = p.1 ix)⟨ix.1.1⟩⌉)
          ⊢ iprop(∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = a ix)⟨ix.1.1⟩⌉) :=
      fun a ν hν => relationalLifting_body_conv a ν hν
    have hfinal : (𝒞⟨PMF.bind μ f⟩ v;
        ∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉) r :=
      C_Bind_Proj μ f
        (fun v => iprop(∀ (ix : X), ⌈(fun (s : Var → Val) => s ix.1.2 = v ix)⟨ix.1.1⟩⌉))
        hconv r hr hstrip
    -- 🤖: The mixture is still concentrated on `R`.
    have hsum : ∑' t : R, (PMF.bind μ f) (t : X → Val) = 1 := by
      have hterm : ∀ a : α, μ a * (∑' t : R, f a t) = μ a := by
        intro a
        by_cases ha : a ∈ μ.support
        · rw [hpure a ha, mul_one]
        · rw [PMF.mem_support_iff, not_not] at ha
          rw [ha, zero_mul]
      calc ∑' t : R, (PMF.bind μ f) (t : X → Val)
          = ∑' (t : R) (a : α), μ a * f a t := by simp only [PMF.bind_apply]
        _ = ∑' (a : α) (t : R), μ a * f a t := ENNReal.tsum_comm
        _ = ∑' a : α, μ a * ∑' t : R, f a t := by
              exact tsum_congr fun a => ENNReal.tsum_mul_left
        _ = ∑' a : α, μ a := tsum_congr hterm
        _ = 1 := PMF.tsum_coe μ
    exact ⟨_, ⟨PMF.bind μ f, rfl⟩, 1, r, (one_mul r).le, hsum, hfinal⟩

-- ### Relational liftings: reading off the law of the tracked variables

open Classical in
/-- 🤖: The state at index `i` reconstructed from a tuple of values for the tracked variables. -/
private def secAt (X : Set (I × Var)) (i : I) (v : X → Val) : Var → Val :=
  fun y => if h : (i, y) ∈ X then v ⟨(i, y), h⟩ else default

open Classical in
/-- 🤖: The restriction of a state to the variables tracked at index `i`. -/
private def stateAt (X : Set (I × Var)) (i : I) (s : Var → Val) : Var → Val :=
  fun y => if (i, y) ∈ X then s y else default

omit [Finite Var] [Countable Val] in
/-- 🤖: The probability space held at an index is monotone in the resource. -/
private lemma PSpace_mono {m₁ m₂ : ValidIndexedPSpPm I Var Val} (h : m₁.val ≤ m₂.val) (i : I) :
    m₁.PSpace i ≤ m₂.PSpace i := by
  have hle : (m₁.val i).1.1 ≤ (m₂.val i).1.1 := (h i).1
  rw [m₁.val_psp_eq_some i, m₂.val_psp_eq_some i] at hle
  exact WithTop.coe_le_coe.mp hle

open MeasureTheory Classical in
/-- 🤖: Elimination form of a relational lifting: it provides a distribution `μ` on tuples,
concentrated on the lifted relation, such that at every index `i` the tracked part of the state
is distributed according to the corresponding pushforward of `μ`; moreover the lifting of any
relation containing the support of `μ` holds on the same resource. -/
private lemma relationalLifting_elim {X : Set (I × Var)} {R : Set (X → Val)}
    {a : IndexedPSpPm I Var Val} (h : (⌊R⌋ : bProp I Var Val) a) :
    ∃ (μ : PMF (X → Val)) (m : ValidIndexedPSpPm I Var Val),
      m.val ≤ a ∧ (∀ v ∈ μ.support, v ∈ R)
      ∧ (∀ R' : Set (X → Val), (∀ v ∈ μ.support, v ∈ R') → (⌊R'⌋ : bProp I Var Val) a)
      ∧ ∀ i : I, ((stateAt X i)⟨i⟩ ~ (μ.map (secAt X i))) m.val := by
  obtain ⟨_, ⟨μ, rfl⟩, c₁, c₂, hle, hpure, hcond⟩ := h
  obtain ⟨m, κ, hown, hbind, hcar⟩ := jointConditioning_elim hcond
  refine ⟨μ, m, le_trans hown (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle),
    pmf_tsum_subtype_eq_one_iff.mp hpure,
    fun R' hR' => ⟨_, ⟨μ, rfl⟩, c₁, c₂, hle, pmf_tsum_subtype_eq_one_iff.mpr hR', hcond⟩,
    fun i => ?_⟩
  have hfib : ∀ v : μ.support, ∀ᵐ s ∂(κ.kernel i v), stateAt X i s = secAt X i v := by
    intro v
    have hcoord : ∀ y : Var,
        ∀ᵐ s ∂(κ.kernel i v), stateAt X i s y = secAt X i (v : X → Val) y := by
      intro y
      by_cases hy : (i, y) ∈ X
      · set Pv : ValidIndexedPSpPm I Var Val := ⟨_, jointConditioning_elem_valid m κ v⟩ with hPv
        have hPS : Pv.PSpace i = ⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩ :=
          ValidIndexedPSpPm.PSpace_of_some Pv i rfl
        have hae := almostSurely_ae Pv (hcar v _ ⟨(⟨(i, y), hy⟩ : X), rfl⟩)
        rw [hPS] at hae
        filter_upwards [hae] with s hs
        simp only [stateAt, secAt, if_pos hy, dif_pos hy]
        exact hs
      · filter_upwards with s
        simp only [stateAt, secAt, if_neg hy, dif_neg hy]
    haveI : Countable Var := Finite.to_countable
    filter_upwards [MeasureTheory.ae_all_iff.2 hcoord] with s hs
    exact funext hs
  obtain ⟨hae, hmap⟩ :=
    map_pmf_bind_of_ae_comp μ (κ.kernel i) (secAt X i) (stateAt X i) (κ.isProb i) hfib
  exact hasDistribution_intro m (by rw [hbind i]; exact hae) (by rw [hbind i]; exact hmap)

open MeasureTheory in
omit [Finite Var] [Countable Val] in
/-- 🤖: A random variable that is almost-everywhere measurable with respect to two independent
sub-spaces of a probability space is almost surely constant, i.e. its law is a point mass. -/
private lemma pmf_support_singleton_of_indep {C : Type*} {p q w W : PSpace (Var → Val)}
    (hw : w =ᵢ p ⊕ᵢ q) (hwW : w ≤ W) (hpW : p ≤ W) (hqW : q ≤ W)
    {E : (Var → Val) → C} {ρ : PMF C}
    (hp : @AEMeasurable _ _ ⊤ p.1.ms E p.1.μ) (hq : @AEMeasurable _ _ ⊤ q.1.ms E q.1.μ)
    (haeW : @AEMeasurable _ _ ⊤ W.1.ms E W.1.μ)
    (hmapW : @Measure.map _ _ W.1.ms ⊤ E W.1.μ = @PMF.toMeasure C ⊤ ρ) :
    ∃ c : C, ρ.support = {c} := by
  classical
  letI : MeasurableSpace C := ⊤
  obtain ⟨g₁, hg₁meas, hg₁ae⟩ := hp
  obtain ⟨g₂, hg₂meas, hg₂ae⟩ := hq
  have hsq : ∀ c : C, ρ c = ρ c * ρ c := by
    intro c
    have hρc : ρ c = W.1.μ (E ⁻¹' {c}) := by
      rw [← PMF.toMeasure_apply_singleton ρ c trivial, ← hmapW,
        Measure.map_apply_of_aemeasurable haeW (show MeasurableSet[⊤] {c} from trivial)]
    have hS₁ : (E ⁻¹' {c} : Set (Var → Val)) =ᵐ[W.1.μ] (g₁ ⁻¹' {c}) := by
      refine ae_eq_of_pspace_le hpW ?_
      filter_upwards [hg₁ae] with x hx
      exact congrArg (fun y => y ∈ ({c} : Set C)) hx
    have hS₂ : (E ⁻¹' {c} : Set (Var → Val)) =ᵐ[W.1.μ] (g₂ ⁻¹' {c}) := by
      refine ae_eq_of_pspace_le hqW ?_
      filter_upwards [hg₂ae] with x hx
      exact congrArg (fun y => y ∈ ({c} : Set C)) hx
    have hinter : (E ⁻¹' {c} : Set (Var → Val)) =ᵐ[W.1.μ]
        ((g₁ ⁻¹' {c} ∩ g₂ ⁻¹' {c} : Set (Var → Val))) := by
      have h := hS₁.inter hS₂
      rwa [Set.inter_self] at h
    have hmeas₁ : MeasurableSet[p.1.ms] (g₁ ⁻¹' {c}) := hg₁meas trivial
    have hmeas₂ : MeasurableSet[q.1.ms] (g₂ ⁻¹' {c}) := hg₂meas trivial
    have hmeasw : MeasurableSet[w.1.ms] (g₁ ⁻¹' {c} ∩ g₂ ⁻¹' {c}) := by
      rw [hw.1]
      exact MeasurableSet.inter (MeasurableSpace.measurableSet_generateFrom (Or.inl hmeas₁))
        (MeasurableSpace.measurableSet_generateFrom (Or.inr hmeas₂))
    calc ρ c = W.1.μ (g₁ ⁻¹' {c} ∩ g₂ ⁻¹' {c}) := by
            rw [hρc]; exact measure_congr hinter
      _ = w.1.μ (g₁ ⁻¹' {c} ∩ g₂ ⁻¹' {c}) := (MeasureOnSpace.le_preserves_measure hwW hmeasw).symm
      _ = p.1.μ (g₁ ⁻¹' {c}) * q.1.μ (g₂ ⁻¹' {c}) := hw.2 _ hmeas₁ _ hmeas₂
      _ = W.1.μ (g₁ ⁻¹' {c}) * W.1.μ (g₂ ⁻¹' {c}) := by
            rw [MeasureOnSpace.le_preserves_measure hpW hmeas₁,
              MeasureOnSpace.le_preserves_measure hqW hmeas₂]
      _ = ρ c * ρ c := by
            rw [hρc]
            exact congrArg₂ (· * ·) (measure_congr hS₁).symm (measure_congr hS₂).symm
  obtain ⟨c, hc⟩ := ρ.support_nonempty
  refine ⟨c, ?_⟩
  have hc1 : ρ c = 1 := by
    refine ((ENNReal.mul_right_inj hc (PMF.apply_ne_top ρ c)).mp ?_).symm
    rw [mul_one]
    exact hsq c
  exact (PMF.apply_eq_one_iff ρ c).mp hc1

-- ### RL-MERGE

theorem RL_Merge {X : Set (I × Var)} {R₁ R₂ : Set (X → Val)} :
  ⌊R₁⌋ ∗ ⌊R₂⌋ ⊢ ⌊ R₁ ∩ R₂ ⌋ := by
    intro r hr h
    obtain ⟨a₁, a₂, hle, h₁, h₂⟩ := h
    have hvw : valid (a₁ * a₂) := valid_mono hle hr
    have hva₁ : valid a₁ := valid_mono (IndexedPSpPm.le_of_mul_left I Val Var) hvw
    have hva₂ : valid a₂ := valid_mono (IndexedPSpPm.le_of_mul_right I Val Var) hvw
    set A₁ : ValidIndexedPSpPm I Var Val := ⟨a₁, hva₁⟩ with hA₁
    set A₂ : ValidIndexedPSpPm I Var Val := ⟨a₂, hva₂⟩ with hA₂
    set W : ValidIndexedPSpPm I Var Val := ⟨a₁ * a₂, hvw⟩ with hW
    obtain ⟨μ₁, m₁, hm₁, hsupp₁, hbuild₁, hlaw₁⟩ := relationalLifting_elim h₁
    obtain ⟨μ₂, m₂, hm₂, hsupp₂, -, hlaw₂⟩ := relationalLifting_elim h₂
    -- 🤖: At every index the tracked state is almost surely constant, since it is measurable
    --     with respect to both independent factors.
    have hconst : ∀ i : I, ∃ u : Var → Val,
        (∀ v ∈ μ₁.support, secAt X i v = u) ∧ (∀ v ∈ μ₂.support, secAt X i v = u) := by
      intro i
      have hwind : W.PSpace i =ᵢ (A₁.PSpace i) ⊕ᵢ (A₂.PSpace i) :=
        PSpace_mul_isIndependentProduct A₁ A₂ W rfl i
      have hpw : A₁.PSpace i ≤ W.PSpace i := PSpace.le_of_isIndependentProduct_left hwind
      have hqw : A₂.PSpace i ≤ W.PSpace i := PSpace.le_of_isIndependentProduct_right hwind
      obtain ⟨hae₁, -⟩ := hasDistribution_elim A₁
        (((stateAt X i)⟨i⟩ ~ (μ₁.map (secAt X i))).upper' hm₁ (hlaw₁ i))
      obtain ⟨hae₂, -⟩ := hasDistribution_elim A₂
        (((stateAt X i)⟨i⟩ ~ (μ₂.map (secAt X i))).upper' hm₂ (hlaw₂ i))
      obtain ⟨haeW₁, hmapW₁⟩ := hasDistribution_elim W
        (((stateAt X i)⟨i⟩ ~ (μ₁.map (secAt X i))).upper'
          (le_trans hm₁ (IndexedPSpPm.le_of_mul_left I Val Var)) (hlaw₁ i))
      obtain ⟨-, hmapW₂⟩ := hasDistribution_elim W
        (((stateAt X i)⟨i⟩ ~ (μ₂.map (secAt X i))).upper'
          (le_trans hm₂ (IndexedPSpPm.le_of_mul_right I Val Var)) (hlaw₂ i))
      rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ W i] at hmapW₁ hmapW₂
      have hlaws : μ₁.map (secAt X i) = μ₂.map (secAt X i) := by
        apply @PMF.toMeasure_injective (Var → Val) ⊤
        rw [← hmapW₁, ← hmapW₂]
      obtain ⟨u, hu⟩ := pmf_support_singleton_of_indep hwind (PSpace_mono (le_refl _) i) hpw hqw
        hae₁ hae₂ haeW₁ hmapW₁
      refine ⟨u, fun v hv => ?_, fun v hv => ?_⟩
      · have : secAt X i v ∈ (μ₁.map (secAt X i)).support :=
          (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩
        rw [hu] at this
        exact this
      · have : secAt X i v ∈ (μ₂.map (secAt X i)).support :=
          (PMF.mem_support_map_iff _ _ _).2 ⟨v, hv, rfl⟩
        rw [← hlaws, hu] at this
        exact this
    choose u hu₁ hu₂ using hconst
    set t : X → Val := fun ix => u ix.1.1 ix.1.2 with ht
    have heq₁ : ∀ v ∈ μ₁.support, v = t := by
      intro v hv
      refine funext (fun ix => ?_)
      have := congrFun (hu₁ ix.1.1 v hv) ix.1.2
      rw [secAt] at this
      simpa [ht, dif_pos ix.2, Prod.mk.eta] using this
    have heq₂ : ∀ v ∈ μ₂.support, v = t := by
      intro v hv
      refine funext (fun ix => ?_)
      have := congrFun (hu₂ ix.1.1 v hv) ix.1.2
      rw [secAt] at this
      simpa [ht, dif_pos ix.2, Prod.mk.eta] using this
    obtain ⟨v₁, hv₁⟩ := μ₁.support_nonempty
    obtain ⟨v₂, hv₂⟩ := μ₂.support_nonempty
    have htR₁ : t ∈ R₁ := (heq₁ v₁ hv₁) ▸ hsupp₁ v₁ hv₁
    have htR₂ : t ∈ R₂ := (heq₂ v₂ hv₂) ▸ hsupp₂ v₂ hv₂
    exact (⌊R₁ ∩ R₂⌋ : bProp I Var Val).upper'
      (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle)
      (hbuild₁ (R₁ ∩ R₂) (fun v hv => by rw [heq₁ v hv]; exact ⟨htR₁, htR₂⟩))

-- ### RL-SURE-MERGE

-- #### RL-SURE-MERGE: Helper lemmas

omit [Countable Val] [Inhabited Val] in
/-- 🤖: A state-dependent quantity only depends on the variables it is sensitive to: two states
agreeing on `pvar e` give the same value. (`Var` is finite, so only finitely many coordinates
have to be changed to pass from one state to the other.) -/
private lemma eval_eq_of_agree_on_pvar {A : Type*} (e : (Var → Val) → A) {s t : Var → Val}
    (h : ∀ y ∈ pvar e, s y = t y) : e s = e t := by
  classical
  have key : ∀ (u : Finset Var) (s : Var → Val), (∀ y, y ∉ u → s y = t y) →
      (∀ y ∈ u, y ∉ pvar e) → e s = e t := by
    intro u
    induction u using Finset.induction with
    | empty =>
      intro s hagree _
      rw [funext fun y => hagree y (by simp)]
    | insert y u hy ih =>
      intro s hagree hnp
      have hy' : y ∉ pvar e := hnp y (Finset.mem_insert_self _ _)
      have hstep : e s = e (Function.update s y (t y)) := by
        by_contra hc
        exact hy' ⟨s, t y, hc⟩
      refine hstep.trans (ih _ ?_ (fun z hz => hnp z (Finset.mem_insert_of_mem hz)))
      intro z hz
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [Function.update_of_ne hzy]
        exact hagree z (by simp [hzy, hz])
  haveI : Fintype Var := Fintype.ofFinite Var
  refine key (Finset.univ.filter (fun y => y ∉ pvar e)) s (fun y hy => ?_) (by simp)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
  exact h y hy

/- 🤖: The original statement of RL-SURE-MERGE is commented out below: it is not provable as
stated, because nothing relates the variable `x` to the variable set `X` of the relational
lifting. If `(i, x) ∉ X`, then the state `s` reconstructed from a tuple `v` in the conclusion
satisfies `s x = default`, while the hypothesis `⌈(fun s => s x = e s)⟨i⟩⌉` only constrains the
actual value of `x`, which the lifting does not track. Taking, for instance, `X = ∅`,
`R = Set.univ` and `e` a constant function with a value different from `default` yields a
satisfiable left-hand side and an unsatisfiable right-hand side (the conclusion would require
`∑' t : (∅ : Set (X → Val)), μ t = 1`). The corrected statement `RL_Sure_Merge` below adds the
missing hypothesis `(i, x) ∈ X`.

open Classical in
theorem RL_Sure_Merge {X : Set (I × Var)} {R : Set (X → Val)} {e : (Var → Val) → Val}
  {i : I} {x : Var}
  :
  pvar e ⊆ {var : Var | (i, var) ∈ X}
  → ⌊R⌋ ∗ ⌈(fun s => s x = e s)⟨i⟩⌉ ⊢
  ⌊R ∩ {v |
      let s : Var → Val :=
        fun x' => if h : (i, x') ∈ X then v ⟨(i, x'), h⟩ else default
      s x = e s
    }⌋ := by
      sorry -- TODO: Rule RL-SURE-MERGE proof
-/

-- #### RL-SURE-MERGE: Spec & Proof

open Classical in
/-- 🤖: Corrected statement of RL-SURE-MERGE: compared with the original rule, the hypothesis
`(i, x) ∈ X` has been added, without which the reconstructed state does not know the value of
`x` and the rule is false (see the comment above). -/
theorem RL_Sure_Merge {X : Set (I × Var)} {R : Set (X → Val)} {e : (Var → Val) → Val}
  {i : I} {x : Var} (hxX : (i, x) ∈ X) -- TODO: Review AI-changed spec (`hxX` added)
  :
  pvar e ⊆ {var : Var | (i, var) ∈ X}
  → ⌊R⌋ ∗ ⌈(fun s => s x = e s)⟨i⟩⌉ ⊢
  ⌊R ∩ {v |
      let s : Var → Val :=
        fun x' => if h : (i, x') ∈ X then v ⟨(i, x'), h⟩ else default
      s x = e s
    }⌋ := by
      intro he r hr h
      obtain ⟨a₁, a₂, hle, hlift, hsure⟩ := h
      set M : ValidIndexedPSpPm I Var Val := ⟨r, hr⟩ with hM
      -- 🤖: The sure assertion transfers to the whole resource.
      have hsureM : ∀ᵐ s ∂(M.PSpace i).1.μ, s x = e s :=
        almostSurely_ae M ((almostSurely (fun s => s x = e s) i).upper'
          (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) hsure)
      obtain ⟨_, ⟨μ, rfl⟩, c₁, c₂, hle', hpure, hcond⟩ := hlift
      obtain ⟨m, κ, hown, hbind, hcar⟩ := jointConditioning_elim hcond
      set sec : (X → Val) → (Var → Val) :=
        fun v x' => if h : (i, x') ∈ X then v ⟨(i, x'), h⟩ else default with hsec
      set E : (Var → Val) → (Var → Val) :=
        fun s x' => if (i, x') ∈ X then s x' else default with hEdef
      -- 🤖: On each fibre of the conditioning, `E` is the state reconstructed from the tuple.
      have hfib : ∀ v : μ.support, ∀ᵐ s ∂(κ.kernel i v), E s = sec v := by
        intro v
        have hcoord : ∀ y : Var, ∀ᵐ s ∂(κ.kernel i v), E s y = sec (v : X → Val) y := by
          intro y
          by_cases hy : (i, y) ∈ X
          · set Pv : ValidIndexedPSpPm I Var Val := ⟨_, jointConditioning_elem_valid m κ v⟩
              with hPv
            have hPS : Pv.PSpace i = ⟨⟨m.ms i, κ.kernel i v⟩, κ.isProb i v⟩ :=
              ValidIndexedPSpPm.PSpace_of_some Pv i rfl
            have hone := hcar v _ ⟨(⟨(i, y), hy⟩ : X), rfl⟩
            have hae := almostSurely_ae Pv hone
            rw [hPS] at hae
            filter_upwards [hae] with s hs
            rw [hEdef, hsec]
            simp only [if_pos hy, dif_pos hy]
            exact hs
          · rw [hEdef, hsec]
            filter_upwards with s
            simp only [if_neg hy, dif_neg hy]
        haveI : Countable Var := Finite.to_countable
        filter_upwards [MeasureTheory.ae_all_iff.2 hcoord] with s hs
        exact funext hs
      obtain ⟨hae, hmap⟩ := map_pmf_bind_of_ae_comp μ (κ.kernel i) sec E (κ.isProb i) hfib
      have hdist : (E⟨i⟩ ~ (μ.map sec)) m.val :=
        hasDistribution_intro m (by rw [hbind i]; exact hae) (by rw [hbind i]; exact hmap)
      have hleM : m.val ≤ r :=
        le_trans hown (le_trans (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle')
          (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle))
      obtain ⟨haeM, hmapM⟩ :=
        hasDistribution_elim M ((E⟨i⟩ ~ (μ.map sec)).upper' hleM hdist)
      rw [ValidIndexedPSpPm.map_μ_eq_map_PSpace_μ M i E] at hmapM
      -- 🤖: The sure event is an event about `E`, hence has probability one for the law of `E`.
      set T : Set (Var → Val) := {u | u x = e u} with hT
      have hpre : E ⁻¹' T = {s | s x = e s} := by
        ext s
        have hEx : E s x = s x := by simp only [hEdef, if_pos hxX]
        have hEe : e (E s) = e s := by
          refine eval_eq_of_agree_on_pvar e (fun y hy => ?_)
          have hy' : (i, y) ∈ X := he hy
          simp only [hEdef, if_pos hy']
        simp only [hT, Set.mem_preimage, Set.mem_setOf_eq, hEx, hEe]
      have hTone : (@PMF.toMeasure (Var → Val) ⊤ (μ.map sec)) T = 1 := by
        haveI : IsProbabilityMeasure (M.PSpace i).1.μ := (M.PSpace i).2
        rw [← hmapM, Measure.map_apply_of_aemeasurable haeM
          (show @MeasurableSet _ (⊤ : MeasurableSpace (Var → Val)) T from trivial), hpre,
          ← MeasureTheory.measure_univ (μ := (M.PSpace i).1.μ)]
        refine MeasureTheory.measure_congr ?_
        filter_upwards [hsureM] with s hs
        exact propext (iff_of_true hs trivial)
      have hsupp : ∀ u ∈ (μ.map sec).support, u ∈ T := by
        refine pmf_tsum_subtype_eq_one_iff.mp ?_
        letI : MeasurableSpace (Var → Val) := ⊤
        rw [tsum_subtype, ← PMF.toMeasure_apply (μ.map sec) (show MeasurableSet T from trivial)]
        exact hTone
      -- 🤖: Hence every tuple in the support of `μ` satisfies the extra condition.
      have hsecT : ∀ v ∈ μ.support, sec v ∈ T := fun v hv =>
        hsupp _ ((PMF.mem_support_map_iff sec μ (sec v)).2 ⟨v, hv, rfl⟩)
      refine ⟨_, ⟨μ, rfl⟩, c₁, c₂,
        le_trans hle' (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle), ?_, hcond⟩
      refine pmf_tsum_subtype_eq_one_iff.mpr (fun v hv => ?_)
      exact ⟨pmf_tsum_subtype_eq_one_iff.mp hpure v hv, hsecT v hv⟩

-- ### COUPLING

-- #### COUPLING: Helper lemmas

open MeasureTheory Classical in
/-- 🤖: Binding a pushed-forward `PMF` with a kernel is the same as binding the original `PMF`
with the kernel precomposed with the pushforward map. -/
private lemma pmf_map_bind_eq {A B Ω : Type*} {ms : MeasurableSpace Ω}
    (μ : PMF A) (f : A → B) (k : B → @Measure Ω ms) :
    @Measure.bind A Ω ⊤ ms (@PMF.toMeasure A ⊤ μ) (fun a => k (f a))
      = @Measure.bind B Ω ⊤ ms (@PMF.toMeasure B ⊤ (μ.map f)) k := by
  refine @Measure.ext _ ms _ _ fun s hs => ?_
  rw [pmf_bind_apply_tsum' μ (fun a => k (f a)) hs, pmf_bind_apply_tsum' (μ.map f) k hs]
  have hstep : ∀ b : B,
      (μ.map f) b * (k b) s = ∑' a : A, (if b = f a then μ a * (k (f a)) s else 0) := by
    intro b
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    by_cases hb : b = f a
    · rw [if_pos hb, if_pos hb, hb]
    · rw [if_neg hb, if_neg hb, zero_mul]
  rw [tsum_congr hstep, ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  simp

-- #### COUPLING: Spec & Proof

set_option maxHeartbeats 1000000 in
open Classical in
theorem Coupling
    {i₁ i₂ : I} {x₁ x₂ : Var} {R : Set (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val)}
    {μ₁ μ₂ : PMF Val} {μ : PMF (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val)}
    (h : i₁ ≠ i₂)
    (h₁ : (fun v ↦ ∑' σ : {σ : (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val) | σ ⟨(i₁, x₁), by simp⟩ = v}, μ σ) = μ₁)
    (h₂ : (fun v ↦ ∑' σ : {σ : (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val) | σ ⟨(i₂, x₂), by simp⟩ = v}, μ σ) = μ₂)
    (hR : ∑' σ : R, μ σ.1 = 1)
  : (fun s ↦ s x₁)⟨i₁⟩ ~ μ₁ ∗ (fun s ↦ s x₂)⟨i₂⟩ ~ μ₂ ⊢ ⌊ R ⌋ := by
    intro r hr hsep
    obtain ⟨b₁, b₂, hle, hda, hdb⟩ := hsep
    have hmem₁ : ((i₁, x₁) : I × Var) ∈ ({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) := by simp
    have hmem₂ : ((i₂, x₂) : I × Var) ∈ ({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) := by simp
    -- 🤖: The two coordinate projections of the coupling.
    let ix₁ : ({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) := ⟨(i₁, x₁), hmem₁⟩
    let ix₂ : ({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) := ⟨(i₂, x₂), hmem₂⟩
    -- 🤖: The hypotheses `h₁`/`h₂` say exactly that `μ₁`/`μ₂` are the marginals of `μ`.
    have hmarg : ∀ (ix : ({(i₁, x₁), (i₂, x₂)} : Set (I × Var))) (ν : PMF Val),
        (fun v ↦ ∑' σ : {σ : (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val) | σ ix = v}, μ σ)
          = ν → PMF.map (fun σ => σ ix) μ = ν := by
      intro ix ν hν
      refine PMF.ext fun v => ?_
      have hv : ∑' σ : {σ : (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val) | σ ix = v}, μ σ
          = ν v := congrFun hν v
      rw [PMF.map_apply, ← hv, tsum_subtype]
      refine tsum_congr fun a => ?_
      rw [Set.indicator_apply]
      by_cases hva : v = a ix
      · rw [if_pos hva, if_pos (show a ∈ {σ | σ ix = v} from hva.symm)]
      · rw [if_neg hva, if_neg (fun hc : a ∈ {σ | σ ix = v} => hva hc.symm)]
    have hm₁ : PMF.map (fun σ => σ ix₁) μ = μ₁ := hmarg ix₁ μ₁ h₁
    have hm₂ : PMF.map (fun σ => σ ix₂) μ = μ₂ := hmarg ix₂ μ₂ h₂
    -- 🤖: Both marginal assertions hold on the whole resource, by upward closure.
    have hd₁ : ((fun s : Var → Val => s x₁)⟨i₁⟩ ~ μ₁) r :=
      (hasDistribution (fun s : Var → Val => s x₁) i₁ μ₁).upper'
        (le_trans (IndexedPSpPm.le_of_mul_left I Val Var) hle) hda
    have hd₂ : ((fun s : Var → Val => s x₂)⟨i₂⟩ ~ μ₂) r :=
      (hasDistribution (fun s : Var → Val => s x₂) i₂ μ₂).upper'
        (le_trans (IndexedPSpPm.le_of_mul_right I Val Var) hle) hdb
    set m : ValidIndexedPSpPm I Var Val := ⟨r, hr⟩ with hm
    obtain ⟨κ₁, hbind₁, hae₁, -⟩ := exists_fibre_kernel m hd₁
    obtain ⟨κ₂, hbind₂, hae₂, -⟩ := exists_fibre_kernel m hd₂
    -- 🤖: Glue the two fibre kernels along the two coordinates of the coupling.
    have hprob : ∀ (j : I) (σ : ({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val),
        IsProbabilityMeasure (if j = i₁ then κ₁.kernel j (σ ix₁)
          else if j = i₂ then κ₂.kernel j (σ ix₂) else m.μ j) := by
      intro j σ
      split_ifs
      · exact κ₁.isProb _ _
      · exact κ₂.isProb _ _
      · exact mu_isProb m j
    let κ : CompatibleKernel (({(i₁, x₁), (i₂, x₂)} : Set (I × Var)) → Val) m :=
      { kernel := fun j σ => if j = i₁ then κ₁.kernel j (σ ix₁)
          else if j = i₂ then κ₂.kernel j (σ ix₂) else m.μ j
        isProb := hprob
        isComp := fun j σ => compat_of_ms m j _ (hprob j σ) }
    have hker₁ : κ.kernel i₁ = fun σ => κ₁.kernel i₁ (σ ix₁) := by
      funext σ
      show (if i₁ = i₁ then _ else _) = _
      rw [if_pos rfl]
    have hker₂ : κ.kernel i₂ = fun σ => κ₂.kernel i₂ (σ ix₂) := by
      funext σ
      show (if i₂ = i₁ then _ else if i₂ = i₂ then _ else _) = _
      rw [if_neg (Ne.symm h), if_pos rfl]
    have hkerelse : ∀ j : I, j ≠ i₁ → j ≠ i₂ → κ.kernel j = fun _ => m.μ j := by
      intro j hj₁ hj₂
      funext σ
      show (if j = i₁ then _ else if j = i₂ then _ else _) = _
      rw [if_neg hj₁, if_neg hj₂]
    -- 🤖: The glued kernel disintegrates `m` along `μ` at every index.
    have hbind : ∀ j : I, m.μ j = Measure.bind (mα := ⊤) (mβ := m.ms j) μ (κ.kernel j) := by
      intro j
      by_cases hj₁ : j = i₁
      · subst hj₁
        rw [hker₁, pmf_map_bind_eq μ (fun σ => σ ix₁) (κ₁.kernel j), hm₁]
        exact hbind₁ j
      by_cases hj₂ : j = i₂
      · subst hj₂
        rw [hker₂, pmf_map_bind_eq μ (fun σ => σ ix₂) (κ₂.kernel j), hm₂]
        exact hbind₂ j
      rw [hkerelse j hj₁ hj₂, const_bind_top]
    -- 🤖: Each coordinate of a point of the coupling lies in the corresponding marginal support.
    have hsupp₁ : ∀ σ : μ.support, (σ : _ → Val) ix₁ ∈ μ₁.support := by
      intro σ
      rw [← hm₁, PMF.mem_support_map_iff]
      exact ⟨σ, σ.2, rfl⟩
    have hsupp₂ : ∀ σ : μ.support, (σ : _ → Val) ix₂ ∈ μ₂.support := by
      intro σ
      rw [← hm₂, PMF.mem_support_map_iff]
      exact ⟨σ, σ.2, rfl⟩
    -- 🤖: `X` has exactly the two elements `ix₁` and `ix₂`.
    have hix : ∀ ix : ({(i₁, x₁), (i₂, x₂)} : Set (I × Var)), ix = ix₁ ∨ ix = ix₂ := by
      rintro ⟨q, hq⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- 🤖: In the fibre over `σ`, every variable of `X` surely takes the value `σ` assigns it.
    have hcar : ∀ σ : μ.support,
        (iprop(∀ (ix : ({(i₁, x₁), (i₂, x₂)} : Set (I × Var))),
          ⌈(fun (s : Var → Val) => s ix.1.2 = (σ : _ → Val) ix)⟨ix.1.1⟩⌉) : bProp I Var Val)
          (κ.point (σ : _ → Val)) := by
      intro σ p hp
      obtain ⟨ix, rfl⟩ := hp
      have hvalid := jointConditioning_elem_valid m κ (σ : _ → Val)
      rcases hix ix with rfl | rfl
      · refine almostSurely_intro ⟨_, hvalid⟩ ?_
        rw [ValidIndexedPSpPm.PSpace_of_some ⟨_, hvalid⟩ _ rfl]
        show ∀ᵐ s ∂(κ.kernel i₁ (σ : _ → Val)), s x₁ = (σ : _ → Val) ix₁
        rw [show κ.kernel i₁ (σ : _ → Val) = κ₁.kernel i₁ ((σ : _ → Val) ix₁) from
          congrFun hker₁ _]
        exact hae₁ ⟨_, hsupp₁ σ⟩
      · refine almostSurely_intro ⟨_, hvalid⟩ ?_
        rw [ValidIndexedPSpPm.PSpace_of_some ⟨_, hvalid⟩ _ rfl]
        show ∀ᵐ s ∂(κ.kernel i₂ (σ : _ → Val)), s x₂ = (σ : _ → Val) ix₂
        rw [show κ.kernel i₂ (σ : _ → Val) = κ₂.kernel i₂ ((σ : _ → Val) ix₂) from
          congrFun hker₂ _]
        exact hae₂ ⟨_, hsupp₂ σ⟩
    exact ⟨_, ⟨μ, rfl⟩, 1, r, (one_mul r).le, hR,
      jointConditioning_intro m κ (le_refl _) hbind hcar⟩

-- # Derived WP rules (see Fig. 12)

-- TODO: Shallow embedding

-- ### WP-LOOP-0

-- TODO: Rule WP-LOOP-0 spec+proof

-- ### WP-LOOP-LOCKSTEP

-- TODO: Rule WP-LOOP-LOCKSTEP spec+proof

-- ### WP-RL-ASSIGN

-- TODO: Rule WP-RL-ASSIGN spec+proof

-- ### WP-IF-UNARY

-- TODO: Rule WP-IF-UNARY spec+proof

end BluebellRules

end Bluebell

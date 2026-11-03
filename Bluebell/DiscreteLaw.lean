import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
🤖: # Laws of discretely distributed random variables

This file collects generic measure-theoretic facts about random variables whose law is a
`PMF`, i.e. whose pushforward measure (taken with respect to the discrete σ-algebra `⊤` on
the codomain) is `PMF.toMeasure`.

The main results are:

* `MeasureTheory.measure_eq_tsum_singletons`: the measure of a countable set is the sum of
  the measures of its singletons;
* `PMF.toMeasure_eq_of_apply_singleton`: a probability measure on the discrete σ-algebra is
  determined by its values on singletons as soon as those match a `PMF`;
* `PMF.exists_measurable_support_valued`: a random variable whose law is a `PMF` has a
  genuinely measurable, support-valued modification;
* `Measurable.prod_mk_top_of_countable_range`: a pair of measurable maps with countable range
  is measurable for the discrete σ-algebra on the product.
-/

open MeasureTheory

namespace MeasureTheory

variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

/-- 🤖: The measure of a countable set is the sum of the measures of its singletons. -/
theorem measure_eq_tsum_singletons (ξ : Measure C) {s : Set C} (hs : s.Countable) :
    ξ s = ∑' c : s, ξ {(c : C)} := by
  conv_lhs => rw [← Set.biUnion_of_singleton s]
  exact measure_biUnion hs
    (fun a _ b _ hab => by simpa [Set.disjoint_singleton] using hab)
    (fun b _ => measurableSet_singleton b)

end MeasureTheory

namespace PMF

variable {C : Type*}

/-- 🤖: A probability measure on the discrete σ-algebra which agrees with a `PMF` on singletons
is the measure induced by that `PMF`. -/
theorem toMeasure_eq_of_apply_singleton (ξ : @Measure C ⊤) [IsProbabilityMeasure ξ]
    (ρ : PMF C) (h : ∀ c, ξ {c} = ρ c) : ξ = @PMF.toMeasure C ⊤ ρ := by
  letI : MeasurableSpace C := ⊤
  haveI : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
  have hcount : ρ.support.Countable := ρ.support_countable
  have hmass : ∀ s : Set C, s.Countable → ξ s = ∑' c : s, ρ c := by
    intro s hs
    rw [measure_eq_tsum_singletons ξ hs]
    exact tsum_congr fun c => h c
  have hsupp : ξ ρ.support = 1 := by
    rw [hmass _ hcount]
    exact (tsum_subtype_eq_of_support_subset (fun x hx => hx)).trans ρ.tsum_coe
  have hcompl : ξ ρ.supportᶜ = 0 := by
    have htot := measure_add_measure_compl (μ := ξ) (s := ρ.support) trivial
    rw [hsupp, measure_univ] at htot
    simpa using htot
  refine @Measure.ext C ⊤ _ _ (fun s _ => ?_)
  have hdiff : ξ (s \ ρ.support) = 0 :=
    measure_mono_null (fun x hx => hx.2) hcompl
  have hsplit : ξ (s ∩ ρ.support) + ξ (s \ ρ.support) = ξ s :=
    measure_inter_add_sdiff s trivial
  rw [hdiff, add_zero] at hsplit
  rw [← hsplit, hmass _ (hcount.mono Set.inter_subset_right),
    PMF.toMeasure_apply ρ trivial]
  have hsub : Function.support (s.indicator (ρ : C → ENNReal)) ⊆ s ∩ ρ.support := by
    intro c hc
    simp only [Function.mem_support] at hc
    by_cases hcs : c ∈ s
    · exact ⟨hcs, by simpa [hcs] using hc⟩
    · simp [hcs] at hc
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hsub)
  exact tsum_congr fun c => (Set.indicator_of_mem c.2.1 _).symm

/-- 🤖: A random variable whose law (for the discrete σ-algebra on the codomain) is the `PMF` `ρ`
admits a measurable modification taking values in the support of `ρ`. -/
theorem exists_measurable_support_valued {Ω : Type*} {ms : MeasurableSpace Ω}
    (ν : Measure Ω) {f : Ω → C} {ρ : PMF C}
    (hf : @AEMeasurable Ω C ⊤ ms f ν)
    (hmap : @Measure.map Ω C ms ⊤ f ν = @PMF.toMeasure C ⊤ ρ) :
    ∃ g : Ω → C, @Measurable Ω C ms ⊤ g ∧ (∀ x, g x ∈ ρ.support) ∧ f =ᵐ[ν] g := by
  classical
  letI : MeasurableSpace C := ⊤
  obtain ⟨g₀, hg₀meas, hg₀ae⟩ := hf
  obtain ⟨c₀, hc₀⟩ := ρ.support_nonempty
  have hmap₀ : @Measure.map Ω C ms ⊤ g₀ ν = @PMF.toMeasure C ⊤ ρ := by
    rw [← hmap]
    exact (Measure.map_congr hg₀ae).symm
  have hnull : ν (g₀ ⁻¹' ρ.supportᶜ) = 0 := by
    have hmeas : @MeasurableSet C ⊤ ρ.supportᶜ := trivial
    have := hg₀meas hmeas
    have happly : (@Measure.map Ω C ms ⊤ g₀ ν) ρ.supportᶜ = ν (g₀ ⁻¹' ρ.supportᶜ) :=
      Measure.map_apply hg₀meas hmeas
    rw [hmap₀] at happly
    rw [← happly, PMF.toMeasure_apply_eq_zero_iff ρ hmeas]
    exact disjoint_compl_right
  have hae_supp : ∀ᵐ x ∂ν, g₀ x ∈ ρ.support := by
    rw [MeasureTheory.ae_iff]
    exact hnull
  refine ⟨fun x => if g₀ x ∈ ρ.support then g₀ x else c₀, ?_, ?_, ?_⟩
  · intro U _
    by_cases hc₀U : c₀ ∈ U
    · have hpre : (fun x => if g₀ x ∈ ρ.support then g₀ x else c₀) ⁻¹' U
          = g₀ ⁻¹' (U ∩ ρ.support) ∪ g₀ ⁻¹' ρ.supportᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hx : g₀ x ∈ ρ.support
        · rw [if_pos hx]; tauto
        · rw [if_neg hx]; tauto
      rw [hpre]
      exact (hg₀meas trivial).union (hg₀meas trivial)
    · have hpre : (fun x => if g₀ x ∈ ρ.support then g₀ x else c₀) ⁻¹' U
          = g₀ ⁻¹' (U ∩ ρ.support) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff]
        by_cases hx : g₀ x ∈ ρ.support
        · rw [if_pos hx]; tauto
        · rw [if_neg hx]; tauto
      rw [hpre]
      exact hg₀meas trivial
  · intro x
    dsimp only
    by_cases hx : g₀ x ∈ ρ.support
    · rw [if_pos hx]; exact hx
    · rw [if_neg hx]; exact hc₀
  · filter_upwards [hg₀ae, hae_supp] with x hx hx'
    rw [hx, if_pos hx']

end PMF

namespace Measurable

/-- 🤖: A pair of maps that are measurable for the discrete σ-algebra on their codomains and take
values in countable sets is measurable for the discrete σ-algebra on the product. -/
theorem prod_mk_top_of_countable_range {Ω A B : Type*} {ms : MeasurableSpace Ω}
    {S₁ : Set A} {S₂ : Set B} (hS₁ : S₁.Countable) (hS₂ : S₂.Countable)
    {g₁ : Ω → A} {g₂ : Ω → B}
    (h₁ : @Measurable Ω A ms ⊤ g₁) (h₂ : @Measurable Ω B ms ⊤ g₂)
    (hr₁ : ∀ x, g₁ x ∈ S₁) (hr₂ : ∀ x, g₂ x ∈ S₂) :
    @Measurable Ω (A × B) ms ⊤ (fun x => (g₁ x, g₂ x)) := by
  intro U _
  have hUcount : (U ∩ S₁ ×ˢ S₂).Countable := (hS₁.prod hS₂).mono Set.inter_subset_right
  have hpre : (fun x => (g₁ x, g₂ x)) ⁻¹' U
      = ⋃ p ∈ (U ∩ S₁ ×ˢ S₂), (g₁ ⁻¹' {p.1} ∩ g₂ ⁻¹' {p.2}) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_biUnion (⟨hx, hr₁ x, hr₂ x⟩ : (g₁ x, g₂ x) ∈ U ∩ S₁ ×ˢ S₂) ⟨rfl, rfl⟩
    · rintro hx
      obtain ⟨p, hp, hx₁, hx₂⟩ := Set.mem_iUnion₂.mp hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
      simpa [hx₁, hx₂] using hp.1
  rw [hpre]
  exact MeasurableSet.biUnion hUcount fun p _ => (h₁ trivial).inter (h₂ trivial)

end Measurable

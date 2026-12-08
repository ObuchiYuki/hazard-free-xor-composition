import HazardFree.Statement

/-!
# Challenge file

The main theorems, stated on top of `Statement.lean` alone, with `sorry`.
This file is imported by nothing. `Axioms.lean` checks that the proved
theorems have exactly these types (`example : <type> := <proved theorem>`).

Theorem S and Corollary S′ appear only as implications from the hypothesis
`HastadShrinkage` (a formal reading of Håstad 1998, Theorem 7.1); they are not
proved unconditionally.
-/

namespace HazardFree

/-- Lemma R (refinement in a one-hole context preserves hazard-freeness). -/
theorem lemmaR_ctx {ι : Type} {C : Ctx ι} {A B : Formula ι} {h : (ι → Bool) → Bool}
    (hF : IsHF (C.fill A) h) (hAB : Refines A B) : IsHF (C.fill B) h := sorry

/-- Corollary 4.3: Håstad's rules applied after a restriction keep hazard-freeness. -/
theorem hastad_restrict_isHF {ι : Type} [DecidableEq ι] {F G : Formula ι}
    {h : (ι → Bool) → Bool} (hF : IsHF F h) (ρ : ι → Option Bool)
    (hr : Reduces (F.restrict ρ) G) :
    IsHF G (restrictFn h ρ) ∧ (∀ α, G.eval α = (F.restrict ρ).eval α) ∧
      G.litLeaves ≤ F.litLeaves := sorry

/-- Corollary W′ (no external theorem). -/
theorem corWPrime : CorWPrime := sorry

/-- Theorem W (no external theorem). -/
theorem theoremW : TheoremW := sorry

/-- Theorem W and Corollary W′ for the syntax with internal negations. -/
theorem theoremW_sizeFu : TheoremW_sizeFu := sorry
theorem corWPrime_raw : CorWPrime_raw := sorry

/-- The inequality in the form of the question (size replaced by hazard-free size
in all three places), for the quantity exactly as defined by London Arazi and Shpilka. -/
theorem theoremW_question : TheoremW_question := sorry
theorem theoremW_questionA : TheoremW_questionA := sorry

/-- The quantities agree for non-constant functions. -/
theorem sizeFuA_eq_Lhf {ι : Type} [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool}
    (hnc : ¬ IsConstFn g) : sizeFuA g = Lhf g := sorry

/-- Restricted functions: all variables vs. live variables only. -/
theorem Lhf_restrictFn_eq_restrictSubFn {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) :
    Lhf (restrictFn h ρ) = Lhf (restrictSubFn h ρ) := sorry

/-- Theorem S and Corollary S′, conditional on the hypothesis `HastadShrinkage`. -/
theorem theoremS_of_hastad (hH : HastadShrinkage) : TheoremS := sorry
theorem corSPrime_of_hastad (hH : HastadShrinkage) : CorSPrime := sorry
theorem theoremS_sizeFu_of_hastad (hH : HastadShrinkage) : TheoremS_sizeFu := sorry
theorem theoremS_sizeFuA_of_hastad (hH : HastadShrinkage) : TheoremS_sizeFuA := sorry
theorem corSPrime_sizeFu_of_hastad (hH : HastadShrinkage) : CorSPrime_sizeFu := sorry

end HazardFree

import HazardFree.TestsHF
import HazardFree.CheckW4

/-!
# Axiom audit and statement check

1. The proved main theorems have exactly the types stated in `Challenge.lean`
   (which is built on `Statement.lean` alone).
2. `#print axioms` for the main theorems and for the supporting lemmas.
   Expected: only `propext`, `Classical.choice`, `Quot.sound` (or a subset).
-/

open HazardFree

/-! ## 1. Types of the main theorems (same text as in `Challenge.lean`) -/

example : ∀ {ι : Type} {C : Ctx ι} {A B : Formula ι} {h : (ι → Bool) → Bool},
    IsHF (C.fill A) h → Refines A B → IsHF (C.fill B) h := @lemmaR_ctx
example : ∀ {ι : Type} [DecidableEq ι] {F G : Formula ι} {h : (ι → Bool) → Bool},
    IsHF F h → ∀ (ρ : ι → Option Bool), Reduces (F.restrict ρ) G →
    IsHF G (restrictFn h ρ) ∧ (∀ α, G.eval α = (F.restrict ρ).eval α) ∧
      G.litLeaves ≤ F.litLeaves := @hastad_restrict_isHF
example : CorWPrime := corWPrime
example : TheoremW := theoremW
example : TheoremW_sizeFu := theoremW_sizeFu
example : CorWPrime_raw := corWPrime_raw
example : TheoremW_question := theoremW_question
example : TheoremW_questionA := theoremW_questionA
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool},
    ¬ IsConstFn g → sizeFuA g = Lhf g := @sizeFuA_eq_Lhf
example : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool)
    (ρ : ι → Option Bool), Lhf (restrictFn h ρ) = Lhf (restrictSubFn h ρ) :=
  @Lhf_restrictFn_eq_restrictSubFn
example : HastadShrinkage → TheoremS := theoremS_of_hastad
example : HastadShrinkage → CorSPrime := corSPrime_of_hastad
example : HastadShrinkage → TheoremS_sizeFu := theoremS_sizeFu_of_hastad
example : HastadShrinkage → TheoremS_sizeFuA := theoremS_sizeFuA_of_hastad
example : HastadShrinkage → CorSPrime_sizeFu := corSPrime_sizeFu_of_hastad

/-! ## 2. Axioms of the main theorems -/

#print axioms HazardFree.lemmaR_ctx
#print axioms HazardFree.hastad_restrict_isHF
#print axioms HazardFree.corWPrime
#print axioms HazardFree.theoremW
#print axioms HazardFree.theoremW_sizeFu
#print axioms HazardFree.corWPrime_raw
#print axioms HazardFree.theoremW_question
#print axioms HazardFree.theoremW_questionA
#print axioms HazardFree.sizeFuA_eq_Lhf
#print axioms HazardFree.Lhf_restrictFn_eq_restrictSubFn
#print axioms HazardFree.theoremS_of_hastad
#print axioms HazardFree.corSPrime_of_hastad
#print axioms HazardFree.theoremS_sizeFu_of_hastad
#print axioms HazardFree.theoremS_sizeFuA_of_hastad
#print axioms HazardFree.corSPrime_sizeFu_of_hastad

/-! ## 3. Axioms of supporting lemmas -/

#print axioms HazardFree.Formula.eval_mono
#print axioms HazardFree.sound
#print axioms HazardFree.isHF_iff
#print axioms HazardFree.isHF_of_refines
#print axioms HazardFree.refines_const
#print axioms HazardFree.refines_var
#print axioms HazardFree.refines_nvar
#print axioms HazardFree.Repl.refines
#print axioms HazardFree.lemmaR
#print axioms HazardFree.lemmaR_ctx
#print axioms HazardFree.lemmaR_const
#print axioms HazardFree.lemmaR_var
#print axioms HazardFree.lemmaR_nvar
#print axioms HazardFree.hfExt_restrict
#print axioms HazardFree.isHF_restrict
#print axioms HazardFree.Step.refines
#print axioms HazardFree.Step.leaves_le
#print axioms HazardFree.Reduces.refines
#print axioms HazardFree.hastad_restrict_isHF
#print axioms HazardFree.Tests.consensus_removal_creates_hazard
#print axioms HazardFree.Tests.consensus_removal_not_refinement
#print axioms HazardFree.Tests.P1b_reduces
#print axioms HazardFree.Tests.P1b_reverse_creates_hazard
#print axioms HazardFree.Tests.P1a_reverse_creates_hazard
#print axioms HazardFree.hsimp_reduces
#print axioms HazardFree.hastadRestrict_isHF
#print axioms HazardFree.Tests.F6_restrict_select_one
#print axioms HazardFree.Tests.F6_restrict_select_zero
#print axioms HazardFree.Tests.P1b_hsimp
#print axioms HazardFree.Tests.F6_isHF
#print axioms HazardFree.Tests.G4_check_fails
#print axioms HazardFree.Tests.F6_restrict_select_one_isHF'
#print axioms HazardFree.hfExt_compose
#print axioms HazardFree.isHF_compose
#print axioms HazardFree.hfExt_subcube
#print axioms HazardFree.block_extract
#print axioms HazardFree.block_extract_unrestricted
#print axioms HazardFree.oneLiveLiteral_xorFin
#print axioms HazardFree.xorFin_test
#print axioms HazardFree.hf_xor_block
#print axioms HazardFree.hf_xor_lower
#print axioms HazardFree.Ctx.eval_fill_decomp
#print axioms HazardFree.isHF_balanced
#print axioms HazardFree.corWPrime_of
#print axioms HazardFree.repl_charge
#print axioms HazardFree.edge_claim
#print axioms HazardFree.survival_general
#print axioms HazardFree.survivalBound
#print axioms HazardFree.birthBound
#print axioms HazardFree.corWPrime
#print axioms HazardFree.block_extract_of_isHF
#print axioms HazardFree.prob_block_dead
#print axioms HazardFree.prob_all_live
#print axioms HazardFree.composition_from_shrinkage
#print axioms HazardFree.small_base
#print axioms HazardFree.balance
#print axioms HazardFree.theoremW_main
#print axioms HazardFree.choose_p
#print axioms HazardFree.theoremW_main_logk
#print axioms HazardFree.dnf_isHF
#print axioms HazardFree.dnf_litLeaves
#print axioms HazardFree.Lhf_le_dnf
#print axioms HazardFree.xorPair_spec
#print axioms HazardFree.isHF_of_computes_xor
#print axioms HazardFree.xorFin_formula
#print axioms HazardFree.Lhf_compose_xor_le
#print axioms HazardFree.Lhf_le_compose_xor
#print axioms HazardFree.theoremW_explicit
#print axioms HazardFree.S_le_two_rpow
#print axioms HazardFree.log2k_sq_le
#print axioms HazardFree.theoremW

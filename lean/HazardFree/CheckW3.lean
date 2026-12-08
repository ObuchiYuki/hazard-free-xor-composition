import HazardFree.PaperBridge
import HazardFree.SPrime
import HazardFree.CheckW2

namespace HazardFree.TestsW

open HazardFree

theorem RawFormula.leaves_pos {ι : Type} (F : RawFormula ι) : 1 ≤ F.leaves := by
  induction F with
  | var i => simp [RawFormula.leaves]
  | const b => simp [RawFormula.leaves]
  | not F ih => simpa [RawFormula.leaves] using ih
  | and L R ihL ihR => simp only [RawFormula.leaves]; omega
  | or L R ihL ihR => simp only [RawFormula.leaves]; omega

theorem sizeFu_const_one : sizeFu (fun _ : Fin 1 → Bool => true) = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨RawFormula.const true, fun α => (hfExt_const true α).symm, rfl⟩
  · obtain ⟨F, _, hF⟩ := Nat.sInf_mem (s := {n | ∃ F : RawFormula (Fin 1),
      RawIsHF F (fun _ => true) ∧ F.leaves = n})
      ⟨_, RawFormula.const true, fun α => (hfExt_const true α).symm, rfl⟩
    have := RawFormula.leaves_pos F
    unfold sizeFu
    omega

theorem sizeFu0_const_zero : sizeFu0 (fun _ : Fin 1 → Bool => true) = 0 := by
  rw [sizeFu0_eq_Lhf]
  exact Nat.le_zero.mp (Lhf_le (g := fun _ : Fin 1 → Bool => true) (G := Formula.const true) (isHF_const true))

end HazardFree.TestsW

#print HazardFree.RawFormula
#print HazardFree.RawFormula.leaves
#print HazardFree.RawFormula.litLeaves
#print HazardFree.RawFormula.depth
#print HazardFree.RawIsHF
#print HazardFree.sizeFu
#print HazardFree.sizeFu0
#print HazardFree.TheoremW_sizeFu
#print HazardFree.CorWPrime_raw
#print HazardFree.CorSPrime
#check @HazardFree.sizeFu_eq_Lhf
#check @HazardFree.theoremW_sizeFu
#check @HazardFree.corWPrime_raw
#check @HazardFree.corSPrime_of_hastad
#print axioms HazardFree.RawFormula.eval_toNNF
#print axioms HazardFree.RawFormula.leaves_toNNF
#print axioms HazardFree.RawFormula.litLeaves_toNNF
#print axioms HazardFree.RawFormula.depth_toNNF
#print axioms HazardFree.Formula.eval_toRaw
#print axioms HazardFree.Formula.leaves_toRaw
#print axioms HazardFree.sizeFu_eq_Lhf
#print axioms HazardFree.sizeFu0_eq_Lhf
#print axioms HazardFree.compose_xor_nonconst
#print axioms HazardFree.theoremW_sizeFu
#print axioms HazardFree.corWPrime_raw
#print axioms HazardFree.corSPrime_of_hastad
#print axioms HazardFree.TestsW.sizeFu_const_one
#print axioms HazardFree.TestsW.sizeFu0_const_zero

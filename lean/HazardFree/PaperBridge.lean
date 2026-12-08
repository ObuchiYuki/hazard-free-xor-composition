import HazardFree.AuditFix
import HazardFree.LhfBasic

namespace HazardFree

variable {ι : Type}

namespace RawFormula

def toNNF : Bool → RawFormula ι → Formula ι
  | false, var i => Formula.var i
  | true, var i => Formula.nvar i
  | pol, const b => Formula.const (xor b pol)
  | pol, not F => toNNF (!pol) F
  | false, and F G => Formula.and (toNNF false F) (toNNF false G)
  | true, and F G => Formula.or (toNNF true F) (toNNF true G)
  | false, or F G => Formula.or (toNNF false F) (toNNF false G)
  | true, or F G => Formula.and (toNNF true F) (toNNF true G)

end RawFormula

def Formula.toRaw : Formula ι → RawFormula ι
  | Formula.var i => RawFormula.var i
  | Formula.nvar i => RawFormula.not (RawFormula.var i)
  | Formula.const b => RawFormula.const b
  | Formula.and F G => RawFormula.and F.toRaw G.toRaw
  | Formula.or F G => RawFormula.or F.toRaw G.toRaw

theorem Formula.eval_toRaw (F : Formula ι) (α : ι → K3) : F.toRaw.eval α = F.eval α := by
  induction F with
  | var i => rfl
  | nvar i => rfl
  | const b => rfl
  | and F G ihF ihG => simp only [Formula.toRaw, RawFormula.eval, Formula.eval, ihF, ihG]
  | or F G ihF ihG => simp only [Formula.toRaw, RawFormula.eval, Formula.eval, ihF, ihG]

theorem Formula.leaves_toRaw (F : Formula ι) : F.toRaw.leaves = F.leaves := by
  induction F with
  | var i => rfl
  | nvar i => rfl
  | const b => rfl
  | and F G ihF ihG => simp only [Formula.toRaw, RawFormula.leaves, Formula.leaves, ihF, ihG]
  | or F G ihF ihG => simp only [Formula.toRaw, RawFormula.leaves, Formula.leaves, ihF, ihG]

theorem RawFormula.eval_toNNF (pol : Bool) (F : RawFormula ι) (α : ι → K3) :
    (F.toNNF pol).eval α = if pol then K3.not (F.eval α) else F.eval α := by
  induction F generalizing pol with
  | var i => cases pol <;> rfl
  | const b => cases pol <;> cases b <;> rfl
  | not F ih =>
    cases pol
    · simp only [RawFormula.toNNF, Bool.not_false, ih, RawFormula.eval]; rfl
    · simp only [RawFormula.toNNF, Bool.not_true, ih, RawFormula.eval, K3.not_not]; rfl
  | and F G ihF ihG =>
    cases pol
    · simp only [RawFormula.toNNF, Formula.eval, ihF, ihG, RawFormula.eval]; rfl
    · simp only [RawFormula.toNNF, Formula.eval, ihF, ihG, RawFormula.eval, ite_true, K3.not_and]
  | or F G ihF ihG =>
    cases pol
    · simp only [RawFormula.toNNF, Formula.eval, ihF, ihG, RawFormula.eval]; rfl
    · simp only [RawFormula.toNNF, Formula.eval, ihF, ihG, RawFormula.eval, ite_true, K3.not_or]

theorem RawFormula.leaves_toNNF (pol : Bool) (F : RawFormula ι) :
    (F.toNNF pol).leaves = F.leaves := by
  induction F generalizing pol with
  | var i => cases pol <;> rfl
  | const b => cases pol <;> rfl
  | not F ih => simp only [RawFormula.toNNF, ih, RawFormula.leaves]
  | and F G ihF ihG =>
    cases pol <;> simp only [RawFormula.toNNF, Formula.leaves, ihF, ihG, RawFormula.leaves]
  | or F G ihF ihG =>
    cases pol <;> simp only [RawFormula.toNNF, Formula.leaves, ihF, ihG, RawFormula.leaves]

theorem RawFormula.litLeaves_toNNF (pol : Bool) (F : RawFormula ι) :
    (F.toNNF pol).litLeaves = F.litLeaves := by
  induction F generalizing pol with
  | var i => cases pol <;> rfl
  | const b => cases pol <;> rfl
  | not F ih => simp only [RawFormula.toNNF, ih, RawFormula.litLeaves]
  | and F G ihF ihG =>
    cases pol <;> simp only [RawFormula.toNNF, Formula.litLeaves, ihF, ihG, RawFormula.litLeaves]
  | or F G ihF ihG =>
    cases pol <;> simp only [RawFormula.toNNF, Formula.litLeaves, ihF, ihG, RawFormula.litLeaves]

theorem RawFormula.depth_toNNF (pol : Bool) (F : RawFormula ι) :
    (F.toNNF pol).depth = F.depth := by
  induction F generalizing pol with
  | var i => cases pol <;> rfl
  | const b => cases pol <;> rfl
  | not F ih => simp only [RawFormula.toNNF, ih, RawFormula.depth]
  | and F G ihF ihG =>
    cases pol <;> simp only [RawFormula.toNNF, Formula.depth, ihF, ihG, RawFormula.depth]
  | or F G ihF ihG =>
    cases pol <;> simp only [RawFormula.toNNF, Formula.depth, ihF, ihG, RawFormula.depth]

theorem RawIsHF.toNNF {F : RawFormula ι} {g : (ι → Bool) → Bool} (hF : RawIsHF F g) :
    IsHF (F.toNNF false) g := fun α => by
  rw [RawFormula.eval_toNNF]
  exact hF α

theorem IsHF.toRaw {F : Formula ι} {g : (ι → Bool) → Bool} (hF : IsHF F g) : RawIsHF F.toRaw g :=
  fun α => by rw [Formula.eval_toRaw]; exact hF α

theorem sizeFu_eq_Lhf [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool} (hnc : ¬ IsConstFn g) :
    sizeFu g = Lhf g := by
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  obtain ⟨G, hG, hGc, hGl⟩ := exists_constFree hF hnc
  apply le_antisymm
  · have : sizeFu g ≤ G.toRaw.leaves := Nat.sInf_le ⟨_, hG.toRaw, rfl⟩
    rw [Formula.leaves_toRaw] at this
    omega
  · obtain ⟨F', hF', hF'l⟩ :=
      Nat.sInf_mem (s := {n | ∃ F : RawFormula ι, RawIsHF F g ∧ F.leaves = n}) ⟨_, G.toRaw, hG.toRaw, rfl⟩
    have h1 := Lhf_le hF'.toNNF
    have h2 := Formula.litLeaves_le_leaves (F'.toNNF false)
    rw [RawFormula.leaves_toNNF] at h2
    unfold sizeFu
    rw [← hF'l]
    omega

theorem sizeFu0_eq_Lhf [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) : sizeFu0 g = Lhf g := by
  unfold sizeFu0
  by_cases h : IsConstFn g
  · rw [ite_pos' h]
    obtain ⟨c, hc⟩ := h
    have he : g = fun _ => c := funext hc
    have : Lhf g ≤ (Formula.const c : Formula ι).litLeaves := Lhf_le (by rw [he]; exact isHF_const c)
    simp only [Formula.litLeaves] at this
    omega
  · rw [ite_neg' h]
    exact sizeFu_eq_Lhf h

theorem compose_xor_nonconst {k m : Nat} (hm : 1 ≤ m) {f : (Fin k → Bool) → Bool}
    (hf : ¬ IsConstFn f) : ¬ IsConstFn (compose f (xorFin m)) := by
  rintro ⟨c, hc⟩
  have he : compose f (xorFin m) = fun _ => c := funext hc
  have h0 : Lhf (compose f (xorFin m)) ≤ (Formula.const c : Formula (Fin k × Fin m)).litLeaves :=
    Lhf_le (by rw [he]; exact isHF_const c)
  have h1 := one_le_Lhf hf
  have h2 := Lhf_le_compose_xor hm f
  simp only [Formula.litLeaves] at h0
  omega

theorem theoremW_sizeFu : TheoremW_sizeFu := by
  obtain ⟨C, hC, h⟩ := theoremW
  refine ⟨C, hC, fun k m hk hm f hf => ?_⟩
  rw [sizeFu_eq_Lhf hf, sizeFu_eq_Lhf (compose_xor_nonconst hm hf)]
  exact h k m hk hm f hf

theorem corWPrime_raw : CorWPrime_raw := by
  intro ι _ _ h F hF p hp0 hp1
  have := corWPrime ι h (F.toNNF false) hF.toNNF p hp0 hp1
  rw [RawFormula.litLeaves_toNNF, RawFormula.depth_toNNF] at this
  simp only [sizeFu0_eq_Lhf]
  exact this

end HazardFree

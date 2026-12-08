import HazardFree.Simplify

namespace HazardFree.Tests

open Formula

def x (i : Fin 3) : Formula (Fin 3) := var i
def nx (i : Fin 3) : Formula (Fin 3) := nvar i

def G4 : Formula (Fin 3) := or (and (x 0) (x 2)) (and (x 1) (nx 2))

def F6 : Formula (Fin 3) := or G4 (and (x 0) (x 1))

def αP : Fin 3 → K3 := fun i => if i = 2 then K3.u else K3.one

theorem leaves_G4 : G4.leaves = 4 := rfl
theorem leaves_F6 : F6.leaves = 6 := rfl

theorem G4_F6_same_boolean : ∀ y, G4.evalB y = F6.evalB y := by
  intro y
  simp only [G4, F6, x, nx, evalB]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> rfl

theorem G4_eval_αP : G4.eval αP = K3.u := by decide

theorem F6_eval_αP : F6.eval αP = K3.one := by decide

theorem leI_one_ofBool {c : Bool} (h : K3.leI K3.one (K3.ofBool c)) : c = true := by
  cases c
  · exact absurd h (by decide)
  · rfl

theorem hfExt_F6_αP : hfExt F6.evalB αP = K3.one := by
  apply (hfExt_eq_ofBool_iff _ _ true).2
  intro y hy
  have h0 := leI_one_ofBool (hy 0)
  have h1 := leI_one_ofBool (hy 1)
  simp only [F6, G4, x, nx, evalB, h0, h1]
  cases y 2 <;> rfl

theorem consensus_removal_creates_hazard : ¬ IsHF G4 G4.evalB := by
  intro hG
  have e : G4.evalB = F6.evalB := funext G4_F6_same_boolean
  have := hG αP
  rw [G4_eval_αP, e, hfExt_F6_αP] at this
  exact absurd this (by decide)

theorem consensus_removal_not_refinement : ¬ Refines F6 G4 := by
  intro h
  have := h αP
  rw [F6_eval_αP, G4_eval_αP] at this
  exact absurd this (by decide)

def y2 (i : Fin 2) : Formula (Fin 2) := var i
def ny2 (i : Fin 2) : Formula (Fin 2) := nvar i

def P1bLeft : Formula (Fin 2) := or (y2 0) (and (ny2 0) (y2 1))
def P1bRight : Formula (Fin 2) := or (y2 0) (y2 1)

def αQ : Fin 2 → K3 := fun i => if i = 0 then K3.u else K3.one

theorem P1b_reduces : Reduces P1bLeft P1bRight := by
  unfold Reduces P1bLeft P1bRight y2 ny2
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Step.or_var_l 0 _)) ?_
  simp only [Formula.setVar]
  exact Step.orR _ (Step.and_one_l _)

theorem P1b_strict : P1bLeft.eval αQ = K3.u ∧ P1bRight.eval αQ = K3.one := by
  constructor <;> decide

theorem P1b_same_boolean : ∀ y, P1bLeft.evalB y = P1bRight.evalB y := by
  intro y
  simp only [P1bLeft, P1bRight, y2, ny2, evalB]
  cases y 0 <;> cases y 1 <;> rfl

theorem P1b_reverse_creates_hazard : ¬ IsHF P1bLeft P1bLeft.evalB := by
  intro hL
  have hR : IsHF P1bRight P1bLeft.evalB :=
    isHF_of_refines hL P1b_reduces.refines
  have := hL αQ
  rw [← hR αQ, P1b_strict.1, P1b_strict.2] at this
  exact absurd this (by decide)

def P1aLeft : Formula (Fin 2) := y2 0
def P1aRight : Formula (Fin 2) := or (y2 0) (and (y2 1) (ny2 1))

def αR : Fin 2 → K3 := fun i => if i = 0 then K3.zero else K3.u

theorem P1a_hazard : P1aLeft.eval αR = K3.zero ∧ P1aRight.eval αR = K3.u := by
  constructor <;> decide

theorem P1a_reverse_creates_hazard : ¬ IsHF P1aRight P1aRight.evalB := by
  intro hR
  have e : P1aRight.evalB = fun y => y 0 := by
    funext y
    simp only [P1aRight, y2, ny2, evalB]
    cases y 0 <;> cases y 1 <;> rfl
  have := hR αR
  rw [e, hfExt_proj, P1a_hazard.2] at this
  exact absurd this (by decide)

theorem P1a_forward_refines : Refines P1aRight P1aLeft :=
  refines_var (fun y => by
    simp only [P1aRight, y2, ny2, evalB]
    cases y 0 <;> cases y 1 <;> rfl)

def ρSel : Fin 3 → Option Bool := fun i => if i = 2 then some true else none

theorem F6_restrict_select_one : hastadRestrict F6 ρSel = x 0 := rfl

def ρSel0 : Fin 3 → Option Bool := fun i => if i = 2 then some false else none

theorem F6_restrict_select_zero : hastadRestrict F6 ρSel0 = x 1 := rfl

theorem F6_restrict_select_one_isHF (hF6 : IsHF F6 F6.evalB) :
    IsHF (x 0) (restrictFn F6.evalB ρSel) := by
  have := (hastadRestrict_isHF hF6 ρSel).1
  rwa [F6_restrict_select_one] at this

theorem P1b_hsimp : hsimp 3 P1bLeft = P1bRight := rfl

theorem G4_restrict_u_free : hastadRestrict G4 (fun _ => none) = G4 := rfl

end HazardFree.Tests

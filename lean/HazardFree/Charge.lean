import HazardFree.WStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

namespace HazardFree

open Finset

variable {ι : Type}

def SimpleFn (g : (ι → Bool) → Bool) : Prop := IsConstFn g ∨ IsLitFn g

theorem simpleFn_congr {g g' : (ι → Bool) → Bool} (h : ∀ y, g y = g' y) (hs : SimpleFn g') :
    SimpleFn g := by
  rcases hs with ⟨c, hc⟩ | ⟨j, a, ha⟩
  · exact Or.inl ⟨c, fun y => by rw [h, hc]⟩
  · exact Or.inr ⟨j, a, fun y => by rw [h, ha]⟩

theorem birth_shape_and {gL gR : (ι → Bool) → Bool} (hn : ¬ SimpleFn (fun y => gL y && gR y))
    (hL : SimpleFn gL) (hR : SimpleFn gR) : BirthEv gL gR := by
  rcases hL with ⟨c, hc⟩ | ⟨j, a, ha⟩
  · exfalso
    cases c
    · exact hn (Or.inl ⟨false, fun y => by simp [hc]⟩)
    · exact hn (simpleFn_congr (fun y => by simp [hc]) hR)
  · rcases hR with ⟨c, hc⟩ | ⟨k, b, hb⟩
    · exfalso
      cases c
      · exact hn (Or.inl ⟨false, fun y => by simp [hc]⟩)
      · exact hn (simpleFn_congr (fun y => by simp [hc]) (Or.inr ⟨j, a, ha⟩))
    · by_cases hjk : j = k
      · exfalso
        subst hjk
        cases a <;> cases b
        · exact hn (Or.inr ⟨j, false, fun y => by show (gL y && gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
        · exact hn (Or.inl ⟨false, fun y => by show (gL y && gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
        · exact hn (Or.inl ⟨false, fun y => by show (gL y && gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
        · exact hn (Or.inr ⟨j, true, fun y => by show (gL y && gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
      · exact ⟨j, k, hjk, ⟨a, ha⟩, ⟨b, hb⟩⟩

theorem birth_shape_or {gL gR : (ι → Bool) → Bool} (hn : ¬ SimpleFn (fun y => gL y || gR y))
    (hL : SimpleFn gL) (hR : SimpleFn gR) : BirthEv gL gR := by
  rcases hL with ⟨c, hc⟩ | ⟨j, a, ha⟩
  · exfalso
    cases c
    · exact hn (simpleFn_congr (fun y => by simp [hc]) hR)
    · exact hn (Or.inl ⟨true, fun y => by simp [hc]⟩)
  · rcases hR with ⟨c, hc⟩ | ⟨k, b, hb⟩
    · exfalso
      cases c
      · exact hn (simpleFn_congr (fun y => by simp [hc]) (Or.inr ⟨j, a, ha⟩))
      · exact hn (Or.inl ⟨true, fun y => by simp [hc]⟩)
    · by_cases hjk : j = k
      · exfalso
        subst hjk
        cases a <;> cases b
        · exact hn (Or.inr ⟨j, false, fun y => by show (gL y || gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
        · exact hn (Or.inl ⟨true, fun y => by show (gL y || gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
        · exact hn (Or.inl ⟨true, fun y => by show (gL y || gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
        · exact hn (Or.inr ⟨j, true, fun y => by show (gL y || gR y) = _; rw [ha, hb]; cases y j <;> rfl⟩)
      · exact ⟨j, k, hjk, ⟨a, ha⟩, ⟨b, hb⟩⟩

open Classical in
noncomputable def indN (P : Prop) : Nat := if P then 1 else 0

theorem indN_le_one (P : Prop) : indN P ≤ 1 := by
  unfold indN
  split_ifs <;> omega

theorem indN_cast (P : Prop) : (indN P : ℝ) = indR P := by
  unfold indN indR
  split_ifs <;> simp

theorem indR_nonneg (P : Prop) : 0 ≤ indR P := by
  unfold indR
  split_ifs <;> norm_num

theorem dite_neg' {α : Type} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (hp : ¬p) :
    dite p a b = b hp := by
  simp [hp]

open Classical in
noncomputable def replTop (A dflt : Formula ι) : Formula ι :=
  if h : IsConstFn A.evalB then Formula.const (Classical.choose h)
  else if h' : IsLitFn A.evalB then
    (if Classical.choose (Classical.choose_spec h') then Formula.nvar (Classical.choose h')
     else Formula.var (Classical.choose h'))
  else dflt

noncomputable def repl : Formula ι → Formula ι
  | Formula.and L R => replTop (Formula.and L R) (Formula.and (repl L) (repl R))
  | Formula.or L R => replTop (Formula.or L R) (Formula.or (repl L) (repl R))
  | A => A

theorem replTop_repl {A dflt : Formula ι} (hd : Repl A dflt) : Repl A (replTop A dflt) := by
  unfold replTop
  split_ifs with h h' ha
  · exact Repl.here (refines_const (Classical.choose_spec h))
  · refine Repl.here (refines_nvar (fun y => ?_))
    rw [Classical.choose_spec (Classical.choose_spec h') y, ha]
    cases y (Classical.choose h') <;> rfl
  · refine Repl.here (refines_var (fun y => ?_))
    rw [Classical.choose_spec (Classical.choose_spec h') y]
    simp only [Bool.not_eq_true] at ha
    rw [ha]
    cases y (Classical.choose h') <;> rfl
  · exact hd

theorem repl_repl (A : Formula ι) : Repl A (repl A) := by
  induction A with
  | var i => exact Repl.refl _
  | nvar i => exact Repl.refl _
  | const b => exact Repl.refl _
  | and L R ihL ihR => exact replTop_repl (Repl.and ihL ihR)
  | or L R ihL ihR => exact replTop_repl (Repl.or ihL ihR)

theorem replTop_simple_le {A : Formula ι} (dflt : Formula ι) (hs : SimpleFn A.evalB) :
    (replTop A dflt).litLeaves ≤ indN (IsLitFn A.evalB) := by
  unfold replTop indN
  split_ifs with h h' ha h'' <;> simp_all [Formula.litLeaves, SimpleFn]

theorem replTop_complex {A : Formula ι} (dflt : Formula ι) (hn : ¬ SimpleFn A.evalB) :
    replTop A dflt = dflt := by
  unfold replTop
  rw [dite_neg' (fun h => hn (Or.inl h)), dite_neg' (fun h => hn (Or.inr h))]

theorem repl_simple_le {A : Formula ι} (hs : SimpleFn A.evalB) :
    (repl A).litLeaves ≤ indN (IsLitFn A.evalB) := by
  cases A with
  | var i =>
    have : IsLitFn (Formula.var i).evalB :=
      ⟨i, false, fun y => by show y i = xor (y i) false; cases y i <;> rfl⟩
    simp [repl, Formula.litLeaves, indN, this]
  | nvar i =>
    have : IsLitFn (Formula.nvar i).evalB :=
      ⟨i, true, fun y => by show (!(y i)) = xor (y i) true; cases y i <;> rfl⟩
    simp [repl, Formula.litLeaves, indN, this]
  | const b => simp [repl, Formula.litLeaves]
  | and L R => exact replTop_simple_le _ hs
  | or L R => exact replTop_simple_le _ hs

theorem leaf_simple_var (i : ι) : SimpleFn (Formula.var i).evalB :=
  Or.inr ⟨i, false, fun y => by show y i = xor (y i) false; cases y i <;> rfl⟩

theorem leaf_simple_nvar (i : ι) : SimpleFn (Formula.nvar i).evalB :=
  Or.inr ⟨i, true, fun y => by show (!(y i)) = xor (y i) true; cases y i <;> rfl⟩

theorem leaf_simple_const (b : Bool) : SimpleFn (Formula.const b : Formula ι).evalB :=
  Or.inl ⟨b, fun _ => rfl⟩

open Classical in
noncomputable def chargeAt : Formula ι → Nat → Nat
  | Formula.and L R, t =>
    (if ¬ SimpleFn (Formula.and L R).evalB ∧ SimpleFn L.evalB ∧ SimpleFn R.evalB then t + 2 else 0) +
      chargeAt L (t + 1) + chargeAt R (t + 1)
  | Formula.or L R, t =>
    (if ¬ SimpleFn (Formula.or L R).evalB ∧ SimpleFn L.evalB ∧ SimpleFn R.evalB then t + 2 else 0) +
      chargeAt L (t + 1) + chargeAt R (t + 1)
  | _, _ => 0

theorem complex_charge (A : Formula ι) (t : Nat) (hn : ¬ SimpleFn A.evalB) :
    (repl A).litLeaves + t ≤ chargeAt A t := by
  induction A generalizing t with
  | var i => exact absurd (leaf_simple_var i) hn
  | nvar i => exact absurd (leaf_simple_nvar i) hn
  | const b => exact absurd (leaf_simple_const b) hn
  | and L R ihL ihR =>
    simp only [repl, replTop_complex _ hn, Formula.litLeaves, chargeAt]
    by_cases hL : SimpleFn L.evalB <;> by_cases hR : SimpleFn R.evalB
    · rw [ite_pos' ⟨hn, hL, hR⟩]
      have := repl_simple_le hL
      have := repl_simple_le hR
      have := indN_le_one (IsLitFn L.evalB)
      have := indN_le_one (IsLitFn R.evalB)
      omega
    · rw [ite_neg' (fun h => hR h.2.2)]
      have := repl_simple_le hL
      have := indN_le_one (IsLitFn L.evalB)
      have := ihR (t + 1) hR
      omega
    · rw [ite_neg' (fun h => hL h.2.1)]
      have := repl_simple_le hR
      have := indN_le_one (IsLitFn R.evalB)
      have := ihL (t + 1) hL
      omega
    · rw [ite_neg' (fun h => hL h.2.1)]
      have := ihL (t + 1) hL
      have := ihR (t + 1) hR
      omega
  | or L R ihL ihR =>
    simp only [repl, replTop_complex _ hn, Formula.litLeaves, chargeAt]
    by_cases hL : SimpleFn L.evalB <;> by_cases hR : SimpleFn R.evalB
    · rw [ite_pos' ⟨hn, hL, hR⟩]
      have := repl_simple_le hL
      have := repl_simple_le hR
      have := indN_le_one (IsLitFn L.evalB)
      have := indN_le_one (IsLitFn R.evalB)
      omega
    · rw [ite_neg' (fun h => hR h.2.2)]
      have := repl_simple_le hL
      have := indN_le_one (IsLitFn L.evalB)
      have := ihR (t + 1) hR
      omega
    · rw [ite_neg' (fun h => hL h.2.1)]
      have := repl_simple_le hR
      have := indN_le_one (IsLitFn R.evalB)
      have := ihL (t + 1) hL
      omega
    · rw [ite_neg' (fun h => hL h.2.1)]
      have := ihL (t + 1) hL
      have := ihR (t + 1) hR
      omega

theorem repl_charge (A : Formula ι) :
    (repl A).litLeaves ≤ indN (IsLitFn A.evalB) + chargeAt A 0 := by
  by_cases hs : SimpleFn A.evalB
  · have := repl_simple_le hs
    omega
  · have := complex_charge A 0 hs
    omega

end HazardFree

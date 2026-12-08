import HazardFree.Xor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

namespace HazardFree

open Finset

def IsLitOf {ι : Type} (g : (ι → Bool) → Bool) (j : ι) : Prop := ∃ a, ∀ y, g y = xor (y j) a

def IsLitFn {ι : Type} (g : (ι → Bool) → Bool) : Prop := ∃ j, IsLitOf g j

def BirthEv {ι : Type} (gA gB : (ι → Bool) → Bool) : Prop :=
  ∃ j k, j ≠ k ∧ IsLitOf gA j ∧ IsLitOf gB k

open Classical in
noncomputable def indR (P : Prop) : ℝ := if P then 1 else 0

def SurvivalBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Formula ι) (p : ℝ), 0 < p → p < 1 →
    Ex p (fun ρ => indR (IsLitFn (A.restrict ρ).evalB)) ≤ qOf p / 2 * Real.sqrt A.litLeaves

def BirthBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Formula ι) (p : ℝ), 0 < p → p < 1 →
    Ex p (fun ρ => indR (BirthEv (A.restrict ρ).evalB (B.restrict ρ).evalB)) ≤
      qOf p ^ 2 / 4 * Real.sqrt (A.litLeaves * B.litLeaves)

end HazardFree

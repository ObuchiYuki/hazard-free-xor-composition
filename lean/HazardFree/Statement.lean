import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Statement file

Definitions and main statements only. This file imports Mathlib only and is
meant to be read against the paper (`PROOF.md`, `paper/`). The proofs are in the
other modules of `HazardFree/`; `Challenge.lean` restates the main theorems on
top of this file alone.
-/

namespace HazardFree

/-! ## Kleene's strong three-valued logic (Section 2.1) -/

inductive K3 where
  | zero
  | u
  | one
  deriving DecidableEq, Repr

namespace K3

def ofBool : Bool → K3
  | false => zero
  | true => one

def not : K3 → K3
  | zero => one
  | u => u
  | one => zero

def and : K3 → K3 → K3
  | zero, _ => zero
  | u, zero => zero
  | u, u => u
  | u, one => u
  | one, b => b

def or : K3 → K3 → K3
  | one, _ => one
  | u, one => one
  | u, u => u
  | u, zero => u
  | zero, b => b

def rank : K3 → Nat
  | zero => 0
  | u => 1
  | one => 2

def leT (a b : K3) : Prop := a.rank ≤ b.rank

def leI (a b : K3) : Prop := a = u ∨ a = b

instance (a b : K3) : Decidable (leI a b) :=
  inferInstanceAs (Decidable (a = u ∨ a = b))

end K3

/-! ## De Morgan formulas with negations at the leaves (Section 2.2) -/

inductive Formula (ι : Type) where
  | var : ι → Formula ι
  | nvar : ι → Formula ι
  | const : Bool → Formula ι
  | and : Formula ι → Formula ι → Formula ι
  | or : Formula ι → Formula ι → Formula ι

section

variable {ι : Type}

namespace Formula

def eval : Formula ι → (ι → K3) → K3
  | var i, α => α i
  | nvar i, α => K3.not (α i)
  | const b, _ => K3.ofBool b
  | and F G, α => K3.and (eval F α) (eval G α)
  | or F G, α => K3.or (eval F α) (eval G α)

def evalB : Formula ι → (ι → Bool) → Bool
  | var i, y => y i
  | nvar i, y => !(y i)
  | const b, _ => b
  | and F G, y => evalB F y && evalB G y
  | or F G, y => evalB F y || evalB G y

def leaves : Formula ι → Nat
  | var _ => 1
  | nvar _ => 1
  | const _ => 1
  | and F G => leaves F + leaves G
  | or F G => leaves F + leaves G

def litLeaves : Formula ι → Nat
  | var _ => 1
  | nvar _ => 1
  | const _ => 0
  | and F G => litLeaves F + litLeaves G
  | or F G => litLeaves F + litLeaves G

def setVar [DecidableEq ι] (i : ι) (b : Bool) : Formula ι → Formula ι
  | var j => if j = i then const b else var j
  | nvar j => if j = i then const (!b) else nvar j
  | const c => const c
  | and F G => and (setVar i b F) (setVar i b G)
  | or F G => or (setVar i b F) (setVar i b G)

def restrict (ρ : ι → Option Bool) : Formula ι → Formula ι
  | var j => match ρ j with
    | some b => const b
    | none => var j
  | nvar j => match ρ j with
    | some b => const (!b)
    | none => nvar j
  | const c => const c
  | and F G => and (restrict ρ F) (restrict ρ G)
  | or F G => or (restrict ρ F) (restrict ρ G)

end Formula

/-! ## Hazard-free extension and hazard-free formulas (Definitions 2.1, 2.2) -/

def Res (α : ι → K3) (y : ι → Bool) : Prop := ∀ i, K3.leI (α i) (K3.ofBool (y i))

open Classical in
noncomputable def hfExt (h : (ι → Bool) → Bool) (α : ι → K3) : K3 :=
  if ∀ y, Res α y → h y = false then K3.zero
  else if ∀ y, Res α y → h y = true then K3.one
  else K3.u

def IsHF (F : Formula ι) (h : (ι → Bool) → Bool) : Prop := ∀ α, F.eval α = hfExt h α

/-! ## Refinements and one-hole contexts (Lemma R) -/

def Refines (A B : Formula ι) : Prop := ∀ α, K3.leI (A.eval α) (B.eval α)

inductive Ctx (ι : Type) where
  | hole : Ctx ι
  | andL : Ctx ι → Formula ι → Ctx ι
  | andR : Formula ι → Ctx ι → Ctx ι
  | orL : Ctx ι → Formula ι → Ctx ι
  | orR : Formula ι → Ctx ι → Ctx ι

def Ctx.fill : Ctx ι → Formula ι → Formula ι
  | hole, A => A
  | andL C G, A => Formula.and (C.fill A) G
  | andR F C, A => Formula.and F (C.fill A)
  | orL C G, A => Formula.or (C.fill A) G
  | orR F C, A => Formula.or F (C.fill A)

/-! ## Restrictions and Håstad's simplification rules (Section 4) -/

def fillB (ρ : ι → Option Bool) (y : ι → Bool) : ι → Bool := fun i =>
  match ρ i with
  | some b => b
  | none => y i

def restrictFn (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) : (ι → Bool) → Bool :=
  fun y => h (fillB ρ y)

open Formula in
inductive Step [DecidableEq ι] : Formula ι → Formula ι → Prop
  | or_zero_l (H : Formula ι) : Step (or (const false) H) H
  | or_zero_r (H : Formula ι) : Step (or H (const false)) H
  | or_one_l (H : Formula ι) : Step (or (const true) H) (const true)
  | or_one_r (H : Formula ι) : Step (or H (const true)) (const true)
  | and_one_l (H : Formula ι) : Step (and (const true) H) H
  | and_one_r (H : Formula ι) : Step (and H (const true)) H
  | and_zero_l (H : Formula ι) : Step (and (const false) H) (const false)
  | and_zero_r (H : Formula ι) : Step (and H (const false)) (const false)
  | or_var_l (i : ι) (H : Formula ι) : Step (or (var i) H) (or (var i) (H.setVar i false))
  | or_var_r (i : ι) (H : Formula ι) : Step (or H (var i)) (or (H.setVar i false) (var i))
  | or_nvar_l (i : ι) (H : Formula ι) : Step (or (nvar i) H) (or (nvar i) (H.setVar i true))
  | or_nvar_r (i : ι) (H : Formula ι) : Step (or H (nvar i)) (or (H.setVar i true) (nvar i))
  | and_var_l (i : ι) (H : Formula ι) : Step (and (var i) H) (and (var i) (H.setVar i true))
  | and_var_r (i : ι) (H : Formula ι) : Step (and H (var i)) (and (H.setVar i true) (var i))
  | and_nvar_l (i : ι) (H : Formula ι) : Step (and (nvar i) H) (and (nvar i) (H.setVar i false))
  | and_nvar_r (i : ι) (H : Formula ι) : Step (and H (nvar i)) (and (H.setVar i false) (nvar i))
  | andL {F F' : Formula ι} (G : Formula ι) : Step F F' → Step (and F G) (and F' G)
  | andR (F : Formula ι) {G G' : Formula ι} : Step G G' → Step (and F G) (and F G')
  | orL {F F' : Formula ι} (G : Formula ι) : Step F F' → Step (or F G) (or F' G)
  | orR (F : Formula ι) {G G' : Formula ι} : Step G G' → Step (or F G) (or F G')

def Reduces [DecidableEq ι] : Formula ι → Formula ι → Prop := Relation.ReflTransGen Step

def Formula.constFree : Formula ι → Prop
  | Formula.var _ => True
  | Formula.nvar _ => True
  | Formula.const _ => False
  | Formula.and F G => F.constFree ∧ G.constFree
  | Formula.or F G => F.constFree ∧ G.constFree

end

/-! ## Block composition and parity (Section 2.5) -/

section

variable {ι κ β : Type}

def blkB (Y : κ × β → Bool) (i : κ) : β → Bool := fun j => Y (i, j)

def compose (f : (κ → Bool) → Bool) (g : (β → Bool) → Bool) : (κ × β → Bool) → Bool :=
  fun Y => f (fun i => g (blkB Y i))

end

section

variable {κ β : Type} [DecidableEq β]

def xorOn (L : List β) (y : β → Bool) : Bool :=
  L.foldr (fun j acc => xor (y j) acc) false

def xorFin (m : Nat) : (Fin m → Bool) → Bool := xorOn (List.finRange m)

end

/-! ## Size, depth, random restrictions, and the weak form (Section 6) -/

section

open Finset

def Formula.depth {ι : Type} : Formula ι → Nat
  | Formula.var _ => 0
  | Formula.nvar _ => 0
  | Formula.const _ => 0
  | Formula.and F G => max F.depth G.depth + 1
  | Formula.or F G => max F.depth G.depth + 1

noncomputable def Lhf {ι : Type} (g : (ι → Bool) → Bool) : Nat :=
  sInf {n | ∃ F : Formula ι, IsHF F g ∧ F.litLeaves = n}

def IsConstFn {ι : Type} (g : (ι → Bool) → Bool) : Prop := ∃ c, ∀ y, g y = c

noncomputable def wt {ι : Type} [Fintype ι] (p : ℝ) (ρ : ι → Option Bool) : ℝ :=
  ∏ i, (match ρ i with
    | none => p
    | some _ => (1 - p) / 2)

noncomputable def Ex {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (X : (ι → Option Bool) → ℝ) : ℝ :=
  ∑ ρ, wt p ρ * X ρ

noncomputable def qOf (p : ℝ) : ℝ := 2 * p / (1 - p)

def CorWPrime : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool) (F : Formula ι),
    IsHF F h → ∀ p : ℝ, 0 < p → p < 1 →
      Ex p (fun ρ => (Lhf (restrictFn h ρ) : ℝ)) ≤
        qOf p / 2 * Real.sqrt F.litLeaves +
          qOf p ^ 2 / 8 * (F.depth * (F.depth + 2) * F.litLeaves)

def TheoremW : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      (Lhf f : ℝ) * m ^ 2 / (2 : ℝ) ^ (C * Real.sqrt (k + Real.logb 2 (m + 1))) ≤
        (Lhf (compose f (xorFin m)) : ℝ)

end

/-! ## Restricted function on the live variables only -/

section

variable {ι : Type}

def fillSub (ρ : ι → Option Bool) (z : {i : ι // ρ i = none} → Bool) : ι → Bool :=
  fun i => match hρ : ρ i with
    | some b => b
    | none => z ⟨i, hρ⟩

def restrictSubFn (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) :
    ({i : ι // ρ i = none} → Bool) → Bool :=
  fun z => h (fillSub ρ z)

end

/-! ## The hypothesis (Håstad 1998, Theorem 7.1) and the strong form (Section 5) -/

def HastadShrinkage : Prop :=
  ∃ CH : ℝ, 0 < CH ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : Formula ι),
    F.constFree → 1 ≤ F.litLeaves →
    ∃ G : (ι → Option Bool) → Formula ι, (∀ ρ, Reduces (F.restrict ρ) (G ρ)) ∧
      ∀ p : ℝ, 0 < p → p < 1 →
        Ex p (fun ρ => ((G ρ).litLeaves : ℝ)) ≤
          CH * (p ^ 2 * (1 + Real.logb 2 (min (1 / p) F.litLeaves) ^ ((3 : ℝ) / 2)) * F.litLeaves +
            p * Real.sqrt F.litLeaves)

def TheoremS : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      c * m ^ 2 * Lhf f / (Real.logb 2 (2 * k) ^ 2 * Real.logb 2 (2 * m) ^ ((3 : ℝ) / 2)) ≤
        (Lhf (compose f (xorFin m)) : ℝ)

def CorSPrime : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool),
    ¬ IsConstFn h → ∀ p : ℝ, 0 < p → p ≤ 1 →
      Ex p (fun ρ => (Lhf (restrictFn h ρ) : ℝ)) ≤
        C * (p ^ 2 * (1 + Real.logb 2 (min (1 / p) (Lhf h : ℝ)) ^ ((3 : ℝ) / 2)) * (Lhf h : ℝ) +
          p * Real.sqrt (Lhf h : ℝ))

/-! ## The syntax of London Arazi and Shpilka (internal negations allowed) -/

inductive RawFormula (ι : Type) where
  | var : ι → RawFormula ι
  | const : Bool → RawFormula ι
  | not : RawFormula ι → RawFormula ι
  | and : RawFormula ι → RawFormula ι → RawFormula ι
  | or : RawFormula ι → RawFormula ι → RawFormula ι

section

variable {ι : Type}

namespace RawFormula

def eval : RawFormula ι → (ι → K3) → K3
  | var i, α => α i
  | const b, _ => K3.ofBool b
  | not F, α => K3.not (eval F α)
  | and F G, α => K3.and (eval F α) (eval G α)
  | or F G, α => K3.or (eval F α) (eval G α)

def leaves : RawFormula ι → Nat
  | var _ => 1
  | const _ => 1
  | not F => leaves F
  | and F G => leaves F + leaves G
  | or F G => leaves F + leaves G

def litLeaves : RawFormula ι → Nat
  | var _ => 1
  | const _ => 0
  | not F => litLeaves F
  | and F G => litLeaves F + litLeaves G
  | or F G => litLeaves F + litLeaves G

def depth : RawFormula ι → Nat
  | var _ => 0
  | const _ => 0
  | not F => depth F
  | and F G => max (depth F) (depth G) + 1
  | or F G => max (depth F) (depth G) + 1

end RawFormula

def RawIsHF (F : RawFormula ι) (g : (ι → Bool) → Bool) : Prop := ∀ α, F.eval α = hfExt g α

noncomputable def sizeFu (g : (ι → Bool) → Bool) : Nat :=
  sInf {n | ∃ F : RawFormula ι, RawIsHF F g ∧ F.leaves = n}

noncomputable def sizeFu0 (g : (ι → Bool) → Bool) : Nat := by
  classical
  exact if IsConstFn g then 0 else sizeFu g

def RawFormula.constFree : RawFormula ι → Prop
  | RawFormula.var _ => True
  | RawFormula.const _ => False
  | RawFormula.not F => F.constFree
  | RawFormula.and F G => F.constFree ∧ G.constFree
  | RawFormula.or F G => F.constFree ∧ G.constFree

noncomputable def sizeFuA (g : (ι → Bool) → Bool) : Nat :=
  sInf {n | ∃ F : RawFormula ι, RawIsHF F g ∧ F.constFree ∧ F.leaves = n}

end

/-! ## Statements in the quantities of London Arazi and Shpilka -/

def TheoremW_sizeFu : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      (sizeFu f : ℝ) * m ^ 2 / (2 : ℝ) ^ (C * Real.sqrt (k + Real.logb 2 (m + 1))) ≤
        (sizeFu (compose f (xorFin m)) : ℝ)

def CorWPrime_raw : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool) (F : RawFormula ι),
    RawIsHF F h → ∀ p : ℝ, 0 < p → p < 1 →
      Ex p (fun ρ => (sizeFu0 (restrictFn h ρ) : ℝ)) ≤
        qOf p / 2 * Real.sqrt F.litLeaves +
          qOf p ^ 2 / 8 * (F.depth * (F.depth + 2) * F.litLeaves)

def TheoremW_question : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      (sizeFu f : ℝ) * sizeFu (xorFin m) / (2 : ℝ) ^ (C * Real.sqrt (k + Real.logb 2 (m + 1))) ≤
        (sizeFu (compose f (xorFin m)) : ℝ)

def TheoremW_questionA : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      (sizeFuA f : ℝ) * sizeFuA (xorFin m) / (2 : ℝ) ^ (C * Real.sqrt (k + Real.logb 2 (m + 1))) ≤
        (sizeFuA (compose f (xorFin m)) : ℝ)

def TheoremS_sizeFu : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      c * m ^ 2 * sizeFu f / (Real.logb 2 (2 * k) ^ 2 * Real.logb 2 (2 * m) ^ ((3 : ℝ) / 2)) ≤
        (sizeFu (compose f (xorFin m)) : ℝ)

def TheoremS_sizeFuA : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ f : (Fin k → Bool) → Bool,
    ¬ IsConstFn f →
      c * m ^ 2 * sizeFuA f / (Real.logb 2 (2 * k) ^ 2 * Real.logb 2 (2 * m) ^ ((3 : ℝ) / 2)) ≤
        (sizeFuA (compose f (xorFin m)) : ℝ)

def CorSPrime_sizeFu : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool),
    ¬ IsConstFn h → ∀ p : ℝ, 0 < p → p ≤ 1 →
      Ex p (fun ρ => (sizeFu0 (restrictFn h ρ) : ℝ)) ≤
        C * (p ^ 2 * (1 + Real.logb 2 (min (1 / p) (sizeFu h : ℝ)) ^ ((3 : ℝ) / 2)) * (sizeFu h : ℝ) +
          p * Real.sqrt (sizeFu h : ℝ))

end HazardFree

import HazardFree.WClosed
import Mathlib.Data.Fin.VecNotation

namespace HazardFree.TestsW

open HazardFree Formula

theorem Lhf_spec {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) :
    (∃ F : Formula ι, IsHF F g ∧ F.litLeaves = Lhf g) ∧
    ∀ F : Formula ι, IsHF F g → Lhf g ≤ F.litLeaves :=
  ⟨Lhf_attained (dnf_isHF g), fun _ hF => Lhf_le hF⟩

theorem lit0_const {ι : Type} (F : Formula ι) (h : F.litLeaves = 0) :
    ∀ y y', F.evalB y = F.evalB y' := by
  induction F with
  | var i => simp [Formula.litLeaves] at h
  | nvar i => simp [Formula.litLeaves] at h
  | const b => intro _ _; rfl
  | and L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    intro y y'
    simp only [Formula.evalB, ihL (by omega) y y', ihR (by omega) y y']
  | or L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    intro y y'
    simp only [Formula.evalB, ihL (by omega) y y', ihR (by omega) y y']

theorem lit1_dep {ι : Type} (i0 : ι) (F : Formula ι) (h : F.litLeaves ≤ 1) :
    ∃ i, ∀ y y', y i = y' i → F.evalB y = F.evalB y' := by
  induction F with
  | var j => exact ⟨j, fun y y' e => e⟩
  | nvar j => exact ⟨j, fun y y' e => by simp [Formula.evalB, e]⟩
  | const b => exact ⟨i0, fun _ _ _ => rfl⟩
  | and L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    by_cases hL : L.litLeaves = 0
    · obtain ⟨i, hi⟩ := ihR (by omega)
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const L hL y y', hi y y' e]⟩
    · obtain ⟨i, hi⟩ := ihL (by omega)
      have hR : R.litLeaves = 0 := by omega
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const R hR y y', hi y y' e]⟩
  | or L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    by_cases hL : L.litLeaves = 0
    · obtain ⟨i, hi⟩ := ihR (by omega)
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const L hL y y', hi y y' e]⟩
    · obtain ⟨i, hi⟩ := ihL (by omega)
      have hR : R.litLeaves = 0 := by omega
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const R hR y y', hi y y' e]⟩

theorem one_le_Lhf {ι : Type} [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool}
    (hg : ¬ IsConstFn g) : 1 ≤ Lhf g := by
  by_contra h0
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  have hz : F.litLeaves = 0 := by omega
  apply hg
  refine ⟨g (fun _ => false), fun y => ?_⟩
  rw [← hF.computes y, ← hF.computes (fun _ => false)]
  exact lit0_const F hz y _

theorem two_le_Lhf {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) {g : (ι → Bool) → Bool}
    (hg : ∀ i, ∃ y y', y i = y' i ∧ g y ≠ g y') : 2 ≤ Lhf g := by
  by_contra h1
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  obtain ⟨i, hi⟩ := lit1_dep i0 F (by omega)
  obtain ⟨y, y', e, hne⟩ := hg i
  apply hne
  rw [← hF.computes y, ← hF.computes y']
  exact hi y y' e

theorem forall_fin2 {β : Type} {P : (Fin 2 → β) → Prop} :
    (∀ a b, P ![a, b]) ↔ ∀ y, P y := by
  constructor
  · intro h y
    have hy : y = ![y 0, y 1] := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rw [hy]
    exact h _ _
  · intro h a b
    exact h _

instance decForallK3' (P : K3 → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  decidable_of_iff (P K3.zero ∧ P K3.u ∧ P K3.one) (by
    constructor
    · rintro ⟨h0, h1, h2⟩ a
      cases a <;> assumption
    · intro h
      exact ⟨h _, h _, h _⟩)

instance decForallFin2 {β : Type} (P : (Fin 2 → β) → Prop) [DecidablePred P]
    [∀ Q : β → Prop, [DecidablePred Q] → Decidable (∀ a, Q a)] : Decidable (∀ y, P y) :=
  decidable_of_iff _ forall_fin2

instance decForallBool' (Q : Bool → Prop) [DecidablePred Q] : Decidable (∀ a, Q a) :=
  decidable_of_iff (Q false ∧ Q true) (by
    constructor
    · rintro ⟨h0, h1⟩ a
      cases a <;> assumption
    · intro h
      exact ⟨h _, h _⟩)

instance decRes2 (α : Fin 2 → K3) (y : Fin 2 → Bool) : Decidable (Res α y) :=
  inferInstanceAs (Decidable (∀ i, K3.leI (α i) (K3.ofBool (y i))))

def hfC2 (h : (Fin 2 → Bool) → Bool) (α : Fin 2 → K3) : K3 :=
  if ∀ y, Res α y → h y = false then K3.zero
  else if ∀ y, Res α y → h y = true then K3.one
  else K3.u

theorem hfC2_eq (h : (Fin 2 → Bool) → Bool) (α : Fin 2 → K3) : hfC2 h α = hfExt h α := by
  unfold hfC2 hfExt
  congr

theorem isHF_of_check2 (F : Formula (Fin 2)) (h : (Fin 2 → Bool) → Bool)
    (hc : ∀ α, F.eval α = hfC2 h α) : IsHF F h :=
  fun α => by rw [hc α, hfC2_eq]

def x1 : (Fin 1 → Bool) → Bool := fun y => y 0
def and2 : (Fin 2 → Bool) → Bool := fun y => y 0 && y 1
def const2 : (Fin 2 → Bool) → Bool := fun _ => true

theorem Lhf_x1 : Lhf x1 = 1 := by
  apply le_antisymm
  · exact Lhf_le (g := x1) (G := var 0) (isHF_var 0)
  · apply one_le_Lhf
    rintro ⟨c, hc⟩
    have h1 := hc (fun _ => true)
    have h0 := hc (fun _ => false)
    simp [x1] at h1 h0
    rw [h1] at h0
    exact absurd h0 (by decide)

theorem Lhf_const2 : Lhf const2 = 0 :=
  Nat.le_zero.mp (Lhf_le (g := const2) (G := const true) (isHF_const true))

theorem and2_formula_isHF : IsHF (and (var 0) (var 1) : Formula (Fin 2)) and2 :=
  isHF_of_check2 _ _ (by decide)

theorem Lhf_and2 : Lhf and2 = 2 := by
  apply le_antisymm
  · exact Lhf_le and2_formula_isHF
  · apply two_le_Lhf 0
    intro i
    match i with
    | ⟨0, _⟩ => exact ⟨![true, true], ![true, false], rfl, by decide⟩
    | ⟨1, _⟩ => exact ⟨![true, true], ![false, true], rfl, by decide⟩

def xor2F : Formula (Fin 2) := or (and (var 0) (nvar 1)) (and (nvar 0) (var 1))

theorem xorFin2_eq (y : Fin 2 → Bool) : xorFin 2 y = xor (y 0) (y 1) := by
  have : xorFin 2 y = xor (y 0) (xor (y 1) false) := rfl
  rw [this]
  cases y 0 <;> cases y 1 <;> rfl

theorem xor2F_isHF : IsHF xor2F (xorFin 2) := by
  apply isHF_of_computes_xor (List.nodup_finRange 2) (fun s => List.mem_finRange s)
  intro y
  show xor2F.evalB y = xorFin 2 y
  rw [xorFin2_eq]
  show (y 0 && !y 1 || !y 0 && y 1) = xor (y 0) (y 1)
  cases y 0 <;> cases y 1 <;> rfl

theorem xor2F_check : ∀ α, xor2F.eval α = hfC2 (xorFin 2) α := by
  intro α
  rw [hfC2_eq, xor2F_isHF α]

theorem Lhf_xor2_le : Lhf (xorFin 2) ≤ 4 := Lhf_le xor2F_isHF

theorem Lhf_xor2_ge2 : 2 ≤ Lhf (xorFin 2) := by
  apply two_le_Lhf 0
  intro i
  match i with
  | ⟨0, _⟩ => exact ⟨![true, true], ![true, false], rfl, by rw [xorFin2_eq, xorFin2_eq]; decide⟩
  | ⟨1, _⟩ => exact ⟨![true, true], ![false, true], rfl, by rw [xorFin2_eq, xorFin2_eq]; decide⟩

theorem compose_k1_m2 (Y : Fin 1 × Fin 2 → Bool) :
    compose x1 (xorFin 2) Y = xor (Y (0, 0)) (Y (0, 1)) := by
  show xorFin 2 (blkB Y 0) = _
  rw [xorFin2_eq]
  rfl

theorem compose_k2_m1 (f : (Fin 2 → Bool) → Bool) (Y : Fin 2 × Fin 1 → Bool) :
    compose f (xorFin 1) Y = f (fun i => Y (i, 0)) := by
  show f (fun i => xorFin 1 (blkB Y i)) = _
  congr 1
  funext i
  show xor (Y (i, 0)) false = Y (i, 0)
  cases Y (i, 0) <;> rfl

theorem wt_sum_one (p : ℝ) : ∑ ρ : Fin 3 → Option Bool, wt p ρ = 1 := wt_sum p

theorem sum_fin1 (g : (Fin 1 → Option Bool) → ℝ) :
    ∑ ρ : Fin 1 → Option Bool, g ρ = g (fun _ => none) + g (fun _ => some false) +
      g (fun _ => some true) := by
  rw [← (Equiv.funUnique (Fin 1) (Option Bool)).symm.sum_comp, Fintype.sum_option,
    Fintype.sum_bool]
  simp only [Equiv.funUnique_symm_apply]
  have e : ∀ o : Option Bool, (uniqueElim o : Fin 1 → Option Bool) = fun _ => o := by
    intro o
    funext i
    rw [Subsingleton.elim i default, uniqueElim_default]
  rw [e, e, e]
  ring

theorem wt_fin1 (p : ℝ) (o : Option Bool) : wt p (fun _ : Fin 1 => o) = wtf p o := by
  rw [wt_eq, Fin.prod_univ_one]

theorem Ex_fin1_star (p : ℝ) : Ex p (fun ρ : Fin 1 → Option Bool => indR (ρ 0 = none)) = p := by
  unfold Ex
  rw [sum_fin1, wt_fin1, wt_fin1, wt_fin1]
  simp [indR, wtf]

theorem Ex_fin1_zero (p : ℝ) :
    Ex p (fun ρ : Fin 1 → Option Bool => indR (ρ 0 = some false)) = (1 - p) / 2 := by
  unfold Ex
  rw [sum_fin1, wt_fin1, wt_fin1, wt_fin1]
  simp [indR, wtf]

theorem Ex_fin1_one (p : ℝ) :
    Ex p (fun ρ : Fin 1 → Option Bool => indR (ρ 0 = some true)) = (1 - p) / 2 := by
  unfold Ex
  rw [sum_fin1, wt_fin1, wt_fin1, wt_fin1]
  simp [indR, wtf]

noncomputable def LhfAll {ι : Type} (g : (ι → Bool) → Bool) : Nat :=
  sInf {n | ∃ F : Formula ι, IsHF F g ∧ F.leaves = n}

theorem leaves_pos {ι : Type} (F : Formula ι) : 1 ≤ F.leaves := by
  induction F with
  | var i => simp [Formula.leaves]
  | nvar i => simp [Formula.leaves]
  | const b => simp [Formula.leaves]
  | and L R ihL ihR => simp only [Formula.leaves]; omega
  | or L R ihL ihR => simp only [Formula.leaves]; omega

theorem LhfAll_const2_ne : LhfAll const2 ≠ Lhf const2 := by
  rw [Lhf_const2]
  intro h
  have hmem : LhfAll const2 ∈ {n | ∃ F : Formula (Fin 2), IsHF F const2 ∧ F.leaves = n} :=
    Nat.sInf_mem ⟨_, const true, isHF_const true, rfl⟩
  obtain ⟨F, _, hF⟩ := hmem
  have := leaves_pos F
  omega

noncomputable def wtBad {ι : Type} [Fintype ι] (p : ℝ) (ρ : ι → Option Bool) : ℝ :=
  ∏ i, (match ρ i with
    | none => p
    | some _ => (1 - p))

theorem wtBad_sum_ne (p : ℝ) (hp : p < 1) : ∑ ρ : Fin 1 → Option Bool, wtBad p ρ ≠ 1 := by
  rw [sum_fin1]
  simp only [wtBad, Fin.prod_univ_one]
  intro h
  linarith

end HazardFree.TestsW

import HazardFree.PaperQuant
import HazardFree.RestrictSub
import HazardFree.CheckW3

namespace HazardFree.TestsS

open HazardFree Formula

def HastadShrinkageVar0Prop : Prop :=
  (var 0 : Formula (Fin 1)).constFree ∧ 1 ≤ (var 0 : Formula (Fin 1)).litLeaves ∧
  ∃ G : (Fin 1 → Option Bool) → Formula (Fin 1),
    (∀ ρ, Reduces ((var 0 : Formula (Fin 1)).restrict ρ) (G ρ)) ∧
    ∀ p : ℝ, 0 < p → p < 1 →
      Ex p (fun ρ => ((G ρ).litLeaves : ℝ)) ≤
        1 * (p ^ 2 * (1 + Real.logb 2 (min (1 / p) ((var 0 : Formula (Fin 1)).litLeaves : ℝ)) ^
          ((3 : ℝ) / 2)) * ((var 0 : Formula (Fin 1)).litLeaves : ℝ) +
          p * Real.sqrt ((var 0 : Formula (Fin 1)).litLeaves : ℝ))

theorem hastadShrinkageVar0 : HastadShrinkageVar0Prop := by
  refine ⟨trivial, Nat.le_refl _, fun ρ => (var 0 : Formula (Fin 1)).restrict ρ,
    fun ρ => Relation.ReflTransGen.refl, ?_⟩
  intro p hp0 hp1
  have hfun : (fun ρ : Fin 1 → Option Bool => (((var 0 : Formula (Fin 1)).restrict ρ).litLeaves : ℝ)) =
      fun ρ => indR (ρ 0 = none) := by
    funext ρ
    cases hρ : ρ 0 <;> simp [Formula.restrict, hρ, Formula.litLeaves, indR]
  have hE : Ex p (fun ρ : Fin 1 → Option Bool =>
      (((var 0 : Formula (Fin 1)).restrict ρ).litLeaves : ℝ)) = p := by
    rw [hfun]
    exact TestsW.Ex_fin1_star p
  rw [hE]
  have hl : ((var 0 : Formula (Fin 1)).litLeaves : ℝ) = 1 := by
    simp [Formula.litLeaves]
  rw [hl]
  have hinv : (1 : ℝ) ≤ 1 / p := by
    rw [le_div_iff₀ hp0]
    linarith
  rw [min_eq_right hinv, Real.logb_one, Real.zero_rpow (by norm_num), Real.sqrt_one]
  nlinarith [sq_nonneg p]

theorem step_var_none {ι : Type} [DecidableEq ι] (i : ι) (G : Formula ι) :
    ¬ Step (Formula.var i) G := by
  intro h
  cases h

theorem reduces_var_eq {ι : Type} [DecidableEq ι] {i : ι} {G : Formula ι}
    (h : Reduces (Formula.var i) G) : G = Formula.var i := by
  unfold Reduces at h
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    subst ih
    exact absurd hs (step_var_none i _)

def BadReduces {ι : Type} (_ _ : Formula ι) : Prop := True

theorem badReduces_var0_const : BadReduces (var 0 : Formula (Fin 1)) (const false) := trivial

theorem reduces_var0_not_const : ¬ Reduces (var 0 : Formula (Fin 1)) (const false) := by
  intro h
  have := reduces_var_eq h
  cases this

def P1bF : Formula (Fin 2) := Formula.or (var 0) (Formula.and (nvar 0) (var 1))

theorem P1b_step : Step P1bF (Formula.or (var 0) ((Formula.and (nvar 0) (var 1)).setVar 0 false)) :=
  Step.or_var_l 0 _

theorem qOf_half : qOf (1 / 2) = 2 := by
  unfold qOf
  norm_num

theorem qOf_third : qOf (1 / 3) = 1 := by
  unfold qOf
  norm_num

theorem depth_example :
    (Formula.and (var 0) (Formula.or (var 1) (nvar 0)) : Formula (Fin 2)).depth = 2 := rfl

theorem depth_leaf : (var 0 : Formula (Fin 1)).depth = 0 := rfl

theorem x1_nonconst : ¬ IsConstFn TestsW.x1 := by
  rintro ⟨d, hd⟩
  have h1 : (true : Bool) = d := hd (fun _ => true)
  have h0 : (false : Bool) = d := hd (fun _ => false)
  exact absurd (h0.trans h1.symm) (by decide)

theorem sizeFu_x1 : sizeFu TestsW.x1 = 1 := by
  rw [sizeFu_eq_Lhf x1_nonconst, TestsW.Lhf_x1]

theorem sizeFuA_x1 : sizeFuA TestsW.x1 = 1 := by
  rw [sizeFuA_eq_sizeFu x1_nonconst, sizeFu_x1]

theorem sizeFu_xor2 : sizeFu (xorFin 2) = 4 := by
  rw [sizeFu_eq_Lhf (xorFin_nonconst (by norm_num)), TestsW.Lhf_xor2]

theorem sizeFuA_xor2 : sizeFuA (xorFin 2) = 4 := by
  rw [sizeFuA_eq_sizeFu (xorFin_nonconst (by norm_num)), sizeFu_xor2]

theorem RawFormula.eval_allU_of_constFree {ι : Type} {F : RawFormula ι} (h : F.constFree) :
    F.eval (fun _ => K3.u) = K3.u := by
  induction F with
  | var i => rfl
  | const b => exact (h : False).elim
  | not F ih =>
    simp only [RawFormula.eval]
    rw [ih h]
    rfl
  | and F G ihF ihG =>
    obtain ⟨h1, h2⟩ := h
    simp only [RawFormula.eval]
    rw [ihF h1, ihG h2]
    rfl
  | or F G ihF ihG =>
    obtain ⟨h1, h2⟩ := h
    simp only [RawFormula.eval]
    rw [ihF h1, ihG h2]
    rfl

theorem sizeFuA_const_zero : sizeFuA (fun _ : Fin 1 → Bool => true) = 0 := by
  unfold sizeFuA
  convert Nat.sInf_empty
  ext n
  constructor
  · rintro ⟨F, hF, hc, _⟩
    have h1 := hF (fun _ => K3.u)
    rw [RawFormula.eval_allU_of_constFree hc, hfExt_const] at h1
    exact absurd h1 (by decide)
  · intro h
    exact (h : False).elim

theorem sizeFuA_ne_sizeFu_const :
    sizeFuA (fun _ : Fin 1 → Bool => true) ≠ sizeFu (fun _ : Fin 1 → Bool => true) := by
  rw [sizeFuA_const_zero, TestsW.sizeFu_const_one]
  decide

theorem Ex_one_fin1 (X : (Fin 1 → Option Bool) → ℝ) : Ex 1 X = X (fun _ => none) := Ex_one X

theorem wt_one_fixed_example : wt 1 (fun _ : Fin 1 => some true) = 0 :=
  wt_one_of_fixed (i := 0) rfl

theorem restrictSubFn_fixed_value :
    restrictSubFn TestsW.x1 (fun _ => some true) (fun _ => false) = true :=
  fillSub_fixed (ρ := fun _ : Fin 1 => some true) (fun _ => false) (i := 0) (c := true) rfl

def fillSubBad {ι : Type} (ρ : ι → Option Bool) (z : {i : ι // ρ i = none} → Bool) : ι → Bool :=
  fun i => if hρ : ρ i = none then z ⟨i, hρ⟩ else false

def restrictSubFnBad {ι : Type} (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) :
    ({i : ι // ρ i = none} → Bool) → Bool :=
  fun z => h (fillSubBad ρ z)

theorem restrictSubFnBad_differs :
    restrictSubFnBad TestsW.x1 (fun _ => some true) (fun _ => false) ≠
      restrictSubFn TestsW.x1 (fun _ => some true) (fun _ => false) := by
  rw [restrictSubFn_fixed_value]
  simp [restrictSubFnBad, fillSubBad, TestsW.x1]

end HazardFree.TestsS

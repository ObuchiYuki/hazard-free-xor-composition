import HazardFree.WCompose
import HazardFree.BalanceDepth
import Mathlib.Analysis.SpecialFunctions.Exp

namespace HazardFree

theorem isHF_of_evalEq {ι : Type} {G F : Formula ι} {h : (ι → Bool) → Bool} (e : EvalEq G F)
    (hF : IsHF F h) : IsHF G h :=
  fun α => by rw [e α, hF α]

theorem qOf_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) : qOf p ≤ 4 * p := by
  unfold qOf
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem y_case {L y d : ℝ} (hL : 1 ≤ L) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (h : L ≤ 4 * y + 4 * (d * (d + 2)) * y ^ 2) : L ≤ 64 * (d + 1) ^ 2 * y ^ 2 := by
  by_cases hc : L / 8 ≤ y
  · have h1 : L ^ 2 ≤ 64 * y ^ 2 := by nlinarith
    have h2 : 64 * y ^ 2 ≤ 64 * (d + 1) ^ 2 * y ^ 2 := by
      have : 1 ≤ (d + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg y]
    nlinarith
  · replace hc := not_le.mp hc
    have h1 : L ≤ 8 * (d * (d + 2)) * y ^ 2 := by nlinarith
    have h2 : 8 * (d * (d + 2)) * y ^ 2 ≤ 64 * (d + 1) ^ 2 * y ^ 2 := by
      have : 8 * (d * (d + 2)) ≤ 64 * (d + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg y)
    linarith

theorem theoremW_main {k m : Nat} {f : (Fin k → Bool) → Bool} {F0 : Formula (Fin k × Fin m)}
    (hF0 : IsHF F0 (compose f (xorFin m))) (t : Nat) (ht : 2 ≤ t) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (hE : (k : ℝ) * (1 - p) ^ m ≤ 1 / 2) :
    (Lhf f : ℝ) ≤ 64 * (3 * t * Real.log (Lhf (compose f (xorFin m))) + 1) ^ 2 * p ^ 2 *
      ((Lhf (compose f (xorFin m)) : ℝ) * 2 ^ (Nat.log t (Lhf (compose f (xorFin m))))) := by
  set S := Lhf (compose f (xorFin m)) with hS
  rcases Nat.eq_zero_or_pos (Lhf f) with hz | hpos
  · rw [hz]
    simp only [Nat.cast_zero]
    positivity
  obtain ⟨F1, hF1, hF1l⟩ := Lhf_attained hF0
  obtain ⟨G, eG, lG, dG⟩ := balance t ht S F1 hF1l
  have hG := isHF_of_evalEq eG hF1
  have hp1 : p < 1 := by linarith
  have hEc : (Fintype.card (Fin k) : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
    rw [Fintype.card_fin]
    exact hE
  have hW := composition_from_shrinkage hG hp0 hp1 hEc
  have hq := qOf_le hp0 hp
  have hq0 := qOf_nonneg hp0 hp1
  set s : ℝ := (G.litLeaves : ℝ)
  set d : ℝ := (G.depth : ℝ)
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
  have hW' : (Lhf f : ℝ) ≤ 4 * (p * Real.sqrt s) + 4 * (d * (d + 2)) * (p * Real.sqrt s) ^ 2 := by
    have e1 : qOf p * Real.sqrt s ≤ 4 * p * Real.sqrt s :=
      mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)
    have e2 : qOf p ^ 2 ≤ (4 * p) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    have e3 : qOf p ^ 2 / 4 * (d * (d + 2) * s) ≤ (4 * p) ^ 2 / 4 * (d * (d + 2) * s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : (4 * p) ^ 2 / 4 * (d * (d + 2) * s) = 4 * (d * (d + 2)) * (p * Real.sqrt s) ^ 2 := by
      rw [mul_pow (p) (Real.sqrt s), hsq]
      ring
    nlinarith
  have hL1 : (1 : ℝ) ≤ Lhf f := by exact_mod_cast hpos
  have hcore := y_case hL1 (by positivity) hd0 hW'
  rw [mul_pow, hsq] at hcore
  have hlogS : 0 ≤ Real.log S := Real.log_natCast_nonneg S
  have hd1 : d + 1 ≤ 3 * t * Real.log S + 1 := by linarith
  have hsS : s ≤ (S : ℝ) * 2 ^ (Nat.log t S) := by
    have : (G.litLeaves : ℝ) ≤ ((S * 2 ^ (Nat.log t S) : Nat) : ℝ) := by exact_mod_cast lG
    simpa using this
  calc (Lhf f : ℝ) ≤ 64 * (d + 1) ^ 2 * (p ^ 2 * s) := hcore
    _ ≤ 64 * (3 * t * Real.log S + 1) ^ 2 * (p ^ 2 * ((S : ℝ) * 2 ^ (Nat.log t S))) := by
        gcongr
    _ = 64 * (3 * t * Real.log S + 1) ^ 2 * p ^ 2 * ((S : ℝ) * 2 ^ (Nat.log t S)) := by ring

theorem choose_p {k m : Nat} (hk : 1 ≤ k) (hm : 2 * Real.log (2 * k) ≤ m) :
    let p := Real.log (2 * k) / m
    0 < p ∧ p ≤ 1 / 2 ∧ (k : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
  intro p
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log (2 * k) := Real.log_pos (by linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  have hp0 : 0 < p := div_pos hlog hmpos
  have hp : p ≤ 1 / 2 := by
    show Real.log (2 * k) / m ≤ 1 / 2
    rw [div_le_iff₀ hmpos]
    linarith
  refine ⟨hp0, hp, ?_⟩
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h2 : (1 - p) ^ m ≤ Real.exp (-p) ^ m := pow_le_pow_left₀ (by linarith) h1 m
  have h3 : Real.exp (-p) ^ m = Real.exp (-(p * m)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have h4 : p * m = Real.log (2 * k) := by
    show Real.log (2 * k) / m * m = Real.log (2 * k)
    field_simp
  have h5 : Real.exp (-(p * m)) = 1 / (2 * k) := by
    rw [h4, Real.exp_neg, Real.exp_log (by linarith)]
    ring
  calc (k : ℝ) * (1 - p) ^ m ≤ k * (1 / (2 * k)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [← h5, ← h3]
        exact h2
    _ = 1 / 2 := by field_simp

theorem theoremW_main_logk {k m : Nat} (hk : 1 ≤ k) (hm : 2 * Real.log (2 * k) ≤ m)
    {f : (Fin k → Bool) → Bool} {F0 : Formula (Fin k × Fin m)}
    (hF0 : IsHF F0 (compose f (xorFin m))) (t : Nat) (ht : 2 ≤ t) :
    (Lhf f : ℝ) * m ^ 2 ≤ 64 * (3 * t * Real.log (Lhf (compose f (xorFin m))) + 1) ^ 2 *
      Real.log (2 * k) ^ 2 *
      ((Lhf (compose f (xorFin m)) : ℝ) * 2 ^ (Nat.log t (Lhf (compose f (xorFin m))))) := by
  obtain ⟨hp0, hp, hE⟩ := choose_p hk hm
  have h := theoremW_main hF0 t ht hp0 hp hE
  have hmpos : (0 : ℝ) < m := by
    have : 0 < Real.log (2 * k) := Real.log_pos (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith)
    linarith
  have hp2 : (Real.log (2 * k) / m) ^ 2 * m ^ 2 = Real.log (2 * k) ^ 2 := by
    field_simp
  calc (Lhf f : ℝ) * m ^ 2
      ≤ (64 * (3 * t * Real.log (Lhf (compose f (xorFin m))) + 1) ^ 2 * (Real.log (2 * k) / m) ^ 2 *
          ((Lhf (compose f (xorFin m)) : ℝ) * 2 ^ (Nat.log t (Lhf (compose f (xorFin m)))))) * m ^ 2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
        rw [← hp2]
        ring

end HazardFree

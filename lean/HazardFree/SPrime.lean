import HazardFree.TheoremS

namespace HazardFree

theorem restrictFn_allStar {ι : Type} (h : (ι → Bool) → Bool) :
    restrictFn h (fun _ => none) = h := rfl

theorem wt_one_allStar {ι : Type} [Fintype ι] : wt 1 (fun _ : ι => none) = 1 := by
  unfold wt
  simp

theorem wt_one_of_fixed {ι : Type} [Fintype ι] {ρ : ι → Option Bool} {i : ι} {b : Bool}
    (hi : ρ i = some b) : wt 1 ρ = 0 := by
  unfold wt
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi]
  norm_num

theorem Ex_one {ι : Type} [Fintype ι] [DecidableEq ι] (X : (ι → Option Bool) → ℝ) :
    Ex 1 X = X (fun _ => none) := by
  unfold Ex
  rw [Finset.sum_eq_single (fun _ => none)]
  · rw [wt_one_allStar, one_mul]
  · intro ρ _ hne
    have hfix : ∃ i b, ρ i = some b := by
      by_contra hc
      apply hne
      funext i
      cases hρ : ρ i with
      | none => rfl
      | some b => exact absurd ⟨i, b, hρ⟩ hc
    obtain ⟨i, b, hi⟩ := hfix
    rw [wt_one_of_fixed hi, zero_mul]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem corSPrime_of_hastad (hH : HastadShrinkage) : CorSPrime := by
  obtain ⟨CH, hCH, hH⟩ := hH
  refine ⟨max CH 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro ι _ _ h hnc p hp0 hp1'
  have hLh1 : 1 ≤ Lhf h := one_le_Lhf hnc
  have hLh1' : (1 : ℝ) ≤ Lhf h := by exact_mod_cast hLh1
  have hs : 0 ≤ Real.sqrt (Lhf h : ℝ) := Real.sqrt_nonneg _
  rcases lt_or_eq_of_le hp1' with hp1 | hp1
  · obtain ⟨F0, hF0, hF0l⟩ := Lhf_attained (dnf_isHF h)
    obtain ⟨G0, hG0, hG0c, hG0l⟩ := exists_constFree hF0 hnc
    have hG0lit : G0.litLeaves = Lhf h := by
      have h1 : Lhf h ≤ G0.litLeaves := Lhf_le hG0
      have h2 : G0.litLeaves ≤ Lhf h := by
        calc G0.litLeaves = G0.leaves := (Formula.leaves_of_constFree hG0c).symm
          _ ≤ F0.litLeaves := hG0l
          _ = Lhf h := hF0l
      omega
    have hL1 : 1 ≤ G0.litLeaves := by
      rw [hG0lit]
      exact hLh1
    obtain ⟨Gs, hred, hbound⟩ := hH ι G0 hG0c hL1
    have hGs : ∀ ρ, IsHF (Gs ρ) (restrictFn h ρ) := fun ρ =>
      isHF_of_refines (isHF_restrict hG0 ρ) (hred ρ).refines
    have hle : Ex p (fun ρ => (Lhf (restrictFn h ρ) : ℝ)) ≤ Ex p (fun ρ => ((Gs ρ).litLeaves : ℝ)) :=
      Ex_mono hp0.le hp1.le (fun ρ => by exact_mod_cast Lhf_le (hGs ρ))
    have hb := hbound p hp0 hp1
    rw [hG0lit] at hb
    have hB : 0 ≤ p ^ 2 * (1 + Real.logb 2 (min (1 / p) (Lhf h : ℝ)) ^ ((3 : ℝ) / 2)) * (Lhf h : ℝ) +
        p * Real.sqrt (Lhf h : ℝ) := by
      have hinvp : 1 < 1 / p := by rw [lt_one_div one_pos hp0]; simpa using hp1
      have hmin1 : 1 ≤ min (1 / p) (Lhf h : ℝ) := le_min hinvp.le hLh1'
      have hlog0 : 0 ≤ Real.logb 2 (min (1 / p) (Lhf h : ℝ)) := Real.logb_nonneg (by norm_num) hmin1
      have ht := Real.rpow_nonneg hlog0 ((3 : ℝ) / 2)
      have h1 := mul_nonneg (mul_nonneg (sq_nonneg p)
        (by linarith : (0 : ℝ) ≤ 1 + Real.logb 2 (min (1 / p) (Lhf h : ℝ)) ^ ((3 : ℝ) / 2)))
        (by linarith : (0 : ℝ) ≤ Lhf h)
      have h2 := mul_nonneg hp0.le hs
      linarith
    exact le_trans (le_trans hle hb) (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  · subst hp1
    rw [Ex_one]
    show (Lhf (restrictFn h (fun _ => none)) : ℝ) ≤ _
    rw [restrictFn_allStar]
    have hmin : min (1 / (1 : ℝ)) (Lhf h : ℝ) = 1 := by
      rw [div_one]
      exact min_eq_left hLh1'
    rw [hmin, Real.logb_one, Real.zero_rpow (by norm_num)]
    have hC : (1 : ℝ) ≤ max CH 1 := le_max_right _ _
    have := mul_le_mul_of_nonneg_right hC (add_nonneg (by linarith : (0 : ℝ) ≤ Lhf h) hs)
    nlinarith

end HazardFree

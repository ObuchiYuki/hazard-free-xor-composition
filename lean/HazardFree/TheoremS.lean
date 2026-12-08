import HazardFree.SStatement
import HazardFree.LhfBasic

namespace HazardFree

theorem log_le_logb2 {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := log_le_one_two
  unfold Real.logb
  rw [le_div_iff₀ hl2]
  nlinarith

theorem one_le_logb2 {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
  simpa using hx

theorem prob_live_of_p {k m : Nat} (hk : 1 ≤ k) (hm : Real.log (2 * k) < m) :
    let p := Real.log (2 * k) / m
    0 < p ∧ p < 1 ∧ (k : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
  intro p
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log (2 * k) := Real.log_pos (by linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  have hp0 : 0 < p := div_pos hlog hmpos
  have hp1 : p < 1 := by
    show Real.log (2 * k) / m < 1
    rw [div_lt_one hmpos]
    exact hm
  refine ⟨hp0, hp1, ?_⟩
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

theorem four_le_sixteen_sq {x : ℝ} (hx : 1 ≤ x) : 4 * x ≤ 16 * x ^ 2 := by nlinarith

theorem le_sq_of_one_le' {x : ℝ} (hx : 1 ≤ x) : x ≤ x ^ 2 := by nlinarith

theorem m_le_two_m_log {m l : ℝ} (hm : 0 ≤ m) (hl : 1 / 2 ≤ l) : m ≤ 2 * m * l := by nlinarith

theorem theoremS_of_hastad (hH : HastadShrinkage) : TheoremS := by
  obtain ⟨CH0, hCH0, hH⟩ := hH
  set CH : ℝ := max CH0 1 with hCHdef
  have hCH1 : 1 ≤ CH := le_max_right _ _
  have hCH0le : CH0 ≤ CH := le_max_left _ _
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := 1 / (32 * Real.log 2 ^ 2 * CH ^ 2) with hc'def
  have hc'pos : 0 < c' := by positivity
  refine ⟨min 1 c', lt_min one_pos hc'pos, ?_⟩
  intro k m hk hm f hf
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set S : ℕ := Lhf f with hSdef
  set L : ℕ := Lhf (compose f (xorFin m)) with hLdef
  have hS1 : 1 ≤ S := one_le_Lhf hf
  have hSL : S ≤ L := Lhf_le_compose_xor hm f
  have hS1' : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hSL' : (S : ℝ) ≤ L := by exact_mod_cast hSL
  set lk : ℝ := Real.logb 2 (2 * k) with hlkdef
  set lm : ℝ := Real.logb 2 (2 * m) with hlmdef
  have hlk1 : 1 ≤ lk := one_le_logb2 (by linarith)
  have hlm1 : 1 ≤ lm := one_le_logb2 (by linarith)
  have hlm32 : 1 ≤ lm ^ ((3 : ℝ) / 2) := Real.one_le_rpow hlm1 (by norm_num)
  have hD : 0 < lk ^ 2 * lm ^ ((3 : ℝ) / 2) := by positivity
  rw [div_le_iff₀ hD]
  have hcle1 : min 1 c' ≤ 1 := min_le_left _ _
  have hclec' : min 1 c' ≤ c' := min_le_right _ _
  have hcpos : 0 ≤ min 1 c' := le_of_lt (lt_min one_pos hc'pos)
  by_cases hsmall : (m : ℝ) ≤ Real.log (2 * k)
  · have hmlk : (m : ℝ) ≤ lk := le_trans hsmall (log_le_logb2 (by linarith))
    have hm2 : (m : ℝ) ^ 2 ≤ lk ^ 2 * lm ^ ((3 : ℝ) / 2) := by
      have : (m : ℝ) ^ 2 ≤ lk ^ 2 := pow_le_pow_left₀ (by linarith) hmlk 2
      exact le_trans this (le_mul_of_one_le_right (by positivity) hlm32)
    calc min 1 c' * m ^ 2 * S ≤ 1 * m ^ 2 * S := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_right hcle1 (by positivity)
      _ ≤ (lk ^ 2 * lm ^ ((3 : ℝ) / 2)) * L := by
          rw [one_mul]
          exact mul_le_mul hm2 hSL' (by linarith) (by positivity)
      _ = L * (lk ^ 2 * lm ^ ((3 : ℝ) / 2)) := by ring
  · have hbig : Real.log (2 * k) < m := not_le.mp hsmall
    obtain ⟨hp0, hp1, hE⟩ := prob_live_of_p hk hbig
    set p : ℝ := Real.log (2 * k) / m with hpdef
    have hnc : ¬ IsConstFn (compose f (xorFin m)) := by
      rintro ⟨c, hc⟩
      have he : compose f (xorFin m) = fun _ => c := funext hc
      have hcf : IsHF (Formula.const c : Formula (Fin k × Fin m)) (compose f (xorFin m)) := by
        rw [he]
        exact isHF_const c
      have h0 : L ≤ (Formula.const c : Formula (Fin k × Fin m)).litLeaves := Lhf_le hcf
      simp only [Formula.litLeaves] at h0
      omega
    obtain ⟨F0, hF0, hF0l⟩ := Lhf_attained (dnf_isHF (compose f (xorFin m)))
    obtain ⟨G0, hG0, hG0c, hG0l⟩ := exists_constFree hF0 hnc
    have hG0lit : G0.litLeaves = L := by
      have h1 : L ≤ G0.litLeaves := Lhf_le hG0
      have h2 : G0.litLeaves ≤ L := by
        calc G0.litLeaves = G0.leaves := (Formula.leaves_of_constFree hG0c).symm
          _ ≤ F0.litLeaves := hG0l
          _ = L := hF0l
      omega
    have hL1 : 1 ≤ G0.litLeaves := by omega
    obtain ⟨Gs, hred, hbound⟩ := hH (Fin k × Fin m) G0 hG0c hL1
    have hGs : ∀ ρ, IsHF (Gs ρ) (restrictFn (compose f (xorFin m)) ρ) := fun ρ =>
      isHF_of_refines (isHF_restrict hG0 ρ) (hred ρ).refines
    have hwt := fun ρ => wt_nonneg' (ι := Fin k × Fin m) hp0 hp1 ρ
    have hpt : ∀ ρ : Fin k × Fin m → Option Bool,
        (S : ℝ) * indR (∀ i, ∃ j, ρ (i, j) = none) ≤ ((Gs ρ).litLeaves : ℝ) := by
      intro ρ
      apply indR_mul_le (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
      intro hlive
      choose sel hsel using hlive
      obtain ⟨G, hG, hGl⟩ := block_extract_of_isHF (hGs ρ) (oneLiveLiteral_xorFin m) sel hsel
      exact_mod_cast Nat.le_trans (Lhf_le hG) hGl
    have hEc : (Fintype.card (Fin k) : ℝ) * (1 - p) ^ m ≤ 1 / 2 := by
      rw [Fintype.card_fin]; exact hE
    have hlow : (S : ℝ) / 2 ≤ Ex p (fun ρ => ((Gs ρ).litLeaves : ℝ)) := by
      calc (S : ℝ) / 2 = (S : ℝ) * (1 / 2) := by ring
        _ ≤ (S : ℝ) * ∑ ρ : Fin k × Fin m → Option Bool, wt p ρ * indR (∀ i, ∃ j, ρ (i, j) = none) :=
          mul_le_mul_of_nonneg_left (prob_all_live hp0 hp1 hEc) (by linarith)
        _ = ∑ ρ : Fin k × Fin m → Option Bool, wt p ρ * ((S : ℝ) * indR (∀ i, ∃ j, ρ (i, j) = none)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ _
          ring
        _ ≤ Ex p (fun ρ => ((Gs ρ).litLeaves : ℝ)) := by
          unfold Ex
          exact Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (hpt ρ) (hwt ρ))
    have hHa := hbound p hp0 hp1
    rw [hG0lit] at hHa
    set A : ℝ := 1 + Real.logb 2 (min (1 / p) (L : ℝ)) ^ ((3 : ℝ) / 2) with hAdef
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hinvp : 1 < 1 / p := by rw [lt_one_div one_pos hp0]; simpa using hp1
    have hmin1 : 1 ≤ min (1 / p) (L : ℝ) := le_min hinvp.le hL1'
    have hlogmin0 : 0 ≤ Real.logb 2 (min (1 / p) (L : ℝ)) :=
      Real.logb_nonneg (by norm_num) hmin1
    have hA1 : 1 ≤ A := by
      have : 0 ≤ Real.logb 2 (min (1 / p) (L : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_nonneg hlogmin0 _
      linarith
    have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
    set y : ℝ := p * Real.sqrt L with hydef
    have hy0 : 0 ≤ y := by positivity
    have hmain : (S : ℝ) / 2 ≤ CH * A * y ^ 2 + CH * y := by
      have hbr : 0 ≤ p ^ 2 * A * L + p * Real.sqrt L := by positivity
      have e : CH * A * y ^ 2 + CH * y = CH * (p ^ 2 * A * L + p * Real.sqrt L) := by
        rw [hydef, mul_pow, hsqL]; ring
      rw [e]
      calc (S : ℝ) / 2 ≤ CH0 * (p ^ 2 * A * L + p * Real.sqrt L) := le_trans hlow hHa
        _ ≤ CH * (p ^ 2 * A * L + p * Real.sqrt L) := mul_le_mul_of_nonneg_right hCH0le hbr
    have hy2 : (S : ℝ) ≤ 16 * CH ^ 2 * A * y ^ 2 := by
      have hAy : 0 ≤ A * y ^ 2 := by positivity
      by_cases hc : (S : ℝ) / 4 ≤ CH * y
      · have h0 : (S : ℝ) ≤ 4 * CH * y := by linarith
        have h1 : (S : ℝ) ^ 2 ≤ (4 * CH * y) ^ 2 := pow_le_pow_left₀ (by linarith) h0 2
        have h3 : (S : ℝ) ≤ (S : ℝ) ^ 2 := le_sq_of_one_le' hS1'
        have h4 : 16 * CH ^ 2 * y ^ 2 * 1 ≤ 16 * CH ^ 2 * y ^ 2 * A :=
          mul_le_mul_of_nonneg_left hA1 (by positivity)
        calc (S : ℝ) ≤ (4 * CH * y) ^ 2 := le_trans h3 h1
          _ = 16 * CH ^ 2 * y ^ 2 * 1 := by ring
          _ ≤ 16 * CH ^ 2 * y ^ 2 * A := h4
          _ = 16 * CH ^ 2 * A * y ^ 2 := by ring
      · replace hc := not_le.mp hc
        have h1 : (S : ℝ) ≤ (4 * CH) * (A * y ^ 2) := by
          have : (S : ℝ) / 4 ≤ CH * A * y ^ 2 := by linarith
          calc (S : ℝ) = 4 * ((S : ℝ) / 4) := by ring
            _ ≤ 4 * (CH * A * y ^ 2) := by linarith
            _ = (4 * CH) * (A * y ^ 2) := by ring
        have h2 : (4 * CH) * (A * y ^ 2) ≤ (16 * CH ^ 2) * (A * y ^ 2) := by
          exact mul_le_mul_of_nonneg_right (four_le_sixteen_sq hCH1) hAy
        calc (S : ℝ) ≤ (4 * CH) * (A * y ^ 2) := h1
          _ ≤ (16 * CH ^ 2) * (A * y ^ 2) := h2
          _ = 16 * CH ^ 2 * A * y ^ 2 := by ring
    have hpinv : 1 / p ≤ 2 * m := by
      have hl12 : (1 : ℝ) / 2 ≤ Real.log (2 * k) := by
        have := half_le_log_two
        have : Real.log 2 ≤ Real.log (2 * k) := Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hlpos : 0 < Real.log (2 * k) := lt_of_lt_of_le (by norm_num) hl12
      rw [hpdef, one_div_div, div_le_iff₀ hlpos]
      exact m_le_two_m_log (by positivity) hl12
    have hAle : A ≤ 2 * lm ^ ((3 : ℝ) / 2) := by
      have hlogle : Real.logb 2 (min (1 / p) (L : ℝ)) ≤ lm :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (le_trans (min_le_left _ _) hpinv)
      have : Real.logb 2 (min (1 / p) (L : ℝ)) ^ ((3 : ℝ) / 2) ≤ lm ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hlogmin0 hlogle (by norm_num)
      linarith
    have hplog : Real.log (2 * k) = Real.log 2 * lk := by
      rw [hlkdef, Real.logb]
      field_simp
    have hpm : p * m = Real.log 2 * lk := by
      rw [hpdef, ← hplog]
      field_simp
    have hy2' : y ^ 2 * m ^ 2 = Real.log 2 ^ 2 * lk ^ 2 * L := by
      rw [hydef, mul_pow, hsqL]
      have : p ^ 2 * m ^ 2 = (Real.log 2 * lk) ^ 2 := by rw [← hpm]; ring
      calc p ^ 2 * (L : ℝ) * m ^ 2 = (p ^ 2 * m ^ 2) * L := by ring
        _ = (Real.log 2 * lk) ^ 2 * L := by rw [this]
        _ = Real.log 2 ^ 2 * lk ^ 2 * L := by ring
    have hkey : (S : ℝ) * m ^ 2 ≤ 32 * Real.log 2 ^ 2 * CH ^ 2 * (L * (lk ^ 2 * lm ^ ((3 : ℝ) / 2))) := by
      have h1 : (S : ℝ) * m ^ 2 ≤ 16 * CH ^ 2 * A * (y ^ 2 * m ^ 2) := by
        have := mul_le_mul_of_nonneg_right hy2 (sq_nonneg (m : ℝ))
        linarith
      rw [hy2'] at h1
      have h2 : 16 * CH ^ 2 * A * (Real.log 2 ^ 2 * lk ^ 2 * L) ≤
          16 * CH ^ 2 * (2 * lm ^ ((3 : ℝ) / 2)) * (Real.log 2 ^ 2 * lk ^ 2 * L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hAle (by positivity)
      calc (S : ℝ) * m ^ 2 ≤ _ := h1
        _ ≤ _ := h2
        _ = 32 * Real.log 2 ^ 2 * CH ^ 2 * (L * (lk ^ 2 * lm ^ ((3 : ℝ) / 2))) := by ring
    have hK : 0 < 32 * Real.log 2 ^ 2 * CH ^ 2 := by positivity
    calc min 1 c' * m ^ 2 * S = min 1 c' * (S * m ^ 2) := by ring
      _ ≤ c' * (S * m ^ 2) := mul_le_mul_of_nonneg_right hclec' (by positivity)
      _ ≤ c' * (32 * Real.log 2 ^ 2 * CH ^ 2 * (L * (lk ^ 2 * lm ^ ((3 : ℝ) / 2)))) :=
          mul_le_mul_of_nonneg_left hkey hc'pos.le
      _ = L * (lk ^ 2 * lm ^ ((3 : ℝ) / 2)) := by
          rw [hc'def]
          field_simp

end HazardFree

import HazardFree.WExplicit

namespace HazardFree

theorem two_rpow_add (a b : ℝ) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  Real.rpow_add (by norm_num) a b

theorem two_rpow_mono {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem two_rpow_pos (a : ℝ) : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a

theorem logb_le_four_sqrt {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have hl2 := half_le_log_two
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem le_two_rpow_four_sqrt {x : ℝ} (hx : 0 < x) : x ≤ (2 : ℝ) ^ (4 * Real.sqrt x) := by
  calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
    _ ≤ (2 : ℝ) ^ (4 * Real.sqrt x) := two_rpow_mono (logb_le_four_sqrt hx)

theorem two_pow_nat (n : Nat) : ((2 : ℝ) ^ n) = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

theorem S_le_two_rpow {k m : Nat} (hk : 1 ≤ k) (S : Nat) (hS : S ≤ (3 ^ k * k) * (2 * m ^ 2)) :
    (S : ℝ) ≤ (2 : ℝ) ^ (4 * ((k : ℝ) + Real.logb 2 (m + 1))) := by
  have hnat : 2 * 3 ^ k * k ≤ 2 ^ (4 * k) := by
    have h3 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have hk2 : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have e : 2 ^ (4 * k) = 2 ^ k * 4 ^ k * 2 ^ k := by
      rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      ring_nf
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hk2
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpow : ((m : ℝ) + 1) ^ (4 : ℕ) = (2 : ℝ) ^ (4 * Real.logb 2 ((m : ℝ) + 1)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm1]
    norm_cast
  have hm2 : ((m : ℝ)) ^ 2 ≤ ((m : ℝ) + 1) ^ (4 : ℕ) := by
    have h1 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have h2 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ (4 : ℕ) :=
      pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ m from by positivity]) (by norm_num)
    linarith
  have hcast : (S : ℝ) ≤ ((2 * 3 ^ k * k : Nat) : ℝ) * (m : ℝ) ^ 2 := by
    have : S ≤ (2 * 3 ^ k * k) * m ^ 2 := by
      calc S ≤ (3 ^ k * k) * (2 * m ^ 2) := hS
        _ = (2 * 3 ^ k * k) * m ^ 2 := by ring
    exact_mod_cast this
  have hnat' : ((2 * 3 ^ k * k : Nat) : ℝ) ≤ (2 : ℝ) ^ (4 * (k : ℝ)) := by
    have : ((2 * 3 ^ k * k : Nat) : ℝ) ≤ ((2 ^ (4 * k) : Nat) : ℝ) := by exact_mod_cast hnat
    have e : ((2 ^ (4 * k) : Nat) : ℝ) = (2 : ℝ) ^ (4 * (k : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      push_cast
      ring_nf
    rw [e] at this
    exact this
  calc (S : ℝ) ≤ ((2 * 3 ^ k * k : Nat) : ℝ) * (m : ℝ) ^ 2 := hcast
    _ ≤ (2 : ℝ) ^ (4 * (k : ℝ)) * ((m : ℝ) + 1) ^ (4 : ℕ) :=
        mul_le_mul hnat' hm2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * ((k : ℝ) + Real.logb 2 (m + 1))) := by
        rw [hpow, ← two_rpow_add]
        ring_nf

theorem log_le_one_two : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem log2k_sq_le {k : Nat} (hk : 1 ≤ k) {Y : ℝ} (hkY : (k : ℝ) ≤ (2 : ℝ) ^ (4 * Y)) (hY : 1 ≤ Y) :
    4 * Real.log (2 * k) ^ 2 ≤ (2 : ℝ) ^ (12 * Y) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl0 : 0 ≤ Real.log (2 * k) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (2 * k) ≤ 2 * k := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * k)
    linarith
  have hsq : Real.log (2 * k) ^ 2 ≤ (2 * k) ^ 2 := pow_le_pow_left₀ hl0 hl1 2
  have hkk : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (4 * Y)) ^ 2 := pow_le_pow_left₀ (by linarith) hkY 2
  have e1 : ((2 : ℝ) ^ (4 * Y)) ^ 2 = (2 : ℝ) ^ (8 * Y) := by
    rw [sq, ← two_rpow_add]; ring_nf
  have e2 : (2 : ℝ) ^ (12 * Y) = (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (8 * Y) * (2 : ℝ) ^ (4 * Y - 4) := by
    rw [← two_rpow_add, ← two_rpow_add]; ring_nf
  have e3 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  have e4 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * Y - 4) := Real.one_le_rpow (by norm_num) (by linarith)
  have hpos : 0 < (2 : ℝ) ^ (8 * Y) := two_rpow_pos _
  rw [e2, e3]
  have h1 : 4 * Real.log (2 * k) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by
    have : (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 := by ring
    linarith
  have h2 : 16 * (k : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ (8 * Y) := by linarith
  have h3 : 16 * (2 : ℝ) ^ (8 * Y) ≤ 16 * (2 : ℝ) ^ (8 * Y) * (2 : ℝ) ^ (4 * Y - 4) :=
    le_mul_of_one_le_right (by positivity) e4
  linarith

theorem theoremW : TheoremW := by
  refine ⟨40, by norm_num, ?_⟩
  intro k m hk hm f _
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set X : ℝ := (k : ℝ) + Real.logb 2 ((m : ℝ) + 1) with hXdef
  have hlogm : 0 ≤ Real.logb 2 ((m : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hX1 : 1 ≤ X := by linarith
  set Y : ℝ := Real.sqrt X with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_sqrt.mpr hX1
  have hYY : Y ^ 2 = X := Real.sq_sqrt (by linarith)
  have hXY : X ≤ (2 : ℝ) ^ (4 * Y) := le_two_rpow_four_sqrt (by linarith)
  have hkY : (k : ℝ) ≤ (2 : ℝ) ^ (4 * Y) := le_trans (by linarith) hXY
  have hL2 := log2k_sq_le hk hkY hY1
  set S := Lhf (compose f (xorFin m)) with hSdef
  have hpos40 : 0 < (2 : ℝ) ^ (40 * Y) := two_rpow_pos _
  rw [div_le_iff₀ hpos40]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hLf0 : (0 : ℝ) ≤ Lhf f := Nat.cast_nonneg _
  have hLS : (Lhf f : ℝ) ≤ S := by exact_mod_cast Lhf_le_compose_xor hm f
  by_cases hsmall : (m : ℝ) < 2 * Real.log (2 * k)
  · have hm2 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (40 * Y) := by
      have h1 : (m : ℝ) ^ 2 ≤ 4 * Real.log (2 * k) ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ^ (12 * Y) ≤ (2 : ℝ) ^ (40 * Y) := two_rpow_mono (by linarith)
      linarith
    calc (Lhf f : ℝ) * m ^ 2 ≤ S * m ^ 2 := mul_le_mul_of_nonneg_right hLS (by positivity)
      _ ≤ S * (2 : ℝ) ^ (40 * Y) := mul_le_mul_of_nonneg_left hm2 hS0
  · have hbig : 2 * Real.log (2 * k) ≤ m := not_lt.mp hsmall
    rcases Nat.eq_zero_or_pos (Lhf f) with hz | hLpos
    · rw [hz]
      simp only [Nat.cast_zero, zero_mul]
      positivity
    set K := ⌈Y⌉₊ with hKdef
    have hK1 : 1 ≤ K := by
      rw [hKdef]
      exact Nat.ceil_pos.mpr (by linarith)
    have hKY : Y ≤ K := Nat.le_ceil Y
    have hKY1 : (K : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
    set t := 2 ^ K with htdef
    have ht2 : 2 ≤ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK1
    obtain ⟨hup, _, h3⟩ := theoremW_explicit hk hm f t ht2
    have hcore := h3 hbig
    rw [← hSdef] at hcore
    have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast hLpos) hLS
    have hSnat : S ≠ 0 := by
      intro h0
      rw [h0] at hS1
      norm_num at hS1
    have hS4 := S_le_two_rpow hk S hup
    have hlnS : Real.log S ≤ 4 * X := by
      have := Real.log_le_log (by linarith) hS4
      rw [Real.log_rpow (by norm_num)] at this
      have := log_le_one_two
      nlinarith [show 0 ≤ X by linarith]
    have hlnS0 : 0 ≤ Real.log S := Real.log_nonneg hS1
    set e := Nat.log t S with hedef
    have he : (e : ℝ) ≤ 4 * Y := by
      have hte : t ^ e ≤ S := Nat.pow_log_le_self t hSnat
      have hte' : (2 : ℝ) ^ ((K * e : Nat) : ℝ) ≤ S := by
        rw [Real.rpow_natCast]
        have : 2 ^ (K * e) ≤ S := by rw [pow_mul]; exact hte
        exact_mod_cast this
      have hKe : ((K * e : Nat) : ℝ) ≤ 4 * X :=
        (Real.rpow_le_rpow_left_iff (by norm_num)).mp (le_trans hte' hS4)
      push_cast at hKe
      have hYe : Y * e ≤ 4 * (Y * Y) := by
        have : Y * e ≤ K * e := mul_le_mul_of_nonneg_right hKY (Nat.cast_nonneg _)
        nlinarith
      nlinarith
    have h2e : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (4 * Y) := by
      rw [← Real.rpow_natCast]
      exact two_rpow_mono he
    have ht : (t : ℝ) ≤ (2 : ℝ) ^ (Y + 1) := by
      have : (t : ℝ) = (2 : ℝ) ^ (K : ℝ) := by
        rw [htdef, Real.rpow_natCast]; push_cast; ring
      rw [this]
      exact two_rpow_mono hKY1.le
    have hA : 3 * t * Real.log S + 1 ≤ (2 : ℝ) ^ (10 * Y) := by
      have e1 : (2 : ℝ) ^ (Y + 1) = 2 * (2 : ℝ) ^ Y := by
        rw [two_rpow_add, Real.rpow_one]; ring
      have h2Y : (1 : ℝ) ≤ (2 : ℝ) ^ Y := Real.one_le_rpow (by norm_num) (by linarith)
      have hstep : 3 * t * Real.log S + 1 ≤ 25 * X * (2 : ℝ) ^ Y := by
        have : (t : ℝ) * Real.log S ≤ 2 * (2 : ℝ) ^ Y * (4 * X) := by
          rw [← e1]
          exact mul_le_mul ht hlnS hlnS0 (two_rpow_pos _).le
        nlinarith
      have hX4 : 25 * X * (2 : ℝ) ^ Y ≤ 25 * (2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y :=
        mul_le_mul_of_nonneg_right (by linarith) (two_rpow_pos _).le
      have e2 : (2 : ℝ) ^ (10 * Y) = (2 : ℝ) ^ (5 : ℝ) * ((2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y) *
          (2 : ℝ) ^ (5 * Y - 5) := by
        rw [← two_rpow_add, ← two_rpow_add, ← two_rpow_add]; ring_nf
      have e3 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
      have e4 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * Y - 5) := Real.one_le_rpow (by norm_num) (by linarith)
      have hp : 0 < (2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y := mul_pos (two_rpow_pos _) (two_rpow_pos _)
      rw [e2, e3]
      have h5 : 25 * (2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y ≤ 32 * ((2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y) := by
        linarith
      have h6 : 32 * ((2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y) ≤
          32 * ((2 : ℝ) ^ (4 * Y) * (2 : ℝ) ^ Y) * (2 : ℝ) ^ (5 * Y - 5) :=
        le_mul_of_one_le_right (by positivity) e4
      linarith
    have hA0 : 0 ≤ 3 * t * Real.log S + 1 := by positivity
    have hA2 : (3 * t * Real.log S + 1) ^ 2 ≤ (2 : ℝ) ^ (20 * Y) := by
      have := pow_le_pow_left₀ hA0 hA 2
      rw [show ((2 : ℝ) ^ (10 * Y)) ^ 2 = (2 : ℝ) ^ (20 * Y) by rw [sq, ← two_rpow_add]; ring_nf] at this
      exact this
    have hB : 64 * Real.log (2 * k) ^ 2 ≤ (2 : ℝ) ^ (16 * Y) := by
      have e2 : (2 : ℝ) ^ (16 * Y) = (2 : ℝ) ^ (4 : ℝ) * (2 : ℝ) ^ (12 * Y) * (2 : ℝ) ^ (4 * Y - 4) := by
        rw [← two_rpow_add, ← two_rpow_add]; ring_nf
      have e3 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      have e4 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * Y - 4) := Real.one_le_rpow (by norm_num) (by linarith)
      have hp : 0 < (2 : ℝ) ^ (12 * Y) := two_rpow_pos _
      rw [e2, e3]
      have h6 : 16 * (2 : ℝ) ^ (12 * Y) ≤ 16 * (2 : ℝ) ^ (12 * Y) * (2 : ℝ) ^ (4 * Y - 4) :=
        le_mul_of_one_le_right (by positivity) e4
      linarith
    have hloss : 64 * (3 * t * Real.log S + 1) ^ 2 * Real.log (2 * k) ^ 2 * (2 : ℝ) ^ e ≤
        (2 : ℝ) ^ (40 * Y) := by
      have e40 : (2 : ℝ) ^ (40 * Y) = (2 : ℝ) ^ (20 * Y) * (2 : ℝ) ^ (16 * Y) * (2 : ℝ) ^ (4 * Y) := by
        rw [← two_rpow_add, ← two_rpow_add]; ring_nf
      rw [e40]
      have hl0 : 0 ≤ Real.log (2 * k) ^ 2 := sq_nonneg _
      calc 64 * (3 * t * Real.log S + 1) ^ 2 * Real.log (2 * k) ^ 2 * (2 : ℝ) ^ e
          = (3 * t * Real.log S + 1) ^ 2 * (64 * Real.log (2 * k) ^ 2) * (2 : ℝ) ^ e := by ring
        _ ≤ (2 : ℝ) ^ (20 * Y) * (2 : ℝ) ^ (16 * Y) * (2 : ℝ) ^ (4 * Y) := by
          apply mul_le_mul (mul_le_mul hA2 hB (by positivity) (two_rpow_pos _).le) h2e
            (by positivity) (by positivity)
    calc (Lhf f : ℝ) * m ^ 2
        ≤ 64 * (3 * t * Real.log S + 1) ^ 2 * Real.log (2 * k) ^ 2 * ((S : ℝ) * 2 ^ e) := hcore
      _ = S * (64 * (3 * t * Real.log S + 1) ^ 2 * Real.log (2 * k) ^ 2 * (2 : ℝ) ^ e) := by ring
      _ ≤ S * (2 : ℝ) ^ (40 * Y) := mul_le_mul_of_nonneg_left hloss hS0

end HazardFree

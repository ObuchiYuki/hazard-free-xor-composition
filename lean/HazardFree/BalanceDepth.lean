import HazardFree.Balance
import HazardFree.WStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

namespace HazardFree

variable {ι : Type}

def Ctx.lit : Ctx ι → Nat
  | Ctx.hole => 0
  | Ctx.andL C G => C.lit + G.litLeaves
  | Ctx.andR F C => F.litLeaves + C.lit
  | Ctx.orL C G => C.lit + G.litLeaves
  | Ctx.orR F C => F.litLeaves + C.lit

theorem Ctx.litLeaves_fill (C : Ctx ι) (X : Formula ι) :
    (C.fill X).litLeaves = C.lit + X.litLeaves := by
  induction C with
  | hole => simp [Ctx.fill, Ctx.lit]
  | andL C G ih => simp only [Ctx.fill, Ctx.lit, Formula.litLeaves, ih]; omega
  | andR F C ih => simp only [Ctx.fill, Ctx.lit, Formula.litLeaves, ih]; omega
  | orL C G ih => simp only [Ctx.fill, Ctx.lit, Formula.litLeaves, ih]; omega
  | orR F C ih => simp only [Ctx.fill, Ctx.lit, Formula.litLeaves, ih]; omega

def MinimalAt (T t : Nat) : Formula ι → Prop
  | Formula.and D1 D2 => D1.litLeaves * t < T ∧ D2.litLeaves * t < T
  | Formula.or D1 D2 => D1.litLeaves * t < T ∧ D2.litLeaves * t < T
  | _ => True

theorem find_split (T t : Nat) (F : Formula ι) (hF : T ≤ F.litLeaves * t) :
    ∃ C : Ctx ι, ∃ D : Formula ι, F = C.fill D ∧ T ≤ D.litLeaves * t ∧ MinimalAt T t D := by
  induction F with
  | var i => exact ⟨Ctx.hole, _, rfl, hF, trivial⟩
  | nvar i => exact ⟨Ctx.hole, _, rfl, hF, trivial⟩
  | const b => exact ⟨Ctx.hole, _, rfl, hF, trivial⟩
  | and L R ihL ihR =>
    by_cases hL : T ≤ L.litLeaves * t
    · obtain ⟨C, D, e, h1, h2⟩ := ihL hL
      exact ⟨Ctx.andL C R, D, by simp [Ctx.fill, e], h1, h2⟩
    · by_cases hR : T ≤ R.litLeaves * t
      · obtain ⟨C, D, e, h1, h2⟩ := ihR hR
        exact ⟨Ctx.andR L C, D, by simp [Ctx.fill, e], h1, h2⟩
      · exact ⟨Ctx.hole, _, rfl, hF, by simp only [MinimalAt]; omega⟩
  | or L R ihL ihR =>
    by_cases hL : T ≤ L.litLeaves * t
    · obtain ⟨C, D, e, h1, h2⟩ := ihL hL
      exact ⟨Ctx.orL C R, D, by simp [Ctx.fill, e], h1, h2⟩
    · by_cases hR : T ≤ R.litLeaves * t
      · obtain ⟨C, D, e, h1, h2⟩ := ihR hR
        exact ⟨Ctx.orR L C, D, by simp [Ctx.fill, e], h1, h2⟩
      · exact ⟨Ctx.hole, _, rfl, hF, by simp only [MinimalAt]; omega⟩

def EvalEq (G F : Formula ι) : Prop := ∀ α, G.eval α = F.eval α

theorem leaf_of_depth_zero_lit_zero {G : Formula ι} (hd : G.depth = 0) (hl : G.litLeaves = 0) :
    ∃ c, G = Formula.const c := by
  cases G with
  | var i => simp [Formula.litLeaves] at hl
  | nvar i => simp [Formula.litLeaves] at hl
  | const c => exact ⟨c, rfl⟩
  | and L R => simp [Formula.depth] at hd
  | or L R => simp [Formula.depth] at hd

theorem small_base (F : Formula ι) (hF : F.litLeaves ≤ 1) :
    ∃ G : Formula ι, EvalEq G F ∧ G.litLeaves ≤ F.litLeaves ∧ G.depth = 0 := by
  induction F with
  | var i => exact ⟨_, fun _ => rfl, le_refl _, rfl⟩
  | nvar i => exact ⟨_, fun _ => rfl, le_refl _, rfl⟩
  | const b => exact ⟨_, fun _ => rfl, le_refl _, rfl⟩
  | and L R ihL ihR =>
    simp only [Formula.litLeaves] at hF
    obtain ⟨GL, eL, lL, dL⟩ := ihL (by omega)
    obtain ⟨GR, eR, lR, dR⟩ := ihR (by omega)
    by_cases h0 : L.litLeaves = 0
    · obtain ⟨c, rfl⟩ := leaf_of_depth_zero_lit_zero dL (by omega)
      cases c
      · refine ⟨Formula.const false, fun α => ?_, Nat.zero_le _, rfl⟩
        show K3.ofBool false = K3.and (L.eval α) (R.eval α)
        rw [← eL α]
        cases R.eval α <;> rfl
      · refine ⟨GR, fun α => ?_, by simp only [Formula.litLeaves]; omega, dR⟩
        show GR.eval α = K3.and (L.eval α) (R.eval α)
        rw [← eL α, ← eR α]
        cases GR.eval α <;> rfl
    · obtain ⟨c, rfl⟩ := leaf_of_depth_zero_lit_zero dR (by omega)
      cases c
      · refine ⟨Formula.const false, fun α => ?_, Nat.zero_le _, rfl⟩
        show K3.ofBool false = K3.and (L.eval α) (R.eval α)
        rw [← eR α]
        cases L.eval α <;> rfl
      · refine ⟨GL, fun α => ?_, by simp only [Formula.litLeaves]; omega, dL⟩
        show GL.eval α = K3.and (L.eval α) (R.eval α)
        rw [← eL α, ← eR α]
        cases GL.eval α <;> rfl
  | or L R ihL ihR =>
    simp only [Formula.litLeaves] at hF
    obtain ⟨GL, eL, lL, dL⟩ := ihL (by omega)
    obtain ⟨GR, eR, lR, dR⟩ := ihR (by omega)
    by_cases h0 : L.litLeaves = 0
    · obtain ⟨c, rfl⟩ := leaf_of_depth_zero_lit_zero dL (by omega)
      cases c
      · refine ⟨GR, fun α => ?_, by simp only [Formula.litLeaves]; omega, dR⟩
        show GR.eval α = K3.or (L.eval α) (R.eval α)
        rw [← eL α, ← eR α]
        cases GR.eval α <;> rfl
      · refine ⟨Formula.const true, fun α => ?_, Nat.zero_le _, rfl⟩
        show K3.ofBool true = K3.or (L.eval α) (R.eval α)
        rw [← eL α]
        cases R.eval α <;> rfl
    · obtain ⟨c, rfl⟩ := leaf_of_depth_zero_lit_zero dR (by omega)
      cases c
      · refine ⟨GL, fun α => ?_, by simp only [Formula.litLeaves]; omega, dL⟩
        show GL.eval α = K3.or (L.eval α) (R.eval α)
        rw [← eL α, ← eR α]
        cases GL.eval α <;> rfl
      · refine ⟨Formula.const true, fun α => ?_, Nat.zero_le _, rfl⟩
        show K3.ofBool true = K3.or (L.eval α) (R.eval α)
        rw [← eR α]
        cases L.eval α <;> rfl

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at this ⊢
  linarith

theorem three_le_log {t n : Nat} (ht : 2 ≤ t) (hn : 2 ≤ n) : (3 : ℝ) ≤ 3 * t * Real.log n := by
  have hl2 := half_le_log_two
  have hlog : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

theorem log_step_D {t n a : Nat} (ht : 2 ≤ t) (hn : 2 ≤ n) (ha : a * t ≤ (t - 1) * n) :
    3 * t * Real.log a + 3 ≤ 3 * t * Real.log n := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    simpa using three_le_log ht hn
  · have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have htm : ((t - 1 : Nat) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have ha' : (a : ℝ) * t ≤ ((t : ℝ) - 1) * n := by
      rw [← htm]
      exact_mod_cast ha
    have hapos : (0 : ℝ) < a := by exact_mod_cast hpos
    have hnpos : (0 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have htpos : (0 : ℝ) < t := by linarith
    have hle : (a : ℝ) ≤ n * (1 - 1 / t) := by
      rw [show (n : ℝ) * (1 - 1 / t) = ((t : ℝ) - 1) * n / t by field_simp]
      rw [le_div_iff₀ htpos]
      linarith
    have hfac : (0 : ℝ) < 1 - 1 / t := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have h1 : Real.log a ≤ Real.log n + Real.log (1 - 1 / t) := by
      rw [← Real.log_mul (ne_of_gt hnpos) (ne_of_gt hfac)]
      exact Real.log_le_log hapos hle
    have h2 : Real.log (1 - 1 / t) ≤ (1 - 1 / t) - 1 := Real.log_le_sub_one_of_pos hfac
    have h3 : (3 * t : ℝ) * (1 / t) = 3 := by field_simp
    have h4 : 3 * t * Real.log a ≤ 3 * t * (Real.log n - 1 / t) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    nlinarith

theorem log_step_C {t n r : Nat} (ht : 2 ≤ t) (hn : 2 ≤ n) (hr : r * t ≤ n) :
    3 * t * Real.log r + 2 ≤ 3 * t * Real.log n := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0
    have := three_le_log ht hn
    simp
    linarith
  · have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hpos
    have htpos : (0 : ℝ) < t := by linarith
    have hr' : (r : ℝ) * t ≤ n := by exact_mod_cast hr
    have h1 : Real.log r + Real.log t ≤ Real.log n := by
      rw [← Real.log_mul (ne_of_gt hrpos) (ne_of_gt htpos)]
      exact Real.log_le_log (by positivity) hr'
    have hl2 := half_le_log_two
    have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht'
    nlinarith

theorem balance (t : Nat) (ht : 2 ≤ t) : ∀ (n : Nat) (F : Formula ι), F.litLeaves = n →
    ∃ G : Formula ι, EvalEq G F ∧ G.litLeaves ≤ n * 2 ^ (Nat.log t n) ∧
      (G.depth : ℝ) ≤ 3 * t * Real.log n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn
  by_cases hsmall : n ≤ 1
  · obtain ⟨G, eG, lG, dG⟩ := small_base F (by omega)
    refine ⟨G, eG, ?_, ?_⟩
    · have : 1 ≤ 2 ^ (Nat.log t n) := Nat.one_le_two_pow
      rw [← hn] at this ⊢
      nlinarith
    · rw [dG]
      simp only [Nat.cast_zero]
      have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      positivity
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨C, D, e, hD, hmin⟩ := find_split ((t - 1) * n) t F (by
      rw [hn]
      have : (t - 1) * n ≤ t * n := Nat.mul_le_mul_right _ (Nat.sub_le t 1)
      linarith [Nat.mul_comm n t])
    have hsum : n = C.lit + D.litLeaves := by rw [← hn, e, Ctx.litLeaves_fill]
    set r := C.lit with hr_def
    set a := D.litLeaves with ha_def
    have ha1 : 1 ≤ a := by
      by_contra h
      have : a = 0 := by omega
      rw [this] at hD
      simp at hD
      omega
    have hrt : r * t ≤ n := by
      have h1 : (t - 1) * n ≤ a * t := hD
      zify [show 1 ≤ t by omega] at h1 ⊢
      have hnz : (n : ℤ) = r + a := by exact_mod_cast hsum
      nlinarith
    have hrn : r < n := by omega
    have hC0 : (C.fill (Formula.const false)).litLeaves = r := by
      rw [Ctx.litLeaves_fill, hr_def]; simp [Formula.litLeaves]
    have hC1 : (C.fill (Formula.const true)).litLeaves = r := by
      rw [Ctx.litLeaves_fill, hr_def]; simp [Formula.litLeaves]
    obtain ⟨G0, e0, l0, d0⟩ := ih r hrn _ hC0
    obtain ⟨G1, e1, l1, d1⟩ := ih r hrn _ hC1
    have hP : ∀ x, x ≤ n → 2 ^ (Nat.log t x) ≤ 2 ^ (Nat.log t n) := fun x hx =>
      Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right hx)
    have hPr : r * (2 * 2 ^ (Nat.log t r)) ≤ r * 2 ^ (Nat.log t n) := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · rw [h0]; simp
      · apply Nat.mul_le_mul_left
        have hl : Nat.log t r + 1 ≤ Nat.log t n := by
          rw [← Nat.log_mul_base (by omega) (by omega)]
          exact Nat.log_mono_right hrt
        calc 2 * 2 ^ (Nat.log t r) = 2 ^ (Nat.log t r + 1) := by ring
          _ ≤ 2 ^ (Nat.log t n) := Nat.pow_le_pow_right (by norm_num) hl
    have hdC0 := log_step_C ht hn2 hrt
    have hbase3 := three_le_log ht hn2
    have hDexists : ∃ D' : Formula ι, EvalEq D' D ∧ D'.litLeaves ≤ a * 2 ^ (Nat.log t n) ∧
        (D'.depth : ℝ) + 2 ≤ 3 * t * Real.log n := by
      have hPn : 1 ≤ 2 ^ (Nat.log t n) := Nat.one_le_two_pow
      cases D with
      | var i =>
        refine ⟨Formula.var i, fun _ => rfl, ?_, ?_⟩
        · rw [ha_def]
          exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        · simp only [Formula.depth, Nat.cast_zero, zero_add]
          linarith
      | nvar i =>
        refine ⟨Formula.nvar i, fun _ => rfl, ?_, ?_⟩
        · rw [ha_def]
          exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        · simp only [Formula.depth, Nat.cast_zero, zero_add]
          linarith
      | const c =>
        refine ⟨Formula.const c, fun _ => rfl, ?_, ?_⟩
        · rw [ha_def]
          exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        · simp only [Formula.depth, Nat.cast_zero, zero_add]
          linarith
      | and D1 D2 =>
        obtain ⟨hm1, hm2⟩ := hmin
        have ha12 : a = D1.litLeaves + D2.litLeaves := rfl
        have hlt1 : D1.litLeaves < n := by
          by_contra h
          have : n * t ≤ D1.litLeaves * t := Nat.mul_le_mul_right _ (by omega)
          have : (t - 1) * n ≤ t * n := Nat.mul_le_mul_right _ (Nat.sub_le t 1)
          nlinarith [Nat.mul_comm n t]
        have hlt2 : D2.litLeaves < n := by
          by_contra h
          have : n * t ≤ D2.litLeaves * t := Nat.mul_le_mul_right _ (by omega)
          have : (t - 1) * n ≤ t * n := Nat.mul_le_mul_right _ (Nat.sub_le t 1)
          nlinarith [Nat.mul_comm n t]
        obtain ⟨H1, f1, m1, g1⟩ := ih _ hlt1 D1 rfl
        obtain ⟨H2, f2, m2, g2⟩ := ih _ hlt2 D2 rfl
        refine ⟨Formula.and H1 H2, fun α => by simp only [Formula.eval, f1 α, f2 α], ?_, ?_⟩
        · simp only [Formula.litLeaves]
          have := hP _ hlt1.le
          have := hP _ hlt2.le
          rw [ha12, Nat.add_mul]
          exact Nat.add_le_add (le_trans m1 (Nat.mul_le_mul_left _ (hP _ hlt1.le)))
            (le_trans m2 (Nat.mul_le_mul_left _ (hP _ hlt2.le)))
        · have s1 := log_step_D ht hn2 hm1.le
          have s2 := log_step_D ht hn2 hm2.le
          have hd1 : (H1.depth : ℝ) ≤ 3 * t * Real.log n - 3 := by linarith
          have hd2 : (H2.depth : ℝ) ≤ 3 * t * Real.log n - 3 := by linarith
          have hm := max_le hd1 hd2
          simp only [Formula.depth, Nat.cast_add, Nat.cast_max, Nat.cast_one]
          linarith
      | or D1 D2 =>
        obtain ⟨hm1, hm2⟩ := hmin
        have ha12 : a = D1.litLeaves + D2.litLeaves := rfl
        have hlt1 : D1.litLeaves < n := by
          by_contra h
          have : n * t ≤ D1.litLeaves * t := Nat.mul_le_mul_right _ (by omega)
          have : (t - 1) * n ≤ t * n := Nat.mul_le_mul_right _ (Nat.sub_le t 1)
          nlinarith [Nat.mul_comm n t]
        have hlt2 : D2.litLeaves < n := by
          by_contra h
          have : n * t ≤ D2.litLeaves * t := Nat.mul_le_mul_right _ (by omega)
          have : (t - 1) * n ≤ t * n := Nat.mul_le_mul_right _ (Nat.sub_le t 1)
          nlinarith [Nat.mul_comm n t]
        obtain ⟨H1, f1, m1, g1⟩ := ih _ hlt1 D1 rfl
        obtain ⟨H2, f2, m2, g2⟩ := ih _ hlt2 D2 rfl
        refine ⟨Formula.or H1 H2, fun α => by simp only [Formula.eval, f1 α, f2 α], ?_, ?_⟩
        · simp only [Formula.litLeaves]
          rw [ha12, Nat.add_mul]
          exact Nat.add_le_add (le_trans m1 (Nat.mul_le_mul_left _ (hP _ hlt1.le)))
            (le_trans m2 (Nat.mul_le_mul_left _ (hP _ hlt2.le)))
        · have s1 := log_step_D ht hn2 hm1.le
          have s2 := log_step_D ht hn2 hm2.le
          have hd1 : (H1.depth : ℝ) ≤ 3 * t * Real.log n - 3 := by linarith
          have hd2 : (H2.depth : ℝ) ≤ 3 * t * Real.log n - 3 := by linarith
          have hm := max_le hd1 hd2
          simp only [Formula.depth, Nat.cast_add, Nat.cast_max, Nat.cast_one]
          linarith
    obtain ⟨D', eD, lD, dD⟩ := hDexists
    refine ⟨Formula.or G0 (Formula.and D' G1), ?_, ?_, ?_⟩
    · intro α
      rw [e, Ctx.eval_fill_decomp C D α]
      simp only [Formula.eval, e0 α, e1 α, eD α]
    · simp only [Formula.litLeaves]
      have hnP : n * 2 ^ (Nat.log t n) = r * 2 ^ (Nat.log t n) + a * 2 ^ (Nat.log t n) := by
        rw [hsum, Nat.add_mul]
      rw [hnP]
      calc G0.litLeaves + (D'.litLeaves + G1.litLeaves)
          ≤ r * 2 ^ (Nat.log t r) + (a * 2 ^ (Nat.log t n) + r * 2 ^ (Nat.log t r)) :=
            Nat.add_le_add l0 (Nat.add_le_add lD l1)
        _ = r * (2 * 2 ^ (Nat.log t r)) + a * 2 ^ (Nat.log t n) := by ring
        _ ≤ r * 2 ^ (Nat.log t n) + a * 2 ^ (Nat.log t n) := Nat.add_le_add_right hPr _
    · have hg0 : (G0.depth : ℝ) ≤ 3 * t * Real.log n - 2 := by linarith
      have hg1 : (G1.depth : ℝ) ≤ 3 * t * Real.log n - 2 := by linarith
      have hgD : (D'.depth : ℝ) ≤ 3 * t * Real.log n - 2 := by linarith
      have hm1 := max_le hgD hg1
      have hm0 := max_le (show (G0.depth : ℝ) ≤ 3 * t * Real.log n - 1 by linarith)
        (show max (D'.depth : ℝ) (G1.depth : ℝ) + 1 ≤ 3 * t * Real.log n - 1 by linarith)
      simp only [Formula.depth, Nat.cast_add, Nat.cast_max, Nat.cast_one]
      linarith

end HazardFree

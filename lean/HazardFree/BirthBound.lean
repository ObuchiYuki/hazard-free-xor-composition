import HazardFree.Birth

namespace HazardFree

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalB_setVar (j : ι) (b : Bool) (F : Formula ι) (y : ι → Bool) :
    (F.setVar j b).evalB y = F.evalB (Function.update y j b) := by
  induction F with
  | var i =>
    by_cases hi : i = j
    · subst hi
      simp [Formula.setVar, Formula.evalB]
    · simp [Formula.setVar, Formula.evalB, hi]
  | nvar i =>
    by_cases hi : i = j
    · subst hi
      simp [Formula.setVar, Formula.evalB]
    · simp [Formula.setVar, Formula.evalB, hi]
  | const c => rfl
  | and F G ihF ihG => simp only [Formula.setVar, Formula.evalB, ihF, ihG]
  | or F G ihF ihG => simp only [Formula.setVar, Formula.evalB, ihF, ihG]

omit [Fintype ι] in
theorem occ_setVar {j i : ι} {b : Bool} {F : Formula ι} (h : (F.setVar j b).Occ i) : i ≠ j := by
  induction F with
  | var k =>
    by_cases hk : k = j
    · simp [Formula.setVar, hk, Formula.Occ] at h
    · simp only [Formula.setVar, hk, ite_false, Formula.Occ] at h
      subst h
      exact hk
  | nvar k =>
    by_cases hk : k = j
    · simp [Formula.setVar, hk, Formula.Occ] at h
    · simp only [Formula.setVar, hk, ite_false, Formula.Occ] at h
      subst h
      exact hk
  | const c => simp [Formula.setVar, Formula.Occ] at h
  | and F G ihF ihG =>
    rcases h with h | h
    · exact ihF h
    · exact ihG h
  | or F G ihF ihG =>
    rcases h with h | h
    · exact ihF h
    · exact ihG h

omit [Fintype ι] in
theorem isLitOf_upd {A : Formula ι} {ρ : ι → Option Bool} {i j : ι} (hρ : ρ i = none)
    (hij : i ≠ j) (b : Bool) (h : IsLitOf (A.restrict ρ).evalB j) :
    IsLitOf (A.restrict (upd ρ i b)).evalB j := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun y => ?_⟩
  rw [evalB_restrict, fillB_upd_of_none hρ, ← evalB_restrict, ha,
    Function.update_of_ne (Ne.symm hij)]

omit [Fintype ι] in
theorem isLitFn_setVar {A B : Formula ι} {ρ : ι → Option Bool} {j k : ι}
    (hA : IsLitOf (A.restrict ρ).evalB j) (hB : IsLitOf (B.restrict ρ).evalB k) (hkj : k ≠ j) :
    IsLitFn ((B.setVar j false).restrict ρ).evalB := by
  have hρ := none_of_isLitOf hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨k, b, fun y => ?_⟩
  have e : Function.update (fillB ρ y) j false = fillB ρ (Function.update y j false) := by
    funext m
    by_cases hm : m = j
    · subst hm
      simp [fillB, hρ]
    · simp only [Function.update_of_ne hm, fillB]
  rw [evalB_restrict, evalB_setVar, e, ← evalB_restrict, hb, Function.update_of_ne hkj]

theorem sum_isLitOf_le (g : (ι → Bool) → Bool) :
    ∑ j, indR (IsLitOf g j) ≤ indR (IsLitFn g) := by
  by_cases h : IsLitFn g
  · obtain ⟨j0, hj0⟩ := h
    rw [indR_of_true ⟨j0, hj0⟩]
    rw [Finset.sum_eq_single j0]
    · exact indR_le_one _
    · intro j _ hj
      exact indR_of_false (fun hl => hj (isLitOf_unique hl hj0))
    · intro hn
      exact absurd (Finset.mem_univ j0) hn
  · rw [indR_of_false h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j _
    exact indR_of_false (fun hl => h ⟨j, hl⟩)

end HazardFree

theorem HazardFree.birthBound : HazardFree.BirthBound := by
  intro ι _ _ A B p hp0 hp1
  open HazardFree in
  have hq := qOf_nonneg hp0 hp1
  open HazardFree in
  have hwt := fun ρ => wt_nonneg' (ι := ι) hp0 hp1 ρ
  open HazardFree in
  let μj : ι → (ι → Option Bool) → ℝ := fun j ρ => wt p ρ * indR (IsLitOf (A.restrict ρ).evalB j)
  open HazardFree in
  have hμj : ∀ j ρ, 0 ≤ μj j ρ := fun j ρ => mul_nonneg (hwt ρ) (indR_nonneg _)
  open HazardFree in
  have hpt : ∀ ρ, indR (BirthEv (A.restrict ρ).evalB (B.restrict ρ).evalB) ≤
      ∑ j, indR (IsLitOf (A.restrict ρ).evalB j) *
        indR (IsLitFn ((B.setVar j false).restrict ρ).evalB) := by
    intro ρ
    by_cases hb : BirthEv (A.restrict ρ).evalB (B.restrict ρ).evalB
    · obtain ⟨j, k, hjk, hA, hB⟩ := hb
      rw [indR_of_true ⟨j, k, hjk, hA, hB⟩]
      have hterm : indR (IsLitOf (A.restrict ρ).evalB j) *
          indR (IsLitFn ((B.setVar j false).restrict ρ).evalB) = 1 := by
        rw [indR_of_true hA, indR_of_true (isLitFn_setVar hA hB (Ne.symm hjk))]
        norm_num
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun j => indR (IsLitOf (A.restrict ρ).evalB j) *
          indR (IsLitFn ((B.setVar j false).restrict ρ).evalB))
        (fun i _ => mul_nonneg (indR_nonneg _) (indR_nonneg _)) (Finset.mem_univ j)
    · rw [indR_of_false hb]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (indR_nonneg _) (indR_nonneg _))
  open HazardFree in
  have hstep2 : ∀ j, ∑ ρ, μj j ρ * indR (IsLitFn ((B.setVar j false).restrict ρ).evalB) ≤
      qOf p / 2 * Real.sqrt B.litLeaves * ∑ ρ, μj j ρ := by
    intro j
    have hr : ∀ ρ i b, ρ i = none → (B.setVar j false).Occ i → μj j ρ ≤ qOf p * μj j (upd ρ i b) := by
      intro ρ i b hρ ho
      have hij := occ_setVar ho
      have hclos : indR (IsLitOf (A.restrict ρ).evalB j) ≤
          indR (IsLitOf (A.restrict (upd ρ i b)).evalB j) :=
        indR_le_of_imp (isLitOf_upd hρ hij b)
      show wt p ρ * indR (IsLitOf (A.restrict ρ).evalB j) ≤
        qOf p * (wt p (upd ρ i b) * indR (IsLitOf (A.restrict (upd ρ i b)).evalB j))
      rw [wt_ratio hp0 hp1 hρ b, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hclos (hwt _)) hq
    have h1 := survival_general (hμj j) hq (B.setVar j false) hr
    have hsq : Real.sqrt ((B.setVar j false).litLeaves) ≤ Real.sqrt B.litLeaves :=
      Real.sqrt_le_sqrt (by exact_mod_cast Formula.litLeaves_setVar_le j false B)
    have hS : 0 ≤ ∑ ρ, μj j ρ := Finset.sum_nonneg (fun ρ _ => hμj j ρ)
    refine le_trans h1 ?_
    apply mul_le_mul_of_nonneg_right _ hS
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  open HazardFree in
  have hstep3 : ∑ j, ∑ ρ, μj j ρ ≤ qOf p / 2 * Real.sqrt A.litLeaves := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (survivalBound ι A p hp0 hp1)
    unfold Ex
    apply Finset.sum_le_sum
    intro ρ _
    show ∑ j, wt p ρ * indR (IsLitOf (A.restrict ρ).evalB j) ≤ wt p ρ * indR (IsLitFn (A.restrict ρ).evalB)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_isLitOf_le _) (hwt ρ)
  open HazardFree in
  calc Ex p (fun ρ => indR (BirthEv (A.restrict ρ).evalB (B.restrict ρ).evalB))
      ≤ ∑ ρ, wt p ρ * ∑ j, indR (IsLitOf (A.restrict ρ).evalB j) *
          indR (IsLitFn ((B.setVar j false).restrict ρ).evalB) := by
        unfold Ex
        exact Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (hpt ρ) (hwt ρ))
    _ = ∑ j, ∑ ρ, μj j ρ * indR (IsLitFn ((B.setVar j false).restrict ρ).evalB) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [μj]
        ring
    _ ≤ ∑ j, qOf p / 2 * Real.sqrt B.litLeaves * ∑ ρ, μj j ρ :=
        Finset.sum_le_sum (fun j _ => hstep2 j)
    _ = qOf p / 2 * Real.sqrt B.litLeaves * ∑ j, ∑ ρ, μj j ρ := by rw [Finset.mul_sum]
    _ ≤ qOf p / 2 * Real.sqrt B.litLeaves * (qOf p / 2 * Real.sqrt A.litLeaves) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = qOf p ^ 2 / 4 * Real.sqrt (A.litLeaves * B.litLeaves) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]
        ring

theorem HazardFree.corWPrime : HazardFree.CorWPrime :=
  HazardFree.corWPrime_of HazardFree.survivalBound HazardFree.birthBound

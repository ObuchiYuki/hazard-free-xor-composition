import HazardFree.Survival
import Mathlib.Tactic.FieldSimp

namespace HazardFree

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem fillB_upd_of_none {ρ : ι → Option Bool} {i : ι} (hρ : ρ i = none) (b : Bool) (y : ι → Bool) :
    fillB (upd ρ i b) y = fillB ρ (Function.update y i b) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [fillB, upd, hρ]
  · simp [fillB, upd, Function.update_of_ne hk]

omit [Fintype ι] in
theorem comp_upd_eq_fillB {ρ : ι → Option Bool} {j : ι} (hρ : ρ j = none) (c : Bool) :
    comp (upd ρ j c) = fillB ρ (Function.update (fun _ => false) j c) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [comp, fillB, upd, hρ]
  · simp only [comp, fillB, upd, Function.update_of_ne hk]
    cases ρ k <;> rfl

omit [Fintype ι] in
theorem none_of_isLitOf {A : Formula ι} {ρ : ι → Option Bool} {j : ι}
    (h : IsLitOf (A.restrict ρ).evalB j) : ρ j = none := by
  obtain ⟨a, ha⟩ := h
  cases hρ : ρ j with
  | none => rfl
  | some c =>
    exfalso
    have e : fillB ρ (fun _ => false) = fillB ρ (Function.update (fun _ => false) j true) := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp [fillB, hρ]
      · simp [fillB, Function.update_of_ne hk]
    have h0 := ha (fun _ => false)
    have h1 := ha (Function.update (fun _ => false) j true)
    rw [evalB_restrict] at h0 h1
    rw [e, h1] at h0
    cases a <;> simp at h0

omit [Fintype ι] in
theorem isLitOf_unique {g : (ι → Bool) → Bool} {j j' : ι} (h : IsLitOf g j) (h' : IsLitOf g j') :
    j = j' := by
  by_contra hne
  obtain ⟨a, ha⟩ := h
  obtain ⟨a', ha'⟩ := h'
  have e0 := ha (fun _ => false)
  have e0' := ha' (fun _ => false)
  have e1 := ha (Function.update (fun _ => false) j true)
  have e1' := ha' (Function.update (fun _ => false) j true)
  rw [Function.update_self] at e1
  rw [Function.update_of_ne (Ne.symm hne)] at e1'
  rw [e1] at e1'
  rw [e0] at e0'
  cases a <;> cases a' <;> simp_all

omit [Fintype ι] in
theorem edge_of_lit {A : Formula ι} {ρ : ι → Option Bool} {j : ι}
    (h : IsLitOf (A.restrict ρ).evalB j) :
    EdgeP (fun ρ' => A.evalB (comp ρ') = true) (fun ρ' => A.evalB (comp ρ') = false) ρ j := by
  have hρ := none_of_isLitOf h
  obtain ⟨a, ha⟩ := h
  have key : ∀ c, A.evalB (comp (upd ρ j c)) = xor c a := by
    intro c
    rw [comp_upd_eq_fillB hρ, ← evalB_restrict, ha, Function.update_self]
  refine ⟨hρ, ?_⟩
  cases a
  · exact Or.inl ⟨by show _ = true; rw [key]; rfl, by show _ = false; rw [key]; rfl⟩
  · exact Or.inr ⟨by show _ = true; rw [key]; rfl, by show _ = false; rw [key]; rfl⟩

theorem survival_general {μ : (ι → Option Bool) → ℝ} (hμ : ∀ ρ, 0 ≤ μ ρ) {q : ℝ} (hq : 0 ≤ q)
    (A : Formula ι) (hr : ∀ ρ j b, ρ j = none → A.Occ j → μ ρ ≤ q * μ (upd ρ j b)) :
    ∑ ρ, μ ρ * indR (IsLitFn (A.restrict ρ).evalB) ≤
      q / 2 * Real.sqrt A.litLeaves * ∑ ρ, μ ρ := by
  set U1 : (ι → Option Bool) → Prop := fun ρ' => A.evalB (comp ρ') = true
  set U0 : (ι → Option Bool) → Prop := fun ρ' => A.evalB (comp ρ') = false
  have hpt : ∀ ρ, indR (IsLitFn (A.restrict ρ).evalB) ≤ ∑ i, indR (EdgeP U1 U0 ρ i) := by
    intro ρ
    by_cases hl : IsLitFn (A.restrict ρ).evalB
    · obtain ⟨j, hj⟩ := hl
      rw [indR_of_true ⟨j, hj⟩, ← indR_of_true (edge_of_lit hj)]
      exact Finset.single_le_sum (f := fun i => indR (EdgeP U1 U0 ρ i))
        (fun i _ => indR_nonneg _) (Finset.mem_univ j)
    · rw [indR_of_false hl]
      exact Finset.sum_nonneg (fun i _ => indR_nonneg _)
  have h1 : ∑ ρ, μ ρ * indR (IsLitFn (A.restrict ρ).evalB) ≤ edgeMass μ U1 U0 := by
    unfold edgeMass
    apply Finset.sum_le_sum
    intro ρ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpt ρ) (hμ ρ)
  have h2 := edge_claim hμ hq A hr U1 U0 (fun ρ h => h) (fun ρ h => h)
  have hM : massOf μ U1 + massOf μ U0 = ∑ ρ, μ ρ := by
    unfold massOf
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases h : A.evalB (comp ρ) = true
    · rw [indR_of_true (show U1 ρ from h), indR_of_false (show ¬ U0 ρ by simp [U0, h])]
      ring
    · rw [indR_of_false (show ¬ U1 ρ from h),
        indR_of_true (show U0 ρ by simpa [U0] using h)]
      ring
  have hm1 := massOf_nonneg hμ U1
  have hm0 := massOf_nonneg hμ U0
  have hs : (0 : ℝ) ≤ A.litLeaves := Nat.cast_nonneg _
  have hprod : massOf μ U1 * massOf μ U0 ≤ (∑ ρ, μ ρ) ^ 2 / 4 := by
    rw [← hM]
    nlinarith [sq_nonneg (massOf μ U1 - massOf μ U0)]
  have hT : (q / 2 * Real.sqrt A.litLeaves * ∑ ρ, μ ρ) ^ 2 =
      q ^ 2 / 4 * A.litLeaves * (∑ ρ, μ ρ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs]
    ring
  have hE2 : edgeMass μ U1 U0 ^ 2 ≤ (q / 2 * Real.sqrt A.litLeaves * ∑ ρ, μ ρ) ^ 2 := by
    rw [hT]
    have hqs : 0 ≤ q ^ 2 * A.litLeaves := mul_nonneg (sq_nonneg q) hs
    calc edgeMass μ U1 U0 ^ 2 ≤ q ^ 2 * A.litLeaves * massOf μ U1 * massOf μ U0 := h2
      _ = q ^ 2 * A.litLeaves * (massOf μ U1 * massOf μ U0) := by ring
      _ ≤ q ^ 2 * A.litLeaves * ((∑ ρ, μ ρ) ^ 2 / 4) := mul_le_mul_of_nonneg_left hprod hqs
      _ = q ^ 2 / 4 * A.litLeaves * (∑ ρ, μ ρ) ^ 2 := by ring
  have hsum : 0 ≤ ∑ ρ, μ ρ := Finset.sum_nonneg (fun ρ _ => hμ ρ)
  exact le_trans h1 (le_of_sq_le_sq' (edgeMass_nonneg hμ U1 U0) (by positivity) hE2)

noncomputable def wtf (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

omit [DecidableEq ι] in
theorem wt_eq (p : ℝ) (ρ : ι → Option Bool) : wt p ρ = ∏ i, wtf p (ρ i) := by
  unfold wt
  apply Finset.prod_congr rfl
  intro i _
  cases ρ i <;> rfl

theorem wt_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ρ : ι → Option Bool} {j : ι}
    (hρ : ρ j = none) (b : Bool) : wt p ρ = qOf p * wt p (upd ρ j b) := by
  rw [wt_eq, wt_eq, ← Finset.mul_prod_erase _ (fun i => wtf p (ρ i)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => wtf p (upd ρ j b i)) (Finset.mem_univ j)]
  have hrest : ∏ i ∈ Finset.univ.erase j, wtf p (upd ρ j b i) =
      ∏ i ∈ Finset.univ.erase j, wtf p (ρ i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [upd, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  simp only [upd, Function.update_self, hρ, wtf]
  have h1p : (1 - p) ≠ 0 := by linarith
  unfold qOf
  field_simp

theorem wt_sum (p : ℝ) : ∑ ρ : ι → Option Bool, wt p ρ = 1 := by
  have h : ∑ o : Option Bool, wtf p o = 1 := by
    rw [Fintype.sum_option]
    simp [wtf]
    ring
  calc ∑ ρ : ι → Option Bool, wt p ρ = ∑ ρ : ι → Option Bool, ∏ i, wtf p (ρ i) :=
        Finset.sum_congr rfl (fun ρ _ => wt_eq p ρ)
    _ = ∏ i : ι, ∑ o : Option Bool, wtf p o := (Fintype.prod_sum (fun (_ : ι) (o : Option Bool) => wtf p o)).symm
    _ = 1 := by simp [h]

omit [DecidableEq ι] in
theorem wt_nonneg' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ι → Option Bool) : 0 ≤ wt p ρ :=
  wt_nonneg hp0.le hp1.le ρ

theorem qOf_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ qOf p := by
  unfold qOf
  apply div_nonneg <;> linarith

end HazardFree

theorem HazardFree.survivalBound : HazardFree.SurvivalBound := by
  intro ι _ _ A p hp0 hp1
  have := HazardFree.survival_general (μ := HazardFree.wt p) (HazardFree.wt_nonneg' hp0 hp1)
    (HazardFree.qOf_nonneg hp0 hp1) A
    (fun ρ j b hρ _ => le_of_eq (HazardFree.wt_ratio hp0 hp1 hρ b))
  rw [HazardFree.wt_sum, mul_one] at this
  exact this

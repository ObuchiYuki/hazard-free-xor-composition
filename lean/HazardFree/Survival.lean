import HazardFree.Assemble

namespace HazardFree

open Finset

def Formula.Occ {ι : Type} : Formula ι → ι → Prop
  | Formula.var i, j => i = j
  | Formula.nvar i, j => i = j
  | Formula.const _, _ => False
  | Formula.and F G, j => F.Occ j ∨ G.Occ j
  | Formula.or F G, j => F.Occ j ∨ G.Occ j

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def comp (ρ : ι → Option Bool) : ι → Bool := fun i => (ρ i).getD false

def upd (ρ : ι → Option Bool) (i : ι) (b : Bool) : ι → Option Bool :=
  Function.update ρ i (some b)

noncomputable def massOf (μ : (ι → Option Bool) → ℝ) (X : (ι → Option Bool) → Prop) : ℝ :=
  ∑ ρ, μ ρ * indR (X ρ)

def EdgeP (X Y : (ι → Option Bool) → Prop) (ρ : ι → Option Bool) (i : ι) : Prop :=
  ρ i = none ∧ ((X (upd ρ i true) ∧ Y (upd ρ i false)) ∨ (X (upd ρ i false) ∧ Y (upd ρ i true)))

noncomputable def edgeMass (μ : (ι → Option Bool) → ℝ) (X Y : (ι → Option Bool) → Prop) : ℝ :=
  ∑ ρ, ∑ i, μ ρ * indR (EdgeP X Y ρ i)

omit [Fintype ι] in
theorem comp_upd_ne {ρ : ι → Option Bool} {i j : ι} (h : i ≠ j) (b : Bool) :
    comp (upd ρ i b) j = comp ρ j := by
  simp [comp, upd, Function.update_of_ne (Ne.symm h)]

omit [Fintype ι] in
theorem comp_upd_self (ρ : ι → Option Bool) (i : ι) (b : Bool) : comp (upd ρ i b) i = b := by
  simp [comp, upd]

theorem indR_le_of_imp {P Q : Prop} (h : P → Q) : indR P ≤ indR Q := by
  unfold indR
  by_cases hP : P
  · simp [hP, h hP]
  · by_cases hQ : Q <;> simp [hP, hQ]

theorem indR_le_one (P : Prop) : indR P ≤ 1 := by
  unfold indR
  split_ifs <;> norm_num

theorem indR_of_false {P : Prop} (h : ¬ P) : indR P = 0 := by
  simp [indR, h]

theorem indR_of_true {P : Prop} (h : P) : indR P = 1 := by
  simp [indR, h]

theorem massOf_nonneg {μ : (ι → Option Bool) → ℝ} (hμ : ∀ ρ, 0 ≤ μ ρ) (X : (ι → Option Bool) → Prop) :
    0 ≤ massOf μ X :=
  Finset.sum_nonneg (fun ρ _ => mul_nonneg (hμ ρ) (indR_nonneg _))

theorem edgeMass_nonneg {μ : (ι → Option Bool) → ℝ} (hμ : ∀ ρ, 0 ≤ μ ρ) (X Y : (ι → Option Bool) → Prop) :
    0 ≤ edgeMass μ X Y :=
  Finset.sum_nonneg (fun ρ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (hμ ρ) (indR_nonneg _)))

theorem reindex_upd {μ : (ι → Option Bool) → ℝ} (hμ : ∀ ρ, 0 ≤ μ ρ) {q : ℝ} (j : ι) (c : Bool)
    (hr : ∀ ρ, ρ j = none → μ ρ ≤ q * μ (upd ρ j c)) (hq : 0 ≤ q) (Z : (ι → Option Bool) → Prop) :
    ∑ ρ, μ ρ * indR (ρ j = none ∧ Z (upd ρ j c)) ≤ q * massOf μ Z := by
  classical
  have h1 : ∀ ρ, μ ρ * indR (ρ j = none ∧ Z (upd ρ j c)) ≤
      q * (if ρ j = none then μ (upd ρ j c) * indR (Z (upd ρ j c)) else 0) := by
    intro ρ
    by_cases hρ : ρ j = none
    · rw [ite_pos' hρ]
      by_cases hZ : Z (upd ρ j c)
      · rw [indR_of_true ⟨hρ, hZ⟩, indR_of_true hZ]
        nlinarith [hr ρ hρ]
      · rw [indR_of_false (fun h => hZ h.2), indR_of_false hZ]
        simp
    · rw [ite_neg' hρ, indR_of_false (fun h => hρ h.1)]
      simp
  refine le_trans (Finset.sum_le_sum (fun ρ _ => h1 ρ)) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hq
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun ρ => upd ρ j c) (Finset.univ.filter (fun ρ : ι → Option Bool => ρ j = none) : Set (ι → Option Bool)) := by
    intro ρ₁ h₁ ρ₂ h₂ he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    funext k
    by_cases hk : k = j
    · subst hk
      rw [h₁, h₂]
    · have := congrFun he k
      simpa [upd, Function.update_of_ne hk] using this
  rw [← Finset.sum_image (f := fun ρ' => μ ρ' * indR (Z ρ')) hinj]
  unfold massOf
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro ρ _ _
  exact mul_nonneg (hμ ρ) (indR_nonneg _)

theorem lit_edge_bound {μ : (ι → Option Bool) → ℝ} (hμ : ∀ ρ, 0 ≤ μ ρ) {q : ℝ} (hq : 0 ≤ q)
    {X Y : (ι → Option Bool) → Prop} (j : ι) (c : Bool)
    (hr : ∀ ρ b, ρ j = none → μ ρ ≤ q * μ (upd ρ j b))
    (hE : ∀ ρ i, EdgeP X Y ρ i → i = j ∧ ρ j = none ∧ X (upd ρ j c) ∧ Y (upd ρ j (!c))) :
    edgeMass μ X Y ≤ q * massOf μ X ∧ edgeMass μ X Y ≤ q * massOf μ Y := by
  have hcol : ∀ ρ, ∑ i, μ ρ * indR (EdgeP X Y ρ i) = μ ρ * indR (EdgeP X Y ρ j) := by
    intro ρ
    apply Finset.sum_eq_single j
    · intro i _ hij
      rw [indR_of_false (fun h => hij (hE ρ i h).1)]
      simp
    · intro h
      exact absurd (Finset.mem_univ j) h
  constructor
  · refine le_trans ?_ (reindex_upd hμ j c (fun ρ hρ => hr ρ c hρ) hq X)
    unfold edgeMass
    apply Finset.sum_le_sum
    intro ρ _
    rw [hcol ρ]
    apply mul_le_mul_of_nonneg_left _ (hμ ρ)
    exact indR_le_of_imp (fun h => ⟨(hE ρ j h).2.1, (hE ρ j h).2.2.1⟩)
  · refine le_trans ?_ (reindex_upd hμ j (!c) (fun ρ hρ => hr ρ (!c) hρ) hq Y)
    unfold edgeMass
    apply Finset.sum_le_sum
    intro ρ _
    rw [hcol ρ]
    apply mul_le_mul_of_nonneg_left _ (hμ ρ)
    exact indR_le_of_imp (fun h => ⟨(hE ρ j h).2.1, (hE ρ j h).2.2.2⟩)

theorem sq_le_of_le_le {E x y q : ℝ} (h0 : 0 ≤ E) (hq : 0 ≤ q) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (h1 : E ≤ q * x) (h2 : E ≤ q * y) : E ^ 2 ≤ q ^ 2 * 1 * x * y := by
  have := mul_le_mul h1 h2 h0 (by positivity)
  nlinarith [this]

theorem le_of_sq_le_sq' {X T : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) (h : X ^ 2 ≤ T ^ 2) : X ≤ T := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hX, Real.sqrt_sq hT] at this

theorem sq_combine {E E1 E2 c sL sR a b : ℝ} (hE : E ≤ E1 + E2) (h0 : 0 ≤ E) (h1 : 0 ≤ E1)
    (h2 : 0 ≤ E2) (hc : 0 ≤ c) (hsL : 0 ≤ sL) (hsR : 0 ≤ sR) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE1 : E1 ^ 2 ≤ c * sL * a) (hE2 : E2 ^ 2 ≤ c * sR * b) :
    E ^ 2 ≤ c * (sL + sR) * (a + b) := by
  have hprod : (E1 * E2) ^ 2 ≤ (c * (sL * b + sR * a) / 2) ^ 2 := by
    have hm := mul_le_mul hE1 hE2 (sq_nonneg _) (by positivity)
    have hsq : (c * sL * a) * (c * sR * b) ≤ (c * (sL * b + sR * a) / 2) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (sL * b - sR * a))]
    calc (E1 * E2) ^ 2 = E1 ^ 2 * E2 ^ 2 := by ring
      _ ≤ (c * sL * a) * (c * sR * b) := hm
      _ ≤ _ := hsq
  have hkey : E1 * E2 ≤ c * (sL * b + sR * a) / 2 :=
    le_of_sq_le_sq' (by positivity) (by positivity) hprod
  have hEE : E * E ≤ (E1 + E2) * (E1 + E2) := mul_self_le_mul_self h0 hE
  nlinarith [hEE, hkey, hE1, hE2]

omit [Fintype ι] [DecidableEq ι] in
theorem evalB_restrict (ρ : ι → Option Bool) (A : Formula ι) (y : ι → Bool) :
    (A.restrict ρ).evalB y = A.evalB (fillB ρ y) := by
  induction A with
  | var j => cases hρ : ρ j <;> simp [Formula.restrict, Formula.evalB, fillB, hρ]
  | nvar j => cases hρ : ρ j <;> simp [Formula.restrict, Formula.evalB, fillB, hρ]
  | const c => rfl
  | and F G ihF ihG => simp only [Formula.restrict, Formula.evalB, ihF, ihG]
  | or F G ihF ihG => simp only [Formula.restrict, Formula.evalB, ihF, ihG]

theorem edge_claim {μ : (ι → Option Bool) → ℝ} (hμ : ∀ ρ, 0 ≤ μ ρ) {q : ℝ} (hq : 0 ≤ q)
    (A : Formula ι) (hr : ∀ ρ j b, ρ j = none → A.Occ j → μ ρ ≤ q * μ (upd ρ j b))
    (X Y : (ι → Option Bool) → Prop)
    (hX : ∀ ρ, X ρ → A.evalB (comp ρ) = true) (hY : ∀ ρ, Y ρ → A.evalB (comp ρ) = false) :
    edgeMass μ X Y ^ 2 ≤ q ^ 2 * A.litLeaves * massOf μ X * massOf μ Y := by
  induction A generalizing X Y with
  | const c =>
    have h0 : edgeMass μ X Y = 0 := by
      unfold edgeMass
      apply Finset.sum_eq_zero
      intro ρ _
      apply Finset.sum_eq_zero
      intro i _
      rw [indR_of_false]
      · simp
      · rintro ⟨_, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · have := hX _ hx
          have := hY _ hy
          simp_all [Formula.evalB]
        · have := hX _ hx
          have := hY _ hy
          simp_all [Formula.evalB]
    rw [h0]
    simp [Formula.litLeaves]
  | var j =>
    have hb := lit_edge_bound hμ hq (X := X) (Y := Y) j true
      (fun ρ b hρ => hr ρ j b hρ rfl)
      (by
        intro ρ i h
        rcases h with ⟨hρ, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · have ex := hX _ hx
          have ey := hY _ hy
          simp only [Formula.evalB] at ex ey
          by_cases hij : i = j
          · subst hij
            exact ⟨rfl, hρ, hx, hy⟩
          · rw [comp_upd_ne hij] at ex ey
            rw [ex] at ey
            exact absurd ey (by decide)
        · have ex := hX _ hx
          have ey := hY _ hy
          simp only [Formula.evalB] at ex ey
          by_cases hij : i = j
          · subst hij
            rw [comp_upd_self] at ex
            exact absurd ex (by decide)
          · rw [comp_upd_ne hij] at ex ey
            rw [ex] at ey
            exact absurd ey (by decide))
    simpa [Formula.litLeaves] using
      sq_le_of_le_le (edgeMass_nonneg hμ X Y) hq (massOf_nonneg hμ X) (massOf_nonneg hμ Y) hb.1 hb.2
  | nvar j =>
    have hb := lit_edge_bound hμ hq (X := X) (Y := Y) j false
      (fun ρ b hρ => hr ρ j b hρ rfl)
      (by
        intro ρ i h
        rcases h with ⟨hρ, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · have ex := hX _ hx
          have ey := hY _ hy
          simp only [Formula.evalB] at ex ey
          by_cases hij : i = j
          · subst hij
            rw [comp_upd_self] at ex
            exact absurd ex (by decide)
          · rw [comp_upd_ne hij] at ex ey
            rw [ex] at ey
            exact absurd ey (by decide)
        · have ex := hX _ hx
          have ey := hY _ hy
          simp only [Formula.evalB] at ex ey
          by_cases hij : i = j
          · subst hij
            exact ⟨rfl, hρ, hx, hy⟩
          · rw [comp_upd_ne hij] at ex ey
            rw [ex] at ey
            exact absurd ey (by decide))
    simpa [Formula.litLeaves] using
      sq_le_of_le_le (edgeMass_nonneg hμ X Y) hq (massOf_nonneg hμ X) (massOf_nonneg hμ Y) hb.1 hb.2
  | and L R ihL ihR =>
    let YL : (ι → Option Bool) → Prop := fun ρ => Y ρ ∧ L.evalB (comp ρ) = false
    let YR : (ι → Option Bool) → Prop := fun ρ => Y ρ ∧ ¬ L.evalB (comp ρ) = false
    have hXL : ∀ ρ, X ρ → L.evalB (comp ρ) = true := by
      intro ρ hx
      have := hX ρ hx
      simp only [Formula.evalB, Bool.and_eq_true] at this
      exact this.1
    have hXR : ∀ ρ, X ρ → R.evalB (comp ρ) = true := by
      intro ρ hx
      have := hX ρ hx
      simp only [Formula.evalB, Bool.and_eq_true] at this
      exact this.2
    have hYR : ∀ ρ, YR ρ → R.evalB (comp ρ) = false := by
      intro ρ ⟨hy, hl⟩
      have := hY ρ hy
      simp only [Formula.evalB] at this
      cases hL : L.evalB (comp ρ) <;> simp_all
    have e1 := ihL (fun ρ j b hρ ho => hr ρ j b hρ (Or.inl ho)) X YL hXL (fun ρ h => h.2)
    have e2 := ihR (fun ρ j b hρ ho => hr ρ j b hρ (Or.inr ho)) X YR hXR hYR
    have hsplit : edgeMass μ X Y ≤ edgeMass μ X YL + edgeMass μ X YR := by
      unfold edgeMass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ρ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hμ ρ)
      by_cases h : EdgeP X Y ρ i
      · rw [indR_of_true h]
        rcases h with ⟨hρ, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · by_cases hl : L.evalB (comp (upd ρ i false)) = false
          · rw [indR_of_true ⟨hρ, Or.inl ⟨hx, hy, hl⟩⟩]
            linarith [indR_nonneg (EdgeP X YR ρ i)]
          · rw [indR_of_true (show EdgeP X YR ρ i from ⟨hρ, Or.inl ⟨hx, hy, hl⟩⟩)]
            linarith [indR_nonneg (EdgeP X YL ρ i)]
        · by_cases hl : L.evalB (comp (upd ρ i true)) = false
          · rw [indR_of_true ⟨hρ, Or.inr ⟨hx, hy, hl⟩⟩]
            linarith [indR_nonneg (EdgeP X YR ρ i)]
          · rw [indR_of_true (show EdgeP X YR ρ i from ⟨hρ, Or.inr ⟨hx, hy, hl⟩⟩)]
            linarith [indR_nonneg (EdgeP X YL ρ i)]
      · rw [indR_of_false h]
        linarith [indR_nonneg (EdgeP X YL ρ i), indR_nonneg (EdgeP X YR ρ i)]
    have hmass : massOf μ YL + massOf μ YR = massOf μ Y := by
      unfold massOf
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      rw [← mul_add]
      congr 1
      by_cases hy : Y ρ
      · by_cases hl : L.evalB (comp ρ) = false
        · rw [indR_of_true (show YL ρ from ⟨hy, hl⟩), indR_of_false (fun h : YR ρ => h.2 hl),
            indR_of_true hy]
          norm_num
        · rw [indR_of_false (fun h : YL ρ => hl h.2), indR_of_true (show YR ρ from ⟨hy, hl⟩),
            indR_of_true hy]
          norm_num
      · rw [indR_of_false (fun h : YL ρ => hy h.1), indR_of_false (fun h : YR ρ => hy h.1),
          indR_of_false hy]
        norm_num
    have hc : 0 ≤ q ^ 2 * massOf μ X := mul_nonneg (sq_nonneg q) (massOf_nonneg hμ X)
    have := sq_combine hsplit (edgeMass_nonneg hμ X Y) (edgeMass_nonneg hμ X YL)
      (edgeMass_nonneg hμ X YR) hc (Nat.cast_nonneg L.litLeaves) (Nat.cast_nonneg R.litLeaves)
      (massOf_nonneg hμ YL) (massOf_nonneg hμ YR)
      (by nlinarith [e1]) (by nlinarith [e2])
    rw [hmass] at this
    simp only [Formula.litLeaves, Nat.cast_add]
    nlinarith [this]
  | or L R ihL ihR =>
    let XL : (ι → Option Bool) → Prop := fun ρ => X ρ ∧ L.evalB (comp ρ) = true
    let XR : (ι → Option Bool) → Prop := fun ρ => X ρ ∧ ¬ L.evalB (comp ρ) = true
    have hYL : ∀ ρ, Y ρ → L.evalB (comp ρ) = false := by
      intro ρ hy
      have := hY ρ hy
      simp only [Formula.evalB, Bool.or_eq_false_iff] at this
      exact this.1
    have hYR : ∀ ρ, Y ρ → R.evalB (comp ρ) = false := by
      intro ρ hy
      have := hY ρ hy
      simp only [Formula.evalB, Bool.or_eq_false_iff] at this
      exact this.2
    have hXR : ∀ ρ, XR ρ → R.evalB (comp ρ) = true := by
      intro ρ ⟨hx, hl⟩
      have := hX ρ hx
      simp only [Formula.evalB] at this
      cases hL : L.evalB (comp ρ) <;> simp_all
    have e1 := ihL (fun ρ j b hρ ho => hr ρ j b hρ (Or.inl ho)) XL Y (fun ρ h => h.2) hYL
    have e2 := ihR (fun ρ j b hρ ho => hr ρ j b hρ (Or.inr ho)) XR Y hXR hYR
    have hsplit : edgeMass μ X Y ≤ edgeMass μ XL Y + edgeMass μ XR Y := by
      unfold edgeMass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro ρ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hμ ρ)
      by_cases h : EdgeP X Y ρ i
      · rw [indR_of_true h]
        rcases h with ⟨hρ, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · by_cases hl : L.evalB (comp (upd ρ i true)) = true
          · rw [indR_of_true (show EdgeP XL Y ρ i from ⟨hρ, Or.inl ⟨⟨hx, hl⟩, hy⟩⟩)]
            linarith [indR_nonneg (EdgeP XR Y ρ i)]
          · rw [indR_of_true (show EdgeP XR Y ρ i from ⟨hρ, Or.inl ⟨⟨hx, hl⟩, hy⟩⟩)]
            linarith [indR_nonneg (EdgeP XL Y ρ i)]
        · by_cases hl : L.evalB (comp (upd ρ i false)) = true
          · rw [indR_of_true (show EdgeP XL Y ρ i from ⟨hρ, Or.inr ⟨⟨hx, hl⟩, hy⟩⟩)]
            linarith [indR_nonneg (EdgeP XR Y ρ i)]
          · rw [indR_of_true (show EdgeP XR Y ρ i from ⟨hρ, Or.inr ⟨⟨hx, hl⟩, hy⟩⟩)]
            linarith [indR_nonneg (EdgeP XL Y ρ i)]
      · rw [indR_of_false h]
        linarith [indR_nonneg (EdgeP XL Y ρ i), indR_nonneg (EdgeP XR Y ρ i)]
    have hmass : massOf μ XL + massOf μ XR = massOf μ X := by
      unfold massOf
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ρ _
      rw [← mul_add]
      congr 1
      by_cases hx : X ρ
      · by_cases hl : L.evalB (comp ρ) = true
        · rw [indR_of_true (show XL ρ from ⟨hx, hl⟩), indR_of_false (fun h : XR ρ => h.2 hl),
            indR_of_true hx]
          norm_num
        · rw [indR_of_false (fun h : XL ρ => hl h.2), indR_of_true (show XR ρ from ⟨hx, hl⟩),
            indR_of_true hx]
          norm_num
      · rw [indR_of_false (fun h : XL ρ => hx h.1), indR_of_false (fun h : XR ρ => hx h.1),
          indR_of_false hx]
        norm_num
    have hc : 0 ≤ q ^ 2 * massOf μ Y := mul_nonneg (sq_nonneg q) (massOf_nonneg hμ Y)
    have := sq_combine hsplit (edgeMass_nonneg hμ X Y) (edgeMass_nonneg hμ XL Y)
      (edgeMass_nonneg hμ XR Y) hc (Nat.cast_nonneg L.litLeaves) (Nat.cast_nonneg R.litLeaves)
      (massOf_nonneg hμ XL) (massOf_nonneg hμ XR)
      (by nlinarith [e1]) (by nlinarith [e2])
    rw [hmass] at this
    simp only [Formula.litLeaves, Nat.cast_add]
    nlinarith [this]

end HazardFree

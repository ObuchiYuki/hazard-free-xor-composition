import HazardFree.Refine

namespace HazardFree

variable {ι : Type}

namespace Formula

theorem eval_setVar [DecidableEq ι] (i : ι) (b : Bool) (F : Formula ι) (α : ι → K3) :
    (F.setVar i b).eval α = F.eval (Function.update α i (K3.ofBool b)) := by
  induction F with
  | var j =>
    by_cases hj : j = i
    · subst hj
      simp [setVar, eval, Function.update_self]
    · simp [setVar, eval, hj]
  | nvar j =>
    by_cases hj : j = i
    · subst hj
      simp [setVar, eval, Function.update_self, K3.not_ofBool]
    · simp [setVar, eval, hj]
  | const c => rfl
  | and F G ihF ihG => simp only [setVar, eval, ihF, ihG]
  | or F G ihF ihG => simp only [setVar, eval, ihF, ihG]

theorem leaves_setVar [DecidableEq ι] (i : ι) (b : Bool) (F : Formula ι) :
    (F.setVar i b).leaves = F.leaves := by
  induction F with
  | var j => by_cases hj : j = i <;> simp [setVar, leaves, hj]
  | nvar j => by_cases hj : j = i <;> simp [setVar, leaves, hj]
  | const c => rfl
  | and F G ihF ihG => simp only [setVar, leaves, ihF, ihG]
  | or F G ihF ihG => simp only [setVar, leaves, ihF, ihG]

theorem litLeaves_setVar_le [DecidableEq ι] (i : ι) (b : Bool) (F : Formula ι) :
    (F.setVar i b).litLeaves ≤ F.litLeaves := by
  induction F with
  | var j => by_cases hj : j = i <;> simp [setVar, litLeaves, hj]
  | nvar j => by_cases hj : j = i <;> simp [setVar, litLeaves, hj]
  | const c => exact Nat.le_refl _
  | and F G ihF ihG => simp only [setVar, litLeaves]; omega
  | or F G ihF ihG => simp only [setVar, litLeaves]; omega

theorem leaves_restrict (ρ : ι → Option Bool) (F : Formula ι) :
    (F.restrict ρ).leaves = F.leaves := by
  induction F with
  | var j => cases hρ : ρ j <;> simp [restrict, leaves, hρ]
  | nvar j => cases hρ : ρ j <;> simp [restrict, leaves, hρ]
  | const c => rfl
  | and F G ihF ihG => simp only [restrict, leaves, ihF, ihG]
  | or F G ihF ihG => simp only [restrict, leaves, ihF, ihG]

theorem litLeaves_restrict_le (ρ : ι → Option Bool) (F : Formula ι) :
    (F.restrict ρ).litLeaves ≤ F.litLeaves := by
  induction F with
  | var j => cases hρ : ρ j <;> simp [restrict, litLeaves, hρ]
  | nvar j => cases hρ : ρ j <;> simp [restrict, litLeaves, hρ]
  | const c => exact Nat.le_refl _
  | and F G ihF ihG => simp only [restrict, litLeaves]; omega
  | or F G ihF ihG => simp only [restrict, litLeaves]; omega

end Formula

def fillK (ρ : ι → Option Bool) (α : ι → K3) : ι → K3 := fun i =>
  match ρ i with
  | some b => K3.ofBool b
  | none => α i

theorem Formula.eval_restrict (ρ : ι → Option Bool) (F : Formula ι) (α : ι → K3) :
    (F.restrict ρ).eval α = F.eval (fillK ρ α) := by
  induction F with
  | var j => cases hρ : ρ j <;> simp [restrict, eval, fillK, hρ]
  | nvar j => cases hρ : ρ j <;> simp [restrict, eval, fillK, hρ, K3.not_ofBool]
  | const c => rfl
  | and F G ihF ihG => simp only [restrict, eval, ihF, ihG]
  | or F G ihF ihG => simp only [restrict, eval, ihF, ihG]

def mixRes (ρ : ι → Option Bool) (α : ι → K3) (z : ι → Bool) : ι → Bool := fun i =>
  match ρ i with
  | some _ => resDefault α i
  | none => z i

theorem hfExt_restrict (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) (α : ι → K3) :
    hfExt (restrictFn h ρ) α = hfExt h (fillK ρ α) := by
  apply hfExt_congr
  intro b
  constructor
  · intro hall z hz
    have hy : Res α (mixRes ρ α z) := by
      intro i
      have hzi := hz i
      unfold mixRes
      unfold fillK at hzi
      cases hρ : ρ i with
      | some c => exact res_resDefault α i
      | none => rw [hρ] at hzi; exact hzi
    have hfill : fillB ρ (mixRes ρ α z) = z := by
      funext i
      have hzi := hz i
      unfold fillB mixRes
      unfold fillK at hzi
      cases hρ : ρ i with
      | some c =>
        rw [hρ, K3.ofBool_leI_iff] at hzi
        exact (K3.ofBool_injective hzi).symm
      | none => rfl
    have := hall _ hy
    rw [restrictFn, hfill] at this
    exact this
  · intro hall y hy
    apply hall
    intro i
    unfold fillK fillB
    cases hρ : ρ i with
    | some c => exact K3.leI_refl _
    | none => exact hy i

theorem isHF_restrict {F : Formula ι} {h : (ι → Bool) → Bool} (hF : IsHF F h)
    (ρ : ι → Option Bool) : IsHF (F.restrict ρ) (restrictFn h ρ) := by
  intro α
  rw [Formula.eval_restrict, hF, hfExt_restrict]

section ConstRules

variable (H : Formula ι) (α : ι → K3)

theorem rule1_exact_l : (Formula.or (Formula.const false) H).eval α = H.eval α := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule1_exact_r : (Formula.or H (Formula.const false)).eval α = H.eval α := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule2_exact_l : (Formula.or (Formula.const true) H).eval α = K3.one := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule2_exact_r : (Formula.or H (Formula.const true)).eval α = K3.one := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule3_exact_l : (Formula.and (Formula.const true) H).eval α = H.eval α := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule3_exact_r : (Formula.and H (Formula.const true)).eval α = H.eval α := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule4_exact_l : (Formula.and (Formula.const false) H).eval α = K3.zero := by
  simp only [Formula.eval]; cases H.eval α <;> rfl
theorem rule4_exact_r : (Formula.and H (Formula.const false)).eval α = K3.zero := by
  simp only [Formula.eval]; cases H.eval α <;> rfl

end ConstRules

section OneVar

variable [DecidableEq ι]

theorem update_eq_of_eq {α : ι → K3} {i : ι} {c : K3} (h : α i = c) :
    Function.update α i c = α := by
  rw [← h]
  exact Function.update_eq_self i α

theorem le_update_of_u {α : ι → K3} {i : ι} (h : α i = K3.u) (c : K3) :
    ∀ j, K3.leI (α j) (Function.update α i c j) := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [h]
    exact K3.u_leI _
  · rw [Function.update_of_ne hj]
    exact K3.leI_refl _

theorem or_lit_refines (a : K3) (x y : K3) (hlo : a = K3.zero → x = y)
    (hu : a = K3.u → K3.leI x y) : K3.leI (K3.or a x) (K3.or a y) := by
  cases a
  · rw [hlo rfl]; exact K3.leI_refl _
  · exact K3.or_mono (K3.leI_refl _) (hu rfl)
  · exact K3.leI_refl _

theorem and_lit_refines (a : K3) (x y : K3) (hhi : a = K3.one → x = y)
    (hu : a = K3.u → K3.leI x y) : K3.leI (K3.and a x) (K3.and a y) := by
  cases a
  · exact K3.leI_refl _
  · exact K3.and_mono (K3.leI_refl _) (hu rfl)
  · rw [hhi rfl]; exact K3.leI_refl _

theorem or_comm_K3 (a b : K3) : K3.or a b = K3.or b a := by
  cases a <;> cases b <;> rfl

theorem and_comm_K3 (a b : K3) : K3.and a b = K3.and b a := by
  cases a <;> cases b <;> rfl

theorem setVar_refines_of {H : Formula ι} {α : ι → K3} {i : ι} (b : Bool)
    (h : α i = K3.ofBool b ∨ α i = K3.u) :
    K3.leI (H.eval α) ((H.setVar i b).eval α) := by
  rw [Formula.eval_setVar]
  rcases h with h | h
  · rw [update_eq_of_eq h]
    exact K3.leI_refl _
  · exact H.eval_mono (le_update_of_u h _)

theorem not_eq_zero_iff (a : K3) : K3.not a = K3.zero ↔ a = K3.one := by
  cases a <;> decide

theorem not_eq_one_iff (a : K3) : K3.not a = K3.one ↔ a = K3.zero := by
  cases a <;> decide

theorem not_eq_u_iff (a : K3) : K3.not a = K3.u ↔ a = K3.u := by
  cases a <;> decide

theorem Step.refines {F G : Formula ι} (hs : Step F G) : Refines F G := by
  induction hs with
  | or_zero_l H => intro α; rw [rule1_exact_l]; exact K3.leI_refl _
  | or_zero_r H => intro α; rw [rule1_exact_r]; exact K3.leI_refl _
  | or_one_l H => intro α; rw [rule2_exact_l]; exact K3.leI_refl _
  | or_one_r H => intro α; rw [rule2_exact_r]; exact K3.leI_refl _
  | and_one_l H => intro α; rw [rule3_exact_l]; exact K3.leI_refl _
  | and_one_r H => intro α; rw [rule3_exact_r]; exact K3.leI_refl _
  | and_zero_l H => intro α; rw [rule4_exact_l]; exact K3.leI_refl _
  | and_zero_r H => intro α; rw [rule4_exact_r]; exact K3.leI_refl _
  | or_var_l i H =>
    intro α
    simp only [Formula.eval]
    exact or_lit_refines _ _ _
      (fun h => by rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool false) h])
      (fun h => setVar_refines_of false (Or.inr h))
  | or_var_r i H =>
    intro α
    simp only [Formula.eval]
    rw [or_comm_K3 _ (α i), or_comm_K3 _ (α i)]
    exact or_lit_refines _ _ _
      (fun h => by rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool false) h])
      (fun h => setVar_refines_of false (Or.inr h))
  | or_nvar_l i H =>
    intro α
    simp only [Formula.eval]
    exact or_lit_refines _ _ _
      (fun h => by
        rw [not_eq_zero_iff] at h
        rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool true) h])
      (fun h => setVar_refines_of true (Or.inr ((not_eq_u_iff _).1 h)))
  | or_nvar_r i H =>
    intro α
    simp only [Formula.eval]
    rw [or_comm_K3 _ (K3.not (α i)), or_comm_K3 _ (K3.not (α i))]
    exact or_lit_refines _ _ _
      (fun h => by
        rw [not_eq_zero_iff] at h
        rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool true) h])
      (fun h => setVar_refines_of true (Or.inr ((not_eq_u_iff _).1 h)))
  | and_var_l i H =>
    intro α
    simp only [Formula.eval]
    exact and_lit_refines _ _ _
      (fun h => by rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool true) h])
      (fun h => setVar_refines_of true (Or.inr h))
  | and_var_r i H =>
    intro α
    simp only [Formula.eval]
    rw [and_comm_K3 _ (α i), and_comm_K3 _ (α i)]
    exact and_lit_refines _ _ _
      (fun h => by rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool true) h])
      (fun h => setVar_refines_of true (Or.inr h))
  | and_nvar_l i H =>
    intro α
    simp only [Formula.eval]
    exact and_lit_refines _ _ _
      (fun h => by
        rw [not_eq_one_iff] at h
        rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool false) h])
      (fun h => setVar_refines_of false (Or.inr ((not_eq_u_iff _).1 h)))
  | and_nvar_r i H =>
    intro α
    simp only [Formula.eval]
    rw [and_comm_K3 _ (K3.not (α i)), and_comm_K3 _ (K3.not (α i))]
    exact and_lit_refines _ _ _
      (fun h => by
        rw [not_eq_one_iff] at h
        rw [Formula.eval_setVar, update_eq_of_eq (c := K3.ofBool false) h])
      (fun h => setVar_refines_of false (Or.inr ((not_eq_u_iff _).1 h)))
  | andL G _ ih => exact fun α => K3.and_mono (ih α) (K3.leI_refl _)
  | andR F _ ih => exact fun α => K3.and_mono (K3.leI_refl _) (ih α)
  | orL G _ ih => exact fun α => K3.or_mono (ih α) (K3.leI_refl _)
  | orR F _ ih => exact fun α => K3.or_mono (K3.leI_refl _) (ih α)

theorem Step.leaves_le {F G : Formula ι} (hs : Step F G) :
    G.leaves ≤ F.leaves ∧ G.litLeaves ≤ F.litLeaves := by
  induction hs with
  | andL G _ ih => simp only [Formula.leaves, Formula.litLeaves]; omega
  | andR F _ ih => simp only [Formula.leaves, Formula.litLeaves]; omega
  | orL G _ ih => simp only [Formula.leaves, Formula.litLeaves]; omega
  | orR F _ ih => simp only [Formula.leaves, Formula.litLeaves]; omega
  | _ =>
    simp only [Formula.leaves, Formula.litLeaves, Formula.leaves_setVar]
    first
    | omega
    | (have := Formula.litLeaves_setVar_le (ι := ι); constructor <;> omega)
    | (constructor
       · omega
       · first
         | exact Nat.add_le_add_left (Formula.litLeaves_setVar_le _ _ _) _
         | exact Nat.add_le_add_right (Formula.litLeaves_setVar_le _ _ _) _)

theorem Reduces.refines {F G : Formula ι} (hr : Reduces F G) : Refines F G := by
  induction hr with
  | refl => exact Refines.refl _
  | tail _ hs ih => exact ih.trans hs.refines

theorem Reduces.leaves_le {F G : Formula ι} (hr : Reduces F G) :
    G.leaves ≤ F.leaves ∧ G.litLeaves ≤ F.litLeaves := by
  induction hr with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | tail _ hs ih =>
    have := hs.leaves_le
    exact ⟨Nat.le_trans this.1 ih.1, Nat.le_trans this.2 ih.2⟩

theorem hastad_restrict_isHF {F G : Formula ι} {h : (ι → Bool) → Bool} (hF : IsHF F h)
    (ρ : ι → Option Bool) (hr : Reduces (F.restrict ρ) G) :
    IsHF G (restrictFn h ρ) ∧ (∀ α, G.eval α = (F.restrict ρ).eval α) ∧
      G.litLeaves ≤ F.litLeaves := by
  have hR := isHF_restrict hF ρ
  have hG := isHF_of_refines hR hr.refines
  exact ⟨hG, fun α => by rw [hG α, hR α],
    Nat.le_trans hr.leaves_le.2 (Formula.litLeaves_restrict_le ρ F)⟩

end OneVar

end HazardFree

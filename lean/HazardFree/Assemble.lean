import HazardFree.Charge

namespace HazardFree

open Finset

section Ex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem wt_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ρ : ι → Option Bool) : 0 ≤ wt p ρ := by
  unfold wt
  apply Finset.prod_nonneg
  intro i _
  split
  · exact hp0
  · linarith

theorem Ex_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X Y : (ι → Option Bool) → ℝ}
    (h : ∀ ρ, X ρ ≤ Y ρ) : Ex p X ≤ Ex p Y := by
  unfold Ex
  apply Finset.sum_le_sum
  intro ρ _
  exact mul_le_mul_of_nonneg_left (h ρ) (wt_nonneg hp0 hp1 ρ)

theorem Ex_add (p : ℝ) (X Y : (ι → Option Bool) → ℝ) :
    Ex p (fun ρ => X ρ + Y ρ) = Ex p X + Ex p Y := by
  unfold Ex
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

theorem Ex_smul (p c : ℝ) (X : (ι → Option Bool) → ℝ) :
    Ex p (fun ρ => c * X ρ) = c * Ex p X := by
  unfold Ex
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

theorem Ex_zero (p : ℝ) : Ex p (fun _ : ι → Option Bool => (0 : ℝ)) = 0 := by
  simp [Ex]

end Ex

variable {ι : Type}

noncomputable def CB (p : ℝ) : Formula ι → Nat → ℝ
  | Formula.and L R, t =>
    (t + 2) * (qOf p ^ 2 / 4 * Real.sqrt (L.litLeaves * R.litLeaves)) + CB p L (t + 1) + CB p R (t + 1)
  | Formula.or L R, t =>
    (t + 2) * (qOf p ^ 2 / 4 * Real.sqrt (L.litLeaves * R.litLeaves)) + CB p L (t + 1) + CB p R (t + 1)
  | _, _ => 0

def SS : Formula ι → Nat
  | Formula.and L R => L.litLeaves + R.litLeaves + SS L + SS R
  | Formula.or L R => L.litLeaves + R.litLeaves + SS L + SS R
  | _ => 0

theorem SS_le (F : Formula ι) : SS F ≤ F.depth * F.litLeaves := by
  induction F with
  | var i => simp [SS]
  | nvar i => simp [SS]
  | const b => simp [SS]
  | and L R ihL ihR =>
    simp only [SS, Formula.depth, Formula.litLeaves]
    have h1 : SS L ≤ max L.depth R.depth * L.litLeaves :=
      Nat.le_trans ihL (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h2 : SS R ≤ max L.depth R.depth * R.litLeaves :=
      Nat.le_trans ihR (Nat.mul_le_mul_right _ (le_max_right _ _))
    nlinarith
  | or L R ihL ihR =>
    simp only [SS, Formula.depth, Formula.litLeaves]
    have h1 : SS L ≤ max L.depth R.depth * L.litLeaves :=
      Nat.le_trans ihL (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h2 : SS R ≤ max L.depth R.depth * R.litLeaves :=
      Nat.le_trans ihR (Nat.mul_le_mul_right _ (le_max_right _ _))
    nlinarith

theorem sqrt_mul_le_half (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

theorem CB_node_le (p : ℝ) (t dL dR : Nat) (sL sR SL SR : Nat) (cL cR : ℝ)
    (hL : cL ≤ qOf p ^ 2 / 8 * (((t + 1 : Nat) : ℝ) + dL + 1) * SL)
    (hR : cR ≤ qOf p ^ 2 / 8 * (((t + 1 : Nat) : ℝ) + dR + 1) * SR) :
    (t + 2) * (qOf p ^ 2 / 4 * Real.sqrt (sL * sR)) + cL + cR ≤
      qOf p ^ 2 / 8 * ((t : ℝ) + ((max dL dR + 1 : Nat) : ℝ) + 1) *
        ((sL + sR + SL + SR : Nat) : ℝ) := by
  have hK : 0 ≤ qOf p ^ 2 / 8 := by positivity
  have hQ4 : 0 ≤ qOf p ^ 2 / 4 := by positivity
  have hsq := sqrt_mul_le_half (sL : ℝ) (sR : ℝ) (by positivity) (by positivity)
  push_cast at hL hR ⊢
  have hdL : (dL : ℝ) ≤ max (dL : ℝ) (dR : ℝ) := le_max_left _ _
  have hdR : (dR : ℝ) ≤ max (dL : ℝ) (dR : ℝ) := le_max_right _ _
  have hM : (0 : ℝ) ≤ max (dL : ℝ) (dR : ℝ) := le_trans (by positivity) hdL
  have ht : (0 : ℝ) ≤ t := by positivity
  have hsLR : (0 : ℝ) ≤ (sL : ℝ) + sR := by positivity
  have hSL : (0 : ℝ) ≤ (SL : ℝ) := by positivity
  have hSR : (0 : ℝ) ≤ (SR : ℝ) := by positivity
  set M := max (dL : ℝ) (dR : ℝ)
  set K := qOf p ^ 2 / 8
  have h1 : (t + 2 : ℝ) * (qOf p ^ 2 / 4 * Real.sqrt (sL * sR)) ≤
      K * ((t : ℝ) + (M + 1) + 1) * (sL + sR) := by
    calc (t + 2 : ℝ) * (qOf p ^ 2 / 4 * Real.sqrt (sL * sR))
        ≤ (t + 2 : ℝ) * (qOf p ^ 2 / 4 * ((sL + sR) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hQ4) (by positivity)
      _ = K * ((t : ℝ) + 2) * (sL + sR) := by simp only [K]; ring
      _ ≤ K * ((t : ℝ) + (M + 1) + 1) * (sL + sR) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hsLR
  have h2 : cL ≤ K * ((t : ℝ) + (M + 1) + 1) * SL :=
    le_trans hL (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hSL)
  have h3 : cR ≤ K * ((t : ℝ) + (M + 1) + 1) * SR :=
    le_trans hR (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hSR)
  calc (t + 2 : ℝ) * (qOf p ^ 2 / 4 * Real.sqrt (sL * sR)) + cL + cR
      ≤ K * ((t : ℝ) + (M + 1) + 1) * (sL + sR) + K * ((t : ℝ) + (M + 1) + 1) * SL +
        K * ((t : ℝ) + (M + 1) + 1) * SR := by linarith
    _ = K * ((t : ℝ) + (M + 1) + 1) * (sL + sR + SL + SR) := by ring

theorem CB_le (p : ℝ) (F : Formula ι) (t : Nat) :
    CB p F t ≤ qOf p ^ 2 / 8 * ((t : ℝ) + F.depth + 1) * (SS F : ℝ) := by
  induction F generalizing t with
  | var i => simp [CB, SS]
  | nvar i => simp [CB, SS]
  | const b => simp [CB, SS]
  | and L R ihL ihR =>
    simp only [CB, SS, Formula.depth]
    exact CB_node_le p t L.depth R.depth _ _ _ _ _ _ (ihL (t + 1)) (ihR (t + 1))
  | or L R ihL ihR =>
    simp only [CB, SS, Formula.depth]
    exact CB_node_le p t L.depth R.depth _ _ _ _ _ _ (ihL (t + 1)) (ihR (t + 1))

theorem chargeAt_leaf_restrict_var (ρ : ι → Option Bool) (j : ι) (t : Nat) :
    chargeAt ((Formula.var j).restrict ρ) t = 0 := by
  simp only [Formula.restrict]
  split <;> rfl

theorem chargeAt_leaf_restrict_nvar (ρ : ι → Option Bool) (j : ι) (t : Nat) :
    chargeAt ((Formula.nvar j).restrict ρ) t = 0 := by
  simp only [Formula.restrict]
  split <;> rfl

open Classical in
theorem birth_term_le_and (L R : Formula ι) (t : Nat) :
    (((if ¬ SimpleFn (Formula.and L R).evalB ∧ SimpleFn L.evalB ∧ SimpleFn R.evalB
      then t + 2 else 0 : Nat)) : ℝ) ≤ ((t : ℝ) + 2) * indR (BirthEv L.evalB R.evalB) := by
  split_ifs with h
  · have hb := birth_shape_and (gL := L.evalB) (gR := R.evalB) h.1 h.2.1 h.2.2
    simp [indR, hb]
  · have := indR_nonneg (BirthEv L.evalB R.evalB)
    push_cast
    positivity

open Classical in
theorem birth_term_le_or (L R : Formula ι) (t : Nat) :
    (((if ¬ SimpleFn (Formula.or L R).evalB ∧ SimpleFn L.evalB ∧ SimpleFn R.evalB
      then t + 2 else 0 : Nat)) : ℝ) ≤ ((t : ℝ) + 2) * indR (BirthEv L.evalB R.evalB) := by
  split_ifs with h
  · have hb := birth_shape_or (gL := L.evalB) (gR := R.evalB) h.1 h.2.1 h.2.2
    simp [indR, hb]
  · have := indR_nonneg (BirthEv L.evalB R.evalB)
    push_cast
    positivity

section Assemble

variable [Fintype ι] [DecidableEq ι]

theorem Ex_charge (hB : BirthBound) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (F : Formula ι)
    (t : Nat) : Ex p (fun ρ => (chargeAt (F.restrict ρ) t : ℝ)) ≤ CB p F t := by
  induction F generalizing t with
  | var j =>
    simp only [chargeAt_leaf_restrict_var, Nat.cast_zero, Ex_zero, CB, le_refl]
  | nvar j =>
    simp only [chargeAt_leaf_restrict_nvar, Nat.cast_zero, Ex_zero, CB, le_refl]
  | const b =>
    simp only [Formula.restrict, chargeAt, Nat.cast_zero, Ex_zero, CB, le_refl]
  | and L R ihL ihR =>
    have hpt : ∀ ρ, (chargeAt ((Formula.and L R).restrict ρ) t : ℝ) ≤
        ((t : ℝ) + 2) * indR (BirthEv (L.restrict ρ).evalB (R.restrict ρ).evalB) +
          ((chargeAt (L.restrict ρ) (t + 1) : ℝ) + (chargeAt (R.restrict ρ) (t + 1) : ℝ)) := by
      intro ρ
      simp only [Formula.restrict, chargeAt, Nat.cast_add]
      have := birth_term_le_and (L.restrict ρ) (R.restrict ρ) t
      linarith
    calc Ex p (fun ρ => (chargeAt ((Formula.and L R).restrict ρ) t : ℝ))
        ≤ Ex p (fun ρ => ((t : ℝ) + 2) * indR (BirthEv (L.restrict ρ).evalB (R.restrict ρ).evalB) +
          ((chargeAt (L.restrict ρ) (t + 1) : ℝ) + (chargeAt (R.restrict ρ) (t + 1) : ℝ))) :=
          Ex_mono hp0.le hp1.le hpt
      _ = ((t : ℝ) + 2) * Ex p (fun ρ => indR (BirthEv (L.restrict ρ).evalB (R.restrict ρ).evalB)) +
          (Ex p (fun ρ => (chargeAt (L.restrict ρ) (t + 1) : ℝ)) +
            Ex p (fun ρ => (chargeAt (R.restrict ρ) (t + 1) : ℝ))) := by
          rw [Ex_add, Ex_smul, Ex_add]
      _ ≤ ((t : ℝ) + 2) * (qOf p ^ 2 / 4 * Real.sqrt (L.litLeaves * R.litLeaves)) +
          (CB p L (t + 1) + CB p R (t + 1)) := by
          gcongr
          · exact hB ι L R p hp0 hp1
          · exact ihL (t + 1)
          · exact ihR (t + 1)
      _ = CB p (Formula.and L R) t := by
          simp only [CB]
          ring
  | or L R ihL ihR =>
    have hpt : ∀ ρ, (chargeAt ((Formula.or L R).restrict ρ) t : ℝ) ≤
        ((t : ℝ) + 2) * indR (BirthEv (L.restrict ρ).evalB (R.restrict ρ).evalB) +
          ((chargeAt (L.restrict ρ) (t + 1) : ℝ) + (chargeAt (R.restrict ρ) (t + 1) : ℝ)) := by
      intro ρ
      simp only [Formula.restrict, chargeAt, Nat.cast_add]
      have := birth_term_le_or (L.restrict ρ) (R.restrict ρ) t
      linarith
    calc Ex p (fun ρ => (chargeAt ((Formula.or L R).restrict ρ) t : ℝ))
        ≤ Ex p (fun ρ => ((t : ℝ) + 2) * indR (BirthEv (L.restrict ρ).evalB (R.restrict ρ).evalB) +
          ((chargeAt (L.restrict ρ) (t + 1) : ℝ) + (chargeAt (R.restrict ρ) (t + 1) : ℝ))) :=
          Ex_mono hp0.le hp1.le hpt
      _ = ((t : ℝ) + 2) * Ex p (fun ρ => indR (BirthEv (L.restrict ρ).evalB (R.restrict ρ).evalB)) +
          (Ex p (fun ρ => (chargeAt (L.restrict ρ) (t + 1) : ℝ)) +
            Ex p (fun ρ => (chargeAt (R.restrict ρ) (t + 1) : ℝ))) := by
          rw [Ex_add, Ex_smul, Ex_add]
      _ ≤ ((t : ℝ) + 2) * (qOf p ^ 2 / 4 * Real.sqrt (L.litLeaves * R.litLeaves)) +
          (CB p L (t + 1) + CB p R (t + 1)) := by
          gcongr
          · exact hB ι L R p hp0 hp1
          · exact ihL (t + 1)
          · exact ihR (t + 1)
      _ = CB p (Formula.or L R) t := by
          simp only [CB]
          ring

end Assemble

theorem corWPrime_of (hS : SurvivalBound) (hB : BirthBound) : CorWPrime := by
  intro ι _ _ h F hF p hp0 hp1
  have hrepl : ∀ ρ, IsHF (repl (F.restrict ρ)) (restrictFn h ρ) :=
    fun ρ => (lemmaR (isHF_restrict hF ρ) (repl_repl _)).1
  have hpt : ∀ ρ, (Lhf (restrictFn h ρ) : ℝ) ≤
      indR (IsLitFn (F.restrict ρ).evalB) + (chargeAt (F.restrict ρ) 0 : ℝ) := by
    intro ρ
    have h1 : Lhf (restrictFn h ρ) ≤ (repl (F.restrict ρ)).litLeaves :=
      Nat.sInf_le ⟨_, hrepl ρ, rfl⟩
    have h2 := repl_charge (F.restrict ρ)
    rw [← indN_cast]
    exact_mod_cast Nat.le_trans h1 h2
  have hQ : 0 ≤ qOf p ^ 2 := sq_nonneg _
  have hSS : ((SS F : Nat) : ℝ) ≤ (F.depth : ℝ) * F.litLeaves := by exact_mod_cast SS_le F
  have hd : (0 : ℝ) ≤ F.depth := by positivity
  have hs : (0 : ℝ) ≤ F.litLeaves := by positivity
  calc Ex p (fun ρ => (Lhf (restrictFn h ρ) : ℝ))
      ≤ Ex p (fun ρ => indR (IsLitFn (F.restrict ρ).evalB) + (chargeAt (F.restrict ρ) 0 : ℝ)) :=
        Ex_mono hp0.le hp1.le hpt
    _ = Ex p (fun ρ => indR (IsLitFn (F.restrict ρ).evalB)) +
        Ex p (fun ρ => (chargeAt (F.restrict ρ) 0 : ℝ)) := Ex_add _ _ _
    _ ≤ qOf p / 2 * Real.sqrt F.litLeaves + CB p F 0 :=
        add_le_add (hS ι F p hp0 hp1) (Ex_charge hB hp0 hp1 F 0)
    _ ≤ qOf p / 2 * Real.sqrt F.litLeaves + qOf p ^ 2 / 8 * (((0 : Nat) : ℝ) + F.depth + 1) * (SS F : ℝ) := by
        gcongr
        exact CB_le p F 0
    _ ≤ qOf p / 2 * Real.sqrt F.litLeaves + qOf p ^ 2 / 8 * (F.depth * (F.depth + 2) * F.litLeaves) := by
        push_cast
        have : ((0 : ℝ) + F.depth + 1) * (SS F : ℝ) ≤ F.depth * (F.depth + 2) * F.litLeaves := by
          calc ((0 : ℝ) + F.depth + 1) * (SS F : ℝ) ≤ ((0 : ℝ) + F.depth + 1) * (F.depth * F.litLeaves) := by
                gcongr
            _ ≤ F.depth * (F.depth + 2) * F.litLeaves := by nlinarith
        have h8 : qOf p ^ 2 / 8 * (((0 : ℝ) + F.depth + 1) * (SS F : ℝ)) ≤
            qOf p ^ 2 / 8 * (F.depth * (F.depth + 2) * F.litLeaves) := by gcongr
        linarith [h8]

end HazardFree

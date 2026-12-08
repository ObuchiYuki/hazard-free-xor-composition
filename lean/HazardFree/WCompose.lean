import HazardFree.BirthBound

namespace HazardFree

open Finset

section Extract

variable {κ β : Type} [DecidableEq β]

theorem block_extract_of_isHF {G' : Formula (κ × β)} {f : (κ → Bool) → Bool}
    {g : (β → Bool) → Bool} {ρ : κ × β → Option Bool}
    (hG' : IsHF G' (restrictFn (compose f g) ρ)) (hOne : OneLiveLiteral g)
    (sel : κ → β) (hsel : ∀ i, ρ (i, sel i) = none) :
    ∃ G : Formula κ, IsHF G f ∧ G.litLeaves ≤ G'.litLeaves := by
  have he : ∀ i, ∃ e, LitOnSubcube g (sel i) (offBits ρ i) e :=
    fun i => hOne (sel i) (offBits ρ i)
  choose e he using he
  refine ⟨G'.bind (selSigma sel e), ?_, ?_⟩
  · intro α
    rw [Formula.eval_bind, hG', hfExt_restrict, hfExt_compose]
    congr 1
    funext i
    rw [blk_fill_selSigma ρ sel hsel e α i, hfExt_subcube (he i)]
    cases e i
    · rfl
    · exact K3.not_not _
  · have := Formula.litLeaves_bind_le (selSigma sel e) 1 (litLeaves_selSigma_le sel e) G'
    rwa [Nat.mul_one] at this

end Extract

theorem Lhf_le {ι : Type} {g : (ι → Bool) → Bool} {G : Formula ι} (hG : IsHF G g) :
    Lhf g ≤ G.litLeaves :=
  Nat.sInf_le ⟨G, hG, rfl⟩

theorem Lhf_attained {ι : Type} {g : (ι → Bool) → Bool} {G : Formula ι} (hG : IsHF G g) :
    ∃ G' : Formula ι, IsHF G' g ∧ G'.litLeaves = Lhf g :=
  Nat.sInf_mem (s := {n | ∃ F : Formula ι, IsHF F g ∧ F.litLeaves = n}) ⟨_, G, hG, rfl⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : Nat}

theorem indR_mul_le {a b : ℝ} {P : Prop} (_ha : 0 ≤ a) (h : P → a ≤ b) (hb : 0 ≤ b) :
    a * indR P ≤ b := by
  by_cases hP : P
  · rw [indR_of_true hP, mul_one]
    exact h hP
  · rw [indR_of_false hP, mul_zero]
    exact hb

theorem prob_block_dead (p : ℝ) (i : κ) :
    ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (∀ j, ρ (i, j) ≠ none) = (1 - p) ^ m := by
  classical
  let φ : κ × Fin m → Option Bool → ℝ := fun c o =>
    wtf p o * (if c.1 = i then (if o = none then 0 else 1) else 1)
  have hind : ∀ ρ : κ × Fin m → Option Bool,
      wt p ρ * indR (∀ j, ρ (i, j) ≠ none) = ∏ c, φ c (ρ c) := by
    intro ρ
    have hI : indR (∀ j, ρ (i, j) ≠ none) =
        ∏ c : κ × Fin m, (if c.1 = i then (if ρ c = none then (0 : ℝ) else 1) else 1) := by
      by_cases hall : ∀ j, ρ (i, j) ≠ none
      · rw [indR_of_true hall]
        symm
        apply Finset.prod_eq_one
        intro c _
        by_cases hc : c.1 = i
        · rw [ite_pos' hc]
          have : ρ c ≠ none := by
            have := hall c.2
            rwa [show ((i, c.2) : κ × Fin m) = c from by rw [← hc]] at this
          rw [ite_neg' this]
        · rw [ite_neg' hc]
      · rw [indR_of_false hall]
        obtain ⟨j, hj⟩ := not_forall.mp hall
        rw [not_not] at hj
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ (i, j))
        simp [hj]
    rw [wt_eq, hI, ← Finset.prod_mul_distrib]
  have hsum : ∀ c : κ × Fin m, ∑ o : Option Bool, φ c o = if c.1 = i then 1 - p else 1 := by
    intro c
    rw [Fintype.sum_option]
    by_cases hc : c.1 = i
    · simp [φ, hc, wtf]
      ring
    · simp [φ, hc, wtf]
      ring
  calc ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (∀ j, ρ (i, j) ≠ none)
      = ∑ ρ : κ × Fin m → Option Bool, ∏ c, φ c (ρ c) := Finset.sum_congr rfl (fun ρ _ => hind ρ)
    _ = ∏ c : κ × Fin m, ∑ o : Option Bool, φ c o := (Fintype.prod_sum φ).symm
    _ = ∏ c : κ × Fin m, (if c.1 = i then 1 - p else 1) := Finset.prod_congr rfl (fun c _ => hsum c)
    _ = ∏ a : κ, ∏ _b : Fin m, (if a = i then 1 - p else 1) := Fintype.prod_prod_type _
    _ = ∏ a : κ, (if a = i then (1 - p) ^ m else 1) := by
        apply Finset.prod_congr rfl
        intro a _
        by_cases ha : a = i <;> simp [ha]
    _ = (1 - p) ^ m := by simp

theorem prob_all_live {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hE : (Fintype.card κ : ℝ) * (1 - p) ^ m ≤ 1 / 2) :
    1 / 2 ≤ ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (∀ i, ∃ j, ρ (i, j) = none) := by
  have hwt := fun ρ => wt_nonneg' (ι := κ × Fin m) hp0 hp1 ρ
  have hsplit : ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (∀ i, ∃ j, ρ (i, j) = none) +
      ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (¬ ∀ i, ∃ j, ρ (i, j) = none) = 1 := by
    rw [← Finset.sum_add_distrib, ← wt_sum (ι := κ × Fin m) p]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases h : ∀ i, ∃ j, ρ (i, j) = none
    · rw [indR_of_true h, indR_of_false (fun hn => hn h)]
      ring
    · rw [indR_of_false h, indR_of_true h]
      ring
  have hdead : ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (¬ ∀ i, ∃ j, ρ (i, j) = none) ≤
      (Fintype.card κ : ℝ) * (1 - p) ^ m := by
    calc ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (¬ ∀ i, ∃ j, ρ (i, j) = none)
        ≤ ∑ ρ : κ × Fin m → Option Bool, ∑ i : κ, wt p ρ * indR (∀ j, ρ (i, j) ≠ none) := by
          apply Finset.sum_le_sum
          intro ρ _
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (hwt ρ)
          by_cases h : ∀ i, ∃ j, ρ (i, j) = none
          · rw [indR_of_false (fun hn => hn h)]
            exact Finset.sum_nonneg (fun i _ => indR_nonneg _)
          · rw [indR_of_true h]
            obtain ⟨i, hi'⟩ := not_forall.mp h
            have hi : ∀ j, ρ (i, j) ≠ none := fun j hj => hi' ⟨j, hj⟩
            rw [← indR_of_true hi]
            exact Finset.single_le_sum (f := fun i => indR (∀ j, ρ (i, j) ≠ none))
              (fun i _ => indR_nonneg _) (Finset.mem_univ i)
      _ = ∑ i : κ, ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (∀ j, ρ (i, j) ≠ none) :=
          Finset.sum_comm
      _ = ∑ _i : κ, (1 - p) ^ m := Finset.sum_congr rfl (fun i _ => prob_block_dead p i)
      _ = (Fintype.card κ : ℝ) * (1 - p) ^ m := by simp
  linarith

theorem composition_from_shrinkage {f : (κ → Bool) → Bool} {F : Formula (κ × Fin m)}
    (hF : IsHF F (compose f (xorFin m))) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hE : (Fintype.card κ : ℝ) * (1 - p) ^ m ≤ 1 / 2) :
    (Lhf f : ℝ) ≤ 2 * (qOf p / 2 * Real.sqrt F.litLeaves +
      qOf p ^ 2 / 8 * (F.depth * (F.depth + 2) * F.litLeaves)) := by
  have hW := corWPrime (κ × Fin m) (compose f (xorFin m)) F hF p hp0 hp1
  have hwt := fun ρ => wt_nonneg' (ι := κ × Fin m) hp0 hp1 ρ
  have hpt : ∀ ρ : κ × Fin m → Option Bool,
      (Lhf f : ℝ) * indR (∀ i, ∃ j, ρ (i, j) = none) ≤
        (Lhf (restrictFn (compose f (xorFin m)) ρ) : ℝ) := by
    intro ρ
    apply indR_mul_le (Nat.cast_nonneg _) _ (Nat.cast_nonneg _)
    intro hlive
    choose sel hsel using hlive
    obtain ⟨G', hG', hG'l⟩ := Lhf_attained (isHF_restrict hF ρ)
    obtain ⟨G, hG, hGl⟩ := block_extract_of_isHF hG' (oneLiveLiteral_xorFin m) sel hsel
    have := Nat.le_trans (Lhf_le hG) hGl
    rw [hG'l] at this
    exact_mod_cast this
  have hlow : (Lhf f : ℝ) * (1 / 2) ≤ Ex p (fun ρ => (Lhf (restrictFn (compose f (xorFin m)) ρ) : ℝ)) := by
    calc (Lhf f : ℝ) * (1 / 2)
        ≤ (Lhf f : ℝ) * ∑ ρ : κ × Fin m → Option Bool, wt p ρ * indR (∀ i, ∃ j, ρ (i, j) = none) :=
          mul_le_mul_of_nonneg_left (prob_all_live hp0 hp1 hE) (Nat.cast_nonneg _)
      _ = ∑ ρ : κ × Fin m → Option Bool, wt p ρ * ((Lhf f : ℝ) * indR (∀ i, ∃ j, ρ (i, j) = none)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ _
          ring
      _ ≤ Ex p (fun ρ => (Lhf (restrictFn (compose f (xorFin m)) ρ) : ℝ)) := by
          unfold Ex
          exact Finset.sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (hpt ρ) (hwt ρ))
  linarith

end HazardFree

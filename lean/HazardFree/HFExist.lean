import HazardFree.WStatement
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace HazardFree

instance : Fintype K3 :=
  ⟨{K3.zero, K3.u, K3.one}, fun x => by cases x <;> simp⟩

theorem card_K3 : Fintype.card K3 = 3 := rfl

variable {ι : Type}

def bigAnd : List (Formula ι) → Formula ι
  | [] => Formula.const true
  | F :: L => Formula.and F (bigAnd L)

def bigOr : List (Formula ι) → Formula ι
  | [] => Formula.const false
  | F :: L => Formula.or F (bigOr L)

theorem bigOr_one {L : List (Formula ι)} {α : ι → K3} {F : Formula ι} (hF : F ∈ L)
    (h : F.eval α = K3.one) : (bigOr L).eval α = K3.one := by
  induction L with
  | nil => simp at hF
  | cons G L ih =>
    simp only [bigOr, Formula.eval]
    rcases List.mem_cons.1 hF with rfl | hm
    · rw [h]
      rfl
    · rw [ih hm]
      cases G.eval α <;> rfl

theorem bigOr_zero {L : List (Formula ι)} {α : ι → K3} (h : ∀ F ∈ L, F.eval α = K3.zero) :
    (bigOr L).eval α = K3.zero := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [bigOr, Formula.eval]
    rw [h G List.mem_cons_self, ih (fun F hF => h F (List.mem_cons_of_mem _ hF))]
    rfl

theorem bigAnd_one {L : List (Formula ι)} {α : ι → K3} (h : ∀ F ∈ L, F.eval α = K3.one) :
    (bigAnd L).eval α = K3.one := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [bigAnd, Formula.eval]
    rw [h G List.mem_cons_self, ih (fun F hF => h F (List.mem_cons_of_mem _ hF))]
    rfl

theorem bigAnd_zero {L : List (Formula ι)} {α : ι → K3} {F : Formula ι} (hF : F ∈ L)
    (h : F.eval α = K3.zero) : (bigAnd L).eval α = K3.zero := by
  induction L with
  | nil => simp at hF
  | cons G L ih =>
    simp only [bigAnd, Formula.eval]
    rcases List.mem_cons.1 hF with rfl | hm
    · rw [h]
      rfl
    · rw [ih hm]
      cases G.eval α <;> rfl

theorem litLeaves_bigOr (L : List (Formula ι)) :
    (bigOr L).litLeaves = (L.map Formula.litLeaves).sum := by
  induction L with
  | nil => rfl
  | cons G L ih => simp [bigOr, Formula.litLeaves, ih]

theorem litLeaves_bigAnd (L : List (Formula ι)) :
    (bigAnd L).litLeaves = (L.map Formula.litLeaves).sum := by
  induction L with
  | nil => rfl
  | cons G L ih => simp [bigAnd, Formula.litLeaves, ih]

def lit (i : ι) : K3 → Formula ι
  | K3.zero => Formula.nvar i
  | K3.one => Formula.var i
  | K3.u => Formula.const true

theorem litLeaves_lit_le (i : ι) (v : K3) : (lit i v).litLeaves ≤ 1 := by
  cases v <;> simp [lit, Formula.litLeaves]

theorem lit_self (i : ι) (α : ι → K3) : (lit i (α i)).eval α = K3.one := by
  cases h : α i <;> simp [lit, Formula.eval, h, K3.not, K3.ofBool]

def compatRes (α β : ι → K3) : ι → Bool :=
  fun i => if α i = K3.u then decide (β i = K3.one) else decide (α i = K3.one)

theorem compatRes_res_left (α β : ι → K3) : Res α (compatRes α β) := by
  intro i
  unfold compatRes
  cases ha : α i <;> simp [K3.leI, K3.ofBool]

theorem compatRes_res_right (α β : ι → K3) (h : ∀ i, (lit i (β i)).eval α ≠ K3.zero) :
    Res β (compatRes α β) := by
  intro i
  have hi := h i
  unfold compatRes
  cases hb : β i <;> cases ha : α i <;>
    simp_all [lit, Formula.eval, K3.not, K3.leI, K3.ofBool]

section Fin

variable [Fintype ι] [DecidableEq ι]

noncomputable def term (β : ι → K3) : Formula ι :=
  bigAnd ((Finset.univ : Finset ι).toList.map (fun i => lit i (β i)))

omit [DecidableEq ι] in
theorem term_self (α : ι → K3) : (term α).eval α = K3.one := by
  apply bigAnd_one
  intro F hF
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hF
  exact lit_self i α

omit [DecidableEq ι] in
theorem term_zero {f : (ι → Bool) → Bool} {α β : ι → K3} (hβ : hfExt f β = K3.one)
    (hα : hfExt f α = K3.zero) : (term β).eval α = K3.zero := by
  by_cases hex : ∃ i, (lit i (β i)).eval α = K3.zero
  · obtain ⟨i, hi⟩ := hex
    exact bigAnd_zero (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩) hi
  · exfalso
    have hno : ∀ i, (lit i (β i)).eval α ≠ K3.zero := fun i hi => hex ⟨i, hi⟩
    have h1 := (hfExt_eq_ofBool_iff f β true).1 hβ _ (compatRes_res_right α β hno)
    have h0 := (hfExt_eq_ofBool_iff f α false).1 hα _ (compatRes_res_left α β)
    rw [h1] at h0
    exact absurd h0 (by decide)

open Classical in
noncomputable def dnf (f : (ι → Bool) → Bool) : Formula ι :=
  bigOr ((Finset.univ.filter (fun β : ι → K3 => hfExt f β = K3.one)).toList.map term)

theorem dnf_det (f : (ι → Bool) → Bool) (α : ι → K3) (b : Bool) (hb : hfExt f α = K3.ofBool b) :
    (dnf f).eval α = K3.ofBool b := by
  classical
  cases b
  · apply bigOr_zero
    intro F hF
    obtain ⟨β, hβm, rfl⟩ := List.mem_map.1 hF
    have hβ : hfExt f β = K3.one := by
      have := Finset.mem_toList.1 hβm
      simpa using this
    exact term_zero hβ hb
  · apply bigOr_one (F := term α) _ (term_self α)
    apply List.mem_map.2
    refine ⟨α, Finset.mem_toList.2 ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩

theorem dnf_isHF (f : (ι → Bool) → Bool) : IsHF (dnf f) f := by
  rw [isHF_iff]
  refine ⟨fun y => ?_, dnf_det f⟩
  have := dnf_det f (embed y) (f y) (hfExt_embed f y)
  rw [Formula.eval_embed] at this
  exact K3.ofBool_injective this

theorem dnf_litLeaves (f : (ι → Bool) → Bool) :
    (dnf f).litLeaves ≤ 3 ^ Fintype.card ι * Fintype.card ι := by
  classical
  have hterm : ∀ β : ι → K3, (term β).litLeaves ≤ Fintype.card ι := by
    intro β
    unfold term
    rw [litLeaves_bigAnd]
    have := List.sum_le_length_nsmul ((Finset.univ : Finset ι).toList.map (fun i => lit i (β i)) |>.map
      Formula.litLeaves) 1 (by
        intro x hx
        obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hF
        exact litLeaves_lit_le i (β i))
    simpa using this
  unfold dnf
  rw [litLeaves_bigOr]
  have := List.sum_le_length_nsmul
    (((Finset.univ.filter (fun β : ι → K3 => hfExt f β = K3.one)).toList.map term).map
      Formula.litLeaves) (Fintype.card ι) (by
        intro x hx
        obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hx
        obtain ⟨β, _, rfl⟩ := List.mem_map.1 hF
        exact hterm β)
  refine le_trans this ?_
  simp only [List.length_map, Finset.length_toList, smul_eq_mul]
  apply Nat.mul_le_mul_right
  calc (Finset.univ.filter (fun β : ι → K3 => hfExt f β = K3.one)).card
      ≤ (Finset.univ : Finset (ι → K3)).card := Finset.card_filter_le _ _
    _ = 3 ^ Fintype.card ι := by simp [Finset.card_univ, card_K3]

theorem Lhf_le_dnf (f : (ι → Bool) → Bool) :
    Lhf f ≤ 3 ^ Fintype.card ι * Fintype.card ι :=
  Nat.le_trans (Nat.sInf_le ⟨_, dnf_isHF f, rfl⟩) (dnf_litLeaves f)

end Fin

end HazardFree

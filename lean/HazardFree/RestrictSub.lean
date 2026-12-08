import HazardFree.AuditFix

namespace HazardFree

variable {ι : Type}

theorem fillSub_fixed {ρ : ι → Option Bool} (z : {i : ι // ρ i = none} → Bool) {i : ι} {c : Bool}
    (hc : ρ i = some c) : fillSub ρ z i = c := by
  unfold fillSub
  split
  · rename_i b hb
    rw [hc] at hb
    exact (Option.some.inj hb).symm
  · rename_i hn
    rw [hc] at hn
    exact absurd hn (by simp)

theorem fillSub_live {ρ : ι → Option Bool} (z : {i : ι // ρ i = none} → Bool) {i : ι}
    (hn : ρ i = none) : fillSub ρ z i = z ⟨i, hn⟩ := by
  unfold fillSub
  split
  · rename_i b hb
    rw [hn] at hb
    exact absurd hb (by simp)
  · rfl

theorem hfExt_restrictSubFn (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) (α : ι → K3)
    (hα : ∀ i c, ρ i = some c → α i = K3.ofBool c) :
    hfExt (restrictSubFn h ρ) (fun j => α j.val) = hfExt h α := by
  apply hfExt_congr
  intro b
  constructor
  · intro hall y hy
    have hfill : fillSub ρ (fun j => y j.val) = y := by
      funext i
      cases hρ : ρ i with
      | some c =>
        rw [fillSub_fixed _ hρ]
        have hyi := hy i
        rw [hα i c hρ, K3.ofBool_leI_iff] at hyi
        exact (K3.ofBool_injective hyi).symm
      | none => rw [fillSub_live _ hρ]
    have hz : Res (fun j : {i : ι // ρ i = none} => α j.val) (fun j => y j.val) := fun j => hy j.val
    have := hall _ hz
    rw [restrictSubFn, hfill] at this
    exact this
  · intro hall z hz
    apply hall
    intro i
    cases hρ : ρ i with
    | some c =>
      rw [fillSub_fixed _ hρ, hα i c hρ]
      exact K3.leI_refl _
    | none =>
      rw [fillSub_live _ hρ]
      exact hz ⟨i, hρ⟩

def Formula.toSub (ρ : ι → Option Bool) : Formula ι → Formula {i : ι // ρ i = none}
  | Formula.var i => if hρ : ρ i = none then Formula.var ⟨i, hρ⟩ else Formula.const false
  | Formula.nvar i => if hρ : ρ i = none then Formula.nvar ⟨i, hρ⟩ else Formula.const true
  | Formula.const b => Formula.const b
  | Formula.and F G => Formula.and (F.toSub ρ) (G.toSub ρ)
  | Formula.or F G => Formula.or (F.toSub ρ) (G.toSub ρ)

def extK (ρ : ι → Option Bool) (β : {i : ι // ρ i = none} → K3) : ι → K3 :=
  fun i => if hρ : ρ i = none then β ⟨i, hρ⟩ else K3.zero

theorem Formula.eval_toSub (ρ : ι → Option Bool) (F : Formula ι) (β : {i : ι // ρ i = none} → K3) :
    (F.toSub ρ).eval β = F.eval (extK ρ β) := by
  induction F with
  | var i =>
    by_cases hρ : ρ i = none
    · simp only [Formula.toSub, hρ, dite_true, Formula.eval, extK]
    · simp only [Formula.toSub, hρ, dite_false, Formula.eval, extK]
      rfl
  | nvar i =>
    by_cases hρ : ρ i = none
    · simp only [Formula.toSub, hρ, dite_true, Formula.eval, extK]
    · simp only [Formula.toSub, hρ, dite_false, Formula.eval, extK]
      rfl
  | const b => rfl
  | and F G ihF ihG => simp only [Formula.toSub, Formula.eval, ihF, ihG]
  | or F G ihF ihG => simp only [Formula.toSub, Formula.eval, ihF, ihG]

theorem Formula.litLeaves_toSub (ρ : ι → Option Bool) (F : Formula ι) :
    (F.toSub ρ).litLeaves ≤ F.litLeaves := by
  induction F with
  | var i =>
    by_cases hρ : ρ i = none
    · simp [Formula.toSub, hρ, Formula.litLeaves]
    · simp [Formula.toSub, hρ, Formula.litLeaves]
  | nvar i =>
    by_cases hρ : ρ i = none
    · simp [Formula.toSub, hρ, Formula.litLeaves]
    · simp [Formula.toSub, hρ, Formula.litLeaves]
  | const b => exact Nat.le_refl _
  | and F G ihF ihG => simp only [Formula.toSub, Formula.litLeaves]; omega
  | or F G ihF ihG => simp only [Formula.toSub, Formula.litLeaves]; omega

theorem fillK_fixed (ρ : ι → Option Bool) (α : ι → K3) :
    ∀ i c, ρ i = some c → fillK ρ α i = K3.ofBool c := by
  intro i c hc
  simp [fillK, hc]

theorem Lhf_restrictFn_eq_restrictSubFn [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool)
    (ρ : ι → Option Bool) : Lhf (restrictFn h ρ) = Lhf (restrictSubFn h ρ) := by
  apply le_antisymm
  · obtain ⟨G, hG, hGl⟩ := Lhf_attained (dnf_isHF (restrictSubFn h ρ))
    have hG' : IsHF (G.rename Subtype.val) (restrictFn h ρ) := by
      intro α
      rw [Formula.eval_rename, hG, hfExt_restrict, ← hfExt_restrictSubFn h ρ (fillK ρ α)
        (fillK_fixed ρ α)]
      congr 1
      funext j
      simp [fillK, j.2]
    have := Lhf_le hG'
    rw [Formula.litLeaves_rename] at this
    omega
  · obtain ⟨G, hG, hGl⟩ := Lhf_attained (dnf_isHF (restrictFn h ρ))
    have hG' : IsHF (G.toSub ρ) (restrictSubFn h ρ) := by
      intro β
      rw [Formula.eval_toSub, hG, hfExt_restrict, ← hfExt_restrictSubFn h ρ (fillK ρ (extK ρ β))
        (fillK_fixed ρ _)]
      congr 1
      funext j
      simp [fillK, extK, j.2]
    have h1 := Lhf_le hG'
    have h2 := Formula.litLeaves_toSub ρ G
    omega

end HazardFree

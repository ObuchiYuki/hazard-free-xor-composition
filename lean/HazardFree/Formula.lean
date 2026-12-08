import HazardFree.K3

namespace HazardFree

variable {ι : Type}

namespace Formula

end Formula

def embed (y : ι → Bool) : ι → K3 := fun i => K3.ofBool (y i)

theorem Formula.eval_embed (F : Formula ι) (y : ι → Bool) :
    F.eval (embed y) = K3.ofBool (F.evalB y) := by
  induction F with
  | var i => rfl
  | nvar i => simp only [Formula.eval, Formula.evalB, embed, K3.not_ofBool]
  | const b => rfl
  | and F G ihF ihG => simp only [Formula.eval, Formula.evalB, ihF, ihG, K3.and_ofBool]
  | or F G ihF ihG => simp only [Formula.eval, Formula.evalB, ihF, ihG, K3.or_ofBool]

theorem ite_neg' {α : Type} {p : Prop} {_ : Decidable p} {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  simp [hp]

theorem ite_pos' {α : Type} {p : Prop} {_ : Decidable p} {a b : α} (hp : p) :
    (if p then a else b) = a := by
  simp [hp]

def Computes (F : Formula ι) (h : (ι → Bool) → Bool) : Prop := ∀ y, F.evalB y = h y

def resDefault (α : ι → K3) : ι → Bool := fun i => decide (α i = K3.one)

theorem res_resDefault (α : ι → K3) : Res α (resDefault α) := by
  intro i
  unfold resDefault
  generalize α i = a
  cases a <;> decide

theorem res_embed_iff (y z : ι → Bool) : Res (embed y) z ↔ z = y := by
  constructor
  · intro hz
    funext i
    have := hz i
    rw [embed, K3.ofBool_leI_iff] at this
    exact K3.ofBool_injective this
  · rintro rfl i
    exact K3.leI_refl _

theorem hfExt_eq_ofBool_iff (h : (ι → Bool) → Bool) (α : ι → K3) (b : Bool) :
    hfExt h α = K3.ofBool b ↔ ∀ y, Res α y → h y = b := by
  unfold hfExt
  cases b with
  | false =>
    constructor
    · intro hh
      by_contra hc
      rw [ite_neg' hc] at hh
      by_cases h1 : ∀ y, Res α y → h y = true
      · rw [ite_pos' h1] at hh
        exact absurd hh (by decide)
      · rw [ite_neg' h1] at hh
        exact absurd hh (by decide)
    · intro hall
      rw [ite_pos' hall]
      rfl
  | true =>
    constructor
    · intro hh
      by_cases h0 : ∀ y, Res α y → h y = false
      · rw [ite_pos' h0] at hh
        exact absurd hh (by decide)
      · rw [ite_neg' h0] at hh
        by_cases h1 : ∀ y, Res α y → h y = true
        · exact h1
        · rw [ite_neg' h1] at hh
          exact absurd hh (by decide)
    · intro hall
      have h0 : ¬ ∀ y, Res α y → h y = false := by
        intro h0
        have e0 := h0 _ (res_resDefault α)
        have e1 := hall _ (res_resDefault α)
        rw [e0] at e1
        exact absurd e1 (by decide)
      rw [ite_neg' h0, ite_pos' hall]
      rfl

theorem hfExt_embed (h : (ι → Bool) → Bool) (y : ι → Bool) :
    hfExt h (embed y) = K3.ofBool (h y) := by
  rw [hfExt_eq_ofBool_iff]
  intro z hz
  rw [(res_embed_iff y z).1 hz]

theorem hfExt_eq_u_of {h : (ι → Bool) → Bool} {α : ι → K3}
    (y₀ y₁ : ι → Bool) (h₀ : Res α y₀) (h₁ : Res α y₁) (e₀ : h y₀ = false) (e₁ : h y₁ = true) :
    hfExt h α = K3.u := by
  rcases K3.eq_u_or_ofBool (hfExt h α) with hu | ⟨b, hb⟩
  · exact hu
  · rw [hfExt_eq_ofBool_iff] at hb
    have a₀ := hb y₀ h₀
    have a₁ := hb y₁ h₁
    rw [e₀] at a₀
    rw [e₁, ← a₀] at a₁
    exact absurd a₁ (by decide)

theorem hfExt_congr {ι' : Type} {h : (ι → Bool) → Bool} {g : (ι' → Bool) → Bool}
    {α : ι → K3} {β : ι' → K3}
    (hiff : ∀ b, (∀ y, Res α y → h y = b) ↔ (∀ z, Res β z → g z = b)) :
    hfExt h α = hfExt g β := by
  have key : ∀ b, hfExt h α = K3.ofBool b ↔ hfExt g β = K3.ofBool b := fun b => by
    rw [hfExt_eq_ofBool_iff, hfExt_eq_ofBool_iff]
    exact hiff b
  rcases K3.eq_u_or_ofBool (hfExt h α) with hu | ⟨b, hb⟩
  · rcases K3.eq_u_or_ofBool (hfExt g β) with hu' | ⟨b', hb'⟩
    · rw [hu, hu']
    · have := (key b').2 hb'
      rw [hu] at this
      exact absurd this (K3.u_ne_ofBool b')
  · rw [hb, (key b).1 hb]

theorem hfExt_const (b : Bool) (α : ι → K3) : hfExt (fun _ => b) α = K3.ofBool b := by
  rw [hfExt_eq_ofBool_iff]
  intro _ _
  rfl

theorem hfExt_proj (i : ι) (α : ι → K3) : hfExt (fun y => y i) α = α i := by
  classical
  rcases K3.eq_u_or_ofBool (α i) with hu | ⟨b, hb⟩
  · rw [hu]
    have hres : ∀ c : Bool, Res α (Function.update (resDefault α) i c) := by
      intro c j
      by_cases hj : j = i
      · subst hj
        rw [hu]
        exact K3.u_leI _
      · rw [Function.update_of_ne hj]
        exact res_resDefault α j
    exact hfExt_eq_u_of _ _ (hres false) (hres true)
      (by simp only [Function.update_self]) (by simp only [Function.update_self])
  · rw [hb, hfExt_eq_ofBool_iff]
    intro y hy
    have := hy i
    rw [hb, K3.ofBool_leI_iff] at this
    exact K3.ofBool_injective this

theorem hfExt_not (h : (ι → Bool) → Bool) (α : ι → K3) :
    hfExt (fun y => !(h y)) α = K3.not (hfExt h α) := by
  rcases K3.eq_u_or_ofBool (hfExt h α) with hu | ⟨b, hb⟩
  · rw [hu]
    rcases K3.eq_u_or_ofBool (hfExt (fun y => !(h y)) α) with hu' | ⟨c, hc⟩
    · rw [hu']
      rfl
    · exfalso
      rw [hfExt_eq_ofBool_iff] at hc
      have : hfExt h α = K3.ofBool (!c) := by
        rw [hfExt_eq_ofBool_iff]
        intro y hy
        have := hc y hy
        cases hhy : h y <;> rw [hhy] at this <;> rw [← this] <;> rfl
      rw [hu] at this
      exact K3.u_ne_ofBool _ this
  · rw [hb, K3.not_ofBool, hfExt_eq_ofBool_iff]
    rw [hfExt_eq_ofBool_iff] at hb
    intro y hy
    rw [hb y hy]

end HazardFree

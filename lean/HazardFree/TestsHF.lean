import HazardFree.Tests
import Mathlib.Data.Fin.VecNotation

namespace HazardFree.Tests

instance decForallK3 (P : K3 → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  decidable_of_iff (P K3.zero ∧ P K3.u ∧ P K3.one) (by
    constructor
    · rintro ⟨h0, h1, h2⟩ a
      cases a <;> assumption
    · intro h
      exact ⟨h _, h _, h _⟩)

theorem forall_fin3 {β : Type} {P : (Fin 3 → β) → Prop} :
    (∀ a b c, P ![a, b, c]) ↔ ∀ y, P y := by
  constructor
  · intro h y
    have hy : y = ![y 0, y 1, y 2] := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    rw [hy]
    exact h _ _ _
  · intro h a b c
    exact h _

instance decForallFin3Bool (P : (Fin 3 → Bool) → Prop) [DecidablePred P] :
    Decidable (∀ y, P y) :=
  decidable_of_iff _ forall_fin3

instance decForallFin3K3 (P : (Fin 3 → K3) → Prop) [DecidablePred P] :
    Decidable (∀ y, P y) :=
  decidable_of_iff _ forall_fin3

instance decRes (α : Fin 3 → K3) (y : Fin 3 → Bool) : Decidable (Res α y) :=
  inferInstanceAs (Decidable (∀ i, K3.leI (α i) (K3.ofBool (y i))))

def hfC (h : (Fin 3 → Bool) → Bool) (α : Fin 3 → K3) : K3 :=
  if ∀ y, Res α y → h y = false then K3.zero
  else if ∀ y, Res α y → h y = true then K3.one
  else K3.u

theorem hfC_eq (h : (Fin 3 → Bool) → Bool) (α : Fin 3 → K3) : hfC h α = hfExt h α := by
  unfold hfC hfExt
  congr

theorem isHF_of_check (F : Formula (Fin 3)) (h : (Fin 3 → Bool) → Bool)
    (hc : ∀ α, F.eval α = hfC h α) : IsHF F h :=
  fun α => by rw [hc α, hfC_eq]

theorem F6_isHF : IsHF F6 F6.evalB :=
  isHF_of_check _ _ (by decide)

theorem G4_check_fails : ¬ ∀ α, G4.eval α = hfC G4.evalB α := by decide

theorem F6_restrict_select_one_isHF' : IsHF (x 0) (restrictFn F6.evalB ρSel) :=
  F6_restrict_select_one_isHF F6_isHF

end HazardFree.Tests

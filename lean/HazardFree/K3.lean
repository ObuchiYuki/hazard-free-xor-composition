import HazardFree.Statement

namespace HazardFree

namespace K3

theorem rank_and (a b : K3) : (and a b).rank = min a.rank b.rank := by
  cases a <;> cases b <;> decide

theorem rank_or (a b : K3) : (or a b).rank = max a.rank b.rank := by
  cases a <;> cases b <;> decide

theorem rank_not (a : K3) : (not a).rank = 2 - a.rank := by
  cases a <;> decide

theorem leI_refl (a : K3) : leI a a := Or.inr rfl

theorem u_leI (a : K3) : leI u a := Or.inl rfl

theorem leI_trans {a b c : K3} : leI a b → leI b c → leI a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem leI_antisymm {a b : K3} : leI a b → leI b a → a = b := by
  cases a <;> cases b <;> decide

theorem leI_u_iff (a : K3) : leI a u ↔ a = u := by
  cases a <;> decide

theorem ofBool_leI_iff (b : Bool) (a : K3) : leI (ofBool b) a ↔ a = ofBool b := by
  cases b <;> cases a <;> decide

theorem ofBool_injective {b c : Bool} (h : ofBool b = ofBool c) : b = c := by
  cases b <;> cases c <;> first | rfl | exact absurd h (by decide)

theorem u_ne_ofBool (b : Bool) : u ≠ ofBool b := by
  cases b <;> decide

theorem eq_u_or_ofBool (a : K3) : a = u ∨ ∃ b, a = ofBool b := by
  cases a
  · exact Or.inr ⟨false, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨true, rfl⟩

theorem not_mono {a a' : K3} : leI a a' → leI (not a) (not a') := by
  cases a <;> cases a' <;> decide

theorem and_mono {a a' b b' : K3} : leI a a' → leI b b' → leI (and a b) (and a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

theorem or_mono {a a' b b' : K3} : leI a a' → leI b b' → leI (or a b) (or a' b') := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

theorem not_ofBool (b : Bool) : not (ofBool b) = ofBool (!b) := by
  cases b <;> rfl

theorem and_ofBool (b c : Bool) : and (ofBool b) (ofBool c) = ofBool (b && c) := by
  cases b <;> cases c <;> rfl

theorem or_ofBool (b c : Bool) : or (ofBool b) (ofBool c) = ofBool (b || c) := by
  cases b <;> cases c <;> rfl

theorem not_not (a : K3) : not (not a) = a := by
  cases a <;> rfl

end K3

end HazardFree

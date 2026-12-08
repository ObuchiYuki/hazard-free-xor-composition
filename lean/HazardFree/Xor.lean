import HazardFree.Block

namespace HazardFree

variable {κ β : Type} [DecidableEq β]

omit [DecidableEq β] in
theorem xorOn_cons (a : β) (L : List β) (y : β → Bool) :
    xorOn (a :: L) y = xor (y a) (xorOn L y) := rfl

theorem xorOn_update_notMem {L : List β} {s : β} (hs : s ∉ L) (y : β → Bool) (c : Bool) :
    xorOn L (Function.update y s c) = xorOn L y := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have has : a ≠ s := fun h => hs (h ▸ List.mem_cons_self)
    have hsL : s ∉ L := fun h => hs (List.mem_cons_of_mem a h)
    rw [xorOn_cons, xorOn_cons, Function.update_of_ne has, ih hsL]

theorem xor_comm_left (p q r : Bool) : xor p (xor q r) = xor q (xor p r) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem xorOn_split {L : List β} (hnd : L.Nodup) {s : β} (hs : s ∈ L) (y : β → Bool) :
    xorOn L y = xor (y s) (xorOn L (Function.update y s false)) := by
  induction L with
  | nil => exact absurd hs List.not_mem_nil
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    by_cases has : a = s
    · subst has
      rw [xorOn_cons, xorOn_cons, Function.update_self, xorOn_update_notMem hnd.1]
      cases y a <;> cases xorOn L y <;> rfl
    · have hsL : s ∈ L := by
        rcases List.mem_cons.1 hs with h | h
        · exact absurd h.symm has
        · exact h
      rw [xorOn_cons, xorOn_cons, ih hnd.2 hsL, Function.update_of_ne has, xor_comm_left]

theorem oneLiveLiteral_xorOn {L : List β} (hnd : L.Nodup) (hall : ∀ s, s ∈ L) :
    OneLiveLiteral (xorOn L) := by
  intro s d
  refine ⟨xorOn L (Function.update d s false), ?_⟩
  intro y hy
  rw [xorOn_split hnd (hall s) y]
  congr 2
  funext j
  by_cases hj : j = s
  · subst hj
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, hy j hj]

theorem oneLiveLiteral_xorFin (m : Nat) : OneLiveLiteral (xorFin m) :=
  oneLiveLiteral_xorOn (List.nodup_finRange m) (fun s => List.mem_finRange s)

theorem xorFin_test : xorFin 3 (fun i => decide (i ≠ 1)) = false ∧
    xorFin 3 (fun i => decide (i = 1)) = true := by
  constructor <;> decide

theorem hf_xor_block [DecidableEq κ] {m : Nat} {F : Formula (κ × Fin m)}
    {f : (κ → Bool) → Bool} (hF : IsHF F (compose f (xorFin m)))
    (ρ : κ × Fin m → Option Bool) (sel : κ → Fin m) (hsel : ∀ i, ρ (i, sel i) = none) :
    ∃ G : Formula κ, IsHF G f ∧ G.litLeaves ≤ (hastadRestrict F ρ).litLeaves :=
  block_extract hF (oneLiveLiteral_xorFin m) ρ sel hsel

theorem hf_xor_lower [DecidableEq κ] {m : Nat} (hm : 0 < m) {F : Formula (κ × Fin m)}
    {f : (κ → Bool) → Bool} (hF : IsHF F (compose f (xorFin m))) :
    ∃ G : Formula κ, IsHF G f ∧ G.litLeaves ≤ F.litLeaves :=
  block_extract_unrestricted hF (oneLiveLiteral_xorFin m) (fun _ => ⟨0, hm⟩)

end HazardFree

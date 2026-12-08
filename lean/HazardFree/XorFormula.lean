import HazardFree.HFExist
import HazardFree.Xor
import Mathlib.Tactic.Linarith

namespace HazardFree

variable {β : Type} [DecidableEq β]

def xorPair : List β → Formula β × Formula β
  | [] => (Formula.const false, Formula.const true)
  | [i] => (Formula.var i, Formula.nvar i)
  | a :: b :: t =>
    let L := a :: b :: t
    let p := xorPair (L.take (L.length / 2))
    let q := xorPair (L.drop (L.length / 2))
    (Formula.or (Formula.and p.1 q.2) (Formula.and p.2 q.1),
     Formula.or (Formula.and p.1 q.1) (Formula.and p.2 q.2))
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]
  all_goals omega

omit [DecidableEq β] in
theorem xorOn_append (L1 L2 : List β) (y : β → Bool) :
    xorOn (L1 ++ L2) y = xor (xorOn L1 y) (xorOn L2 y) := by
  induction L1 with
  | nil => simp [xorOn]
  | cons a L ih =>
    rw [List.cons_append, xorOn_cons, xorOn_cons, ih]
    cases y a <;> cases xorOn L y <;> cases xorOn L2 y <;> rfl

omit [DecidableEq β] in
theorem xorPair_spec : ∀ (n : Nat) (L : List β), L.length = n → ∀ y,
    (xorPair L).1.evalB y = xorOn L y ∧ (xorPair L).2.evalB y = !(xorOn L y) ∧
    ((1 ≤ n) → (xorPair L).1.litLeaves + 1 ≤ 2 * n ^ 2 ∧ (xorPair L).2.litLeaves + 1 ≤ 2 * n ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL y
  match L, hL with
  | [], hL =>
    subst hL
    refine ⟨by simp [xorPair, Formula.evalB, xorOn], by simp [xorPair, Formula.evalB, xorOn],
      fun h => absurd h (by norm_num)⟩
  | [i], hL =>
    subst hL
    refine ⟨?_, ?_, fun _ => ⟨by simp [xorPair, Formula.litLeaves], by simp [xorPair, Formula.litLeaves]⟩⟩
    · simp [xorPair, Formula.evalB, xorOn]
    · simp [xorPair, Formula.evalB, xorOn]
  | a :: b :: t, hL =>
    set L := a :: b :: t with hLdef
    have hlen : L.length = t.length + 2 := by simp [hLdef]
    have hn : n = t.length + 2 := by rw [← hL, hlen]
    have h1 : (L.take (L.length / 2)).length = L.length / 2 := by
      simp only [List.length_take]; omega
    have h2 : (L.drop (L.length / 2)).length = L.length - L.length / 2 := by
      simp only [List.length_drop]
    obtain ⟨p1, p2, p3⟩ := ih (L.length / 2) (by omega) (L.take (L.length / 2)) h1 y
    obtain ⟨q1, q2, q3⟩ := ih (L.length - L.length / 2) (by omega) (L.drop (L.length / 2)) h2 y
    have happ : xorOn L y = xor (xorOn (L.take (L.length / 2)) y) (xorOn (L.drop (L.length / 2)) y) := by
      rw [← xorOn_append, List.take_append_drop]
    have hx : xorPair L = (Formula.or (Formula.and (xorPair (L.take (L.length / 2))).1
        (xorPair (L.drop (L.length / 2))).2) (Formula.and (xorPair (L.take (L.length / 2))).2
        (xorPair (L.drop (L.length / 2))).1),
      Formula.or (Formula.and (xorPair (L.take (L.length / 2))).1
        (xorPair (L.drop (L.length / 2))).1) (Formula.and (xorPair (L.take (L.length / 2))).2
        (xorPair (L.drop (L.length / 2))).2)) := by
      rw [hLdef, xorPair]
    rw [hx]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Formula.evalB, p1, p2, q1, q2, happ]
      cases xorOn (L.take (L.length / 2)) y <;> cases xorOn (L.drop (L.length / 2)) y <;> rfl
    · simp only [Formula.evalB, p1, p2, q1, q2, happ]
      cases xorOn (L.take (L.length / 2)) y <;> cases xorOn (L.drop (L.length / 2)) y <;> rfl
    · intro _
      have ha1 : 1 ≤ L.length / 2 := by omega
      have hb1 : 1 ≤ L.length - L.length / 2 := by omega
      obtain ⟨pa, pb⟩ := p3 ha1
      obtain ⟨qa, qb⟩ := q3 hb1
      simp only [Formula.litLeaves]
      set A := L.length / 2
      set B := L.length - L.length / 2
      have hAB : n = A + B := by omega
      have hdiff : B = A ∨ B = A + 1 := by omega
      rw [hAB]
      constructor
      · rcases hdiff with h | h <;> rw [h] at qa qb ⊢ <;> nlinarith
      · rcases hdiff with h | h <;> rw [h] at qa qb ⊢ <;> nlinarith

theorem isHF_of_computes_xor {L : List β} (hnd : L.Nodup) (hall : ∀ s, s ∈ L)
    {F : Formula β} (hF : Computes F (xorOn L)) : IsHF F (xorOn L) := by
  classical
  rw [isHF_iff]
  refine ⟨hF, fun α b hb => ?_⟩
  by_cases hbool : ∀ i, α i ≠ K3.u
  · have hy : α = embed (fun i => decide (α i = K3.one)) := by
      funext i
      have := hbool i
      unfold embed
      cases h : α i <;> simp_all [K3.ofBool]
    rw [hy] at hb ⊢
    rw [Formula.eval_embed, hF]
    rw [hfExt_embed] at hb
    exact hb
  · exfalso
    obtain ⟨i, hi⟩ := not_forall.mp hbool
    rw [not_not] at hi
    have hres : ∀ c, Res α (Function.update (resDefault α) i c) := by
      intro c j
      by_cases hj : j = i
      · subst hj
        rw [hi]
        exact K3.u_leI _
      · rw [Function.update_of_ne hj]
        exact res_resDefault α j
    have hall' := (hfExt_eq_ofBool_iff _ α b).1 hb
    have e1 := hall' _ (hres true)
    have e0 := hall' _ (hres false)
    rw [xorOn_split hnd (hall i), Function.update_self, Function.update_idem] at e1 e0
    rw [← e0] at e1
    simp at e1

theorem xorFin_formula (m : Nat) (hm : 1 ≤ m) :
    ∃ G : Formula (Fin m), IsHF G (xorFin m) ∧ G.litLeaves ≤ 2 * m ^ 2 := by
  obtain ⟨hs, _, hl⟩ := xorPair_spec m (List.finRange m) (List.length_finRange) (fun _ => false)
  refine ⟨(xorPair (List.finRange m)).1, ?_, ?_⟩
  · apply isHF_of_computes_xor (List.nodup_finRange m) (fun s => List.mem_finRange s)
    intro y
    exact (xorPair_spec m (List.finRange m) (List.length_finRange) y).1
  · have := (hl hm).1
    omega

theorem Lhf_compose_xor_le {k m : Nat} (hm : 1 ≤ m) (f : (Fin k → Bool) → Bool) :
    Lhf (compose f (xorFin m)) ≤ (3 ^ k * k) * (2 * m ^ 2) := by
  obtain ⟨G, hG, hGl⟩ := xorFin_formula m hm
  have h := isHF_compose (dnf_isHF f) hG
  have hd := dnf_litLeaves (ι := Fin k) f
  rw [Fintype.card_fin] at hd
  exact Nat.le_trans (Nat.sInf_le ⟨_, h.1, rfl⟩) (Nat.le_trans h.2 (Nat.mul_le_mul hd hGl))

end HazardFree

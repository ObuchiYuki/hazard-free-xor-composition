import HazardFree.WClosed

namespace HazardFree

variable {ι : Type}

theorem Formula.leaves_of_constFree {F : Formula ι} (h : F.constFree) : F.leaves = F.litLeaves := by
  induction F with
  | var i => rfl
  | nvar i => rfl
  | const b => exact absurd h id
  | and L R ihL ihR => simp only [Formula.leaves, Formula.litLeaves, ihL h.1, ihR h.2]
  | or L R ihL ihR => simp only [Formula.leaves, Formula.litLeaves, ihL h.1, ihR h.2]

theorem Formula.litLeaves_le_leaves (F : Formula ι) : F.litLeaves ≤ F.leaves := by
  induction F with
  | var i => exact le_refl _
  | nvar i => exact le_refl _
  | const b => exact Nat.zero_le _
  | and L R ihL ihR => simp only [Formula.leaves, Formula.litLeaves]; omega
  | or L R ihL ihR => simp only [Formula.leaves, Formula.litLeaves]; omega

def ce : Formula ι → Bool ⊕ Formula ι
  | Formula.var i => Sum.inr (Formula.var i)
  | Formula.nvar i => Sum.inr (Formula.nvar i)
  | Formula.const b => Sum.inl b
  | Formula.and F G =>
    match ce F, ce G with
    | Sum.inl false, _ => Sum.inl false
    | Sum.inl true, r => r
    | _, Sum.inl false => Sum.inl false
    | l, Sum.inl true => l
    | Sum.inr A, Sum.inr B => Sum.inr (Formula.and A B)
  | Formula.or F G =>
    match ce F, ce G with
    | Sum.inl true, _ => Sum.inl true
    | Sum.inl false, r => r
    | _, Sum.inl true => Sum.inl true
    | l, Sum.inl false => l
    | Sum.inr A, Sum.inr B => Sum.inr (Formula.or A B)

def CeSpec (F : Formula ι) : Prop :=
  (∀ c, ce F = Sum.inl c → ∀ α, F.eval α = K3.ofBool c) ∧
  (∀ G, ce F = Sum.inr G → (∀ α, G.eval α = F.eval α) ∧ G.constFree ∧ G.leaves ≤ F.litLeaves)

theorem ce_spec (F : Formula ι) : CeSpec F := by
  induction F with
  | var i =>
    refine ⟨fun c h => by simp [ce] at h, fun G h => ?_⟩
    simp only [ce, Sum.inr.injEq] at h
    subst h
    exact ⟨fun _ => rfl, trivial, le_refl _⟩
  | nvar i =>
    refine ⟨fun c h => by simp [ce] at h, fun G h => ?_⟩
    simp only [ce, Sum.inr.injEq] at h
    subst h
    exact ⟨fun _ => rfl, trivial, le_refl _⟩
  | const b =>
    refine ⟨fun c h α => ?_, fun G h => by simp [ce] at h⟩
    simp only [ce, Sum.inl.injEq] at h
    subst h
    rfl
  | and L R ihL ihR =>
    obtain ⟨cL, gL⟩ := ihL
    obtain ⟨cR, gR⟩ := ihR
    rcases hL : ce L with a | A <;> rcases hR : ce R with b | B
    · cases a
      · refine ⟨fun c h α => ?_, fun G h => ?_⟩
        · simp only [ce, hL, hR, Sum.inl.injEq] at h
          subst h
          simp only [Formula.eval, cL false hL α]
          cases R.eval α <;> rfl
        · simp [ce, hL, hR] at h
      · cases b
        · refine ⟨fun c h α => ?_, fun G h => ?_⟩
          · simp only [ce, hL, hR, Sum.inl.injEq] at h
            subst h
            simp only [Formula.eval, cL true hL α, cR false hR α]
            rfl
          · simp [ce, hL, hR] at h
        · refine ⟨fun c h α => ?_, fun G h => ?_⟩
          · simp only [ce, hL, hR, Sum.inl.injEq] at h
            subst h
            simp only [Formula.eval, cL true hL α, cR true hR α]
            rfl
          · simp [ce, hL, hR] at h
    · cases a
      · refine ⟨fun c h α => ?_, fun G h => ?_⟩
        · simp only [ce, hL, hR, Sum.inl.injEq] at h
          subst h
          simp only [Formula.eval, cL false hL α]
          cases R.eval α <;> rfl
        · simp [ce, hL, hR] at h
      · refine ⟨fun c h => ?_, fun G h => ?_⟩
        · simp [ce, hL, hR] at h
        · simp only [ce, hL, hR, Sum.inr.injEq] at h
          subst h
          obtain ⟨e, hc, hl⟩ := gR B hR
          refine ⟨fun α => ?_, hc, ?_⟩
          · simp only [Formula.eval, cL true hL α, ← e α]
            cases B.eval α <;> rfl
          · simp only [Formula.litLeaves]
            omega
    · cases b
      · refine ⟨fun c h α => ?_, fun G h => ?_⟩
        · simp only [ce, hL, hR, Sum.inl.injEq] at h
          subst h
          simp only [Formula.eval, cR false hR α]
          cases L.eval α <;> rfl
        · simp [ce, hL, hR] at h
      · refine ⟨fun c h => ?_, fun G h => ?_⟩
        · simp [ce, hL, hR] at h
        · simp only [ce, hL, hR, Sum.inr.injEq] at h
          subst h
          obtain ⟨e, hc, hl⟩ := gL A hL
          refine ⟨fun α => ?_, hc, ?_⟩
          · simp only [Formula.eval, cR true hR α, ← e α]
            cases A.eval α <;> rfl
          · simp only [Formula.litLeaves]
            omega
    · refine ⟨fun c h => ?_, fun G h => ?_⟩
      · simp [ce, hL, hR] at h
      · simp only [ce, hL, hR, Sum.inr.injEq] at h
        subst h
        obtain ⟨eA, hcA, hlA⟩ := gL A hL
        obtain ⟨eB, hcB, hlB⟩ := gR B hR
        refine ⟨fun α => ?_, ⟨hcA, hcB⟩, ?_⟩
        · simp only [Formula.eval, eA α, eB α]
        · simp only [Formula.leaves, Formula.litLeaves]
          omega
  | or L R ihL ihR =>
    obtain ⟨cL, gL⟩ := ihL
    obtain ⟨cR, gR⟩ := ihR
    rcases hL : ce L with a | A <;> rcases hR : ce R with b | B
    · cases a
      · cases b
        · refine ⟨fun c h α => ?_, fun G h => ?_⟩
          · simp only [ce, hL, hR, Sum.inl.injEq] at h
            subst h
            simp only [Formula.eval, cL false hL α, cR false hR α]
            rfl
          · simp [ce, hL, hR] at h
        · refine ⟨fun c h α => ?_, fun G h => ?_⟩
          · simp only [ce, hL, hR, Sum.inl.injEq] at h
            subst h
            simp only [Formula.eval, cL false hL α, cR true hR α]
            rfl
          · simp [ce, hL, hR] at h
      · refine ⟨fun c h α => ?_, fun G h => ?_⟩
        · simp only [ce, hL, hR, Sum.inl.injEq] at h
          subst h
          simp only [Formula.eval, cL true hL α]
          cases R.eval α <;> rfl
        · simp [ce, hL, hR] at h
    · cases a
      · refine ⟨fun c h => ?_, fun G h => ?_⟩
        · simp [ce, hL, hR] at h
        · simp only [ce, hL, hR, Sum.inr.injEq] at h
          subst h
          obtain ⟨e, hc, hl⟩ := gR B hR
          refine ⟨fun α => ?_, hc, ?_⟩
          · simp only [Formula.eval, cL false hL α, ← e α]
            cases B.eval α <;> rfl
          · simp only [Formula.litLeaves]
            omega
      · refine ⟨fun c h α => ?_, fun G h => ?_⟩
        · simp only [ce, hL, hR, Sum.inl.injEq] at h
          subst h
          simp only [Formula.eval, cL true hL α]
          cases R.eval α <;> rfl
        · simp [ce, hL, hR] at h
    · cases b
      · refine ⟨fun c h => ?_, fun G h => ?_⟩
        · simp [ce, hL, hR] at h
        · simp only [ce, hL, hR, Sum.inr.injEq] at h
          subst h
          obtain ⟨e, hc, hl⟩ := gL A hL
          refine ⟨fun α => ?_, hc, ?_⟩
          · simp only [Formula.eval, cR false hR α, ← e α]
            cases A.eval α <;> rfl
          · simp only [Formula.litLeaves]
            omega
      · refine ⟨fun c h α => ?_, fun G h => ?_⟩
        · simp only [ce, hL, hR, Sum.inl.injEq] at h
          subst h
          simp only [Formula.eval, cR true hR α]
          cases L.eval α <;> rfl
        · simp [ce, hL, hR] at h
    · refine ⟨fun c h => ?_, fun G h => ?_⟩
      · simp [ce, hL, hR] at h
      · simp only [ce, hL, hR, Sum.inr.injEq] at h
        subst h
        obtain ⟨eA, hcA, hlA⟩ := gL A hL
        obtain ⟨eB, hcB, hlB⟩ := gR B hR
        refine ⟨fun α => ?_, ⟨hcA, hcB⟩, ?_⟩
        · simp only [Formula.eval, eA α, eB α]
        · simp only [Formula.leaves, Formula.litLeaves]
          omega

theorem exists_constFree {F : Formula ι} {h : (ι → Bool) → Bool} (hF : IsHF F h)
    (hnc : ¬ IsConstFn h) :
    ∃ G : Formula ι, IsHF G h ∧ G.constFree ∧ G.leaves ≤ F.litLeaves := by
  obtain ⟨cF, gF⟩ := ce_spec F
  rcases hce : ce F with c | G
  · exfalso
    apply hnc
    refine ⟨c, fun y => ?_⟩
    have := cF c hce (embed y)
    rw [Formula.eval_embed] at this
    rw [← hF.computes y]
    exact K3.ofBool_injective this
  · obtain ⟨e, hc, hl⟩ := gF G hce
    exact ⟨G, fun α => by rw [e α, hF α], hc, hl⟩

noncomputable def LhfU (g : (ι → Bool) → Bool) : Nat :=
  sInf {n | ∃ F : Formula ι, IsHF F g ∧ F.leaves = n}

noncomputable def LhfA (g : (ι → Bool) → Bool) : Nat :=
  sInf {n | ∃ F : Formula ι, IsHF F g ∧ F.constFree ∧ F.leaves = n}

theorem Lhf_eq_LhfU_LhfA [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool} (hnc : ¬ IsConstFn g) :
    LhfU g = Lhf g ∧ LhfA g = Lhf g := by
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  obtain ⟨G, hG, hGc, hGl⟩ := exists_constFree hF hnc
  have hU1 : LhfU g ≤ Lhf g := Nat.le_trans (Nat.sInf_le ⟨G, hG, rfl⟩) (by omega)
  have hA1 : LhfA g ≤ Lhf g := Nat.le_trans (Nat.sInf_le ⟨G, hG, hGc, rfl⟩) (by omega)
  have hU2 : Lhf g ≤ LhfU g := by
    obtain ⟨F', hF', hF'l⟩ :=
      Nat.sInf_mem (s := {n | ∃ F : Formula ι, IsHF F g ∧ F.leaves = n}) ⟨_, G, hG, rfl⟩
    unfold LhfU
    rw [← hF'l]
    exact Nat.le_trans (Lhf_le hF') (Formula.litLeaves_le_leaves F')
  have hA2 : Lhf g ≤ LhfA g := by
    obtain ⟨F', hF', _, hF'l⟩ :=
      Nat.sInf_mem (s := {n | ∃ F : Formula ι, IsHF F g ∧ F.constFree ∧ F.leaves = n}) ⟨_, G, hG, hGc, rfl⟩
    unfold LhfA
    rw [← hF'l]
    exact Nat.le_trans (Lhf_le hF') (Formula.litLeaves_le_leaves F')
  exact ⟨le_antisymm hU1 hU2, le_antisymm hA1 hA2⟩

def Formula.vars [DecidableEq ι] : Formula ι → Finset ι
  | Formula.var i => {i}
  | Formula.nvar i => {i}
  | Formula.const _ => ∅
  | Formula.and F G => F.vars ∪ G.vars
  | Formula.or F G => F.vars ∪ G.vars

theorem fillB_idem (ρ : ι → Option Bool) (y : ι → Bool) : fillB ρ (fillB ρ y) = fillB ρ y := by
  funext i
  unfold fillB
  cases ρ i <;> rfl

theorem restrictFn_idem (h : (ι → Bool) → Bool) (ρ : ι → Option Bool) :
    restrictFn (restrictFn h ρ) ρ = restrictFn h ρ := by
  funext y
  simp only [restrictFn, fillB_idem]

theorem vars_restrict [DecidableEq ι] (F : Formula ι) (ρ : ι → Option Bool) :
    ∀ i ∈ (F.restrict ρ).vars, ρ i = none := by
  induction F with
  | var j =>
    intro i hi
    cases hρ : ρ j with
    | none =>
      simp only [Formula.restrict, hρ, Formula.vars, Finset.mem_singleton] at hi
      rw [hi]
      exact hρ
    | some b => simp [Formula.restrict, hρ, Formula.vars] at hi
  | nvar j =>
    intro i hi
    cases hρ : ρ j with
    | none =>
      simp only [Formula.restrict, hρ, Formula.vars, Finset.mem_singleton] at hi
      rw [hi]
      exact hρ
    | some b => simp [Formula.restrict, hρ, Formula.vars] at hi
  | const c => intro i hi; simp [Formula.restrict, Formula.vars] at hi
  | and L R ihL ihR =>
    intro i hi
    simp only [Formula.restrict, Formula.vars, Finset.mem_union] at hi
    rcases hi with h | h
    · exact ihL i h
    · exact ihR i h
  | or L R ihL ihR =>
    intro i hi
    simp only [Formula.restrict, Formula.vars, Finset.mem_union] at hi
    rcases hi with h | h
    · exact ihL i h
    · exact ihR i h

theorem Lhf_restrictFn_live [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → Bool)
    (ρ : ι → Option Bool) :
    ∃ G : Formula ι, IsHF G (restrictFn h ρ) ∧ G.litLeaves = Lhf (restrictFn h ρ) ∧
      ∀ i ∈ G.vars, ρ i = none := by
  obtain ⟨G0, hG0, hl⟩ := Lhf_attained (dnf_isHF (restrictFn h ρ))
  have hG : IsHF (G0.restrict ρ) (restrictFn h ρ) := by
    have := isHF_restrict hG0 ρ
    rwa [restrictFn_idem] at this
  refine ⟨G0.restrict ρ, hG, le_antisymm ?_ (Lhf_le hG), vars_restrict G0 ρ⟩
  rw [← hl]
  exact Formula.litLeaves_restrict_le ρ G0

end HazardFree

import HazardFree.WClosed

namespace HazardFree

open Formula

theorem Lhf_spec {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) :
    (∃ F : Formula ι, IsHF F g ∧ F.litLeaves = Lhf g) ∧
    ∀ F : Formula ι, IsHF F g → Lhf g ≤ F.litLeaves :=
  ⟨Lhf_attained (dnf_isHF g), fun _ hF => Lhf_le hF⟩

theorem lit0_const {ι : Type} (F : Formula ι) (h : F.litLeaves = 0) :
    ∀ y y', F.evalB y = F.evalB y' := by
  induction F with
  | var i => simp [Formula.litLeaves] at h
  | nvar i => simp [Formula.litLeaves] at h
  | const b => intro _ _; rfl
  | and L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    intro y y'
    simp only [Formula.evalB, ihL (by omega) y y', ihR (by omega) y y']
  | or L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    intro y y'
    simp only [Formula.evalB, ihL (by omega) y y', ihR (by omega) y y']

theorem lit1_dep {ι : Type} (i0 : ι) (F : Formula ι) (h : F.litLeaves ≤ 1) :
    ∃ i, ∀ y y', y i = y' i → F.evalB y = F.evalB y' := by
  induction F with
  | var j => exact ⟨j, fun y y' e => e⟩
  | nvar j => exact ⟨j, fun y y' e => by simp [Formula.evalB, e]⟩
  | const b => exact ⟨i0, fun _ _ _ => rfl⟩
  | and L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    by_cases hL : L.litLeaves = 0
    · obtain ⟨i, hi⟩ := ihR (by omega)
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const L hL y y', hi y y' e]⟩
    · obtain ⟨i, hi⟩ := ihL (by omega)
      have hR : R.litLeaves = 0 := by omega
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const R hR y y', hi y y' e]⟩
  | or L R ihL ihR =>
    simp only [Formula.litLeaves] at h
    by_cases hL : L.litLeaves = 0
    · obtain ⟨i, hi⟩ := ihR (by omega)
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const L hL y y', hi y y' e]⟩
    · obtain ⟨i, hi⟩ := ihL (by omega)
      have hR : R.litLeaves = 0 := by omega
      exact ⟨i, fun y y' e => by simp only [Formula.evalB, lit0_const R hR y y', hi y y' e]⟩

theorem one_le_Lhf {ι : Type} [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool}
    (hg : ¬ IsConstFn g) : 1 ≤ Lhf g := by
  by_contra h0
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  have hz : F.litLeaves = 0 := by omega
  apply hg
  refine ⟨g (fun _ => false), fun y => ?_⟩
  rw [← hF.computes y, ← hF.computes (fun _ => false)]
  exact lit0_const F hz y _

theorem two_le_Lhf {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) {g : (ι → Bool) → Bool}
    (hg : ∀ i, ∃ y y', y i = y' i ∧ g y ≠ g y') : 2 ≤ Lhf g := by
  by_contra h1
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  obtain ⟨i, hi⟩ := lit1_dep i0 F (by omega)
  obtain ⟨y, y', e, hne⟩ := hg i
  apply hne
  rw [← hF.computes y, ← hF.computes y']
  exact hi y y' e

end HazardFree

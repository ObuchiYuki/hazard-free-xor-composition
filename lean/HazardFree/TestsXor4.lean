import HazardFree.TestsW

namespace HazardFree.TestsW

open HazardFree

theorem sum_fin2 (g : (Fin 2 → Option Bool) → ℝ) :
    ∑ ρ : Fin 2 → Option Bool, g ρ = ∑ a : Option Bool, ∑ b : Option Bool, g ![a, b] := by
  rw [← (piFinTwoEquiv (fun _ => Option Bool)).symm.sum_comp, Fintype.sum_prod_type]
  rfl

def mu2 (ρ : Fin 2 → Option Bool) : ℝ := if ρ 0 = none ∧ ρ 1 = none then 0 else 1

def X2 (ρ : Fin 2 → Option Bool) : Prop :=
  ρ 0 ≠ none ∧ ρ 1 ≠ none ∧ xorFin 2 (comp ρ) = true

def Y2 (ρ : Fin 2 → Option Bool) : Prop :=
  ρ 0 ≠ none ∧ ρ 1 ≠ none ∧ xorFin 2 (comp ρ) = false

theorem massX2 : massOf mu2 X2 = 2 := by
  unfold massOf
  rw [sum_fin2]
  simp [Fintype.sum_option, mu2, X2, indR, comp, xorFin2_eq]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

theorem massY2 : massOf mu2 Y2 = 2 := by
  unfold massOf
  rw [sum_fin2]
  simp [Fintype.sum_option, mu2, Y2, indR, comp, xorFin2_eq]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

theorem edgeMass2 : edgeMass mu2 X2 Y2 = 4 := by
  unfold edgeMass
  rw [sum_fin2]
  simp [Fintype.sum_option, Fin.sum_univ_two, mu2, EdgeP, X2, Y2, upd, indR, comp, xorFin2_eq,
    Function.update_apply]
  norm_num

theorem mu2_nonneg (ρ : Fin 2 → Option Bool) : 0 ≤ mu2 ρ := by
  unfold mu2
  split_ifs <;> norm_num

theorem mu2_le_one (ρ : Fin 2 → Option Bool) : mu2 ρ ≤ 1 := by
  unfold mu2
  split_ifs <;> norm_num

theorem mu2_upd (ρ : Fin 2 → Option Bool) (j : Fin 2) (b : Bool) : mu2 (upd ρ j b) = 1 := by
  unfold mu2
  rw [ite_neg']
  rintro ⟨h0, h1⟩
  match j with
  | ⟨0, _⟩ => simp [upd] at h0
  | ⟨1, _⟩ => simp [upd] at h1

theorem Lhf_xor2_ge4 : 4 ≤ Lhf (xorFin 2) := by
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF (xorFin 2))
  have h := edge_claim (μ := mu2) mu2_nonneg (q := 1) (by norm_num) F
    (fun ρ j b _ _ => by rw [mu2_upd, one_mul]; exact mu2_le_one ρ) X2 Y2
    (fun ρ hx => by rw [hF.computes]; exact hx.2.2)
    (fun ρ hy => by rw [hF.computes]; exact hy.2.2)
  rw [edgeMass2, massX2, massY2, hFl] at h
  have : (4 : ℝ) ≤ Lhf (xorFin 2) := by nlinarith
  exact_mod_cast this

theorem Lhf_xor2 : Lhf (xorFin 2) = 4 := le_antisymm Lhf_xor2_le Lhf_xor2_ge4

end HazardFree.TestsW

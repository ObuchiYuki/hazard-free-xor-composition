import HazardFree.WMain
import HazardFree.XorFormula

namespace HazardFree

theorem compose_xor_has_hf {k m : Nat} (hm : 1 ≤ m) (f : (Fin k → Bool) → Bool) :
    ∃ F0 : Formula (Fin k × Fin m), IsHF F0 (compose f (xorFin m)) := by
  obtain ⟨G, hG, _⟩ := xorFin_formula m hm
  exact ⟨_, (isHF_compose (dnf_isHF f) hG).1⟩

theorem Lhf_le_compose_xor {k m : Nat} (hm : 1 ≤ m) (f : (Fin k → Bool) → Bool) :
    Lhf f ≤ Lhf (compose f (xorFin m)) := by
  obtain ⟨F0, hF0⟩ := compose_xor_has_hf hm f
  obtain ⟨F1, hF1, hF1l⟩ := Lhf_attained hF0
  obtain ⟨G, hG, hGl⟩ := hf_xor_lower hm hF1
  rw [← hF1l]
  exact Nat.le_trans (Lhf_le hG) hGl

theorem theoremW_explicit {k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (f : (Fin k → Bool) → Bool)
    (t : Nat) (ht : 2 ≤ t) :
    Lhf (compose f (xorFin m)) ≤ (3 ^ k * k) * (2 * m ^ 2) ∧
    Lhf f ≤ Lhf (compose f (xorFin m)) ∧
    (2 * Real.log (2 * k) ≤ m →
      (Lhf f : ℝ) * m ^ 2 ≤ 64 * (3 * t * Real.log (Lhf (compose f (xorFin m))) + 1) ^ 2 *
        Real.log (2 * k) ^ 2 *
        ((Lhf (compose f (xorFin m)) : ℝ) * 2 ^ (Nat.log t (Lhf (compose f (xorFin m)))))) := by
  refine ⟨Lhf_compose_xor_le hm f, Lhf_le_compose_xor hm f, fun hlog => ?_⟩
  obtain ⟨F0, hF0⟩ := compose_xor_has_hf hm f
  exact theoremW_main_logk hk hlog hF0 t ht

end HazardFree

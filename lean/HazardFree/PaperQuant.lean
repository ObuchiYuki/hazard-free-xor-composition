import HazardFree.PaperBridge
import HazardFree.SPrime

namespace HazardFree

variable {ι : Type}

theorem Formula.toRaw_constFree {F : Formula ι} (h : F.constFree) : F.toRaw.constFree := by
  induction F with
  | var i => trivial
  | nvar i => trivial
  | const b => exact h
  | and F G ihF ihG =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨ihF h1, ihG h2⟩
  | or F G ihF ihG =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨ihF h1, ihG h2⟩

theorem sizeFuA_eq_sizeFu [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool}
    (hnc : ¬ IsConstFn g) : sizeFuA g = sizeFu g := by
  obtain ⟨F, hF, hFl⟩ := Lhf_attained (dnf_isHF g)
  obtain ⟨G, hG, hGc, hGl⟩ := exists_constFree hF hnc
  have hmem : ∃ F : RawFormula ι, RawIsHF F g ∧ F.constFree ∧ F.leaves = G.toRaw.leaves :=
    ⟨G.toRaw, hG.toRaw, Formula.toRaw_constFree hGc, rfl⟩
  apply le_antisymm
  · have h1 : sizeFuA g ≤ G.toRaw.leaves := Nat.sInf_le hmem
    rw [Formula.leaves_toRaw] at h1
    rw [sizeFu_eq_Lhf hnc]
    omega
  · obtain ⟨F', hF', _, hF'l⟩ :=
      Nat.sInf_mem (s := {n | ∃ F : RawFormula ι, RawIsHF F g ∧ F.constFree ∧ F.leaves = n})
        ⟨_, hmem⟩
    have h2 : sizeFu g ≤ F'.leaves := Nat.sInf_le ⟨F', hF', rfl⟩
    unfold sizeFuA
    rw [← hF'l]
    exact h2

theorem sizeFuA_eq_Lhf [Fintype ι] [DecidableEq ι] {g : (ι → Bool) → Bool}
    (hnc : ¬ IsConstFn g) : sizeFuA g = Lhf g :=
  (sizeFuA_eq_sizeFu hnc).trans (sizeFu_eq_Lhf hnc)

theorem xorFin_nonconst {m : Nat} (hm : 1 ≤ m) : ¬ IsConstFn (xorFin m) := by
  rintro ⟨c, hc⟩
  have hx1 : ¬ IsConstFn (fun y : Fin 1 → Bool => y 0) := by
    rintro ⟨d, hd⟩
    have h1 : (true : Bool) = d := hd (fun _ => true)
    have h0 : (false : Bool) = d := hd (fun _ => false)
    exact absurd (h0.trans h1.symm) (by decide)
  exact compose_xor_nonconst hm hx1 ⟨c, fun Y => hc _⟩

theorem sizeFu_xorFin_le {m : Nat} (hm : 1 ≤ m) : sizeFu (xorFin m) ≤ 2 * m ^ 2 := by
  obtain ⟨G, hG, hGl⟩ := xorFin_formula m hm
  rw [sizeFu_eq_Lhf (xorFin_nonconst hm)]
  exact Nat.le_trans (Lhf_le hG) hGl

theorem theoremW_question : TheoremW_question := by
  obtain ⟨C, hC, h⟩ := theoremW_sizeFu
  refine ⟨C + 1, by linarith, fun k m hk hm f hf => ?_⟩
  have hW := h k m hk hm f hf
  set s : ℝ := Real.sqrt (k + Real.logb 2 (m + 1)) with hsdef
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.logb 2 (m + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hs1 : 1 ≤ s := by
    have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ k + Real.logb 2 (m + 1) by linarith)
    rw [Real.sqrt_one] at h1
    rw [hsdef]
    exact h1
  have hD : 0 < (2 : ℝ) ^ (C * s) := Real.rpow_pos_of_pos (by norm_num) _
  have hE : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
    simpa using this
  have hsplit : (2 : ℝ) ^ ((C + 1) * s) = (2 : ℝ) ^ (C * s) * (2 : ℝ) ^ s := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have ha : (0 : ℝ) ≤ sizeFu f := Nat.cast_nonneg _
  have hb : (sizeFu (xorFin m) : ℝ) ≤ 2 * m ^ 2 := by exact_mod_cast sizeFu_xorFin_le hm
  rw [hsplit]
  calc (sizeFu f : ℝ) * sizeFu (xorFin m) / ((2 : ℝ) ^ (C * s) * (2 : ℝ) ^ s)
      ≤ (sizeFu f : ℝ) * (2 * m ^ 2) / ((2 : ℝ) ^ (C * s) * 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb ha) (by positivity)
          (mul_le_mul_of_nonneg_left hE hD.le)
    _ = (sizeFu f : ℝ) * m ^ 2 / (2 : ℝ) ^ (C * s) := by
        rw [div_eq_div_iff (by positivity) hD.ne']
        ring
    _ ≤ _ := hW

theorem theoremW_questionA : TheoremW_questionA := by
  obtain ⟨C, hC, h⟩ := theoremW_question
  refine ⟨C, hC, fun k m hk hm f hf => ?_⟩
  rw [sizeFuA_eq_sizeFu hf, sizeFuA_eq_sizeFu (xorFin_nonconst hm),
    sizeFuA_eq_sizeFu (compose_xor_nonconst hm hf)]
  exact h k m hk hm f hf

theorem theoremS_sizeFu_of_hastad (hH : HastadShrinkage) : TheoremS_sizeFu := by
  obtain ⟨c, hc, h⟩ := theoremS_of_hastad hH
  refine ⟨c, hc, fun k m hk hm f hf => ?_⟩
  rw [sizeFu_eq_Lhf hf, sizeFu_eq_Lhf (compose_xor_nonconst hm hf)]
  exact h k m hk hm f hf

theorem theoremS_sizeFuA_of_hastad (hH : HastadShrinkage) : TheoremS_sizeFuA := by
  obtain ⟨c, hc, h⟩ := theoremS_of_hastad hH
  refine ⟨c, hc, fun k m hk hm f hf => ?_⟩
  rw [sizeFuA_eq_Lhf hf, sizeFuA_eq_Lhf (compose_xor_nonconst hm hf)]
  exact h k m hk hm f hf

theorem corSPrime_sizeFu_of_hastad (hH : HastadShrinkage) : CorSPrime_sizeFu := by
  obtain ⟨C, hC, h⟩ := corSPrime_of_hastad hH
  refine ⟨C, hC, fun ι _ _ g hnc p hp0 hp1 => ?_⟩
  simp only [sizeFu0_eq_Lhf]
  rw [sizeFu_eq_Lhf hnc]
  exact h ι g hnc p hp0 hp1

end HazardFree

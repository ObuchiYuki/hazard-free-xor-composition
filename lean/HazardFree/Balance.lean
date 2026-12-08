import HazardFree.Refine

namespace HazardFree

variable {ι : Type}

theorem K3.ctx_andL (c0 z c1 g : K3) :
    K3.and (K3.or c0 (K3.and z c1)) g = K3.or (K3.and c0 g) (K3.and z (K3.and c1 g)) := by
  cases c0 <;> cases z <;> cases c1 <;> cases g <;> rfl

theorem K3.ctx_andR (c0 z c1 g : K3) :
    K3.and g (K3.or c0 (K3.and z c1)) = K3.or (K3.and g c0) (K3.and z (K3.and g c1)) := by
  cases c0 <;> cases z <;> cases c1 <;> cases g <;> rfl

theorem K3.ctx_orL (c0 z c1 g : K3) :
    K3.or (K3.or c0 (K3.and z c1)) g = K3.or (K3.or c0 g) (K3.and z (K3.or c1 g)) := by
  cases c0 <;> cases z <;> cases c1 <;> cases g <;> rfl

theorem K3.ctx_orR (c0 z c1 g : K3) :
    K3.or g (K3.or c0 (K3.and z c1)) = K3.or (K3.or g c0) (K3.and z (K3.or g c1)) := by
  cases c0 <;> cases z <;> cases c1 <;> cases g <;> rfl

theorem K3.ctx_hole (z : K3) : z = K3.or K3.zero (K3.and z K3.one) := by
  cases z <;> rfl

theorem Ctx.eval_fill_decomp (C : Ctx ι) (A : Formula ι) (α : ι → K3) :
    (C.fill A).eval α =
      K3.or ((C.fill (Formula.const false)).eval α)
        (K3.and (A.eval α) ((C.fill (Formula.const true)).eval α)) := by
  induction C with
  | hole => exact K3.ctx_hole _
  | andL C G ih =>
    simp only [Ctx.fill, Formula.eval]
    rw [ih]
    exact K3.ctx_andL _ _ _ _
  | andR F C ih =>
    simp only [Ctx.fill, Formula.eval]
    rw [ih]
    exact K3.ctx_andR _ _ _ _
  | orL C G ih =>
    simp only [Ctx.fill, Formula.eval]
    rw [ih]
    exact K3.ctx_orL _ _ _ _
  | orR F C ih =>
    simp only [Ctx.fill, Formula.eval]
    rw [ih]
    exact K3.ctx_orR _ _ _ _

def Ctx.balanced (C : Ctx ι) (A : Formula ι) : Formula ι :=
  Formula.or (C.fill (Formula.const false)) (Formula.and A (C.fill (Formula.const true)))

theorem Ctx.eval_balanced (C : Ctx ι) (A : Formula ι) (α : ι → K3) :
    (C.balanced A).eval α = (C.fill A).eval α :=
  (C.eval_fill_decomp A α).symm

theorem isHF_balanced {C : Ctx ι} {A : Formula ι} {h : (ι → Bool) → Bool}
    (hF : IsHF (C.fill A) h) : IsHF (C.balanced A) h :=
  fun α => by rw [Ctx.eval_balanced, hF]

end HazardFree

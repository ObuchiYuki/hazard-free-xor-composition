import HazardFree.Formula

namespace HazardFree

variable {ι : Type}

theorem Refines.refl (A : Formula ι) : Refines A A := fun _ => K3.leI_refl _

theorem Refines.trans {A B C : Formula ι} (h₁ : Refines A B) (h₂ : Refines B C) :
    Refines A C := fun α => K3.leI_trans (h₁ α) (h₂ α)

theorem Formula.eval_mono (F : Formula ι) {α β : ι → K3} (hαβ : ∀ i, K3.leI (α i) (β i)) :
    K3.leI (F.eval α) (F.eval β) := by
  induction F with
  | var i => exact hαβ i
  | nvar i => exact K3.not_mono (hαβ i)
  | const b => exact K3.leI_refl _
  | and F G ihF ihG => exact K3.and_mono ihF ihG
  | or F G ihF ihG => exact K3.or_mono ihF ihG

theorem sound {F : Formula ι} {h : (ι → Bool) → Bool} (hF : Computes F h) (α : ι → K3) :
    K3.leI (F.eval α) (hfExt h α) := by
  rcases K3.eq_u_or_ofBool (F.eval α) with hu | ⟨b, hb⟩
  · rw [hu]
    exact K3.u_leI _
  · have hext : hfExt h α = K3.ofBool b := by
      rw [hfExt_eq_ofBool_iff]
      intro y hy
      have hm := F.eval_mono (β := embed y) hy
      rw [hb, F.eval_embed, K3.ofBool_leI_iff] at hm
      rw [← hF y]
      exact K3.ofBool_injective hm
    rw [hb, hext]
    exact K3.leI_refl _

theorem IsHF.computes {F : Formula ι} {h : (ι → Bool) → Bool} (hF : IsHF F h) : Computes F h := by
  intro y
  have := hF (embed y)
  rw [F.eval_embed, hfExt_embed] at this
  exact K3.ofBool_injective this

theorem isHF_iff (F : Formula ι) (h : (ι → Bool) → Bool) :
    IsHF F h ↔ Computes F h ∧ ∀ α b, hfExt h α = K3.ofBool b → F.eval α = K3.ofBool b := by
  constructor
  · intro hF
    exact ⟨hF.computes, fun α b hb => by rw [hF α, hb]⟩
  · rintro ⟨hc, hdet⟩ α
    rcases K3.eq_u_or_ofBool (hfExt h α) with hu | ⟨b, hb⟩
    · have := sound hc α
      rw [hu, K3.leI_u_iff] at this
      rw [this, hu]
    · rw [hdet α b hb, hb]

theorem isHF_of_refines {F G : Formula ι} {h : (ι → Bool) → Bool}
    (hF : IsHF F h) (hFG : Refines F G) : IsHF G h := by
  have hG : Computes G h := by
    intro y
    have := hFG (embed y)
    rw [F.eval_embed, G.eval_embed, hF.computes y, K3.ofBool_leI_iff] at this
    exact (K3.ofBool_injective this)
  intro α
  have h₁ := sound hG α
  rw [← hF α] at h₁ ⊢
  exact (K3.leI_antisymm (hFG α) h₁).symm

theorem refines_of_isHF {A B : Formula ι} {g : (ι → Bool) → Bool}
    (hA : Computes A g) (hB : IsHF B g) : Refines A B := by
  intro α
  rw [hB α]
  exact sound hA α

theorem isHF_var (i : ι) : IsHF (Formula.var i) (fun y => y i) :=
  fun α => (hfExt_proj i α).symm

theorem isHF_nvar (i : ι) : IsHF (Formula.nvar i) (fun y => !(y i)) := by
  intro α
  rw [hfExt_not (fun y => y i) α, hfExt_proj]
  rfl

theorem isHF_const (b : Bool) : IsHF (Formula.const b : Formula ι) (fun _ => b) :=
  fun α => (hfExt_const b α).symm

theorem refines_const {A : Formula ι} {b : Bool} (hA : ∀ y, A.evalB y = b) :
    Refines A (Formula.const b) :=
  refines_of_isHF hA (isHF_const b)

theorem refines_var {A : Formula ι} {i : ι} (hA : ∀ y, A.evalB y = y i) :
    Refines A (Formula.var i) :=
  refines_of_isHF hA (isHF_var i)

theorem refines_nvar {A : Formula ι} {i : ι} (hA : ∀ y, A.evalB y = !(y i)) :
    Refines A (Formula.nvar i) :=
  refines_of_isHF hA (isHF_nvar i)

inductive Repl : Formula ι → Formula ι → Prop
  | refl (F : Formula ι) : Repl F F
  | here {A B : Formula ι} : Refines A B → Repl A B
  | and {A A' B B' : Formula ι} : Repl A A' → Repl B B' → Repl (Formula.and A B) (Formula.and A' B')
  | or {A A' B B' : Formula ι} : Repl A A' → Repl B B' → Repl (Formula.or A B) (Formula.or A' B')

theorem Repl.refines {F G : Formula ι} (hR : Repl F G) : Refines F G := by
  induction hR with
  | refl F => exact Refines.refl F
  | here h => exact h
  | and _ _ ih₁ ih₂ => exact fun α => K3.and_mono (ih₁ α) (ih₂ α)
  | or _ _ ih₁ ih₂ => exact fun α => K3.or_mono (ih₁ α) (ih₂ α)

theorem Ctx.repl_fill (C : Ctx ι) {A B : Formula ι} (hAB : Refines A B) :
    Repl (C.fill A) (C.fill B) := by
  induction C with
  | hole => exact Repl.here hAB
  | andL C G ih => exact Repl.and ih (Repl.refl G)
  | andR F C ih => exact Repl.and (Repl.refl F) ih
  | orL C G ih => exact Repl.or ih (Repl.refl G)
  | orR F C ih => exact Repl.or (Repl.refl F) ih

theorem lemmaR {F G : Formula ι} {h : (ι → Bool) → Bool} (hF : IsHF F h) (hR : Repl F G) :
    IsHF G h ∧ ∀ α, G.eval α = F.eval α := by
  have hG := isHF_of_refines hF hR.refines
  exact ⟨hG, fun α => by rw [hG α, hF α]⟩

theorem lemmaR_ctx {C : Ctx ι} {A B : Formula ι} {h : (ι → Bool) → Bool}
    (hF : IsHF (C.fill A) h) (hAB : Refines A B) : IsHF (C.fill B) h :=
  (lemmaR hF (C.repl_fill hAB)).1

theorem lemmaR_const {C : Ctx ι} {A : Formula ι} {b : Bool} {h : (ι → Bool) → Bool}
    (hF : IsHF (C.fill A) h) (hA : ∀ y, A.evalB y = b) : IsHF (C.fill (Formula.const b)) h :=
  lemmaR_ctx hF (refines_const hA)

theorem lemmaR_var {C : Ctx ι} {A : Formula ι} {i : ι} {h : (ι → Bool) → Bool}
    (hF : IsHF (C.fill A) h) (hA : ∀ y, A.evalB y = y i) : IsHF (C.fill (Formula.var i)) h :=
  lemmaR_ctx hF (refines_var hA)

theorem lemmaR_nvar {C : Ctx ι} {A : Formula ι} {i : ι} {h : (ι → Bool) → Bool}
    (hF : IsHF (C.fill A) h) (hA : ∀ y, A.evalB y = !(y i)) : IsHF (C.fill (Formula.nvar i)) h :=
  lemmaR_ctx hF (refines_nvar hA)

end HazardFree

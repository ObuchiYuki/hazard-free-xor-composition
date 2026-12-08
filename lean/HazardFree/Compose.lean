import HazardFree.Refine
import Mathlib.Tactic.Choose

namespace HazardFree

variable {ι κ β : Type}

theorem K3.not_and (a b : K3) : K3.not (K3.and a b) = K3.or (K3.not a) (K3.not b) := by
  cases a <;> cases b <;> rfl

theorem K3.not_or (a b : K3) : K3.not (K3.or a b) = K3.and (K3.not a) (K3.not b) := by
  cases a <;> cases b <;> rfl

namespace Formula

def neg : Formula ι → Formula ι
  | var i => nvar i
  | nvar i => var i
  | const b => const (!b)
  | and F G => or (neg F) (neg G)
  | or F G => and (neg F) (neg G)

theorem eval_neg (F : Formula ι) (α : ι → K3) : F.neg.eval α = K3.not (F.eval α) := by
  induction F with
  | var i => rfl
  | nvar i => simp only [neg, eval, K3.not_not]
  | const b => simp only [neg, eval, K3.not_ofBool]
  | and F G ihF ihG => simp only [neg, eval, ihF, ihG, K3.not_and]
  | or F G ihF ihG => simp only [neg, eval, ihF, ihG, K3.not_or]

theorem litLeaves_neg (F : Formula ι) : F.neg.litLeaves = F.litLeaves := by
  induction F with
  | var i => rfl
  | nvar i => rfl
  | const b => rfl
  | and F G ihF ihG => simp only [neg, litLeaves, ihF, ihG]
  | or F G ihF ihG => simp only [neg, litLeaves, ihF, ihG]

def bind (σ : κ → Formula ι) : Formula κ → Formula ι
  | var i => σ i
  | nvar i => (σ i).neg
  | const b => const b
  | and F G => and (bind σ F) (bind σ G)
  | or F G => or (bind σ F) (bind σ G)

theorem eval_bind (σ : κ → Formula ι) (F : Formula κ) (α : ι → K3) :
    (F.bind σ).eval α = F.eval (fun i => (σ i).eval α) := by
  induction F with
  | var i => rfl
  | nvar i => simp only [bind, eval, eval_neg]
  | const b => rfl
  | and F G ihF ihG => simp only [bind, eval, ihF, ihG]
  | or F G ihF ihG => simp only [bind, eval, ihF, ihG]

theorem litLeaves_bind_le (σ : κ → Formula ι) (s : Nat) (hs : ∀ i, (σ i).litLeaves ≤ s)
    (F : Formula κ) : (F.bind σ).litLeaves ≤ F.litLeaves * s := by
  induction F with
  | var i => simpa [bind, litLeaves] using hs i
  | nvar i => simpa [bind, litLeaves, litLeaves_neg] using hs i
  | const b => simp [bind, litLeaves]
  | and F G ihF ihG =>
    simp only [bind, litLeaves, Nat.add_mul]
    exact Nat.add_le_add ihF ihG
  | or F G ihF ihG =>
    simp only [bind, litLeaves, Nat.add_mul]
    exact Nat.add_le_add ihF ihG

def rename (e : β → ι) : Formula β → Formula ι
  | var j => var (e j)
  | nvar j => nvar (e j)
  | const b => const b
  | and F G => and (rename e F) (rename e G)
  | or F G => or (rename e F) (rename e G)

theorem eval_rename (e : β → ι) (F : Formula β) (α : ι → K3) :
    (F.rename e).eval α = F.eval (α ∘ e) := by
  induction F with
  | var j => rfl
  | nvar j => rfl
  | const b => rfl
  | and F G ihF ihG => simp only [rename, eval, ihF, ihG]
  | or F G ihF ihG => simp only [rename, eval, ihF, ihG]

theorem litLeaves_rename (e : β → ι) (F : Formula β) : (F.rename e).litLeaves = F.litLeaves := by
  induction F with
  | var j => rfl
  | nvar j => rfl
  | const b => rfl
  | and F G ihF ihG => simp only [rename, litLeaves, ihF, ihG]
  | or F G ihF ihG => simp only [rename, litLeaves, ihF, ihG]

end Formula

def blk (X : κ × β → K3) (i : κ) : β → K3 := fun j => X (i, j)

theorem hfExt_le_of_res {h : (ι → Bool) → Bool} {α : ι → K3} {y : ι → Bool} (hy : Res α y) :
    K3.leI (hfExt h α) (K3.ofBool (h y)) := by
  rcases K3.eq_u_or_ofBool (hfExt h α) with hu | ⟨b, hb⟩
  · rw [hu]
    exact K3.u_leI _
  · have := (hfExt_eq_ofBool_iff h α b).1 hb y hy
    rw [hb, this]
    exact K3.leI_refl _

theorem hfExt_attains {h : (ι → Bool) → Bool} {α : ι → K3} {b : Bool}
    (hb : K3.leI (hfExt h α) (K3.ofBool b)) : ∃ y, Res α y ∧ h y = b := by
  by_contra hne
  have hall : ∀ y, Res α y → h y = !b := by
    intro y hy
    cases hhy : h y <;> cases b <;> simp_all
  have hext := (hfExt_eq_ofBool_iff h α (!b)).2 hall
  rw [hext] at hb
  cases b <;> exact absurd hb (by decide)

theorem hfExt_compose (f : (κ → Bool) → Bool) (g : (β → Bool) → Bool) (X : κ × β → K3) :
    hfExt (compose f g) X = hfExt f (fun i => hfExt g (blk X i)) := by
  apply hfExt_congr
  intro b
  constructor
  · intro hall z hz
    have hatt : ∀ i, ∃ y, Res (blk X i) y ∧ g y = z i := fun i => hfExt_attains (hz i)
    choose Ys hYres hYg using hatt
    have hres : Res X (fun p => Ys p.1 p.2) := fun p => hYres p.1 p.2
    have := hall _ hres
    have hz' : (fun i => g (blkB (fun p => Ys p.1 p.2) i)) = z := by
      funext i
      exact hYg i
    simp only [compose] at this
    rw [hz'] at this
    exact this
  · intro hall Y hY
    apply hall
    intro i
    exact hfExt_le_of_res (fun j => hY (i, j))

theorem isHF_compose {F : Formula κ} {G : Formula β} {f : (κ → Bool) → Bool}
    {g : (β → Bool) → Bool} (hF : IsHF F f) (hG : IsHF G g) :
    IsHF (F.bind (fun i => G.rename (fun j => (i, j)))) (compose f g) ∧
      (F.bind (fun i => G.rename (fun j => (i, j)))).litLeaves ≤ F.litLeaves * G.litLeaves := by
  constructor
  · intro X
    rw [Formula.eval_bind, hfExt_compose]
    have : (fun i => (G.rename (fun j => (i, j))).eval X) = fun i => hfExt g (blk X i) := by
      funext i
      rw [Formula.eval_rename, ← hG]
      rfl
    rw [this, hF]
  · exact Formula.litLeaves_bind_le _ _ (fun i => Nat.le_of_eq (Formula.litLeaves_rename _ _)) F

end HazardFree

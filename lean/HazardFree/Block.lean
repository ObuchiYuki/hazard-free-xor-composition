import HazardFree.Compose
import HazardFree.Simplify

namespace HazardFree

variable {κ β : Type}

def LitOnSubcube (g : (β → Bool) → Bool) (s : β) (d : β → Bool) (e : Bool) : Prop :=
  ∀ y, (∀ j, j ≠ s → y j = d j) → g y = xor (y s) e

def OneLiveLiteral (g : (β → Bool) → Bool) : Prop :=
  ∀ s d, ∃ e, LitOnSubcube g s d e

section

variable [DecidableEq β]

def subcubePt (s : β) (a : K3) (d : β → Bool) : β → K3 :=
  fun j => if j = s then a else K3.ofBool (d j)

theorem hfExt_subcube {g : (β → Bool) → Bool} {s : β} {d : β → Bool} {e : Bool}
    (hg : LitOnSubcube g s d e) (a : K3) :
    hfExt g (subcubePt s a d) = if e then K3.not a else a := by
  rcases K3.eq_u_or_ofBool a with ha | ⟨b, hb⟩
  · subst ha
    have hw : ∀ c, Res (subcubePt s K3.u d) (Function.update d s c) := by
      intro c j
      unfold subcubePt
      by_cases hj : j = s
      · rw [ite_pos' hj]
        exact K3.u_leI _
      · rw [ite_neg' hj, Function.update_of_ne hj]
        exact K3.leI_refl _
    have hval : ∀ c, g (Function.update d s c) = xor c e := by
      intro c
      have := hg (Function.update d s c) (fun j hj => Function.update_of_ne hj _ _)
      rw [this, Function.update_self]
    have := hfExt_eq_u_of (h := g) (Function.update d s e) (Function.update d s (!e)) (hw _) (hw _)
      (by rw [hval]; cases e <;> rfl) (by rw [hval]; cases e <;> rfl)
    rw [this]
    cases e <;> rfl
  · subst hb
    have hr : (if e then K3.not (K3.ofBool b) else K3.ofBool b) = K3.ofBool (xor b e) := by
      cases e <;> cases b <;> rfl
    rw [hr, hfExt_eq_ofBool_iff]
    intro y hy
    have hys : y s = b := by
      have := hy s
      unfold subcubePt at this
      rw [ite_pos' rfl, K3.ofBool_leI_iff] at this
      exact K3.ofBool_injective this
    have hoff : ∀ j, j ≠ s → y j = d j := by
      intro j hj
      have := hy j
      unfold subcubePt at this
      rw [ite_neg' hj, K3.ofBool_leI_iff] at this
      exact K3.ofBool_injective this
    rw [hg y hoff, hys]

end

section

variable [DecidableEq β]

def selSigma (sel : κ → β) (e : κ → Bool) (p : κ × β) : Formula κ :=
  if p.2 = sel p.1 then (if e p.1 then Formula.nvar p.1 else Formula.var p.1)
  else Formula.const false

def offBits (ρ : κ × β → Option Bool) (i : κ) : β → Bool :=
  fun j => fillB ρ (fun _ => false) (i, j)

theorem litLeaves_selSigma_le (sel : κ → β) (e : κ → Bool) (p : κ × β) :
    (selSigma sel e p).litLeaves ≤ 1 := by
  unfold selSigma
  split
  · split <;> exact Nat.le_refl _
  · exact Nat.zero_le _

theorem blk_fill_selSigma (ρ : κ × β → Option Bool) (sel : κ → β)
    (hsel : ∀ i, ρ (i, sel i) = none) (e : κ → Bool) (α : κ → K3) (i : κ) :
    blk (fillK ρ (fun p => (selSigma sel e p).eval α)) i =
      subcubePt (sel i) (if e i then K3.not (α i) else α i) (offBits ρ i) := by
  funext j
  unfold blk fillK subcubePt offBits fillB
  by_cases hj : j = sel i
  · subst hj
    rw [hsel i, ite_pos' rfl]
    simp only [selSigma]
    cases e i <;> rfl
  · rw [ite_neg' hj]
    cases hρ : ρ (i, j) with
    | some b => rfl
    | none =>
      simp only [selSigma, ite_neg' hj]
      rfl

theorem block_extract [DecidableEq κ] {F : Formula (κ × β)} {f : (κ → Bool) → Bool} {g : (β → Bool) → Bool}
    (hF : IsHF F (compose f g)) (hOne : OneLiveLiteral g) (ρ : κ × β → Option Bool)
    (sel : κ → β) (hsel : ∀ i, ρ (i, sel i) = none) :
    ∃ G : Formula κ, IsHF G f ∧ G.litLeaves ≤ (hastadRestrict F ρ).litLeaves := by
  have he : ∀ i, ∃ e, LitOnSubcube g (sel i) (offBits ρ i) e :=
    fun i => hOne (sel i) (offBits ρ i)
  choose e he using he
  refine ⟨(hastadRestrict F ρ).bind (selSigma sel e), ?_, ?_⟩
  · intro α
    have hR := (hastadRestrict_isHF hF ρ).1
    rw [Formula.eval_bind, hR, hfExt_restrict, hfExt_compose]
    congr 1
    funext i
    rw [blk_fill_selSigma ρ sel hsel e α i, hfExt_subcube (he i)]
    cases e i
    · rfl
    · exact K3.not_not _
  · have := Formula.litLeaves_bind_le (selSigma sel e) 1 (litLeaves_selSigma_le sel e)
      (hastadRestrict F ρ)
    rwa [Nat.mul_one] at this

theorem block_extract_unrestricted [DecidableEq κ] {F : Formula (κ × β)} {f : (κ → Bool) → Bool}
    {g : (β → Bool) → Bool} (hF : IsHF F (compose f g)) (hOne : OneLiveLiteral g)
    (sel : κ → β) : ∃ G : Formula κ, IsHF G f ∧ G.litLeaves ≤ F.litLeaves := by
  obtain ⟨G, hG, hle⟩ := block_extract hF hOne (fun _ => none) sel (fun _ => rfl)
  exact ⟨G, hG, Nat.le_trans hle (hastadRestrict_isHF hF _).2⟩

end

end HazardFree

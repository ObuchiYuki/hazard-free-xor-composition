import HazardFree.Hastad

namespace HazardFree

variable {ι : Type} [DecidableEq ι]

open Formula

def orLitL (A B : Formula ι) : Formula ι :=
  match B with
  | const false => A
  | const true => const true
  | B => or A B

def orLitR (A B : Formula ι) : Formula ι :=
  match A with
  | const false => B
  | const true => const true
  | A => or A B

def andLitL (A B : Formula ι) : Formula ι :=
  match B with
  | const true => A
  | const false => const false
  | B => and A B

def andLitR (A B : Formula ι) : Formula ι :=
  match A with
  | const true => B
  | const false => const false
  | A => and A B

def hor (rec : Formula ι → Formula ι) (A B : Formula ι) : Formula ι :=
  match A, B with
  | const false, B => B
  | const true, _ => const true
  | A, const false => A
  | _, const true => const true
  | var i, B => orLitL (var i) (rec (B.setVar i false))
  | nvar i, B => orLitL (nvar i) (rec (B.setVar i true))
  | A, var i => orLitR (rec (A.setVar i false)) (var i)
  | A, nvar i => orLitR (rec (A.setVar i true)) (nvar i)
  | A, B => or A B

def hand (rec : Formula ι → Formula ι) (A B : Formula ι) : Formula ι :=
  match A, B with
  | const true, B => B
  | const false, _ => const false
  | A, const true => A
  | _, const false => const false
  | var i, B => andLitL (var i) (rec (B.setVar i true))
  | nvar i, B => andLitL (nvar i) (rec (B.setVar i false))
  | A, var i => andLitR (rec (A.setVar i true)) (var i)
  | A, nvar i => andLitR (rec (A.setVar i false)) (nvar i)
  | A, B => and A B

def hsimp : Nat → Formula ι → Formula ι
  | 0, F => F
  | _ + 1, var i => var i
  | _ + 1, nvar i => nvar i
  | _ + 1, const b => const b
  | n + 1, Formula.or F G => hor (hsimp n) (hsimp n F) (hsimp n G)
  | n + 1, Formula.and F G => hand (hsimp n) (hsimp n F) (hsimp n G)

theorem red_single {F G : Formula ι} (h : Step F G) : Reduces F G :=
  Relation.ReflTransGen.single h

theorem red_refl (F : Formula ι) : Reduces F F := Relation.ReflTransGen.refl

theorem red_trans {F G H : Formula ι} (h₁ : Reduces F G) (h₂ : Reduces G H) : Reduces F H :=
  Relation.ReflTransGen.trans h₁ h₂

theorem red_orL {A A' : Formula ι} (B : Formula ι) (h : Reduces A A') :
    Reduces (or A B) (or A' B) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (Step.orL B hs)

theorem red_orR (A : Formula ι) {B B' : Formula ι} (h : Reduces B B') :
    Reduces (or A B) (or A B') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (Step.orR A hs)

theorem red_andL {A A' : Formula ι} (B : Formula ι) (h : Reduces A A') :
    Reduces (and A B) (and A' B) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (Step.andL B hs)

theorem red_andR (A : Formula ι) {B B' : Formula ι} (h : Reduces B B') :
    Reduces (and A B) (and A B') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (Step.andR A hs)

theorem orLitL_reduces (A B : Formula ι) : Reduces (or A B) (orLitL A B) := by
  unfold orLitL
  split
  · exact red_single (Step.or_zero_r _)
  · exact red_single (Step.or_one_r _)
  · exact red_refl _

theorem orLitR_reduces (A B : Formula ι) : Reduces (or A B) (orLitR A B) := by
  unfold orLitR
  split
  · exact red_single (Step.or_zero_l _)
  · exact red_single (Step.or_one_l _)
  · exact red_refl _

theorem andLitL_reduces (A B : Formula ι) : Reduces (and A B) (andLitL A B) := by
  unfold andLitL
  split
  · exact red_single (Step.and_one_r _)
  · exact red_single (Step.and_zero_r _)
  · exact red_refl _

theorem andLitR_reduces (A B : Formula ι) : Reduces (and A B) (andLitR A B) := by
  unfold andLitR
  split
  · exact red_single (Step.and_one_l _)
  · exact red_single (Step.and_zero_l _)
  · exact red_refl _

theorem hor_reduces (rec : Formula ι → Formula ι) (hrec : ∀ X, Reduces X (rec X))
    (A B : Formula ι) : Reduces (or A B) (hor rec A B) := by
  unfold hor
  split
  · exact red_single (Step.or_zero_l _)
  · exact red_single (Step.or_one_l _)
  · exact red_single (Step.or_zero_r _)
  · exact red_single (Step.or_one_r _)
  · exact red_trans (red_single (Step.or_var_l _ _))
      (red_trans (red_orR _ (hrec _)) (orLitL_reduces _ _))
  · exact red_trans (red_single (Step.or_nvar_l _ _))
      (red_trans (red_orR _ (hrec _)) (orLitL_reduces _ _))
  · exact red_trans (red_single (Step.or_var_r _ _))
      (red_trans (red_orL _ (hrec _)) (orLitR_reduces _ _))
  · exact red_trans (red_single (Step.or_nvar_r _ _))
      (red_trans (red_orL _ (hrec _)) (orLitR_reduces _ _))
  · exact red_refl _

theorem hand_reduces (rec : Formula ι → Formula ι) (hrec : ∀ X, Reduces X (rec X))
    (A B : Formula ι) : Reduces (and A B) (hand rec A B) := by
  unfold hand
  split
  · exact red_single (Step.and_one_l _)
  · exact red_single (Step.and_zero_l _)
  · exact red_single (Step.and_one_r _)
  · exact red_single (Step.and_zero_r _)
  · exact red_trans (red_single (Step.and_var_l _ _))
      (red_trans (red_andR _ (hrec _)) (andLitL_reduces _ _))
  · exact red_trans (red_single (Step.and_nvar_l _ _))
      (red_trans (red_andR _ (hrec _)) (andLitL_reduces _ _))
  · exact red_trans (red_single (Step.and_var_r _ _))
      (red_trans (red_andL _ (hrec _)) (andLitR_reduces _ _))
  · exact red_trans (red_single (Step.and_nvar_r _ _))
      (red_trans (red_andL _ (hrec _)) (andLitR_reduces _ _))
  · exact red_refl _

theorem hsimp_reduces (n : Nat) (F : Formula ι) : Reduces F (hsimp n F) := by
  induction n generalizing F with
  | zero => exact red_refl _
  | succ n ih =>
    cases F with
    | var i => exact red_refl _
    | nvar i => exact red_refl _
    | const b => exact red_refl _
    | or F G =>
      simp only [hsimp]
      exact red_trans (red_trans (red_orL _ (ih F)) (red_orR _ (ih G))) (hor_reduces _ ih _ _)
    | and F G =>
      simp only [hsimp]
      exact red_trans (red_trans (red_andL _ (ih F)) (red_andR _ (ih G))) (hand_reduces _ ih _ _)

def hastadRestrict (F : Formula ι) (ρ : ι → Option Bool) : Formula ι :=
  hsimp (F.leaves + 1) (F.restrict ρ)

theorem hastadRestrict_isHF {F : Formula ι} {h : (ι → Bool) → Bool} (hF : IsHF F h)
    (ρ : ι → Option Bool) :
    IsHF (hastadRestrict F ρ) (restrictFn h ρ) ∧ (hastadRestrict F ρ).litLeaves ≤ F.litLeaves := by
  have := hastad_restrict_isHF hF ρ (hsimp_reduces (F.leaves + 1) (F.restrict ρ))
  exact ⟨this.1, this.2.2⟩

end HazardFree

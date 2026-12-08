# Where the Lean formalization differs from the written proof

The written proof is [PROOF.md](PROOF.md) (and the same text in `paper/`). The Lean development is in [lean/HazardFree/](lean/HazardFree/). Definitions and main statements are in `Statement.lean`; the main theorems are restated with `sorry` in `Challenge.lean`; `Axioms.lean` checks that the proved theorems have exactly those types and prints their axioms.

Items in the order of the paper.

1. **Formulas and size.** Lean formulas (`Formula`) are binary trees with negations at the leaves; constant leaves are allowed, and `Formula.litLeaves` counts literal leaves only (as `L(F)` in Section 2.2). `Lhf g` is defined as the infimum over the natural numbers of `litLeaves` over formulas `F` with `IsHF F g`, where `IsHF F g` means that `F` computes the hazard-free extension `hfExt g` at every point of `T^n` (Definition 2.2). For a constant function the infimum is `0`, realised by a constant leaf (the convention of Section 2.3).

2. **The syntax of London Arazi and Shpilka.** The paper states Theorems S and W for formulas with negations at the leaves and notes (Section 2.2, Fact 2.3) that this changes nothing. Lean has a second syntax `RawFormula` with internal negation gates and two quantities on it: `sizeFu` (all leaves counted, constant leaves allowed) and `sizeFuA` (leaves are input variables only, as in the definition of size in [LS25]). Their agreement with `Lhf` for non-constant functions is proved (`sizeFu_eq_Lhf`, `sizeFuA_eq_sizeFu`, `sizeFuA_eq_Lhf`). For `RawFormula`, "hazard-free" is taken as "computes the hazard-free extension" (`RawIsHF`); the equivalence with "has no hazard" is a Lean theorem only for formulas with negations at the leaves (`isHF_iff`).

3. **Restrictions.** The paper regards `h|ρ` as a function of the live variables. Lean's `restrictFn h ρ` is a function of all variables that ignores the fixed ones. `Lhf_restrictFn_eq_restrictSubFn` proves that this gives the same `L_hf` as the function on the subtype of live variables (`restrictSubFn`).

4. **Expectations.** The expectation over `ρ ∼ R_p` is the finite weighted sum `Ex p X = Σ_ρ wt p ρ · X ρ`, with `wt p ρ` the product of `p` over live variables and `(1 − p)/2` over fixed ones. No probability library is used.

5. **Proposition 4.2 and Håstad's procedure.** The paper's Proposition 4.2 is about any finite sequence of applications of rules 1–6. In Lean, `Step` is one application of a rule at any position (including the general one-variable rules `ℓ ∨ H ↦ ℓ ∨ H|_{ℓ←0}` and `ℓ ∧ H ↦ ℓ ∧ H|_{ℓ←1}`, with `H` arbitrary), and `Reduces` is its reflexive-transitive closure. A bottom-up implementation of the procedure, `hsimp`, is shown to be such a sequence (`hsimp_reduces`).

6. **Lemma R.** Lean proves Lemma R for formulas with negations at the leaves (`lemmaR` for simultaneous replacement, `lemmaR_ctx` for a one-hole context). The circuit version mentioned in the paper is not formalized.

7. **Fact 2.9(b).** Lean constructs a hazard-free formula for `XOR_m` with at most `2m²` literal leaves (`xorFin_formula`), a stronger bound than the `4m²` used in the paper. The formal statement in the form of the question uses this upper bound only. Khrapchenko's lower bound (Fact 2.9(c)) is not formalized and not used.

8. **Lemmas 6.1 and 6.2.** The paper states Lemma 6.1 for any `q`-fixing distribution. Lean states and proves both lemmas for `R_p` only (`SurvivalBound`, `BirthBound`, proved as `survivalBound`, `birthBound`), which is the only case used for Corollary W′. The proof of Lemma 6.1 goes through an edge-counting statement (`edge_claim`) for weights satisfying a `q`-fixing condition on the variables that occur in the formula.

9. **Lemma 6.3 and Corollary W′.** The charging of Lemma 6.3 is organised in Lean through an explicit replacement map `repl` and a charge function (`repl_charge`), and Corollary W′ is derived from Lemmas 6.1 and 6.2 in `corWPrime_of`. The formal `CorWPrime` does not require `h` to be non-constant and allows constant leaves in the given formula, so it is slightly more general than the paper's Corollary W′; the bound `(q/2)√s + (q²/8)·d(d+2)·s` is the same.

10. **Lemma 6.6 (balancing).** Lean's balancing lemma `balance` is parametrised by an integer `t ≥ 2` instead of `ε`: it gives a formula with the same three-valued function, at most `n · 2^{⌊log_t n⌋}` literal leaves and depth at most `3 t ln n`. In the proof of Theorem W, Lean takes `t = 2^{⌈√(k + log₂(m+1))⌉}` in place of the paper's choice `ε = 1/√(log₂ s)`.

11. **Theorem W.** The formal statement `TheoremW` is the paper's Theorem W (existence of an absolute constant `C`). The witness in the Lean proof is `C = 40`; the written proof gives `C = 31`. The difference comes from the parametrization in item 10, the choice of the restriction parameter, and the form of Lemmas 6.1–6.3 in Lean. The statement in the form of the question (`TheoremW_question`, `TheoremW_questionA`, with `sizeFu(XOR_m)` resp. `sizeFuA(XOR_m)` in place of `m²`) is proved with the constant `C + 1`.

12. **Theorem S and Corollary S′.** These are proved only as implications from the hypothesis `HastadShrinkage` (`theoremS_of_hastad`, `corSPrime_of_hastad` and the variants in the quantities of [LS25]). `HastadShrinkage` is a definition (a `Prop`), not an axiom. It states: there is `C_H > 0` such that for every finite set of variables and every constant-free formula `F` with at least one literal leaf there are formulas `G(ρ)` with `Reduces (F.restrict ρ) (G ρ)` for every `ρ`, and `Ex p (litLeaves ∘ G) ≤ C_H · [p² (1 + (log₂ min(1/p, L(F)))^{3/2}) L(F) + p√L(F)]` for all `0 < p < 1`. The paper's Theorem H is a statement about the specific formula produced by Håstad's procedure; the hypothesis only asks for some formula reachable by the rules, so it follows from Theorem H under the reading that Håstad's procedure is a sequence of rule applications (item 5). This reading is made outside Lean. The case `p = 1` of Corollary S′ is handled directly (`Ex_one`). The Lean proof of Theorem S uses `C_H' = max(C_H, 1)` and the constant `c = min(1, 1/(32 (ln 2)² C_H'²))`, as in the paper.

13. **Tests.** `TestsS.lean` checks the body of `HastadShrinkage` on one instance (a one-variable formula, `C_H = 1`). This does not show that the hypothesis is satisfiable. Other `Tests*.lean` and `Check*.lean` files contain small examples and consistency checks (for instance the counterexamples of Remark 3.2); they are not part of the main statements.

14. **Layout.** All definitions used in the main statements were collected, unchanged in text, namespace and variable context, into `Statement.lean`, so that it imports Mathlib only. The proof modules import it.

The Lean side adds no claim beyond the paper.

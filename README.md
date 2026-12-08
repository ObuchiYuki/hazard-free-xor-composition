# Shrinkage of Hazard-Free De Morgan Formulas, and Composition with Parity

**For every non-constant f : {0,1}^k → {0,1} and every m ≥ 1, the hazard-free formula size satisfies L_hf(f ◇ XOR_m) ≥ L_hf(f) · m² / 2^{C√(k + log₂(m+1))} for an absolute constant C (no external theorem; machine-checked in Lean), and, assuming Håstad's shrinkage theorem (1998, Theorem 7.1), L_hf(f ◇ XOR_m) ≥ c · m² · L_hf(f) / [(log₂ 2k)² (log₂ 2m)^{3/2}].**

[![verify](https://github.com/ObuchiYuki/hazard-free-xor-composition/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/hazard-free-xor-composition/actions/workflows/verify.yml)
[![lean](https://github.com/ObuchiYuki/hazard-free-xor-composition/actions/workflows/lean.yml/badge.svg)](https://github.com/ObuchiYuki/hazard-free-xor-composition/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24968881.svg)](https://doi.org/10.5281/zenodo.24968881)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24968881](https://doi.org/10.5281/zenodo.24968881) (all versions)  
**Status:** research note (not peer-reviewed). Theorem W and Corollary W′ are machine-checked in Lean 4 without any external theorem. Theorem S and Corollary S′ rely on Håstad's Theorem 7.1 (1998), which is not re-proved here; in Lean they are proved only as implications from a formal hypothesis stating that theorem. No human expert has reviewed the proofs.

## Setting

- **Kleene's logic.** T = {0, u, 1}, where u is an unknown bit. Gates are evaluated in Kleene's strong three-valued logic (∧ = min, ∨ = max in the order 0 < u < 1, ¬u = u).
- **Hazard-free formulas.** A De Morgan formula F for h : {0,1}^n → {0,1} is hazard-free if, on every input α ∈ T^n, it outputs b ∈ {0,1} whenever h takes the value b on all Boolean completions of α (Ikenmeyer, Komarath, Lenzen, Lysikov, Mokhov, Sreenivasaiah). L_hf(h) is the least number of leaves of a hazard-free De Morgan formula for h. For non-constant h this is the quantity size_F^u(h) of London Arazi and Shpilka. For constant functions we set L_hf = 0.
- **Block composition.** (f ◇ g)(X) = f(g(X_1), …, g(X_k)) on disjoint blocks X_1, …, X_k.
- **Random restrictions.** R_p leaves each variable unfixed with probability p and fixes it to 0 or 1 with probability (1 − p)/2 each.

## Results

| | Statement | How it is checked |
| :--- | :--- | :--- |
| **Lemma R** | If F computes the hazard-free extension of h, replacing subformulas by formulas that are pointwise at least as defined (in the information order) does not change the three-valued function at the root. Håstad's six simplification rules, including the one-variable rules in their general form and under recursive application, are such replacements; so Håstad's simplified formula of a restricted hazard-free formula is hazard-free for the restricted function. | Lean (formulas with negations at the leaves) |
| **Corollary W′** | If h has a hazard-free formula with s ≥ 1 literal leaves and depth d, then for p ∈ (0,1), q = 2p/(1−p): E_{ρ∼R_p}[L_hf(h\|ρ)] ≤ (q/2)√s + (q²/8)·d(d+2)·s. | Lean, unconditional |
| **Theorem W** | L_hf(f ◇ XOR_m) ≥ L_hf(f) · m² / 2^{C√(k + log₂(m+1))}, for an absolute constant C > 0. | Lean, unconditional (witness C = 40; the written proof gives C = 31) |
| **Corollary S′** | For non-constant h with L = L_hf(h), p ∈ (0,1]: E_{ρ∼R_p}[L_hf(h\|ρ)] ≤ C[p²(1 + (log₂ min(1/p, L))^{3/2}) L + p√L]. | Relies on Håstad 1998, Theorem 7.1. Lean: only as an implication from a hypothesis stating that theorem |
| **Theorem S** | L_hf(f ◇ XOR_m) ≥ c · m² · L_hf(f) / [(log₂ 2k)² (log₂ 2m)^{3/2}], for an absolute constant c > 0. | Relies on Håstad 1998, Theorem 7.1. Lean: only as an implication from a hypothesis stating that theorem |

Theorem W is an asymptotic statement. With the constants obtained (31 on paper, 40 in Lean) it beats the elementary bound max(L_hf(f), m²) only for very large parameters, roughly m > 2^{241} and k > 670 for C = 31 (Remark 6.8 of [PROOF.md](PROOF.md)). Theorem S, whose loss is polylogarithmic, does not have this limitation, but it relies on Håstad's theorem.

### Relation to a question of London Arazi and Shpilka

In the open problems section of *On the complexity of hazard-free formulas* (arXiv:2411.09026; ICALP 2025; ACM Transactions on Computation Theory 18(2), Article 17, 2026), London Arazi and Shpilka recall the parity composition theorem of Dinur and Meir,

size_F(f ◇ XOR_m) ≥ size_F(f) · size_F(XOR_m) / 2^{Õ(√(k + log m))},

and write that they "wonder if" size_F can be replaced by the hazard-free size size_F^u in it. This is a question in the open problems section, not a numbered conjecture.

Theorems S and W give an affirmative answer to this inequality question, in the form "size_F replaced by size_F^u in all three places":
- Theorem S (assuming Håstad 1998, Theorem 7.1) gives it with a polylogarithmic loss, which is smaller than the loss 2^{Õ(√(k + log m))} in the question;
- Theorem W gives it with loss 2^{O(√(k + log m))} and no external theorem. In Lean, this inequality is stated and proved with size_F^u exactly as defined by London Arazi and Shpilka (leaves are input variables, internal negations allowed): `theoremW_questionA`.

What this does **not** do:
- It does not adapt the Karchmer–Wigderson argument of Dinur and Meir to the hazard-free setting, and says nothing about whether that is possible. (The journal version of their paper also asks whether the shrinkage method extends to hazard-free formulas; Corollaries S′ and W′ are relevant to that remark, but we claim nothing beyond what they state.)
- It concerns only the inner function XOR_m and only formula size. Nothing follows for the hazard-free KRW conjectures of London Arazi and Shpilka for other inner functions, for depth, or for circuits (DAGs).
- In our literature search we did not find a published statement answering this question; we make no priority claim.

## The idea

1. **Refinement principle (Lemma R).** Every Kleene formula is monotone in the information order (u below 0 and 1). If F already computes the hazard-free extension h̃, which is maximal among monotone extensions, then any replacement that moves a subformula up in the information order leaves the root unchanged. This principle is classical in logic synthesis (for a different model of hazards); the note states it in Kleene's model with a short proof.
2. **Håstad's rules are refinements.** Four of Håstad's six simplification rules are identities of the three-valued logic. The two one-variable rules ℓ ∨ H ↦ ℓ ∨ H|_{ℓ←0} and ℓ ∧ H ↦ ℓ ∧ H|_{ℓ←1} are not, but they move up in the information order. Hence Håstad's syntactic simplification of a hazard-free formula after a restriction is again hazard-free, and his shrinkage bound applies to L_hf (Corollary S′).
3. **Composition with parity.** Restrict with p ≈ ln(2k)/m so that every block keeps a live variable with probability ≥ 1/2. Such a restriction leaves a copy of f (up to negated inputs), so L_hf does not drop below L_hf(f), while shrinkage makes the expected size small. Comparing gives Theorem S.
4. **Without Håstad's theorem.** A self-contained depth-dependent shrinkage bound (Corollary W′) via the collapse-to-a-literal method of Filmus, Meir and Tal, plus a Brent–Spira/Bonet–Buss balancing that uses only identities of the three-valued logic, gives Theorem W.

[PROOF.md](PROOF.md) has the full text; `paper/` has the same text in LaTeX.

## Lean formalization

[lean/](lean/) has about 6,400 lines in 41 files (Lean 4, Mathlib). There is no `sorry`, `admit`, `native_decide` or added axiom outside `Challenge.lean`. The 15 main theorems depend only on `propext`, `Classical.choice` and `Quot.sound` ([lean/axioms.txt](lean/axioms.txt), [lean/build-full.log](lean/build-full.log)).

| Paper | Lean file | Declaration |
| :--- | :--- | :--- |
| Lemma R (Section 3) | `Refine.lean` | `HazardFree.lemmaR`, `HazardFree.lemmaR_ctx` |
| Proposition 4.1, 4.2 | `Hastad.lean` | `HazardFree.Step.refines`, `HazardFree.Reduces.refines` |
| Corollary 4.3 | `Hastad.lean` | `HazardFree.hastad_restrict_isHF` |
| Fact 2.8 | `Compose.lean` | `HazardFree.hfExt_compose`, `HazardFree.isHF_compose` |
| Fact 2.10 | `HFExist.lean` | `HazardFree.dnf_isHF`, `HazardFree.Lhf_le_dnf` |
| Lemma 6.1, 6.2 (for R_p) | `Birth.lean`, `BirthBound.lean` | `HazardFree.survivalBound`, `HazardFree.birthBound` |
| Lemma 6.6 | `BalanceDepth.lean` | `HazardFree.balance` |
| Corollary W′ | `BirthBound.lean` | `HazardFree.corWPrime : CorWPrime` |
| Theorem W | `WClosed.lean` | `HazardFree.theoremW : TheoremW` |
| Theorem W, Corollary W′ with internal negations | `PaperBridge.lean` | `HazardFree.theoremW_sizeFu`, `HazardFree.corWPrime_raw` |
| The inequality in the form of the question | `PaperQuant.lean` | `HazardFree.theoremW_question`, `HazardFree.theoremW_questionA` |
| Quantity exactly as in London Arazi–Shpilka | `PaperQuant.lean` | `HazardFree.sizeFuA_eq_Lhf` |
| Restricted function on live variables | `RestrictSub.lean` | `HazardFree.Lhf_restrictFn_eq_restrictSubFn` |
| Theorem S (conditional) | `TheoremS.lean` | `HazardFree.theoremS_of_hastad : HastadShrinkage → TheoremS` |
| Corollary S′ (conditional) | `SPrime.lean` | `HazardFree.corSPrime_of_hastad : HastadShrinkage → CorSPrime` |
| Theorem S, Corollary S′ in the quantities of London Arazi–Shpilka (conditional) | `PaperQuant.lean` | `theoremS_sizeFu_of_hastad`, `theoremS_sizeFuA_of_hastad`, `corSPrime_sizeFu_of_hastad` |

**Theorem S and Corollary S′ are not proved unconditionally.** `HastadShrinkage` (in `Statement.lean`) is a hypothesis, a `Prop`, not an axiom. It states a constant C_H such that every constant-free formula F admits, for each restriction ρ, a formula reachable from F|ρ by the formalized simplification rules whose expected number of leaves is at most C_H[p²(1 + (log₂ min(1/p, L))^{3/2})L + p√L]. That it follows from Håstad's Theorem 7.1 rests on a reading made outside Lean: Håstad's simplification procedure is a sequence of applications of these rules. The hypothesis was tested on a single instance only; this does not show that it is satisfiable.

**Formalized:** Lemma R and Håstad's rules for formulas with negations at the leaves; the composition facts; Corollary W′ and Theorem W unconditionally (also for the syntax with internal negations, and in the exact form of the question); Theorem S and Corollary S′ conditionally. **Paper only:** Håstad's Theorem 7.1 itself; Khrapchenko's lower bound (used only for comparison); the circuit (DAG) version of Lemma R; the sanity checks of Section 7 and the remarks.

**Trust base.** The machine checks the proofs, not that `Statement.lean` says what the paper says. `Statement.lean` imports Mathlib only and contains every definition used in the main statements (Kleene logic `K3`, `Formula`, `hfExt`, `IsHF`, `Lhf`, `restrict`, `Step`/`Reduces`, `compose`, `xorFin`, `Ex`, `RawFormula`, `sizeFuA`, and the statements `TheoremW`, `CorWPrime`, `TheoremS`, `CorSPrime`, `HastadShrinkage`, `TheoremW_questionA`, …), so that a reader can check them against the paper. `Challenge.lean` restates the 15 main theorems with `sorry` on top of `Statement.lean` alone; `Axioms.lean` checks (`example : <type> := <theorem>`) that the proved theorems have exactly these types. `comparator.json` lists the theorems and permitted axioms for a Comparator run; that run is not part of CI. [DEVIATIONS.md](DEVIATIONS.md) lists where the Lean route differs from the written proof.

```sh
cd lean && lake exe cache get && lake build && lake env lean HazardFree/Axioms.lean
```

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+) and exact arithmetic. It checks small cases, not the theorems:
- Kleene-logic identities and information-order monotonicity; the examples of Remark 3.2 and Proposition 4.1(c);
- all constant-free formulas on 3 variables with up to 3 leaves (`--deep`: up to 4 leaves, 53,646 formulas) under all 27 restrictions: the simplified formula refines the restricted one, and for hazard-free formulas it is hazard-free for the restricted function (Corollary 4.3);
- Corollary W′ with exact expectations for several p, and Lemmas 6.1 and 6.2 with exact probabilities;
- Facts 2.8–2.10 on small cases, and the balancing of Lemma 6.6 on random formulas;
- the arithmetic in the proofs of Theorems S and W and the thresholds of Remark 6.8.

```sh
python3 verify.py          # a few seconds
python3 verify.py --deep   # about 4 minutes
```

## Scope and limits

- Formulas (trees) only, and the inner function XOR_m only. Lemma R holds for circuits, but the shrinkage and charging arguments do not.
- Theorem S relies on Håstad's Theorem 7.1, a published theorem about his syntactically simplified formula, which is not re-proved here. Tal's logarithm-free shrinkage bound is not used: it bounds the formula size of the restricted function, not a specific simplified formula, and we have not examined whether its proof can be read as producing such a formula by refinements (Remark 8.2). So the factor (log₂ 2m)^{3/2} remains, and the (log₂ 2k)² factor too; for standard formulas Tal's Lemma 7.1 gives a constant loss.
- Theorem W is asymptotic, with large constants (see above).
- Corollaries S′ and W′ need the convention L_hf(constant) = 0.
- Boolean-equivalent simplifications in general do not preserve hazard-freeness (Remark 3.2); only information-order refinements do.
- For standard formulas, the same argument gives nothing beyond Håstad's bound.

## Related work

- C. Ikenmeyer, B. Komarath, C. Lenzen, V. Lysikov, A. Mokhov, K. Sreenivasaiah. On the complexity of hazard-free circuits. J. ACM 66(4), 2019.
- C. Ikenmeyer, B. Komarath, N. Saurabh. Karchmer–Wigderson games for hazard-free computation. ITCS 2023.
- L. London Arazi, A. Shpilka. On the complexity of hazard-free formulas. arXiv:2411.09026; ICALP 2025; ACM ToCT 18(2), Article 17, 2026. doi:10.1145/3811821.
- I. Dinur, O. Meir. Toward the KRW composition conjecture: cubic formula lower bounds via communication complexity. Computational Complexity 27(3), 2018.
- J. Håstad. The shrinkage exponent of de Morgan formulas is 2. SIAM J. Comput. 27(1), 1998.
- A. Tal. Shrinkage of De Morgan formulae by spectral techniques. FOCS 2014; ECCC TR14-048, Revision 1.
- Y. Filmus, O. Meir, A. Tal. Shrinkage under random projections, and cubic formula lower bounds for AC0. Theory of Computing 19, 2023.
- S. Jukna. Notes on hazard-free circuits. SIAM J. Discrete Math. 35(2), 2021.
- Kung. Hazard-non-increasing gate-level optimization algorithms. ICCAD 1992. (Logic-synthesis form of the refinement principle.)

The full reference list, with the versions consulted, is at the end of [PROOF.md](PROOF.md).

## How it was checked

- The derivations were developed with AI assistance (Claude by Anthropic).
- The statements and proofs were checked by independent adversarial checks by AI agents of the same model family, and by a cross-family check (Gemini by Google). These checks included exhaustive computer checks of small cases.
- The Lean statements were audited against the paper and the sources, by the same family and by the cross-family model.
- The literature search was done by AI agents; it covers the sources listed in PROOF.md, and some ranges (for example full citation lists of the source papers) may be incomplete.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Shrinkage of Hazard-Free De Morgan Formulas, and Composition with Parity.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24968881. https://github.com/ObuchiYuki/hazard-free-xor-composition

## Acknowledgments

AI assistance: Claude by Anthropic for drafting, the search for proofs, the checks and the Lean formalization; Gemini by Google for the cross-family checks.

## License

Code (`verify.py`, `lean/`): [MIT](LICENSE). Text (README, PROOF.md, DEVIATIONS.md, `paper/`): [CC BY 4.0](LICENSE-docs).

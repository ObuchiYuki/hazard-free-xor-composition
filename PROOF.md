# Shrinkage of hazard-free De Morgan formulas, and composition with parity

Yuki Obuchi. Research note, first published 2026-12-08. Not peer-reviewed.

## Abstract

A De Morgan formula is hazard-free if, when evaluated in Kleene's three-valued logic on inputs some of whose bits are unknown, it outputs a Boolean value whenever that value is determined by the known bits. We show that the syntactic simplification rules used in Håstad's proof that the shrinkage exponent of De Morgan formulas is 2 preserve hazard-freeness. The underlying principle, that replacing a signal by one that is pointwise at least as defined cannot introduce hazards, is classical in logic synthesis. What we verify is that Håstad's one-variable simplification rules, which are not identities of the three-valued logic, are replacements of this kind, also in their general form and when applied recursively after a restriction. Consequently Håstad's shrinkage bound holds for hazard-free formula size `L_hf`. As an application, using Håstad's shrinkage theorem [Hås98], for every non-constant `f : {0,1}^k → {0,1}` and every `m ≥ 1`,

`L_hf(f ◇ XOR_m) ≥ c · m² · L_hf(f) / [(log₂ 2k)² (log₂ 2m)^{3/2}]`

for an absolute constant `c > 0`. We also give a self-contained proof (no external shrinkage theorem) of the weaker bound `L_hf(f ◇ XOR_m) ≥ L_hf(f) · m² / 2^{C√(k + log₂(m+1))}`. Either bound gives an affirmative answer to a question of London Arazi and Shpilka, who asked whether, in the composition theorem of Dinur and Meir for parity, formula size can be replaced by hazard-free formula size. (Status: research note, not peer-reviewed; the proofs have been checked by AI models (Section 10) but have not been read by a human expert. The weak form and the accompanying shrinkage bound are machine-checked in Lean, with statement-level audit, without any external theorem. The strong form relies on [Hås98, Theorem 7.1], which we did not re-verify; it is machine-checked only conditionally, with a formal statement of that theorem as a hypothesis. The scope of each of these labels is given in Section 9. The weak form is an asymptotic statement, and with the constant obtained it goes beyond elementary bounds only for very large parameters; see Remark 6.8.)

## 1. Introduction

### 1.1 The question

Hazard-free computation asks a circuit or formula to behave robustly on partially unknown inputs. Let `T = {0, u, 1}`, where `u` stands for an unknown (unstable) bit. A De Morgan formula `F` for a Boolean function `h` is hazard-free if, evaluated gate by gate in Kleene's strong three-valued logic, it outputs `b ∈ {0,1}` on every `α ∈ T^n` such that `h` takes the value `b` on all Boolean completions of `α` (Ikenmeyer, Komarath, Lenzen, Lysikov, Mokhov and Sreenivasaiah [IKLLMS19]). We write `L_hf(h)` for the minimum number of leaves of a hazard-free De Morgan formula for `h` (for non-constant `h` this is `size_F^u(h)` in [LS25]; for constants we set `L_hf = 0`, see Section 2.3) and `L(h)` for the usual De Morgan formula size. Always `L_hf(h) ≥ L(h)`, and the gap can be large: for monotone `h`, `L_hf(h)` equals monotone formula size.

London Arazi and Shpilka [LS25] study hazard-free formulas through a hazard-free variant of Karchmer–Wigderson games [IKS23]. In the open problems section (arXiv:2411.09026v3, Section 7) they write:

> Finally, we consider block compositions with the XOR function. Recall that the hazard-free complexity of `XOR_n` is equal to its standard formula complexity. Additionally, its prime implicants and prime implicates are `f^{-1}(1)` and `f^{-1}(0)`, respectively, meaning its hazard-free and the classic KW games are equivalent. This naturally leads to the question of whether the lower bound proof of Dinur and Meir [4] can be adapted to the hazard-free setting. Specifically, we wonder if, in the following theorem, one can replace `size_F` with `size_F^u`.
>
> Theorem 7.3 (Composition over parity [4, Theorem 3.1]). Let `f : {0,1}^k → {0,1}` be a non-constant Boolean function. Then: `size_F(f ◇ XOR_m) ≥ size_F(f) · size_F(XOR_m) / 2^{Õ(√(k + log m))}`, where `Õ(t) := O(t · log^{O(1)} t)`.

Here [4] is Dinur–Meir [DM18]. This question is already in the first arXiv version of [LS25].

Note on the journal version. The journal version of [LS25] (ACM Transactions on Computation Theory 18(2), Article 17, 2026) states the same question and theorem in its open problems section, and adds a remark asking whether the shrinkage method extends to hazard-free formulas. Corollaries S′ and W′ below are relevant to that remark, but we make no claim about it beyond what Corollaries S′ and W′ state. The claims of this note are stated in Section 1.2 for the question quoted above.

### 1.2 Results

- A known principle (Lemma R, Section 3). If a De Morgan formula computes the hazard-free extension of `h`, then replacing subformulas by formulas that are pointwise at least as large in the information order (`u` below `0` and `1`) does not change the three-valued function computed at the root. This is the Kleene-logic form of a principle that already exists in the logic synthesis literature (Section 1.3); we state it with a short proof.
- Håstad's rules (Section 4). Each of the six simplification rules of [Hås98, Section 3] is such a replacement: four are three-valued identities, two (the one-variable simplification rules) are proper information-order refinements, in their general form (substitution at arbitrary depth in the other subformula) and under recursive application. Hence the simplified formula `F⌈ρ` of a hazard-free formula `F` for `h` is a hazard-free formula for the restricted function `h|ρ`.
- Corollary S′ and Theorem S (Section 5). By Håstad's Theorem 7.1 (Theorem H below), hazard-free formula size shrinks under random restrictions with the same bound as in [Hås98], and `L_hf(f ◇ XOR_m) ≥ c · m² · L_hf(f) / [(log₂ 2k)² (log₂ 2m)^{3/2}]`.
- Corollary W′ and Theorem W (Section 6). Without any external shrinkage theorem, a depth-dependent shrinkage bound and `L_hf(f ◇ XOR_m) ≥ L_hf(f) · m² / 2^{C√(k + log₂(m+1))}`.

The contribution of this note is the second item and its consequences, the third and fourth items.

Since `L_hf(XOR_m) ≤ 4m²`, Theorem S implies `L_hf(f ◇ XOR_m) ≥ (c/4) · L_hf(f) · L_hf(XOR_m) / [(log₂ 2k)² (log₂ 2m)^{3/2}]`, and the loss factor is at most `2^{O(√(k + log m))}`. So, by Theorem H, the inequality asked for in [LS25] holds with a loss smaller than the one asked for; Theorem W gives it with loss `2^{O(√(k + log m))}` and no external theorem. This gives an affirmative answer to the question quoted in Section 1.1, in the form "can `size_F` be replaced by `size_F^u` in Theorem 7.3". (Status: as stated at the end of the abstract. The strong form relies on Theorem H; the weak form does not, but its constant is large, see Remark 6.8.) We do not adapt the Karchmer–Wigderson argument of Dinur and Meir, and we make no statement about whether it can be adapted.

### 1.3 Relation to known results

- The refinement principle. That the gates, and hence every circuit, are monotone in the information order goes back to Mukaidono [Muk72], and the hazard-free extension is the unique maximal monotone extension of a Boolean function ([IKLLMS19, Section 3]; see also [Juk21, Section 2]). Lemma R is an instance of a classical principle from logic synthesis: replacing a signal by one that is pointwise at least as defined cannot introduce new hazards. This principle appears, for a different model of hazards, in the logic synthesis literature, for example in Kung [Kun92]; particular rewritings of this kind, such as `A ∨ (Ā ∧ B) → A ∨ B`, go back to Unger [Ung69]. We did not have access to the published texts of [Kun92] and [Ung69] and cite them only for this general attribution. We state the principle directly in Kleene's three-valued model and include a short self-contained proof, since we need it for formulas, in combination with restrictions, and for Håstad's one-variable simplification rules in their general form and under recursive application. We do not claim that Lemma R follows from the results of [Kun92]; the models differ.
- Standard formulas. For usual formula size the bound `L(f ◇ XOR_m) ≳ L(f) · m²` up to polylogarithmic factors follows from Håstad's shrinkage theorem [Hås98], as explained for instance in [FMT23, Section 1] and in Rossman's lecture notes [Ros19, Lemma 20]. With the shrinkage method of Tal the loss is a constant: [Tal14, Lemma 7.1] states: "For any `h : {0,1}^r → {0,1}`, let `f = h ∘ ⊕_m`, then `L(f) = Θ(L(h) · L(⊕_m)) = Θ(L(h) · m²)`" (numbering of the ECCC version TR14-048, Revision 1). Dinur and Meir [DM18] proved the bound with loss `2^{Õ(√(k + log m))}` by a Karchmer–Wigderson argument. Our Theorem S is the statement of Håstad's form with `L` replaced by `L_hf` on both sides; it does not improve any bound for standard formulas, and it does not reach the constant loss that [Tal14, Lemma 7.1] gives for standard formulas.
- The hazard-free setting. [LS25] note the trivial transfer `L_hf ≥ L` (in particular for Andreev's function, [LS25, Section 4.1]), the equality `L_hf(XOR_m) = L(XOR_m)`, and prove depth (communication) lower bounds for compositions with a monotone outer function. A size lower bound for `f ◇ XOR_m` in terms of `L_hf(f)` for arbitrary `f`, or a shrinkage statement for hazard-free formulas, is not in [LS25]. We are not aware of a published statement of either, and we make no priority claim.
- The hazard-free composition conjectures. [LS25] state two conjectures for arbitrary non-constant `f` and `g` (numbering of arXiv version v3; the journal version may number them differently): "Conjecture 1.28 (Hazard-Free KRW conjecture). Let `f : {0,1}^n → {0,1}` and `g : {0,1}^m → {0,1}` be non-constant Boolean functions. Then the following holds: `depth_F^u(f ◇ g) ≈ depth_F^u(f) + depth_F^u(g)`." and "Conjecture 1.29 (Hazard-free strong KRW conjecture). Let `f : {0,1}^n → {0,1}` and `g : {0,1}^m → {0,1}` be non-constant Boolean functions. Then the following holds: `size_F^u(f ◇ g) ≈ size_F^u(f) · size_F^u(g)`." The present note concerns only the inner function `XOR_m` and only formula size; it makes no claim about these conjectures for other inner functions or about depth (Section 8).
- Tal's theorem. As stated, [Tal14, Theorem 1.2] (conference version [Tal14a]) bounds the expected formula size of the restricted function, `E[L(h|ρ)] = O(p² L(h) + p√L(h))`. Lemma R needs more: a specific formula for `h|ρ` obtained from the given one by refinements. We have not examined whether the proof in [Tal14] can be read as providing such a formula. Håstad's theorem is a statement about a specific simplified formula, which is why it can be used here.
- Tools. The self-contained route of Section 6 follows the method of Filmus, Meir and Tal [FMT23] for the probability that a formula collapses to a literal, and a Brent/Spira-type balancing in the form of Bonet and Buss [BB94].

## 2. Preliminaries

### 2.1 Kleene's logic and two orders

Let `B = {0,1}` and `T = {0, u, 1}`. We use two different orders on `T`.

- The truth order `0 <_T u <_T 1`. On `T` put `x ∧ y = min(x, y)`, `x ∨ y = max(x, y)` with respect to `≤_T`, and `¬0 = 1`, `¬1 = 0`, `¬u = u`. This is Kleene's strong three-valued logic. `(T, ∧, ∨)` is a chain, hence a bounded distributive lattice with bottom `0` and top `1`; De Morgan's laws and double negation hold as identities on `T`.
- The information order `≤_I`: `u ≤_I 0`, `u ≤_I 1`, and `0`, `1` are incomparable. So `u` is the least element and `0`, `1` are maximal. On `T^n` it is taken coordinatewise.

Kleene's logic is an abstraction of static hazards (see [LS25, Section 1] and the references there); dynamic hazards are not considered in this note.

For `α ∈ T^n` let `Res(α) = {y ∈ B^n : α ≤_I y}` be the set of resolutions (Boolean completions) of `α`. It is non-empty.

Definition 2.1 (hazard-free extension, [IKLLMS19]). For `h : B^n → B` define `h~ : T^n → T` by `h~(α) = b` if `h(y) = b` for all `y ∈ Res(α)`, and `h~(α) = u` if `h` takes both values on `Res(α)`.

### 2.2 Formulas

A De Morgan formula is a binary tree whose internal nodes are labelled `∧` or `∨` and whose leaves are labelled by literals `x_i`, `x̄_i` or by constants `0`, `1`. A formula is constant-free if it has no constant leaves. `L(F)` denotes the number of literal leaves of `F` (constant leaves are not counted). The depth of a node is the number of its proper ancestors; the depth of a formula is the maximum depth of a leaf. A formula `F` defines a function `T^n → T` by evaluating gates in Kleene's logic, with `x̄_i` evaluated as `¬α_i`. We write `F ≤_I G` if `F(α) ≤_I G(α)` for all `α ∈ T^n`, and `F =_T G` if `F(α) = G(α)` for all `α ∈ T^n`.

Negations are placed at the leaves. This is no loss: since De Morgan's laws and double negation are identities on `T`, internal negation gates can be pushed to the leaves without changing the three-valued function or the number of leaves.

Definition 2.2. A formula `F` is a hazard-free formula for `h : B^n → B` if `F(α) = h~(α)` for all `α ∈ T^n`. `L_hf(h)` is the minimum of `L(F)` over hazard-free formulas `F` for `h`.

By Fact 2.4 below this agrees with the definition by absence of hazards in [IKLLMS19], [LS25].

### 2.3 Constants

Fact 2.3. (i) The four constant-propagation rules `0 ∨ X = X`, `1 ∨ X = 1`, `1 ∧ X = X`, `0 ∧ X = 0` are identities on `T`. (ii) A constant-free formula outputs `u` on the all-`u` input. (iii) If `g` is non-constant, then every hazard-free formula `G` for `g` can be turned, by constant propagation, into a constant-free hazard-free formula for `g` with at most `L(G)` leaves. Hence for non-constant `g` the following three numbers coincide: the minimum number of leaves of a constant-free hazard-free formula for `g`; the minimum number of literal leaves when constant leaves are allowed; the minimum total number of leaves when constant leaves are allowed. (iv) The hazard-free extension of a constant function is that constant on all of `T^n`; hence a constant function has no constant-free hazard-free formula, and we put `L_hf(0) = L_hf(1) = 0`, realised by the one-leaf constant formula.

Proof. (i) `max(0, v) = v`, `max(1, v) = 1`, `min(1, v) = v`, `min(0, v) = 0` for all `v ∈ T`. (ii) Induction: literals give `u`, and `u ∧ u = u ∨ u = u`. (iii) Apply (i) bottom-up; the result computes the same function on `T^n`, is either a single constant or constant-free, and cannot be a single constant because `g` is not constant. (iv) By definition and (ii). ∎

So for the non-constant functions `f`, `XOR_m`, `f ◇ XOR_m` appearing in Theorems S and W there is no ambiguity in `L_hf`, and it equals `size_F^u` of [LS25]. The convention `L_hf(constant) = 0` matters only in the shrinkage statements (Corollaries S′ and W′), where the restricted function may be constant; it matches [Hås98, Section 2] ("we define the size and depth of a constant function to be 0"). With cost 1 for constants those two statements would be false for small `p`.

### 2.4 Basic facts

Fact 2.4 (monotonicity and soundness; Lean: `Formula.eval_mono`, `sound`, `isHF_iff`). (a) `∧`, `∨`, `¬` are monotone with respect to `≤_I`. Hence every formula (indeed every circuit) is `≤_I`-monotone: `α ≤_I β` implies `F(α) ≤_I F(β)`. (b) If `F` computes `h` on `B^n`, then `F ≤_I h~`. (c) Consequently, `F` is a hazard-free formula for `h` if and only if `F` computes `h` on Boolean inputs and has no hazard, i.e. there is no `α` with `F(α) = u` and `h` constant on `Res(α)`.

These facts are standard ((a) goes back to [Muk72]; (b) is one half of the maximality of `h~` among monotone extensions, [IKLLMS19, Section 3], [Juk21, Section 2]). We include the proofs for completeness.

Proof. (a) For `¬`: `¬u = u` is below everything. For `∧`: let `x_j ≤_I y_j`, `j = 1,2`. If `x_1 ∧ x_2 = u` there is nothing to show. If `x_1 ∧ x_2 = 1` then `x_1 = x_2 = 1`, so `y_1 = y_2 = 1` by maximality of `1`. If `x_1 ∧ x_2 = 0` then some `x_j = 0`, so `y_j = 0` and `y_1 ∧ y_2 = 0` (note `0 ∧ u = 0`). `∨` is dual. The claim for formulas follows by induction. (b) If `F(α) = u` there is nothing to show. If `F(α) = b ∈ B`, then for every `y ∈ Res(α)` we have `b = F(α) ≤_I F(y) = h(y)` by (a), so `h(y) = b` by maximality; thus `h~(α) = b`. (c) By (b), `F(α) ≠ h~(α)` can only happen when `F(α) = u` and `h~(α) ∈ B`. ∎

A restriction is a `ρ ∈ {0, 1, ⋆}^n`; coordinates with `ρ_i = ⋆` are live, the others are fixed. `h|ρ` is the function of the live variables obtained by substituting the fixed values, and `F|ρ` is the formula obtained from `F` by replacing each leaf on a fixed variable by the corresponding constant (no simplification). For a live `i` and `b ∈ B`, `ρ^{i←b}` denotes `ρ` with coordinate `i` changed from `⋆` to `b`.

Fact 2.5 (restrictions commute with hazard-free extension; Lean: `hfExt_restrict`, `isHF_restrict`). For every `h` and `ρ`, `(h|ρ)~(α) = h~(α, c)` for all `α ∈ T^{live}`, where `c` is the vector of fixed values. Hence if `F` is a hazard-free formula for `h`, then `F|ρ` computes `(h|ρ)~`.

Proof. Since `c` has no `u`, `Res(α, c) = Res(α) × {c}`. ∎

Fact 2.6 (restriction does not increase `L_hf`). For every `h` and `ρ`, `L_hf(h|ρ) ≤ L_hf(h)`.

Proof. Take a hazard-free formula `F` for `h` with `L_hf(h)` literal leaves. `F|ρ` computes `(h|ρ)~` by Fact 2.5; propagate constants (Fact 2.3(i)). ∎

Fact 2.7 (negating inputs). For `c ∈ B^k` let `f^{(c)}(z) = f(z ⊕ c)`. Then `L_hf(f^{(c)}) = L_hf(f)`.

Proof. Let `Φ_c : T^k → T^k` apply `¬` in the coordinates with `c_i = 1`. It is an involution and `Res(Φ_c(α)) = Φ_c(Res(α))`, so `(f^{(c)})~ = f~ ∘ Φ_c`. If `F` is a hazard-free formula for `f`, swapping `x_i` and `x̄_i` at the leaves for all `i` with `c_i = 1` gives a formula with the same number of leaves computing `F ∘ Φ_c` on `T^k` (using `¬¬v = v` on `T`). The converse direction is the same statement for `f^{(c)}`. ∎

### 2.5 Block composition and parity

For `f : B^k → B` and `g : B^m → B`, the block composition `f ◇ g : (B^m)^k → B` is `(f ◇ g)(X) = f(g(X_1), …, g(X_k))`, where `X_1, …, X_k` are the rows of the `k × m` matrix `X` (disjoint blocks of variables).

Fact 2.8 (Lean: `hfExt_compose`, `isHF_compose`). (a) `(f ◇ g)~(X) = f~(g~(X_1), …, g~(X_k))` for all `X ∈ (T^m)^k`. (b) For non-constant `f`, `g`: `L_hf(f ◇ g) ≤ L_hf(f) · L_hf(g)`.

Proof. (a) Since the blocks are disjoint, `Res(X) = Res(X_1) × … × Res(X_k)`. For each `i`, `g(Res(X_i))` is a non-empty subset of `B` and equals `Res(g~(X_i))` by definition of `g~`. Hence the set of vectors `(g(y_1), …, g(y_k))`, `y ∈ Res(X)`, is exactly `Res(β)` with `β = (g~(X_1), …, g~(X_k))`, and `f ◇ g` is constant on `Res(X)` with value `b` iff `f` is constant on `Res(β)` with value `b`. (b) Let `F`, `G` be minimal constant-free hazard-free formulas for `f`, `g`, and let `G′` be the De Morgan dual of `G` (swap `∧`/`∨` and negate literals), which has `L(G)` leaves and computes `¬ g~` on `T^m`. Replace each leaf `x_i` of `F` by `G(X_i)` and each leaf `x̄_i` by `G′(X_i)`. By (a) the result is a hazard-free formula for `f ◇ g`. ∎

Fact 2.9 (parity; Lean for (b): `xorFin_formula`, with the bound `2n²`). (a) `(XOR_n)~(α) = u` for every `α ∈ T^n \ B^n`; hence every formula computing `XOR_n` is hazard-free and `L_hf(XOR_n) = L(XOR_n)`. (b) For `n ≥ 1`, `L(XOR_n) ≤ 4n²`. (c) [Khr71] `L(XOR_n) ≥ n²`.

Proof. (a) Flipping the completion of one `u` coordinate flips the parity, so `(XOR_n)~(α) = u`; by Fact 2.4(b) any formula `F` for `XOR_n` has `F(α) ≤_I u`, i.e. `F(α) = u`. (b) From `x ⊕ y = (x ∧ ȳ) ∨ (x̄ ∧ y)` and the fact that the negation of a formula has the same size, `L(XOR_{2n}) ≤ 4 L(XOR_n)`, so `L(XOR_n) ≤ n²` when `n` is a power of two. In general let `n′ < 2n` be the least power of two with `n′ ≥ n`, fix `n′ − n` variables to `0` and propagate constants. (c) is Khrapchenko's theorem; we use it only for comparison. ∎

Fact 2.10 (prime implicants; Lean: `dnf_isHF`, `Lhf_le_dnf`). For non-constant `f : B^k → B`, the disjunction of all prime implicants of `f` is a hazard-free formula for `f`. Hence `L_hf(f) ≤ k · 3^k`.

Proof. Let `D` be this DNF; it computes `f`, so `D ≤_I f~` by Fact 2.4(b), and it suffices to show `D(α) = f~(α)` when `f~(α) ∈ B`. If `f~(α) = 1`, the conjunction of the literals that are `1` at `α` is an implicant of `f`; it contains a prime implicant, which evaluates to `1` at `α`. If `f~(α) = 0`, every term `t` of `D` has a literal equal to `0` at `α`: otherwise all literals of `t` are `1` or `u` at `α`, and since `t` contains no complementary pair there is `y ∈ Res(α)` with `t(y) = 1`, so `f(y) = 1`, a contradiction. There are at most `3^k` terms, each with at most `k` literals. ∎

## 3. The refinement principle

Lemma R is the Kleene-logic form of a principle known in logic synthesis (Section 1.3). We give a short proof because we did not find the form needed below (formulas, restrictions, and the rules of Section 4) stated in the literature.

Lemma R (information-order refinements preserve hazard-freeness; Lean: `lemmaR`, `lemmaR_ctx`, for formulas). Let `F` be a De Morgan formula (or circuit), evaluated in Kleene's logic, that computes the hazard-free extension `h~` of a Boolean function `h : B^n → B`. Let `G` be obtained from `F` by replacing pairwise non-nested subformulas `A_1, …, A_r` by formulas (or circuits) `A′_1, …, A′_r` with `A_j ≤_I A′_j`. (Nested replacements can be carried out one after another. In a circuit, a shared node is replaced in all its uses simultaneously, or the circuit is unfolded first.) Then `G(α) = F(α) = h~(α)` for all `α ∈ T^n`. In particular the following replacements are of this kind:

1. constant propagation (four rules; these are `=_T`);
2. replacing a subformula that, as a Boolean function, equals a constant or a literal by that constant leaf or literal leaf;
3. Håstad's one-variable simplification rules `ℓ ∨ H ↦ ℓ ∨ H|_{ℓ←0}` and `ℓ ∧ H ↦ ℓ ∧ H|_{ℓ←1}` for a literal `ℓ ∈ {x_i, x̄_i}` (where `H|_{ℓ←b}` is `H` with `x_i` fixed to the value that makes `ℓ = b`), and their repeated application.

Consequently, if `F` is a hazard-free formula for `h`, then for every restriction `ρ` the simplified formula `F⌈ρ` of [Hås98] is a hazard-free formula for `h|ρ` (Corollary 4.3).

Proof. The examples 1–3 are treated in Lemma 3.1 and Proposition 4.1. The main statement has two steps.

(c) Context monotonicity. Write `F = C[A_1, …, A_r]` where `C` is a formula with `r` extra variables `z_1, …, z_r` standing for the replaced subformulas. By Fact 2.4(a), `C` is `≤_I`-monotone in all its variables, including the `z_j` (negation is also `≤_I`-monotone, so this holds for circuits with internal negations as well). Hence `F(α) = C(α, A_1(α), …) ≤_I C(α, A′_1(α), …) = G(α)` for every `α`.

(d) Saturation at the root. Suppose `F = h~` on `T^n` and `G` is any formula with `F ≤_I G`. For `y ∈ B^n`, `F(y) = h(y)` is `≤_I`-maximal, so `G(y) = h(y)`. Thus `G` computes `h`, and Fact 2.4(b) gives `G ≤_I h~ = F`. So `F ≤_I G ≤_I F`, and `G = F` on `T^n` by antisymmetry.

Combining (c) and (d) proves the lemma. ∎

Lemma 3.1 (constant and literal subformulas). If a formula `A` computes, on Boolean inputs, a constant `c` or a literal `ℓ`, then `A ≤_I c`, respectively `A ≤_I ℓ`.

Proof. The hazard-free extension of the constant `c` is `c`, and that of the function `ℓ` is the literal `ℓ` evaluated in `T` (if `α_i ∈ B` all resolutions agree with `ℓ(α)`; if `α_i = u` both values occur and `ℓ(α) = u`). Apply Fact 2.4(b) to `A`. ∎

Remark 3.2 (what Lemma R does not say). In step (d) it is essential that `G` is a formula; an arbitrary table `G : T^n → T` with `F ≤_I G` need not equal `h~`. More importantly, the lemma is one-directional. Boolean-equivalent rewritings in the other direction, and Boolean-equivalent rewritings that reduce the number of leaves, can create hazards:

- `x_1 ∨ x_2` is hazard-free, but the Boolean-equivalent `x_1 ∨ (x̄_1 ∧ x_2)` outputs `u` at `(u, 1)` where the function is determined to be `1`;
- `x_1` is hazard-free, but `x_1 ∨ (x_2 ∧ x̄_2)` outputs `u` at `(0, u)`;
- the 6-leaf formula `(x_1 ∧ x_3) ∨ (x_2 ∧ x̄_3) ∨ (x_1 ∧ x_2)` is a hazard-free formula for the multiplexer; deleting the consensus term `x_1 ∧ x_2` gives a Boolean-equivalent 4-leaf formula with a hazard at `(1, 1, u)`.

So "Boolean-equivalent and smaller" is not enough; what is used is the direction of the information order. (That removing redundant terms can create hazards is well known; see [Juk21].)

## 4. Håstad's simplification rules are refinements

We recall [Hås98, Section 3]. After substituting the values given by a restriction, the following rules are applied:

1. if one input of a `∨`-gate is `0`, erase it and let the other input take the place of the gate;
2. if one input of a `∨`-gate is `1`, replace the gate by `1`;
3. if one input of a `∧`-gate is `1`, erase it and let the other input take the place of the gate;
4. if one input of a `∧`-gate is `0`, replace the gate by `0`;
5. if one input of a `∨`-gate is reduced to a single literal `x_i` (`x̄_i`), substitute `x_i = 0` (`1`) in the formula giving the other input, and simplify further in that subformula if possible;
6. if one input of a `∧`-gate is reduced to a single literal `x_i` (`x̄_i`), substitute `x_i = 1` (`0`) in the formula giving the other input, and simplify further in that subformula if possible.

Rules 5 and 6 are called the one-variable simplification rules. The rules are applied bottom-up: for `φ = φ_1 ∧ φ_2` one first simplifies `φ_1` and `φ_2` and only then applies the rules at the top gate. The resulting formula is denoted `φ⌈ρ`; it is either a single constant or constant-free, and `L(φ⌈ρ) ≤ L(φ)`. [Hås98] notes that all rules preserve the Boolean function computed.

Proposition 4.1 (classification of the six rules; Lean: `Step.refines`). (a) Rules 1–4 are identities on `T`: the formula before and after are `=_T`. (b) Rules 5 and 6 are information-order refinements: for every literal `ℓ` on `x_i` and every formula `H`,

`ℓ ∨ H ≤_I ℓ ∨ H|_{ℓ←0}` and `ℓ ∧ H ≤_I ℓ ∧ H|_{ℓ←1}`.

(c) Rules 5 and 6 are in general not `=_T`, and are not instances of Lemma 3.1.

Proof. (a) is Fact 2.3(i). (b) We treat `∧`; `∨` is dual. Fix `α ∈ T^n` and let `α′` be `α` with coordinate `i` replaced by the Boolean value that makes `ℓ = 1`; then `(H|_{ℓ←1})(α) = H(α′)`. If `ℓ(α) = 0`, both sides are `0`. If `ℓ(α) = 1`, then `α′ = α` and both sides are `H(α)`. If `ℓ(α) = u`, then `α_i = u`, so `α ≤_I α′`, hence `H(α) ≤_I H(α′)` by Fact 2.4(a) and `u ∧ H(α) ≤_I u ∧ H(α′)` by monotonicity of `∧`. (c) Rule 5 turns `x_1 ∨ (x̄_1 ∧ x_2)` into `x_1 ∨ (1 ∧ x_2)`, which becomes `x_1 ∨ x_2` by rule 3. At `(u, 1)` the former is `u` and the latter is `1`; neither `x̄_1 ∧ x_2` nor `x_1 ∨ x_2` is a constant or a literal. ∎

Note that in (b) the formula `H` is arbitrary and `ℓ` may occur in it at any depth; the example in (c) is the shallow special case mentioned in Section 1.3.

Proposition 4.2 (Lean: `Reduces.refines`). Let `φ` be a formula, `ρ` a restriction, and let `ψ` be any formula obtained from `φ|ρ` by a finite sequence of applications of rules 1–6 (at any gates, in any order). Then `φ|ρ ≤_I ψ`. In particular `φ|ρ ≤_I φ⌈ρ`.

Proof. Each application replaces a subformula `A` of the current formula by a formula `A′` with `A ≤_I A′`: for rules 1–4 by Proposition 4.1(a); for rules 5–6 the substitution step is Proposition 4.1(b), and the "further simplifications" are again applications of the rules. By step (c) in the proof of Lemma R each application moves the whole formula up in `≤_I`, and `≤_I` is transitive. ∎

Corollary 4.3 (Lean: `hastad_restrict_isHF`). If `F` is a hazard-free formula for `h`, then for every restriction `ρ`, `F⌈ρ` is a hazard-free formula for `h|ρ`, and so `L_hf(h|ρ) ≤ L(F⌈ρ)`. Moreover `F⌈ρ` is a single constant if and only if `h|ρ` is constant.

Proof. `F|ρ` computes `(h|ρ)~` by Fact 2.5, `F|ρ ≤_I F⌈ρ` by Proposition 4.2, and step (d) of Lemma R gives `F⌈ρ = (h|ρ)~` on `T^{live}`. For the last claim, `F⌈ρ` is a constant or constant-free. If `F⌈ρ` is a single constant, the function `h|ρ` it computes is constant. Conversely, if `h|ρ` is constant then `(h|ρ)~` is that constant, which a constant-free formula cannot compute by Fact 2.3(ii). (If `ρ` has no live variable there is no constant-free formula at all, so `F⌈ρ` is a constant.) ∎

(The last sentence of Corollary 4.3 is not needed below. It contrasts with the Boolean situation, where, as [Hås98, Section 5] points out, a formula representing a tautology need not simplify to the constant `1`.)

## 5. The strong form

For `p ∈ [0,1]`, `R_p` is the distribution on restrictions in which each variable independently is `⋆` with probability `p` and `0`, `1` with probability `(1−p)/2` each. All logarithms are to base 2 unless written `ln`.

Theorem H (Håstad [Hås98, Theorem 7.1]; external). "Let `φ` be a formula of size `L` and `ρ` a random restriction in `R_p`. Then the expected size of `φ⌈ρ` is bounded by `O(p² (1 + (log(min(1/p, L)))^{3/2}) L + p√L)`."

We use it in the following reading: there is an absolute constant `C_H ≥ 1` such that for every constant-free De Morgan formula `φ` with `L = L(φ) ≥ 1` leaves and every `p ∈ (0, 1]`,

`E_{ρ∼R_p}[L(φ⌈ρ)] ≤ C_H · [p² (1 + (log₂ min(1/p, L))^{3/2}) L + p√L]`,

where `φ⌈ρ` is the specific formula produced by rules 1–6 and a constant has size `0`. That the constant is absolute is visible from the proof: [Hås98] derives Theorem 7.1 from its Lemma 7.2, which has explicit constants (30 and 200), together with its Lemma 4.1. Two points matter for us. First, the subject of the theorem is the size of the syntactically simplified formula `φ⌈ρ` defined in [Hås98, Section 3], not merely the formula size of the function computed by `φ|ρ`. Second, the expectation is unconditional ([Hås98] remarks that Theorem 7.1 does not consider conditional probabilities), so below we never condition `ρ` on an event before applying it. We quote from the author's version of [Hås98].

Corollary S′ (shrinkage of hazard-free formulas, Håstad form; relies on Theorem H; Lean, conditional: `corSPrime_of_hastad : HastadShrinkage → CorSPrime`). There is an absolute constant `C > 0` such that for every non-constant Boolean function `h`, with `L = L_hf(h) ≥ 1`, every `p ∈ (0, 1]` and `ρ ∼ R_p`,

`E_ρ[L_hf(h|ρ)] ≤ C · [p² (1 + (log₂ min(1/p, L))^{3/2}) L + p√L]`,

with the convention that constant formulas are allowed and `L_hf(h|ρ) = 0` when `h|ρ` is constant.

Proof. Let `F` be a constant-free hazard-free formula for `h` with `L` leaves (Fact 2.3(iii)). By Corollary 4.3, `L_hf(h|ρ) ≤ L(F⌈ρ)` for every `ρ`. Take expectations and apply Theorem H; `C = C_H`. ∎

Theorem S (composition with parity, strong form; relies on Theorem H; Lean, conditional: `theoremS_of_hastad : HastadShrinkage → TheoremS`). There is an absolute constant `c > 0` such that for all integers `k, m ≥ 1` and every non-constant `f : {0,1}^k → {0,1}`,

`L_hf(f ◇ XOR_m) ≥ c · m² · L_hf(f) / [(log₂(2k))² (log₂(2m))^{3/2}]`.

Consequently, by Fact 2.9(b), `L_hf(f ◇ XOR_m) ≥ (c/4) · L_hf(f) · L_hf(XOR_m) / [(log₂(2k))² (log₂(2m))^{3/2}]`.

Proof. Let `h = f ◇ XOR_m`, `S = L_hf(f) ≥ 1` and `L = L_hf(h) ≥ 1`; `h` is non-constant.

Step 1 (one live variable per block). Let `σ` be a restriction of the `km` variables that leaves exactly one variable `z_i` live in each block `i`. Then `h|σ(z) = f(z ⊕ c)` where `c_i` is the parity of the fixed bits of block `i`, so `L_hf(h|σ) = S` by Fact 2.7. More generally, if `ρ` leaves at least one variable live in every block, extend it to such a `σ` by fixing all but one live variable per block to `0`; then `S = L_hf(h|σ) ≤ L_hf(h|ρ)` by Fact 2.6. In particular `L ≥ S`.

Step 2 (small `m`). If `m ≤ ln(2k)`, then `m < log₂(2k)` and `log₂(2m) ≥ 1`, so `m² S / [(log₂ 2k)² (log₂ 2m)^{3/2}] < S ≤ L`.

Step 3 (large `m`). Let `m > ln(2k)` and `p = ln(2k)/m ∈ (0,1)`. Let `E` be the event that `ρ ∼ R_p` leaves a live variable in every block. A given block has no live variable with probability `(1−p)^m ≤ e^{−pm} = 1/(2k)`, so `Pr[E] ≥ 1/2` by the union bound. By Step 1, `L_hf(h|ρ) ≥ S` on `E`, and `L_hf(h|ρ) ≥ 0` always. Hence, without conditioning,

`S/2 ≤ E_ρ[L_hf(h|ρ)] ≤ C_H · [p² A L + p√L]`, where `A = 1 + (log₂ min(1/p, L))^{3/2} ≥ 1`,

by Corollary S′. So `C_H p² A L ≥ S/4` or `C_H p√L ≥ S/4`. In the first case `p² L ≥ S/(4 C_H A)`. In the second, `p² L ≥ S²/(16 C_H²) ≥ S/(16 C_H² A)` because `S ≥ 1` and `A ≥ 1`. Since `C_H ≥ 1`, in both cases `L ≥ S/(16 C_H² A p²)`. Now `1 < 1/p = m/ln(2k) ≤ m/ln 2 < 2m`, so `A ≤ 1 + (log₂ 2m)^{3/2} ≤ 2 (log₂ 2m)^{3/2}`, and `p² = (ln 2)² (log₂ 2k)²/m²`. Therefore

`L ≥ m² S / [32 (ln 2)² C_H² (log₂ 2k)² (log₂ 2m)^{3/2}]`.

Steps 2 and 3 give the theorem with `c = min(1, 1/(32 (ln 2)² C_H²))`. The cases `k = 1` and `m = 1` are included (`k = m = 1` falls under Step 3 since `1 > ln 2`). ∎

Remark 5.3 (the logarithmic factors). The factor `(log₂ 2k)²` comes from the choice `p = ln(2k)/m`, which keeps all `k` blocks alive. The factor `(log₂ 2m)^{3/2}` is the logarithmic factor of Theorem H. For standard formulas neither factor is needed: [Tal14, Lemma 7.1] gives `L(f ◇ XOR_m) = Θ(L(f) · m²)`. Whether the factors can be removed for hazard-free formulas is open; see Remark 8.2.

## 6. A self-contained weak form

This section does not use Theorem H or any other external shrinkage theorem. The price is a dependence on the depth of the formula, which is then removed by balancing.

For `q ≥ 0`, a probability distribution `ν` on restrictions is called `q`-fixing if `ν(ρ) ≤ q · ν(ρ^{i←b})` for every `ρ`, every live coordinate `i` of `ρ` and every `b ∈ B`. `R_p` with `p < 1` is `q`-fixing with `q = 2p/(1−p)` (with equality). We say that a Boolean function is a literal if it equals `x_i` or `x̄_i` for some variable `i`.

Lemma 6.1 (collapse to a literal; Lean: `survivalBound`, for `R_p`). Let `A` be a constant-free formula with `s ≥ 1` leaves computing `a`, and let `ν` be `q`-fixing. Then `Pr_{ρ∼ν}[a|ρ is a literal] ≤ (q/2)√s`.

Proof. Route every pair `(x, y) ∈ a^{-1}(1) × a^{-1}(0)` from the root to a leaf of `A`, keeping the invariant that the current subformula is `1` on `x` and `0` on `y`: at a gate `A_1 ∨ A_2` go to `A_1` if `A_1(x) = 1` and to `A_2` otherwise; at a gate `A_1 ∧ A_2` go to `A_1` if `A_1(y) = 0` and to `A_2` otherwise. At the leaf `λ` reached, the literal is `1` on `x` and `0` on `y`, so `x` and `y` differ in the variable `i_λ` of `λ`. The choice at `∨` depends only on `x` and the choice at `∧` only on `y`, so the pairs routed to `λ` form a rectangle `X_λ × Y_λ`, and these `s` rectangles partition `a^{-1}(1) × a^{-1}(0)`.

Let `U_b` be the set of restrictions `ρ` with `a|ρ` constant equal to `b`; `U_0`, `U_1` are disjoint, so `ν(U_1) ν(U_0) ≤ 1/4`. For `ρ ∈ U_1 ∪ U_0` let `ρ°` be the Boolean point obtained by setting all live variables to `0`. Put `A_λ = {ρ ∈ U_1 : ρ° ∈ X_λ}` and `B_λ = {ρ ∈ U_0 : ρ° ∈ Y_λ}`; the sets `A_λ × B_λ` partition `U_1 × U_0`, so `Σ_λ ν(A_λ) ν(B_λ) = ν(U_1) ν(U_0)`.

Let `E` be the event that `a|ρ` is a literal, on the variable `i(ρ)`. For `ρ ∈ E` let `ρ^1`, `ρ^0` be `ρ` with `i(ρ)` fixed so that the literal becomes `1`, respectively `0`. Then `ρ^1 ∈ U_1`, `ρ^0 ∈ U_0`, and the points `(ρ^1)°`, `(ρ^0)°` differ exactly in coordinate `i(ρ)`; so the leaf `λ` to which this pair is routed has `i_λ = i(ρ)`. Let `E_λ` be the set of `ρ ∈ E` routed to `λ`. On `E_λ` the map `ρ ↦ ρ^1` is injective (recover `ρ` by making `i_λ` live again) with image in `A_λ`, and `ν(ρ) ≤ q ν(ρ^1)`; hence `ν(E_λ) ≤ q ν(A_λ)`, and likewise `ν(E_λ) ≤ q ν(B_λ)`. By Cauchy–Schwarz,

`ν(E) = Σ_λ ν(E_λ) ≤ q Σ_λ √(ν(A_λ) ν(B_λ)) ≤ q √(s · Σ_λ ν(A_λ) ν(B_λ)) ≤ (q/2)√s`. ∎

Lemma 6.2 (two literals; Lean: `birthBound`). Let `A`, `B` be constant-free formulas with `s_A`, `s_B` leaves computing `a`, `b`, let `p ∈ (0,1)`, `q = 2p/(1−p)` and `ρ ∼ R_p`. Then

`Pr[a|ρ and b|ρ are literals on two different variables] ≤ (q²/4) √(s_A s_B)`.

Proof. Fix a literal `μ` on a variable `j` with `Pr[a|ρ = μ] > 0`. On the event `a|ρ = μ`, `j` is live; write `ρ = (⋆_j, ρ′)`. The set `𝓕` of `ρ′` with `a|_{(⋆_j, ρ′)} = μ` is closed under fixing further variables (restricting the function `μ` in variables other than `j` leaves it equal to `μ`). Since the coordinates of `ρ` are independent, the conditional distribution `ν′` of `ρ′` is `R_p` on the other coordinates conditioned on `𝓕`, and it is `q`-fixing: for `ρ′ ∈ 𝓕` both `ρ′` and `ρ′^{i←b}` lie in `𝓕` and the normalisation cancels; for `ρ′ ∉ 𝓕`, `ν′(ρ′) = 0`. Let `B_0` be `B` with `x_j` fixed to `0` and constants propagated; it is a constant or a constant-free formula with at most `s_B` leaves. If `b|ρ` is a literal on a variable `i ≠ j`, then `b_0|ρ′` is the same literal. The conditional probability of this is at most `(q/2)√s_B` (it is `0` if `B_0` is a constant, and Lemma 6.1 applies to `B_0` and `ν′` otherwise). Summing over `μ` (the events `a|ρ = μ` are disjoint) and using Lemma 6.1 for `A`,

`Pr ≤ Pr[a|ρ is a literal] · (q/2)√s_B ≤ (q²/4) √(s_A s_B)`. ∎

No independence between the two children is used.

Lemma 6.3 (deterministic charging; Lean: `repl_charge` and `corWPrime_of`). Let `F` be a constant-free formula of depth `d` and `ρ` a restriction. Call a node `v` of `F` simple if the Boolean function of the subformula at `v`, restricted by `ρ`, is a constant or a literal, and complex otherwise. Call an internal node a birth if it is complex and both its children are simple. Assume the root is complex, and let `G_ρ` be obtained from `F|ρ` by replacing the subformula at every simple node all of whose proper ancestors are complex by the corresponding constant or literal leaf, and then propagating constants. Then:

(a) `F|ρ ≤_I G_ρ`; hence if `F` is a hazard-free formula for `h`, then `G_ρ` is a hazard-free formula for `h|ρ`;
(b) at every birth, the restricted functions of the two children are literals on two different variables;
(c) `L(G_ρ) ≤ Σ_v (depth(v) + 2) ≤ (d + 1) · #{births}`, the sum being over births `v` all of whose ancestors are complex.

Proof. (a) By Lemma 3.1 each replaced subformula moves up in `≤_I`; the replaced subformulas are disjoint; apply steps (c), (d) of Lemma R together with Fact 2.5. (b) If a child were constant, or both children were literals on the same variable, the node would be simple (`ℓ ∧ ℓ = ℓ`, `ℓ ∧ ℓ̄ = 0`, and dually). (c) Let `𝒯` be the set of nodes all of whose ancestors, including themselves, are complex. It contains the root and is closed under taking parents. Each node of `𝒯` is internal and each of its two children is either in `𝒯` or a replaced simple node. Let `b_j` be the number of nodes of `𝒯` with exactly `j` children in `𝒯`. The number of replaced nodes is `2b_0 + b_1`, so `L(G_ρ) ≤ 2b_0 + b_1`. The nodes counted by `b_0` are births. Every node counted by `b_1` is a proper ancestor of a node counted by `b_0` (descend inside `𝒯`), so `b_1 ≤ Σ depth(v)` over those births. Finally a birth is an internal node, so its depth is at most `d − 1`. ∎

Corollary W′ (shrinkage of hazard-free formulas, depth-dependent form; Lean: `corWPrime : CorWPrime`). Let `h` be a non-constant Boolean function that has a hazard-free De Morgan formula with `s ≥ 1` literal leaves and depth `d ≥ 0`. Then for every `p ∈ (0,1)`, with `q = 2p/(1−p)` and `ρ ∼ R_p`,

`E_ρ[L_hf(h|ρ)] ≤ (q/2)√s + (q²/8) · d(d+2) · s`,

with the convention that constant formulas are allowed and `L_hf(h|ρ) = 0` when `h|ρ` is constant.

Proof. We may assume the formula `F` is constant-free (Fact 2.3; propagation does not increase `s` or `d`). If the root is simple under `ρ`, then `h|ρ` is a constant (cost `0`) or a literal (cost `1`); the latter has probability at most `(q/2)√s` by Lemma 6.1. If the root is complex, `L_hf(h|ρ) ≤ L(G_ρ) ≤ (d+1) · #{births}` by Lemma 6.3. By Lemma 6.3(b) and Lemma 6.2, an internal node `v` with subtrees of `s_1(v)`, `s_2(v)` leaves is a birth with probability at most `(q²/4)√(s_1(v) s_2(v)) ≤ (q²/8)(s_1(v) + s_2(v))`. Each leaf has at most `d` internal ancestors, so `Σ_v (s_1(v) + s_2(v)) ≤ d·s`. Hence

`E_ρ[L_hf(h|ρ)] ≤ (q/2)√s + (q²/8)(d+1) d s ≤ (q/2)√s + (q²/8) d(d+2) s`. ∎

Remark 6.4. The proof gives the slightly smaller factor `d(d+1)` in place of `d(d+2)`.

Lemma 6.5 (one-hole contexts in Kleene's logic). Let `C(z)` be a formula in which the variable `z` occurs at exactly one leaf, positively. Then, for all values in `T` of `z` and of the other variables,

`C(z) = C(0) ∨ (z ∧ C(1))`.

Proof. Induction along the path from the root to the leaf `z`, using that `(T, ∧, ∨)` is a distributive lattice with bottom `0` and top `1`. For `C(z) = z` the right side is `0 ∨ (z ∧ 1) = z`. If `C(z) = A ∧ C_1(z)`, then `A ∧ (C_1(0) ∨ (z ∧ C_1(1))) = (A ∧ C_1(0)) ∨ (z ∧ A ∧ C_1(1))`. If `C(z) = A ∨ C_1(z)`, then `(A ∨ C_1(0)) ∨ (z ∧ (A ∨ C_1(1))) = A ∨ C_1(0) ∨ (z ∧ A) ∨ (z ∧ C_1(1))` and `z ∧ A` is absorbed by `A`. Here `A` is an arbitrary element of `T` (the value of a side formula, which may contain negated literals). ∎

Lemma 6.6 (balancing with three-valued identities; Lean: `balance`, in a different parametrization, see DEVIATIONS.md). Let `F` be a constant-free formula with `n ≥ 1` leaves and let `ε ∈ (0, 1]`. There is a constant-free formula `F′` with `F′ =_T F`, `L(F′) ≤ n^{1+ε}` and depth at most `3(1 + 2^{1/ε} ln n)`.

Proof. Let `γ = 2^{−1/ε} ≤ 1/2`, so `2γ^ε = 1`. We define `F′` by recursion on `n`; for `n = 1` put `F′ = F`. Let `n ≥ 2`. Starting at the root, move to a child as long as that child has more than `(1−γ)n` leaves (at most one child does, since `γ ≤ 1/2`). Let `D` be the node where this stops. Then `L(D) > (1−γ)n ≥ 1`, so `D = D_1 ∘ D_2` is a gate with `L(D_1), L(D_2) ≤ (1−γ)n`, and the number of leaves outside `D` is `r = n − L(D) < γn`. Write `F = C[D]`. By Lemma 6.5,

`F =_T C(0) ∨ ((D_1 ∘ D_2) ∧ C(1))`.

Propagate constants in `C(0)` and `C(1)`; each becomes a constant or a constant-free formula with at most `r` leaves. Apply the recursion to `D_1`, `D_2` and to the non-constant ones among `C(0)`, `C(1)`, and propagate constants once more. The result `F′` is `=_T F`, and it is constant-free because `F` is not constant on `T` (Fact 2.3(ii)).

Size: with `a = L(D_1)`, `b = L(D_2)`, by induction `L(F′) ≤ a^{1+ε} + b^{1+ε} + 2r^{1+ε} ≤ (a + b) n^ε + 2r (γn)^ε = (a + b + r) n^ε = n^{1+ε}`.

Depth: each level of the recursion adds at most `3` to the depth and passes from `n` leaves to pieces with at most `(1−γ)n` leaves (note `r < γn ≤ (1−γ)n`). A level is entered only with at least `2` leaves, so the number of levels is at most `1 + ln(n)/(−ln(1−γ)) ≤ 1 + (ln n)/γ`. ∎

The recursion is the classical one (Brent, Spira; in this size–depth trade-off form Bonet and Buss [BB94]). The only point specific to our setting is that every step is an identity on `T`, not just on `B`, so the balanced formula computes the same three-valued function and is hazard-free if `F` is.

Theorem W (composition with parity, weak form; no external theorem; Lean: `theoremW : TheoremW`). There is an absolute constant `C > 0` such that for all integers `k, m ≥ 1` and every non-constant `f : {0,1}^k → {0,1}`,

`L_hf(f ◇ XOR_m) ≥ L_hf(f) · m² / 2^{C√(k + log₂(m+1))}`.

Proof. Let `h = f ◇ XOR_m`, `S = L_hf(f)`, `s = L_hf(h)` and `K = k + log₂(m+1) ≥ 2`. As in Step 1 of the proof of Theorem S, `s ≥ S`, and `L_hf(h|ρ) ≥ S` whenever `ρ` leaves a live variable in every block.

Case 1: `m ≤ 2 ln(2k)`. Using `(ln x)² ≤ x` for `x ≥ 1` and `log₂ k ≤ 2√k`, we get `m² ≤ 4 (ln 2k)² ≤ 8k ≤ 2^{3 + 2√k} ≤ 2^{5√K}`, so `S m² / 2^{5√K} ≤ S ≤ s`.

Case 2: `m > 2 ln(2k)`. Then `m ≥ 2`, `h` depends on at least two variables, so `s ≥ 2`. Let `p = ln(2k)/m < 1/2`, so `q = 2p/(1−p) < 4p`. Let `F` be a constant-free hazard-free formula for `h` with `s` leaves and apply Lemma 6.6 with `ε = 1/√(log₂ s) ∈ (0,1]`. With `w = √(log₂ s) ≥ 1`, the balanced formula `F′` is a hazard-free formula for `h` with

`s′ ≤ s · 2^w` leaves and depth `d′ ≤ 3 + 3 · 2^w ln s`.

As in Step 3 of the proof of Theorem S, the event that every block keeps a live variable has probability at least `1/2`. By Corollary W′ applied to `F′`, without conditioning,

`S/2 ≤ E_ρ[L_hf(h|ρ)] ≤ (q/2)√s′ + (q²/8) d′(d′+2) s′ ≤ 2p√s′ + 2p² (d′+1)² s′`.

If `2p√s′ ≥ S/4` then `p² s′ ≥ S²/64 ≥ S/64`; otherwise `p² s′ ≥ S/(8 (d′+1)²)`. In both cases `s′ ≥ S m² / [64 (ln 2k)² (d′+1)²]`. Since `ln s ≤ w² ≤ 2^{2w}`, we have `d′ + 1 ≤ 7 · 2^{3w}`, hence

`s ≥ S m² / [64 · 49 · (ln 2k)² · 2^{7w}]`.

By Facts 2.8, 2.9 and 2.10, `s ≤ L_hf(f) · L_hf(XOR_m) ≤ 4 k 3^k m²`, so `log₂ s ≤ 2 + log₂ k + k log₂ 3 + 2 log₂ m ≤ 5K` and `7w ≤ 16√K`. Also `64 · 49 < 2^{12}` and `(ln 2k)² ≤ 2k ≤ 2^{1 + 2√k}`. Altogether `s ≥ S m² / 2^{13 + 2√k + 16√K} ≥ S m² / 2^{31√K}`.

So `C = 31` works in both cases. ∎

Remark 6.7. The argument only uses `log₂ s`, so the loss in Theorem W can be written as `(ln 2k)² · 2^{O(√(log₂ L_hf(f ◇ XOR_m)))}`. Lemmas 6.1 and 6.2 follow the method of [FMT23].

Remark 6.8 (the size of the constant). Theorem W is an asymptotic statement. With a constant of the size obtained here it says more than two elementary bounds only for very large parameters. The elementary bounds are `L_hf(f ◇ XOR_m) ≥ L_hf(f)` (Step 1 of the proof of Theorem S) and `L_hf(f ◇ XOR_m) ≥ m²` (fix all blocks except one on whose value `f` depends, so that the restricted function is `XOR_m` or its negation, and use Facts 2.6, 2.7 and 2.9). The bound of Theorem W exceeds `max(L_hf(f), m²)` only if both `m²` and `L_hf(f)` exceed the loss factor `2^{C√(k + log₂(m+1))}`. For `C = 31` the condition on `m²` already forces `m > 2^{241}`, and, since `L_hf(f) ≤ k · 3^k` (Fact 2.10), the two conditions together force `k` to be larger than about `670`. For the constant `C = 40` of the machine-checked proof (Section 9) the corresponding thresholds are `m > 2^{400}` and `k` larger than about `1130`. We did not try to reduce the constant. Theorem S, whose loss is polylogarithmic, is not affected by this remark.

## 7. Sanity checks

A lower bound of this shape should be tested against cases where the answer is known.

(i) `f = XOR_k`. Then `f ◇ XOR_m = XOR_{km}` and `L_hf(XOR_{km}) = L(XOR_{km})` lies between `(km)²` and `4(km)²` (Fact 2.9). The right side of Theorem S is at most `4c (km)² < (km)²` because `c ≤ 1/(32 (ln 2)²) < 1/4`. No contradiction; the bound matches the upper bound `L(XOR_{km}) ≤ 4(km)²` up to the logarithmic factors.

(ii) The universal upper bound. For every non-constant `f`, `L_hf(f ◇ XOR_m) ≤ 4m² · L_hf(f)` (Facts 2.8, 2.9). The lower bounds of Theorems S and W never exceed it. So the theorems determine `L_hf(f ◇ XOR_m)` up to the stated loss, for every `f`.

(iii) Monotone `f`. For monotone non-constant `f`, `L_hf(f)` equals the monotone formula size `L_+(f)`. This is known ([IKLLMS19] for circuits; [Juk21]); for formulas the proof is short. (≤) A monotone formula is monotone in the truth order on `T`; if `f` is constant `b` on `Res(α)`, comparing `α` with its all-`0` and all-`1` completions gives `F(α) = b`. (≥) Let `F(x) = H(x, x̄)` be a constant-free hazard-free formula for `f`, with `H` a positive formula in `2k` variables, and let `F_+(x) = H(x, 1, …, 1)`. The map `ψ : T → B`, `ψ(0) = 0`, `ψ(u) = ψ(1) = 1`, is a lattice homomorphism. For `a ∈ B^k` let `α_i = u` if `a_i = 1` and `α_i = 0` if `a_i = 0`; then `ψ(α_i) = a_i` and `ψ(¬α_i) = 1`, so `ψ(F(α)) = F_+(a)`. If `f(a) = 0`, every resolution of `α` is below `a`, so `f~(α) = 0`, `F(α) = 0` and `F_+(a) = 0`. If `f(a) = 1`, then `F_+(a) ≥ H(a, ā) = 1`. So `F_+` computes `f`, and after constant propagation it is a monotone formula with at most `L(F)` leaves. The same argument shows `L_hf(f) ≥ L_+(f^▽)` for arbitrary `f`, where `f^▽(a) = max_{b ≤ a} f(b)` is the upward closure (compare [Juk21]).
For monotone `f`, Theorem S therefore reads `L_hf(f ◇ XOR_m) ≥ c · m² · L_+(f)/polylog`. This does not conflict with the existence of small non-monotone formulas for `f`: substituting parity formulas into a formula for `f` that has hazards yields a formula for `f ◇ XOR_m` that has hazards (embed a hazard of the outer formula in the first variable of each block, the others set to `0`).

(iv) Standard formulas. Running the proof of Theorem S with `L` in place of `L_hf` (any Boolean-equivalent simplification is then allowed) gives `L(f ◇ XOR_m) ≥ c · m² · L(f)/[(log₂ 2k)² (log₂ 2m)^{3/2}]`. With the parameters of Andreev's function, `k = log n`, `m = n/log n`, `L(f) = Ω(n/log log n)`, this is `Ω(n³/((log n)^{7/2} (log log n)³))`, which is exactly [Hås98, Theorem 8.1]. So the bound claims nothing beyond what shrinkage is known to give for standard formulas; for standard formulas the stronger statement with constant loss is known [Tal14, Lemma 7.1].

(v) A function with `L_hf` much larger than `L`. Let `PERM_r` on `k = r²` variables accept exactly the permutation matrices. It has a De Morgan formula with at most `2k^{3/2}` leaves (every row contains a `1`, and no column contains two `1`s). Its upward closure is the bipartite perfect matching function, whose monotone formula size is `2^{Ω(r)}` by the monotone depth lower bound of Raz and Wigderson [RW92]; so `L_hf(PERM_r) ≥ 2^{Ω(√k)}` by (iii). Then `L(PERM_r ◇ XOR_m) ≤ 8 k^{3/2} m²`, whereas Theorem S gives `L_hf(PERM_r ◇ XOR_m) ≥ c · m² · 2^{Ω(√k)}/polylog`, consistent with the upper bound `4m² · L_hf(PERM_r)`. It is worth separating, in such an example, what the restriction argument alone gives and what Theorem S adds: `L_hf(f ◇ XOR_m) ≥ L_hf(f)` already follows from a restriction (Step 1 of the proof of Theorem S), which accounts for the exponential part; Theorem S adds the factor `m²`, which the trivial transfer `L_hf ≥ L` cannot give when `L_hf(f)` is much larger than `L(f)`.

(vi) Degenerate parameters. For `m = 1` the theorems reduce to `L_hf(f) ≥ c′ L_hf(f)`. For `k = 1` they give `L(XOR_m) ≥ c m²/(log₂ 2m)^{3/2}`, weaker than Khrapchenko's bound.

## 8. Limits

What this note does not claim.

- The strong form (Theorem S, Corollary S′) relies on Theorem H, i.e. on [Hås98, Theorem 7.1] as a statement about the syntactically simplified formula. We did not re-verify its proof, and the machine-checked version of the strong form is conditional on a formal statement of Theorem H as a hypothesis (Section 9). Only Theorem W and Corollary W′ are proved without an external theorem.
- Theorem W is asymptotic. With the constants obtained (`C = 31` in Section 6, `C = 40` in the machine-checked proof) it exceeds the elementary bound `max(L_hf(f), m²)` only for very large `k` and `m` (Remark 6.8); we make no claim that it improves on known bounds for parameters of practical size. Theorem S does not have this limitation, but relies on Theorem H.
- We do not remove the factor `(log₂ 2m)^{3/2}`, and we do not substitute the bound of [Tal14] for Theorem H (Section 1.3, Remark 8.2).
- The principle behind Lemma R is not claimed as a contribution of this note (Section 1.3). Lemma R is also one-directional: it is false that Boolean-equivalent simplifications, or Boolean-equivalent rewritings that reduce the number of leaves, preserve hazard-freeness (Remark 3.2).
- Corollaries S′ and W′ require the convention `L_hf(constant) = 0`.
- We do not adapt the Karchmer–Wigderson structure theorem of Dinur and Meir to the hazard-free game; whether that proof can be adapted is not addressed. The affirmative answer given here is by shrinkage (status: as stated in the abstract; the strong form relies on Theorem H).
- The results are about formulas (trees) and about the inner function `XOR_m` only. Lemma R itself holds for circuits, but the shrinkage and charging arguments do not. Nothing is claimed about circuit size, about depth additivity, about the KRW conjecture, or about the hazard-free KRW conjectures of [LS25] (Conjectures 1.28 and 1.29 in arXiv version v3) for general inner functions.
- For Andreev's function the results give nothing beyond what is already noted in [LS25, Section 4.1]: since `size_F^u ≥ size_F`, the lower bound `Ω(n³/(log² n log log n))` of [Tal14] holds in the hazard-free setting. Using the known counting lower bound `max_f L_hf(f) ≥ max_f L(f) = Ω(2^k/log k)` for `k`-bit functions, the unconditional bound obtained by applying Theorem S to Andreev's function is weaker than this by logarithmic factors. (The maximum of `L_hf` over `k`-bit functions is not known; see the open problems in [LS25].)
- No priority claim is made (Section 1.3).

Remark 8.1 (the method). Any shrinkage or simplification argument for Boolean formulas in which every rewriting step is either a three-valued identity or an information-order refinement transfers to hazard-free formulas by Lemma R. Arguments that replace a subformula by a smaller Boolean-equivalent one, without control of the information order, do not transfer by this route.

Remark 8.2 (open point). We have not examined whether the proof of the logarithm-free shrinkage bound in [Tal14], or another proof of a bound of that type, can be read as producing a specific formula for `h|ρ` by refinements of the given one. If so, Lemma R would apply, and the logarithmic factor `(log₂ min(1/p, L))^{3/2}` in Corollary S′, and hence the factor `(log₂ 2m)^{3/2}` in Theorem S, would disappear. For standard formulas, [Tal14, Lemma 7.1] has no loss depending on `k` either; we do not know whether a hazard-free analogue of that lemma holds.

## 9. Formalization status

The argument has been formalized in Lean 4 with Mathlib (directory `lean/HazardFree/`, 41 files; the definitions and main statements are collected in `Statement.lean`). All formal theorems named below are free of `sorry` and depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). We use two labels. Machine-checked: the formal proof is accepted by Lean. Statement-level audit: the formal statement, with its definitions unfolded, has been compared with the statement of this note and with the sources, independently of the proof. For each item we state the scope; outside the stated scope nothing is claimed.

(1) The refinement part. Lemma R, the fact that each of Håstad's six rules is an information-order refinement and its closure under sequences of rule applications (Propositions 4.1 and 4.2), the fact that the simplified formula after a restriction is a hazard-free formula for the restricted function (Corollary 4.3, first sentence), the composition identity and the universal upper bound (Fact 2.8). Main formal theorems: `lemmaR`, `hastad_restrict_isHF`, `hfExt_compose`, `isHF_compose`. Machine-checked, with statement-level audit. Scope: formulas that are trees with negations at the leaves.

(2) The weak form. Theorem W and Corollary W′, unconditionally (`theoremW : TheoremW`, `corWPrime : CorWPrime`, statements in `Statement.lean`), and the same two statements for the syntax of [LS25] in which internal negations are allowed (`theoremW_sizeFu`, `corWPrime_raw`, using `sizeFu_eq_Lhf`). Machine-checked, with statement-level audit; no external theorem is assumed. The proofs are carried out entirely inside the proof assistant; the lemmas of Section 6 and the facts of Section 2 that they use are proved there and are not assumed.

(3) The quantity exactly as defined in [LS25] and the form of the question. The minimum number of leaves over hazard-free formulas whose leaves are input variables only (`sizeFuA`), its agreement with the other conventions for non-constant functions (`sizeFuA_eq_sizeFu`, `sizeFuA_eq_Lhf`), and the inequality in the form of the question of Section 1.1, that is, Theorem 7.3 with `size_F` replaced by `size_F^u` in all three places (`theoremW_question`, `theoremW_questionA`). These statements are unconditional. Machine-checked, with statement-level audit.

(4) The strong form, conditionally. Theorem S and Corollary S′ are machine-checked only as implications from a formal statement of Theorem H: `theoremS_of_hastad : HastadShrinkage → TheoremS` and `corSPrime_of_hastad : HastadShrinkage → CorSPrime` (statements in `Statement.lean`), together with variants in the quantities of [LS25]. Here `HastadShrinkage` is a hypothesis, not an axiom: it says that there is a constant `C_H > 0` such that, over every finite set of variables, every constant-free formula `F` with at least one leaf admits, for each restriction `ρ`, a formula `G(ρ)` reachable from `F|ρ` by applications of the formalized rules, with `Σ_ρ w_p(ρ) · L(G(ρ)) ≤ C_H · [p² (1 + (log₂ min(1/p, L(F)))^{3/2}) L(F) + p√L(F)]` for all `0 < p < 1`. Machine-checked only conditionally, as implications from this hypothesis; the formal statements (including `HastadShrinkage` itself, the variants in the quantities of [LS25], and the range `0 < p ≤ 1` in `CorSPrime`) have a statement-level audit. Scope and caveats:

- This is not an unconditional formal proof of Theorem S or Corollary S′. Theorem H itself is not formalized.
- That the hypothesis `HastadShrinkage` follows from [Hås98, Theorem 7.1] rests on one reading made outside Lean: that the simplification procedure of [Hås98, Section 3] is a sequence of applications of the formalized rules. The statement-level audit compared this reading with the author's version of [Hås98] and found that it holds.
- The hypothesis has been tested on a single instance only (it holds for a one-variable formula). This does not show that the hypothesis as a whole can be satisfied; that is the content of Håstad's theorem.

Layout. `Statement.lean` (imports Mathlib only) contains every definition used in the main formal statements, and the statements themselves as `Prop`s. `Challenge.lean` restates the main theorems on top of `Statement.lean` alone, with `sorry`. `Axioms.lean` checks that the proved theorems have exactly these types and prints their axioms.

How the formal statements read. In (1), (2) and (4) formulas are binary trees with negations at the leaves, and constant leaves are allowed. `L_hf(g)` is the least number of literal leaves of a formula that computes `g~` (an infimum over the natural numbers; every function of finitely many variables has such a formula). The restricted function `h|ρ` is regarded as a function of all the variables that ignores the fixed ones; that this gives the same `L_hf` as the function on the live variables alone is a formal theorem (`Lhf_restrictFn_eq_restrictSubFn`).

- `CorWPrime`: for every finite set of variables, every `h`, every formula `F` computing `h~` with `s` literal leaves and depth `d`, and every `0 < p < 1`, with `q = 2p/(1−p)`: `Σ_ρ w_p(ρ) · L_hf(h|ρ) ≤ (q/2)√s + (q²/8) · d(d+2) · s`. Here the sum is over all restrictions `ρ` and `w_p(ρ)` is the product, over the variables, of `p` for a live variable and `(1−p)/2` for a fixed one. So the expectation is a weighted finite sum, and no library of probability theory is used. (`h` is not required to be non-constant.)
- `TheoremW`: there is a real `C > 0` such that for all `k, m ≥ 1` and every non-constant `f : {0,1}^k → {0,1}`: `L_hf(f) · m² / 2^{C√(k + log₂(m+1))} ≤ L_hf(f ◇ XOR_m)`.
- `TheoremS`: there is a real `c > 0` such that for all `k, m ≥ 1` and every non-constant `f : {0,1}^k → {0,1}`: `c · m² · L_hf(f) / [(log₂ 2k)² (log₂ 2m)^{3/2}] ≤ L_hf(f ◇ XOR_m)`. `CorSPrime` is Corollary S′ with the expectation written as the same weighted finite sum, for `0 < p ≤ 1`.

The constant. The witness in the machine-checked proof of Theorem W is `C = 40`, not the `C = 31` of Section 6. The formal proof rearranges three steps of the argument (the counting in the balancing recursion, the choice of the restriction parameter, and the form of the probability and charging lemmas) into a form that is convenient in Lean, and this changes the constant. Both are proofs of the same statement, which asserts only the existence of `C`. For what constants of this size mean, see Remark 6.8.

Outside the formalization, or not established by it:

- an unconditional formal proof of Theorem S or Corollary S′;
- circuits (directed acyclic graphs); all formal statements are about trees;
- for trees with internal negations, the equivalence between "has no hazard" and "computes the hazard-free extension" (it is a formal theorem for trees with negations at the leaves; for the general syntax we rely on the definition as stated in [LS25]);
- a lower bound `L(XOR_m) ≥ m²` (Khrapchenko's theorem is not formalized; the formal statement in the form of the question uses only the upper bound on `L_hf(XOR_m)`);
- the comparison with the typeset journal versions of [Hås98] and [LS25]; the formal statements were compared with the author's version of [Hås98] and with the arXiv version of [LS25];
- whether the proof of Dinur and Meir adapts to the hazard-free setting, which the formalization does not address.

The formalization shows that the formal statements listed in (1)–(4) hold in the stated scopes. It does not by itself show that the question of [LS25] was open, and we draw no conclusion of that kind from it.

## 10. How this note was checked

The derivations were developed with AI assistance (Claude by Anthropic). The statements and proofs were checked by independent adversarial checks by AI agents of the same model family and by a cross-family check (Gemini by Google), which included exhaustive computer checks of small cases; the standalone verifier `verify.py` in this repository repeats checks of this kind independently. The Lean formalization and its statement-level audit are described in Section 9. No human expert has reviewed the proofs, and the note is not peer-reviewed. In our literature search we did not find a published statement answering the question of [LS25] quoted in Section 1.1; we make no priority claim.

## References

Sources were consulted in the following versions: [Hås98] in the author's version (numbering of the author's version), [LS25] in arXiv version v3, [Tal14] in ECCC TR14-048, Revision 1. The remaining entries are cited bibliographically.

- [BB94] M. L. Bonet, S. R. Buss. Size-depth tradeoffs for Boolean formulae. Information Processing Letters 49(3) (1994), 151–155. doi:10.1016/0020-0190(94)90093-0.
- [DM18] I. Dinur, O. Meir. Toward the KRW composition conjecture: cubic formula lower bounds via communication complexity. Computational Complexity 27(3) (2018), 375–462. doi:10.1007/s00037-017-0159-x.
- [FMT23] Y. Filmus, O. Meir, A. Tal. Shrinkage under random projections, and cubic formula lower bounds for AC0. Theory of Computing 19, Article 7 (2023), 1–51. doi:10.4086/toc.2023.v019a007.
- [Hås98] J. Håstad. The shrinkage exponent of de Morgan formulas is 2. SIAM Journal on Computing 27(1) (1998), 48–64. doi:10.1137/S0097539794261556. (Quoted from the author's version, with its numbering.)
- [IKLLMS19] C. Ikenmeyer, B. Komarath, C. Lenzen, V. Lysikov, A. Mokhov, K. Sreenivasaiah. On the complexity of hazard-free circuits. Journal of the ACM 66(4) (2019), Article 25, 20 pp. doi:10.1145/3320123. Preliminary version: STOC 2018, 878–889.
- [IKS23] C. Ikenmeyer, B. Komarath, N. Saurabh. Karchmer–Wigderson games for hazard-free computation. ITCS 2023, LIPIcs 251, 74:1–74:25. doi:10.4230/LIPIcs.ITCS.2023.74.
- [Juk21] S. Jukna. Notes on hazard-free circuits. SIAM Journal on Discrete Mathematics 35(2) (2021), 770–787. doi:10.1137/20M1355240; arXiv:2012.10976.
- [Khr71] V. M. Khrapchenko. Complexity of the realization of a linear function in the class of Π-circuits. Mat. Zametki 9(1) (1971), 35–40.
- [Kun92] Kung. Hazard-non-increasing gate-level optimization algorithms. Proc. IEEE/ACM International Conference on Computer-Aided Design (ICCAD 1992), 631–634. doi:10.1109/ICCAD.1992.279300.
- [LS25] L. London Arazi, A. Shpilka. On the complexity of hazard-free formulas. arXiv:2411.09026 (quoted from v3, with the numbering of v3); ICALP 2025, LIPIcs 334, 115; journal version ACM Transactions on Computation Theory 18(2), Article 17 (2026), doi:10.1145/3811821.
- [Muk72] M. Mukaidono. On the B-ternary logical function — a ternary logic considering ambiguity. Systems, Computers, Controls 3(3) (1972), 27–36.
- [RW92] R. Raz, A. Wigderson. Monotone circuits for matching require linear depth. Journal of the ACM 39(3) (1992), 736–744. doi:10.1145/146637.146684.
- [Ros19] B. Rossman. Lecture notes for CSC2429/MAT1304, Lecture 2 (2019). [lecture notes, not refereed]
- [Tal14] A. Tal. Shrinkage of de Morgan formulae by spectral techniques. ECCC TR14-048, Revision 1 (2016). (Theorem 1.2, Lemma 7.1 and the bound for Andreev's function are quoted from this version; the original ECCC report TR14-048 has a different title and does not contain Lemma 7.1.)
- [Tal14a] A. Tal. Shrinkage of De Morgan formulae by spectral techniques. FOCS 2014, 551–560. doi:10.1109/FOCS.2014.65. (Conference version of [Tal14].)
- [Ung69] S. H. Unger. Asynchronous Sequential Switching Circuits. Wiley-Interscience, 1969.

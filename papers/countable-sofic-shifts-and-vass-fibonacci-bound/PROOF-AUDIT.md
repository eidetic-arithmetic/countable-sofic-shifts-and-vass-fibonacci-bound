# Proof Audit: Decidability of Conjugacy for Countable Sofic Shifts and the Sharp Fibonacci Bound for Counter Systems

All part, section, theorem, proposition, lemma, corollary, example, figure, equation, and page numbers below refer to the compiled standalone manuscript `Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.pdf` (58 pages).

- **[C]** Cited classical published result from the bibliography (`[1]`–`[25]`). Every theorem in the manuscript is completely unconditional and cites no internal, private, or unreleased material.
- **[W]** Complete written proof in the paper.
- **[L] Companion Lean 4.36.0 library (`Lean/SoficShiftsAndVASS/`):** Verified **48-declaration** Lean 4.36.0 + Mathlib v4.36.0 library (36 unconditional algebraic, combinatorial, dynamical, and VASS-execution theorems across `FibonacciBound.lean`, `CounterSystems.lean`, `ContextRing.lean`, and `SoficShifts.lean`, plus 12 curated headline wrapper declarations in `Paper.lean` that directly call those unconditional proofs; zero `sorry`, zero custom axioms, zero placeholder hypothesis structures, standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` only, verified by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt`). The full automata-theoretic, topological, linear-programming, and graph-theoretic proofs remain on paper (`[W]`).
- **[V] Independent Python verification (`scripts/verify_sofic_and_vass.py`):** Exact standard-library integer and rational arithmetic verifier (logged in `scripts/VERIFICATION-LOG.txt`) checking three-loop sliding-block encoders/decoders on 8,076 bidirectional windows, finite-type 2-block recoding conjugacy on 67 edge graphs, hidden-state countable sofic shifts and uncountable SCC rejection, exact rational-arithmetic degree computation for $d = 1, \dots, 7$, the 105-step Figure 1 execution at $m = 4$, and compressed execution witnesses through $d = 16$.

## Headline Main Theorems (Section 1.2)

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem A (Conjugacy, finite-type complexity, and window bounds for countable sofic shifts, p. 4) | [W] | **Unconditional**; summarizes Theorem 4.1, Corollary 4.2, Proposition 4.3, Theorem 5.1, and Theorem 5.3; algebraic and dynamical core machine-checked in `ContextRing.lean`, `SoficShifts.lean`, and `Paper.lean` (`theorem_A_*`). |
| Theorem B (Surjunctivity, injunctivity, and the Moore property for countable sofic shifts, p. 5) | [W] | **Unconditional**; summarizes Theorems 6.1, 6.2, and 6.3; algebraic commutation/balance core and conjugacy invariance machine-checked in `ContextRing.lean`, `SoficShifts.lean`, and `Paper.lean` (`theorem_B_*`). |
| Theorem C (Signed records, finite-to-one maps, embeddings, omission monoids, and factors, p. 6) | [W] | **Unconditional**; summarizes Theorems 7.1, 7.3, 7.4, 7.5, 7.7, 7.8, 7.9, 7.11, and 7.12 and Corollary 7.6; gap-product recovery uniqueness machine-checked in `ContextRing.lean` and `Paper.lean` (`theorem_C_gap_product_unique`). |
| Theorem D (Two-end growth dichotomy for counter systems, p. 6) | [W] | **Unconditional**; summarizes Theorem 8.2 (using Lemmas 8.1 and 8.3); polynomial-time rational LP degree algorithm independently tested in `scripts/verify_sofic_and_vass.py` for $d = 1, \dots, 7$. |
| Theorem E (Sharp Fibonacci bound for counter systems and strongly connected VASS, p. 7) | [W] | **Unconditional**; summarizes Theorem 9.1 (using Lemmas 9.2 and 9.3 and Example 9.4 / Figure 1); Fibonacci rank-update induction, strict improvement $f_{d+1} < 2^d$ ($d \ge 3$), complete step-by-step soundness of the 4-counter VASS `vass4` (including the 105-step witness and $\Omega(m^5)$ lower bound), and all-dimension sweep scale lower bounds machine-checked in `FibonacciBound.lean`, `CounterSystems.lean`, and `Paper.lean` (`theorem_E_*`). |

## Part I: Countable Sofic Shifts (Sections 2–7)

### Section 2: Distant Contexts, Exact Splitting, and Height

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma 2.1 (Transport of contexts, p. 11) | [W] | Unconditional; bi-infinite cut stability under sliding-block conjugacies and finite-order shift equivariance (`[21]`, `[1]`, `[7]`). |
| Lemma 2.2 (Exact splitting, p. 11) | [W] | Unconditional; unique factorization $\cls{x} = \cls{x_L}\cls{x_R}$ across any cut in a trimmed right-resolving presentation. |

### Section 3: Two-Cut Counting and the One-Boundary Lemma

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma 3.1 (One-Boundary Lemma, p. 13) | [W] | Unconditional; inclusion–exclusion over $B + 1$ interior cuts in $\Zzero[\cC_X]$; underlying alternating-sum cancellation identity $\sum_{\varnothing \ne S \subseteq \{0,\dots,B\}} (-1)^{|S|-1} D(\min S) = D(B)$ machine-checked in `SoficShifts.lean` (`alternating_min_sum_eq_last`) and `Paper.lean` (`theorem_A_one_boundary_cancellation`). |
| Equations (3.4)–(3.7) (One-step operator $N_X$ and cut-convention transport, pp. 14–15) | [W] | Unconditional; invertibility of $1 + J$, equivalence-relation properties of $N_Y \tau(R) = R N_X$, and cut-convention transport (3.7) machine-checked in `ContextRing.lean` (`one_add_isUnit`, `stepConj_refl`, `stepConj_trans`, `stepConj_symm`, `stepConj_change_convention`). |

### Section 4: Reconstruction of Conjugacies and the Finite-Type Decision Test

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 4.1 (Conjugacy of countable sofic shifts, p. 15) | [W] | Unconditional; height-by-height reconstruction realizing every integral solution $R \in 1 + J$ of $N_Y \tau(R) = R N_X$ (eq. (4.1)) via Smith normal form (`[12]`); exact height-$m$ deficit balance (eq. (4.3)), residual $\tau$-invariance (Section 4.3), and cycle-sum annihilation machine-checked in `ContextRing.lean` (`exact_deficit_balance`, `residual_tau_invariant`, `cycle_sum_one_sub_tau`). |
| Corollary 4.2 (Finite-type $\mathrm{NP}$ decision test, p. 19) | [W] | Unconditional; specialization of Theorem 4.1 to edge graphs via incidence algebras and Kannan–Bachem (`[12]`), independently tested on 67 edge graphs in `scripts/verify_sofic_and_vass.py`. |
| Proposition 4.3 (Dimension triple identification, p. 19) | [W] | Unconditional; recovers Krieger's ordered dimension triple (`[16]`, `[4]`, `[14]`, `[3]`) on countable SFTs. |

### Section 5: Optimal Sliding-Block Radius and General Window Bounds

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 5.1 (Optimal radius for three-loop shifts, p. 20) | [W] | Unconditional; exact conjugacy criterion $\gcd(a, b) \mid (c' - c)$ and optimal radius formula; $3 \times 3$ unitriangular criterion (eq. (1.2)) and $(6, 10)$ parity instantiation machine-checked in `ContextRing.lean` (`three_loop_conjugacy_iff`, `three_loop_6_10_parity`), and local rules verified on 8,076 windows in `scripts/verify_sofic_and_vass.py`. |
| Example 5.2 (Optimal radius for $(a,b,c,c') = (6,10,0,2)$, p. 21) | [W] | Unconditional; explicit $L^* = 1$ calculation, also verified in `scripts/verify_sofic_and_vass.py` (1,376 windows). |
| Theorem 5.3 (Window bounds and decision complexity, p. 22) | [W] | Unconditional; $2^{\poly(n)}$ SFT upper bound, $2^{k-1} - k$ lower bound, and $2^{2^{\poly(n)}}$ / $\mathrm{NEXP}$ sofic upper bound via Lemma 5.4 and Kannan–Bachem (`[12]`). |
| Lemma 5.4 (Radius recurrence in height induction, p. 23) | [W] | Unconditional; parallel discrepancy distribution across $B$-separated blocks. |

### Section 6: Surjunctivity, Injunctivity, and the Moore Property

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 6.1 (Characterization and decidability of surjunctivity, p. 25) | [W] | Unconditional; linear feasibility test (eq. (6.1)) via exterior companion filtration $I_j$; full-period commutation law and $(j+1)$-st power terminal balance (eq. (6.8)) machine-checked in `ContextRing.lean` (`surjunctivity_commutation_and_balance`), and conjugacy invariance of surjunctivity machine-checked in `SoficShifts.lean` (`ShiftConjugacy.surjunctive_iff`). |
| Theorem 6.2 (Arbitrary finite fibre fusion in rank-four Myhill shifts, p. 29) | [W] | Unconditional; explicit single-periodic-point, at-most-three-mark Myhill shift with radius-$1$ surjective endomorphism having a fibre of arbitrary size $s \ge 2$ (`[6]`, `[9]`). |
| Theorem 6.3 (Characterization and decidability of injunctivity and the Moore property, p. 30) | [W] | Unconditional; linear feasibility over terminal duplications and nonterminal divisions $\cV$ (eq. (6.11)), proved via Lemmas 6.4 and 6.5. |
| Lemma 6.4 (Lifting successful lists, p. 31) | [W] | Unconditional; preimage-list existence from surjectivity on $X_j$. |
| Lemma 6.5 (Reflection of periodic intervals and bounded fibres, p. 31) | [W] | Unconditional; compactness of the full shift and periodic-tail locking. |

### Section 7: Signed Records, Maps, Embeddings, Omission Monoids, and Factors

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 7.1 (Realization of signed step records, p. 34) | [W] | Unconditional; minimum-gap mark shift realizing every $N \in 1 + J_{\cS}$ with positive height-$1$ cycle sums (eq. (7.1)); uniqueness of recovery from the gap-$g$ product $A_g = (N - 1)\tau(N)\cdots\tau^g(N)$ (eq. (7.2)) machine-checked in `ContextRing.lean` (`gapProduct_injective`) and `Paper.lean` (`theorem_C_gap_product_unique`). |
| Lemma 7.2 (Componentwise multiplication of fibres, p. 36) | [W] | Unconditional; pair-ring factorization of finite-to-one maps. |
| Theorem 7.3 (Classification of finite-to-one maps, p. 36) | [W] | Unconditional; fibre-sum table conjugacy invariant via Lemma 7.2. |
| Theorem 7.4 (Simultaneous realization of finite-to-one maps, p. 37) | [W] | Unconditional; finite candidate tables and quadratic integer realizability. |
| Theorem 7.5 (Decidability of embedding, p. 38) | [W] | Unconditional; linearization of Theorem 7.4 for $1$-to-$1$ maps (eq. (7.7)) via integer linear programming (`[19]`, `[10]`). |
| Corollary 7.6 ($\mathrm{NP}$-completeness of countable SFT embedding, p. 39) | [W] | Unconditional; $\mathrm{NP}$ membership from Theorem 7.5 and hardness from `[13]`, `[21]`. |
| Theorem 7.7 (Composition law of cofinite-in-orbits embeddings, p. 39) | [W] | Unconditional; effectively finitely generated omission submonoid $\Gamma \cap (\N^{\cO} \rtimes F)$. |
| Theorem 7.8 (Realization of arbitrary lattice positive-orthant monoids, p. 40) | [W] | Unconditional; explicit countable sofic realization (and binary coding) achieving exact omission monoid $L \cap \N^r$. |
| Theorem 7.9 (Bounded restriction of an arbitrary factor map, p. 41) | [W] | Unconditional; bounded-fibre sofic restriction $Z \subseteq X$ with $\#(Z \cap f^{-1}(y)) \le |\cC_X \setminus \{0\}|^{\max(1, h_Y)}$ via Lemma 7.10. |
| Lemma 7.10 (Extension at a cut, p. 42) | [W] | Unconditional; forward-class gluing preserving boundedness of fibres. |
| Theorem 7.11 (Quadratic arithmetic criterion for arbitrary factor maps, p. 43) | [W] | Unconditional; combines Theorems 7.4 and 7.9. |
| Theorem 7.12 (Decidability through Cantor–Bendixson rank three, p. 44) | [W] | Unconditional; linearization of eq. (7.17) at height $\le 2$, deciding arbitrary factors, pre-injective maps, bounded-fibre maps, and the Myhill property through rank three. |

## Part II: Two-End Counter Systems and the Sharp Fibonacci Bound for VASS (Sections 8–9)

### Section 8: Two-End Counter Systems and the Logarithmic–Polynomial Dichotomy

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Lemma 8.1 (Balance criterion, p. 45) | [W] | Unconditional; Farkas duality characterizing bounded-change zero-cost components (`[5]`, `[25]`). |
| Theorem 8.2 (Two-end growth dichotomy, p. 46) | [W] | Unconditional; nested LP sequence, geometric doubling for $O(\log(2+N))$, and nested Euler tours with Lemma 8.3 for $\Theta(N^{1/s})$; polynomial-time rational LP degree computation verified in `scripts/verify_sofic_and_vass.py` for $d = 1, \dots, 7$. |
| Lemma 8.3 (Interior deficit bound, p. 49) | [W] | Unconditional; prefix stock deficit control for buffered nested Euler tours. |

### Section 9: The Sharp Fibonacci Bound for Counter Systems and VASS

| Claim | Status | Dependencies / Notes on fidelity |
| --- | --- | --- |
| Theorem 9.1 (Sharp Fibonacci dimension bound, p. 50) | [W] | Unconditional; upper bound $s \le f_{d+1}$ via Lemmas 9.2–9.3, eq. (9.6), and Section 9.2.1; sharp unit-increment construction in Section 9.3 and strongly connected VASS reduction in Section 9.4. Core Fibonacci induction, strict improvement over $2^d$ ($d \ge 3$), complete 4-counter VASS witness, and all-dimension sweep scale lower bounds machine-checked in `FibonacciBound.lean`, `CounterSystems.lean`, and `Paper.lean`. |
| Lemma 9.2 (One dimension is already consumed, p. 51) | [W] | Unconditional; linear-algebraic rank drop across the dual filtration $U_l$. |
| Lemma 9.3 (Component visit bound, p. 52) | [W] | Unconditional; induction bounding SCC visit counts and establishing eq. (9.5) and the critical level-gap inequality $l \le T_{l-1}$ (eq. (9.6)). |
| Example 9.4 & Figure 1 (Four counters, sharp degree five, pp. 55–56) | [W], [L], [V] | Unconditional; unit increments, strong connectivity, general $k \ge 2$ feasible run of exact length $m(m+1) + 1 + r(r(m+1)+1)$, $m = 4$ specialization ($105$ steps from stock $17$), and $64 L \ge m^5$ ($k \ge 4$) all fully machine-checked in `CounterSystems.lean` (`vass4_*`) and independently checked in `scripts/verify_sofic_and_vass.py`. |

## Paper-to-Lean Map (All 48 Audited Declarations)

Every declaration below is audited by `Lean/Audit.lean` and recorded in `Lean/AXIOM-AUDIT.txt` using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`). All 48 declarations are unconditional theorems (36 core theorems in four library modules plus 12 curated wrapper declarations in `Paper.lean`).

| # | Lean declaration (`SoficShiftsAndVASS.*`) | Module | Paper reference | Scope / Fidelity |
| --- | --- | --- | --- | --- |
| 1 | `fib_values_one_to_nine` | `FibonacciBound.lean` | Theorem E (p. 7), Theorem 9.1 (p. 50) | Exact degree values $f_2, \dots, f_{10} = 1, 2, 3, 5, 8, 13, 21, 34, 55$. |
| 2 | `fib_le_two_pow` | `FibonacciBound.lean` | Theorem E (p. 7) | $f_{d+1} \le 2^d$ for all $d \in \N$. |
| 3 | `fib_lt_two_pow_of_ge_three` | `FibonacciBound.lean` | Theorem E (p. 7) | Strict improvement $f_{d+1} < 2^d$ over Zuleger's bound for all $d \ge 3$. |
| 4 | `fib_step_bound` | `FibonacciBound.lean` | Section 9.2.1 (p. 54) | Exact rank-update inequality $m f_{j+1} + f_j \le f_{j+m+1}$ and $(m-1) f_{j+1} + f_j \le f_{j+m}$ for $m \ge 1$. |
| 5 | `fib_step_eq_two` | `FibonacciBound.lean` | Section 9.2.1 (p. 54) | Exact equality at multiplicity $m = 2$, explaining paired-counter sharpness. |
| 6 | `critical_trace_fib_bound` | `FibonacciBound.lean` | Section 9.2.1, eq. (9.6) (pp. 53–54) | Inductive Fibonacci bound $(T, S) \le (f_{d+1}, f_d)$ along any valid critical-level trace of dimension $\le d$. |
| 7 | `final_degree_le_fib` | `FibonacciBound.lean` | Theorem 9.1, eq. (9.1) (pp. 50, 54) | Final polynomial degree $s \le f_{d+1}$ for any $d \ge 1$ and valid trace of dimension $\le d$. |
| 8 | `phaseExp_eq_fib` | `FibonacciBound.lean` | Section 9.3, eq. (9.7) (p. 54) | Exact identification $p_j = f_{2j-1}$ for all $j \ge 1$. |
| 9 | `phaseExp_sum_eq_fib` | `FibonacciBound.lean` | Section 9.3, eq. (9.7) (p. 54) | Exact partial-sum identity $\sum_{i=1}^j p_i = f_{2j}$ for all $j \ge 1$. |
| 10 | `extremal_degree_even` | `FibonacciBound.lean` | Section 9.3 (p. 54) | Even dimension $d = 2h$: $p_{h+1} = f_{2h+1} = f_{d+1}$. |
| 11 | `extremal_degree_odd` | `FibonacciBound.lean` | Section 9.3 (p. 54) | Odd dimension $d = 2h+1$: $p_{h+1} + \sum_{i=1}^h p_i = f_{2h+2} = f_{d+1}$. |
| 12 | `vass4_unit_increments` | `CounterSystems.lean` | Example 9.4 & Figure 1 (pp. 55–56) | Every transition of the 6-state, 4-counter VASS `vass4` lies in $\{-1, 0, 1\}^4$. |
| 13 | `vass4_strongly_connected` | `CounterSystems.lean` | Example 9.4 & Figure 1 (pp. 55–56) | The control graph of `vass4` is strongly connected. |
| 14 | `vass4_degree_five_witness` | `CounterSystems.lean` | Example 9.4 & Figure 1 (pp. 55–56) | Step-by-step sound nonnegative execution of `vass4` from $(4m+1, 0, 0, 0)$ of exact length $m(m+1) + 1 + r(r(m+1)+1)$ for all $m = 2k \ge 4$. |
| 15 | `vass4_m4_exact_105` | `CounterSystems.lean` | Example 9.4 (p. 55) | Concrete specialization at $m = 4$: $105$ valid nonnegative steps from $(17, 0, 0, 0)$. |
| 16 | `vass4_quintic_lower_bound` | `CounterSystems.lean` | Example 9.4 (p. 55) | Exact quintic lower bound $m^5 \le 64 L$ for all $k \ge 4$ ($m = 2k \ge 8$). |
| 17 | `rScale_ge_pow` | `CounterSystems.lean` | Section 9.3 (p. 54) | Extremal scale lower bounds $r_j(8m) \ge 8 m^{p_j}$ and $\prod_{i=1}^j r_i(8m) \ge 8 m^{f_{2j}}$. |
| 18 | `extremal_length_ge_pow_even` | `CounterSystems.lean` | Section 9.3 (p. 54) | Even dimension $d = 2h$: sweep length lower bound $\ge m^{f_{2h+1}}$. |
| 19 | `extremal_length_ge_pow_odd` | `CounterSystems.lean` | Section 9.3 (p. 54) | Odd dimension $d = 2h+1$: sweep length lower bound $\ge m^{f_{2h+2}}$. |
| 20 | `ContextAlgebra.one_add_isUnit` | `ContextRing.lean` | Section 3.1 (p. 13) | Every $1 + u$ ($u \in J$) is a unit in a nilpotent context algebra via finite geometric sum. |
| 21 | `ContextAlgebra.stepConj_refl` | `ContextRing.lean` | Section 3.2, eq. (3.6) (p. 15) | Reflexivity of twisted conjugacy $N_Y \tau(R) = R N_X$. |
| 22 | `ContextAlgebra.stepConj_trans` | `ContextRing.lean` | Section 3.2, eq. (3.6) (p. 15) | Transitivity (composition) of twisted conjugacy $N_Y \tau(R) = R N_X$. |
| 23 | `ContextAlgebra.stepConj_symm` | `ContextRing.lean` | Section 3.2, eq. (3.6) (p. 15) | Symmetry (inversion in $1 + J$) of twisted conjugacy. |
| 24 | `ContextAlgebra.stepConj_change_convention` | `ContextRing.lean` | Section 3.2, eq. (3.7) (p. 15) | Exact invariance of twisted conjugacy under cut-convention changes $N \mapsto A N \tau(A)^{-1}$. |
| 25 | `ContextAlgebra.exact_deficit_balance` | `ContextRing.lean` | Section 4.2, eq. (4.3) (p. 17) | Exact height-$m$ deficit balance $(\Delta_Y - \Delta_X) \equiv (U - U_*) - \tau(U - U_*) \pmod{J^{m+1}}$. |
| 26 | `ContextAlgebra.residual_tau_invariant` | `ContextRing.lean` | Section 4.3 (p. 17) | Residual $\tau$-invariance of $U - U_1 \pmod{J^{m+1}}$ when $U \equiv U_1 \pmod{J^m}$. |
| 27 | `ContextAlgebra.cycle_sum_one_sub_tau` | `ContextRing.lean` | Section 4.3 (p. 17) | Vanishing of $\sum_{k=0}^{s-1} \tau^k(w - \tau w)$ along any $\tau$-cycle of period $s$. |
| 28 | `ContextAlgebra.surjunctivity_commutation_and_balance` | `ContextRing.lean` | Section 6.1.2, eqs. (6.6)–(6.8) (p. 27) | Commutation law $\mu(Wv) = \mu(vW)$ and terminal power commutator vanishing $\mu(U W^{j+1} U^{-1} - W^{j+1}) = 0$. |
| 29 | `ContextAlgebra.gapProduct_injective` | `ContextRing.lean` | Theorem 7.1, eq. (7.2) (pp. 34–35) | Unique recovery of $N \in 1 + J$ from the gap-$g$ mark product $A_g(N) = (N - 1)\tau(N)\cdots\tau^g(N)$. |
| 30 | `three_loop_conjugacy_iff` | `ContextRing.lean` | Section 1.3, eq. (1.2) (p. 7); Theorem 5.1 (p. 20) | Exact $3 \times 3$ unitriangular solvability $\exists R,\ N_{c'} R = R N_c \iff \gcd(a, b) \mid (c' - c)$. |
| 31 | `three_loop_6_10_parity` | `ContextRing.lean` | Section 1.3 (p. 7); Example 5.2 (p. 21) | Concrete $(a, b) = (6, 10)$ parity separation: $c' = 2$ solvable, $c' = 1$ unsolvable. |
| 32 | `SlidingBlockCode.commutes_shiftRight` | `SoficShifts.lean` | Section 1.2 (p. 4) | Every sliding-block code commutes with right translation $T$. |
| 33 | `SlidingBlockCode.commutes_shiftRight_iter` | `SoficShifts.lean` | Section 1.2 (p. 4) | Every sliding-block code commutes with all iterates $T^k$. |
| 34 | `ShiftConjugacy.periodicEquiv` | `SoficShifts.lean` | Section 2.1 (p. 9) | A shift conjugacy induces a bijection on $p$-periodic points for every period $p$. |
| 35 | `ShiftConjugacy.surjunctive_iff` | `SoficShifts.lean` | Section 6.1 (p. 25) | Surjunctivity is a topological conjugacy invariant of two-sided subshifts. |
| 36 | `alternating_min_sum_eq_last` | `SoficShifts.lean` | Lemma 3.1 (p. 13) | Exact alternating-sum identity $\sum_{\varnothing \ne S \subseteq \{0,\dots,B\}} (-1)^{|S|-1} D(\min S) = D(B)$. |
| 37 | `Paper.theorem_A_one_boundary_cancellation` | `Paper.lean` | Theorem A (p. 4), Lemma 3.1 (p. 13) | Curated wrapper calling #36 (`alternating_min_sum_eq_last`). |
| 38 | `Paper.theorem_A_cut_convention_invariance` | `Paper.lean` | Theorem A (p. 4), eq. (3.7) (p. 15) | Curated wrapper calling #24 (`stepConj_change_convention`). |
| 39 | `Paper.theorem_A_exact_deficit_balance` | `Paper.lean` | Theorem A (p. 4), eq. (4.3) (p. 17) | Curated wrapper calling #25 (`exact_deficit_balance`). |
| 40 | `Paper.theorem_A_three_loop_criterion` | `Paper.lean` | Theorem A(iii) (p. 5), eq. (1.2) (p. 7) | Curated wrapper calling #30 (`three_loop_conjugacy_iff`). |
| 41 | `Paper.theorem_A_periodic_invariance` | `Paper.lean` | Theorem A (p. 4), Section 2.1 (p. 9) | Curated wrapper calling #34 (`ShiftConjugacy.periodicEquiv`). |
| 42 | `Paper.theorem_B_surjunctivity_balance` | `Paper.lean` | Theorem B(i) (p. 5), eq. (6.8) (p. 27) | Curated wrapper calling #28 (`surjunctivity_commutation_and_balance`). |
| 43 | `Paper.theorem_B_surjunctivity_conjugacy_invariant` | `Paper.lean` | Theorem B(i) (p. 5), Section 6.1 (p. 25) | Curated wrapper calling #35 (`ShiftConjugacy.surjunctive_iff`). |
| 44 | `Paper.theorem_C_gap_product_unique` | `Paper.lean` | Theorem C(i) (p. 6), eq. (7.2) (p. 34) | Curated wrapper calling #29 (`gapProduct_injective`). |
| 45 | `Paper.theorem_E_fibonacci_upper_bound` | `Paper.lean` | Theorem E(i)–(ii) (p. 7), Theorem 9.1 (p. 50) | Curated wrapper calling #7 (`final_degree_le_fib`). |
| 46 | `Paper.theorem_E_improves_zuleger` | `Paper.lean` | Theorem E(ii) (p. 7) | Curated wrapper calling #3 (`fib_lt_two_pow_of_ge_three`). |
| 47 | `Paper.theorem_E_vass4_sharp_degree_five` | `Paper.lean` | Theorem E(ii) (p. 7), Example 9.4 (p. 55) | Curated wrapper bundling #12–#16 (`vass4_*`). |
| 48 | `Paper.theorem_E_extremal_all_dimensions` | `Paper.lean` | Theorem E(ii) (p. 7), Section 9.3 (p. 54) | Curated wrapper bundling #18–#19 (`extremal_length_ge_pow_*`). |

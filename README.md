# Decidability of Conjugacy for Countable Sofic Shifts and the Sharp Fibonacci Bound for Counter Systems

A 58-page monograph, companion Lean 4.36.0 + Mathlib v4.36.0 library, and exact standard-library Python verifier establishing two unconditional structural and algorithmic classification theorems for finite-state dynamical systems governed by two-sided boundary constraints: (I) decidability of topological conjugacy, surjunctivity, injunctivity, the Moore property, and embedding for countable two-sided sofic shifts at all Cantor–Bendixson ranks, together with signed-record realization, omission monoids, bounded factor restrictions, and rank-three factor/Myhill decidability; and (II) an exact two-end logarithmic–polynomial growth dichotomy for counter systems and the sharp Fibonacci polynomial-degree bound $s \le f_{d+1}$ for $d$-counter systems and strongly connected $d$-dimensional vector addition systems with states (VASS), improving Zuleger's $2^d$ bound for all $d \ge 3$ and attained by strongly connected unit-increment VASS in every dimension $d \ge 1$.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 58 pp.)](papers/countable-sofic-shifts-and-vass-fibonacci-bound/Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.pdf) · [LaTeX source](papers/countable-sofic-shifts-and-vass-fibonacci-bound/Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.tex) · [Proof audit](papers/countable-sofic-shifts-and-vass-fibonacci-bound/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/SoficShiftsAndVASS.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt) · [Python verifier](scripts/verify_sofic_and_vass.py)

## The results

All five main theorems are completely unconditional and rely solely on classical published mathematics:

- **Theorem A (Conjugacy, finite-type complexity, and window bounds for countable sofic shifts; Theorem 4.1, Corollary 4.2, Proposition 4.3, and Theorems 5.1 and 5.3).** Topological conjugacy of countable two-sided sofic shifts presented by finite labelled graphs is decidable at all Cantor–Bendixson ranks via a finite context semigroup $\mathcal{C}_X$, finite-order translation automorphism $\tau$, nilpotent disturbance ideal $J \subset \mathbb{Z}_0[\mathcal{C}_X]$, and twisted linear system $N_Y \tau(R) = R N_X$ ($R \in 1 + J$), with every integral solution realized by an actual conjugacy. For countable shifts of finite type given by edge graphs, the decision problem lies in $\mathrm{NP}$, recovers the classical ordered dimension triple, and admits mutually inverse sliding-block codes of radius at most $2^{\operatorname{poly}(n)}$ (matching an exponential lower bound $2^{k-1} - k$); for arbitrary labelled graphs, conjugacy lies in $\mathrm{NEXP}$ with double-exponential radius bounds. For the three-loop family $X_c$, conjugacy holds if and only if $\gcd(a, b) \mid (c' - c)$, with an exact optimal radius formula.
- **Theorem B (Surjunctivity, injunctivity, and the Moore property for countable sofic shifts; Theorems 6.1, 6.2, and 6.3).** Surjunctivity, injunctivity, and the Moore property are all decidable by explicit rational linear feasibility tests over the context algebra. By contrast, surjunctivity and the Myhill property do not bound fibre sizes: for every $s \ge 2$, there is a rank-four Myhill shift with a single periodic point and at most three marks per configuration admitting a radius-one surjective endomorphism with a fibre of size $s$.
- **Theorem C (Signed records, finite-to-one maps, embeddings, omission monoids, and factors; Theorems 7.1, 7.3, 7.4, 7.5, 7.7, 7.8, 7.9, 7.11, and 7.12; Corollary 7.6).** Characterizes all realizable signed step operators $N \in 1 + J_{\mathcal{S}}$; decides conjugacy of finite-to-one maps; decides embedding at all ranks ($\mathrm{NP}$-complete for countable shifts of finite type); computes the finitely generated monoid of cofinite-in-orbits self-embeddings and realizes every lattice positive-orthant monoid $L \cap \mathbb{N}^r$; proves that every factor map restricts to a bounded-fibre sofic subsystem; and decides arbitrary factor maps, pre-injective maps, bounded-fibre maps, and the Myhill property through Cantor–Bendixson rank three.
- **Theorem D (Two-end growth dichotomy for counter systems; Theorem 8.2, Lemmas 8.1 and 8.3).** For every counter system with separate linear charges on initial stocks, final stocks, and control breaks, the minimum length-$N$ cost satisfies either $J_N = O(\log(2 + N))$ or $J_N = \Theta(N^{1/s})$ for a positive integer $s$, and both the regime and the integer $s$ are computable in polynomial time.
- **Theorem E (Sharp Fibonacci bound for counter systems and strongly connected VASS; Theorem 9.1, Lemmas 9.2 and 9.3, Example 9.4, and Figure 1).** In every $d$-counter system in the polynomial regime ($d \ge 1$), the degree satisfies $s \le f_{d+1}$ (where $f_1 = f_2 = 1$, $f_{j+2} = f_{j+1} + f_j$). Consequently, every strongly connected $d$-counter VASS with polynomially bounded maximum execution length satisfies $L(n) = O(n^{f_{d+1}})$, strictly improving Zuleger's $2^d$ bound for all $d \ge 3$, and equality is attained by strongly connected unit-increment VASS in every dimension $d \ge 1$ (giving the sharp degree sequence $1, 2, 3, 5, 8, 13, 21, 34, 55, \dots$ for $d = 1, \dots, 9$).

## Formalization and verification status

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/SoficShiftsAndVASS/`) verifies **48 audited unconditional declarations** using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`; see [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt)), with zero `sorry`, zero custom axioms, and zero hypothesis-placeholder structures:
- **36 core unconditional theorems** across four modules:
  - `FibonacciBound.lean` (11 declarations): exact Fibonacci values for $d = 1, \dots, 9$, $f_{d+1} \le 2^d$, strict improvement $f_{d+1} < 2^d$ for $d \ge 3$, rank-update inequalities and $m = 2$ equality, critical-level trace upper bound $s \le f_{d+1}$, and phase-exponent identities $p_j = f_{2j-1}$, $\sum_{i=1}^j p_i = f_{2j}$ in even and odd dimensions.
  - `CounterSystems.lean` (8 declarations): full step-by-step soundness of the 6-state, 4-counter VASS `vass4` of Figure 1 (unit increments, strong connectivity, general feasible execution family of length $m(m+1) + 1 + r(r(m+1)+1)$, the 105-step witness from stock $17$ at $m = 4$, and $64 L \ge m^5$ for $k \ge 4$) and all-dimension extremal sweep scale lower bounds matching $f_{d+1}$.
  - `ContextRing.lean` (12 declarations): unipotent unit group $1 + J$, reflexivity/transitivity/symmetry and cut-convention transport of $N_Y \tau(R) = R N_X$, height-$m$ exact deficit balance, residual $\tau$-invariance, cycle-sum annihilation, surjunctivity commutation law and $(j+1)$-st power terminal balance, gap-product uniqueness, and the exact $3 \times 3$ unitriangular three-loop criterion (including the $(6, 10)$ parity test).
  - `SoficShifts.lean` (5 declarations): sliding-block equivariance for $T$ and $T^k$, conjugacy invariance of periodic points and surjunctivity, and the exact alternating-sum cancellation identity $\sum_{\varnothing \ne S \subseteq \{0,\dots,B\}} (-1)^{|S|-1} D(\min S) = D(B)$ of the One-Boundary Lemma.
- **12 curated headline wrapper declarations** in `Paper.lean` (`theorem_A_*`, `theorem_B_*`, `theorem_C_*`, and `theorem_E_*`) that directly call those unconditional proofs.

The full automata-theoretic, topological, linear-programming, and graph-theoretic proofs remain on paper (`[W]`). See [PROOF-AUDIT.md](papers/countable-sofic-shifts-and-vass-fibonacci-bound/PROOF-AUDIT.md) for the claim-by-claim audit and complete 48-declaration Paper-to-Lean map across all 58 pages.

An independent standard-library Python verifier ([scripts/verify_sofic_and_vass.py](scripts/verify_sofic_and_vass.py); log in [scripts/VERIFICATION-LOG.txt](scripts/VERIFICATION-LOG.txt)) additionally checks three-loop local rules on 8,076 bidirectional windows, finite-type 2-block recoding conjugacy on 67 edge graphs, hidden-state countable sofic shifts and uncountable SCC rejection, exact rational-arithmetic degree computation for $d = 1, \dots, 7$, the 105-step Figure 1 execution, and compressed execution witnesses through $d = 16$.

## Build and verify

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

Inside the monorepo with the shared Mathlib cache:

```sh
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

Run the independent standard-library Python verifier:

```sh
python3 scripts/verify_sofic_and_vass.py
```

Rebuild the 58-page PDF (three passes):

```sh
cd papers/countable-sofic-shifts-and-vass-fibonacci-bound
pdflatex -interaction=nonstopmode -halt-on-error Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.tex
pdflatex -interaction=nonstopmode -halt-on-error Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.tex
pdflatex -interaction=nonstopmode -halt-on-error Countable-Sofic-Shifts-and-VASS-Fibonacci-Bound.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.

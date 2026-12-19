import SoficShiftsAndVASS.FibonacciBound
import SoficShiftsAndVASS.CounterSystems
import SoficShiftsAndVASS.ContextRing
import SoficShiftsAndVASS.SoficShifts

/-!
# Headline Paper Interface (`SoficShiftsAndVASS.Paper`)

This module exposes the machine-checked unconditional cores of Theorems A–E
from *Decidability of Conjugacy for Countable Sofic Shifts and the Sharp
Fibonacci Bound for Counter Systems*, wired directly to the unconditional
proofs in `FibonacciBound`, `CounterSystems`, `ContextRing`, and `SoficShifts`.
-/

namespace SoficShiftsAndVASS.Paper

open SoficShiftsAndVASS

/-! ### Theorem A: Conjugacy of Countable Sofic Shifts (Algebraic & Dynamical Core) -/

/-- Theorem A (One-Boundary inclusion-exclusion cancellation):
exact alternating sum over nonempty cut subsets equals `D(B)`. -/
theorem theorem_A_one_boundary_cancellation {M : Type*} [AddCommGroup M]
    (B : ℕ) (D : ℕ → M) :
    ((Finset.range (B + 1)).powerset.filter Finset.Nonempty).sum
      (fun S => if h : S.Nonempty then ((-1 : ℤ) ^ (S.card - 1)) • D (S.min' h) else 0) =
    D B :=
  alternating_min_sum_eq_last B D

/-- Theorem A (Unit group `1 + J` and cut-convention invariance):
every element `1 + u` (`u ∈ J`) is a unit, and twisted conjugacy `N_Y τ(U) = U N_X`
is preserved under cut-radius changes (equation `(3.7)`). -/
theorem theorem_A_cut_convention_invariance {R : Type*} [Ring R] (C : ContextAlgebra R)
    {NX NY U AX AY : R}
    (hAX : C.isUnipotent AX) (hAY : C.isUnipotent AY)
    (h : C.StepConj NX NY U) :
    C.StepConj
      (AX * NX * C.τ (C.unipotentInv AX))
      (AY * NY * C.τ (C.unipotentInv AY))
      (AY * U * C.unipotentInv AX) :=
  C.stepConj_change_convention hAX hAY h

/-- Theorem A (Height-`m` exact deficit balance, equation `(4.3)`):
the difference of omitted-orbit counts satisfies `Δ_Y - Δ_X ≡ (1 - τ)(U - U_*) (mod J^{m+1})`,
whose sum over every `τ`-cycle vanishes. -/
theorem theorem_A_exact_deficit_balance {R : Type*} [Ring R] (C : ContextAlgebra R)
    {m : ℕ} {NX NY NX' NY' U U' : R}
    (hNX : C.isUnipotent NX) (hNY' : C.isUnipotent NY')
    (hU : C.isUnipotent U) (hU' : C.isUnipotent U')
    (hUdiff : C.inIdeal m (U - U'))
    (hDX : C.inIdeal m (NX - NX'))
    (hDY : C.inIdeal m (NY - NY'))
    (heq : C.inIdeal (m + 1) (NY * C.τ U - U * NX))
    (heq' : C.inIdeal (m + 1) (NY' * C.τ U' - U' * NX')) :
    C.inIdeal (m + 1) (((NY - NY') - (NX - NX')) - ((U - U') - C.τ (U - U'))) :=
  C.exact_deficit_balance hNX hNY' hU hU' hUdiff hDX hDY heq heq'

/-- Theorem A (Three-loop running example, Section 1.3, equation `(1.2)`):
`N_{c'} R = R N_c` has an integer unitriangular solution iff `gcd(a, b) ∣ (c' - c)`. -/
theorem theorem_A_three_loop_criterion (a b c c' : ℤ) :
    (∃ r s t : ℤ, ut3 a b c' * ut3 r s t = ut3 r s t * ut3 a b c) ↔
      (Int.gcd a b : ℤ) ∣ (c' - c) :=
  three_loop_conjugacy_iff a b c c'

/-- Theorem A (Conjugacy invariance of periodic points):
a topological conjugacy induces a bijection on `p`-periodic points for every `p`. -/
def theorem_A_periodic_invariance {A B : Type*} {X : Subshift A} {Y : Subshift B}
    (e : ShiftConjugacy X Y) (p : ℕ) :
    PeriodicPoints X p ≃ PeriodicPoints Y p :=
  e.periodicEquiv p

/-! ### Theorem B: Decidability of Surjunctivity (Algebraic Balance Core) -/

/-- Theorem B (Surjunctivity commutation law and `(j + 1)`-st power balance, Section 6.1.2, equation `(6.8)`):
a linear functional `λ` annihilating `N τ(z) - z N` induces `μ(v) = λ(v N)` commuting
with `W = fullStep N - 1` and vanishing on every terminal power commutator. -/
theorem theorem_B_surjunctivity_balance {R : Type*} [Ring R] (C : ContextAlgebra R)
    (N : R) (hN : C.isUnipotent N) (lam : R →+ ℚ)
    (hlam : ∀ z : R, C.inJ z → lam (N * C.τ z - z * N) = 0) :
    let W := C.fullStep N - 1
    let mu : R → ℚ := fun v => lam (v * N)
    (∀ v : R, C.inJ v → mu (W * v) = mu (v * W)) ∧
    (∀ (U : R) (j : ℕ), C.isUnipotent U →
      (∀ x : R, C.inJ x → (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) * x = 0) →
      mu (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) = 0) :=
  C.surjunctivity_commutation_and_balance N hN lam hlam

/-- Theorem B (Conjugacy invariance of surjunctivity). -/
theorem theorem_B_surjunctivity_conjugacy_invariant {A B : Type*}
    {X : Subshift A} {Y : Subshift B} (e : ShiftConjugacy X Y) :
    X.Surjunctive ↔ Y.Surjunctive :=
  e.surjunctive_iff

/-! ### Theorem C: Signed Record Realization and Embedding Core -/

/-- Theorem C (Gap-`g` step recovery uniqueness, Theorem 7.1, equation `(7.2)`):
the one-step operator `N ∈ 1 + J` is uniquely determined by `A_g = (N - 1) τ(N) ⋯ τ^g(N)`. -/
theorem theorem_C_gap_product_unique {R : Type*} [Ring R] (C : ContextAlgebra R)
    (g : ℕ) {K N : R} (hK : C.isUnipotent K) (hN : C.isUnipotent N)
    (heq : C.gapProduct g K = C.gapProduct g N) : K = N :=
  C.gapProduct_injective g hK hN heq

/-! ### Theorems D and E: Sharp Fibonacci Bound for Strongly Connected VASS -/

/-- Theorem E (Fibonacci upper bound on any valid critical-level trace of dimension `≤ d`):
every final polynomial degree `s` forced by the filtration rank recurrence satisfies `s ≤ f_{d+1}`. -/
theorem theorem_E_fibonacci_upper_bound (d s : ℕ) (hd : 1 ≤ d) (tr : List (ℕ × ℕ))
    (hvalid : ValidTrace 1 0 tr) (hdim : traceDim tr ≤ d)
    (hs : s = 1 ∨ s ≤ (runTrace 1 0 tr).1) :
    s ≤ fib (d + 1) :=
  final_degree_le_fib d s hd tr hvalid hdim hs

/-- Theorem E (Strict improvement over Zuleger's `2^d` bound for all `d ≥ 3`). -/
theorem theorem_E_improves_zuleger {d : ℕ} (hd : 3 ≤ d) :
    fib (d + 1) < 2 ^ d :=
  fib_lt_two_pow_of_ge_three hd

/-- Theorem E (Sharpness in dimension `d = 4`: strongly connected unit-increment VASS of degree `f_5 = 5`):
`vass4` is strongly connected with increments in `{-1, 0, 1}^4`, admits valid executions
from `(4m + 1, 0, 0, 0)` of exact length `m(m + 1) + 1 + r(r(m + 1) + 1) = Ω(m^5)`,
and attains `105` feasible steps from initial stock `17` at `m = 4`. -/
theorem theorem_E_vass4_sharp_degree_five :
    vass4.UnitIncrements ∧
    vass4.StronglyConnected ∧
    (∃ y : Fin 4 → ℤ, ValidRun vass4 .s1 ![17, 0, 0, 0] .s3 y 105) ∧
    (∀ k : ℕ, 2 ≤ k →
      let m : ℕ := 2 * k
      let r : ℕ := 2 * (m * (m + 1) / 8)
      ∃ y : Fin 4 → ℤ,
        ValidRun vass4 .s1 ![(4 * m + 1 : ℤ), 0, 0, 0] .s3 y
          (m * (m + 1) + 1 + r * (r * (m + 1) + 1))) ∧
    (∀ k : ℕ, 4 ≤ k →
      let m : ℕ := 2 * k
      let r : ℕ := 2 * (m * (m + 1) / 8)
      m ^ 5 ≤ 64 * (m * (m + 1) + 1 + r * (r * (m + 1) + 1))) :=
  ⟨vass4_unit_increments, vass4_strongly_connected, vass4_m4_exact_105,
   vass4_degree_five_witness, vass4_quintic_lower_bound⟩

/-- Theorem E (All-dimension extremal exponent matching `f_{d+1}`):
in both even dimension `d = 2h` and odd dimension `d = 2h + 1`, the sweep scale
recurrence achieves exact length lower bound `≥ m^(f_{d+1})` at scale `8m`. -/
theorem theorem_E_extremal_all_dimensions (h m : ℕ) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    m ^ fib (2 * h + 1) ≤
      rScale (8 * m) h * (Finset.Icc 1 h).prod (rScale (8 * m)) ∧
    m ^ fib (2 * h + 2) ≤
      rScale (8 * m) (h + 1) * (Finset.Icc 1 h).prod (rScale (8 * m)) :=
  ⟨extremal_length_ge_pow_even h m hh hm, extremal_length_ge_pow_odd h m hh hm⟩

end SoficShiftsAndVASS.Paper

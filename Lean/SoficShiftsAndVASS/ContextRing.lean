import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Context Semigroup Ring, Nilpotent Ideal Filtration, and Algebraic Conjugacy Core

This module formalizes the unconditional algebraic core of Part I:
1. A context algebra `(R, τ, J)` with finite-order translation automorphism `τ^M = id`
   and a nilpotent two-sided disturbance ideal `J` (`J^{H+1} = 0`).
2. Invertibility of `1 + J` via finite geometric sums (`one_add_isUnit`), and
   equivalence-relation / cut-convention transport properties of the twisted
   conjugacy equation `N_Y * τ R = R * N_X` (equations `(3.6)`–`(3.7)` and `(4.1)`).
3. The height-`m` exact deficit identity `(4.3)` (`Δ_Y - Δ_X ≡ (R - R_*) - τ(R - R_*)`)
   and residual `τ`-invariance (Section 4.3), plus cycle-sum annihilation of `(1 - τ)`.
4. The surjunctivity functional commutation law and `(j + 1)`-st power balance
   identity `(6.8)` (`μ(U W^{j+1} U⁻¹ - W^{j+1}) = 0`) from Theorem B (Section 6.1.2).
5. Gap-product uniqueness `(K - 1) τ(K) ⋯ τ^g(K) = (N - 1) τ(N) ⋯ τ^g(N) → K = N`
   from Theorem C (Theorem 7.1, equation `(7.2)`).
6. Exact `3 × 3` unitriangular conjugacy criterion `∃ R, N_{c'} R = R N_c ↔ gcd(a, b) ∣ (c' - c)`
   for the three-loop running example (Section 1.3, equation `(1.2)`).
-/

namespace SoficShiftsAndVASS

/-- An abstract context algebra capturing the contracted semigroup ring `ℤ[𝒞_X]`,
its translation automorphism `τ` of finite order `M ≥ 1`, and its nilpotent
height filtration `J^(0) ⊇ J^(1) ⊇ ⋯ ⊇ J^(H+1) = 0`. -/
structure ContextAlgebra (R : Type*) [Ring R] where
  τ : R ≃+* R
  period : ℕ
  period_pos : 0 < period
  τ_pow_period : ∀ x : R, (τ ^ period) x = x
  height : ℕ
  inIdeal : ℕ → R → Prop
  inIdeal_zero_level : ∀ x, inIdeal 0 x
  inIdeal_zero : ∀ k, inIdeal k 0
  inIdeal_add : ∀ {k x y}, inIdeal k x → inIdeal k y → inIdeal k (x + y)
  inIdeal_neg : ∀ {k x}, inIdeal k x → inIdeal k (-x)
  inIdeal_sub : ∀ {k x y}, inIdeal k x → inIdeal k y → inIdeal k (x - y)
  inIdeal_mul : ∀ {i j x y}, inIdeal i x → inIdeal j y → inIdeal (i + j) (x * y)
  inIdeal_anti : ∀ {i j x}, i ≤ j → inIdeal j x → inIdeal i x
  inIdeal_τ : ∀ {k x}, inIdeal k x → inIdeal k (τ x)
  inIdeal_top : ∀ {x}, inIdeal (height + 1) x → x = 0

namespace ContextAlgebra

variable {R : Type*} [Ring R] (C : ContextAlgebra R)

/-- Membership in the disturbance ideal `J = J^1`. -/
def inJ (x : R) : Prop := C.inIdeal 1 x

/-- Membership in the unipotent group `1 + J`. -/
def isUnipotent (u : R) : Prop := C.inJ (u - 1)

lemma inIdeal_mul_left {k : ℕ} {x y : R} (hy : C.inIdeal k y) : C.inIdeal k (x * y) := by
  simpa using C.inIdeal_mul (C.inIdeal_zero_level x) hy

lemma inIdeal_mul_right {k : ℕ} {x y : R} (hx : C.inIdeal k x) : C.inIdeal k (x * y) := by
  simpa using C.inIdeal_mul hx (C.inIdeal_zero_level y)

lemma inIdeal_pow {x : R} (hx : C.inJ x) : ∀ n : ℕ, C.inIdeal n (x ^ n)
  | 0 => by simpa using C.inIdeal_zero_level 1
  | n + 1 => by
      rw [pow_succ]
      exact C.inIdeal_mul (inIdeal_pow hx n) hx

lemma nilpotent_of_inJ {x : R} (hx : C.inJ x) : x ^ (C.height + 1) = 0 :=
  C.inIdeal_top (C.inIdeal_pow hx (C.height + 1))

lemma inIdeal_τ_pow {k : ℕ} {x : R} (hx : C.inIdeal k x) : ∀ n : ℕ, C.inIdeal k ((C.τ ^ n) x)
  | 0 => by simpa using hx
  | n + 1 => by
      have h : (C.τ ^ (n + 1)) x = C.τ ((C.τ ^ n) x) := by
        rw [pow_succ']
        rfl
      rw [h]
      exact C.inIdeal_τ (inIdeal_τ_pow hx n)

lemma inIdeal_sum {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → R)
    (hf : ∀ i ∈ s, C.inIdeal k (f i)) : C.inIdeal k (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using C.inIdeal_zero k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact C.inIdeal_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Explicit inverse of `1 + u` for `u ∈ J` via the finite geometric sum `∑_{k=0}^H (-u)^k`. -/
def invOneAdd (u : R) : R :=
  (Finset.range (C.height + 1)).sum (fun k => (-u) ^ k)

private lemma one_add_mul_geom_sum (u : R) :
    ∀ n : ℕ, (1 + u) * (Finset.range n).sum (fun k => (-u) ^ k) = 1 - (-u) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, mul_add, one_add_mul_geom_sum u n, pow_succ']
      noncomm_ring

private lemma geom_sum_mul_one_add (u : R) :
    ∀ n : ℕ, (Finset.range n).sum (fun k => (-u) ^ k) * (1 + u) = 1 - (-u) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_mul_one_add u n, pow_succ]
      noncomm_ring

lemma one_add_mul_invOneAdd {u : R} (hu : C.inJ u) :
    (1 + u) * C.invOneAdd u = 1 := by
  unfold invOneAdd
  rw [one_add_mul_geom_sum u (C.height + 1), C.nilpotent_of_inJ (C.inIdeal_neg hu), sub_zero]

lemma invOneAdd_mul_one_add {u : R} (hu : C.inJ u) :
    C.invOneAdd u * (1 + u) = 1 := by
  unfold invOneAdd
  rw [geom_sum_mul_one_add u (C.height + 1), C.nilpotent_of_inJ (C.inIdeal_neg hu), sub_zero]

/-- Every element `1 + u` (`u ∈ J`) is a unit in `R`, with inverse still in `1 + J`. -/
theorem one_add_isUnit {u : R} (hu : C.inJ u) : IsUnit (1 + u) :=
  ⟨⟨1 + u, C.invOneAdd u, C.one_add_mul_invOneAdd hu, C.invOneAdd_mul_one_add hu⟩, rfl⟩

/-- Explicit inverse of a unipotent element `a ∈ 1 + J`. -/
def unipotentInv (a : R) : R := C.invOneAdd (a - 1)

lemma mul_unipotentInv {a : R} (ha : C.isUnipotent a) : a * C.unipotentInv a = 1 := by
  have h : 1 + (a - 1) = a := by abel
  simpa [unipotentInv, h] using C.one_add_mul_invOneAdd ha

lemma unipotentInv_mul {a : R} (ha : C.isUnipotent a) : C.unipotentInv a * a = 1 := by
  have h : 1 + (a - 1) = a := by abel
  simpa [unipotentInv, h] using C.invOneAdd_mul_one_add ha

lemma unipotentInv_isUnipotent {a : R} (ha : C.isUnipotent a) :
    C.isUnipotent (C.unipotentInv a) := by
  have hmul : a * C.unipotentInv a = 1 := C.mul_unipotentInv ha
  have hdiff : C.unipotentInv a - 1 = -(a - 1) * C.unipotentInv a := by
    calc
      C.unipotentInv a - 1 = C.unipotentInv a - a * C.unipotentInv a := by rw [hmul]
      _ = -(a - 1) * C.unipotentInv a := by noncomm_ring
  rw [isUnipotent, hdiff]
  exact C.inIdeal_mul_right (C.inIdeal_neg ha)

lemma isUnipotent_one : C.isUnipotent 1 := by
  simpa [isUnipotent, inJ] using C.inIdeal_zero 1

lemma isUnipotent_mul {a b : R} (ha : C.isUnipotent a) (hb : C.isUnipotent b) :
    C.isUnipotent (a * b) := by
  have h : a * b - 1 = (a - 1) * b + (b - 1) := by noncomm_ring
  rw [isUnipotent, h]
  exact C.inIdeal_add (C.inIdeal_mul_right ha) hb

lemma isUnipotent_τ {a : R} (ha : C.isUnipotent a) : C.isUnipotent (C.τ a) := by
  have h : C.τ a - 1 = C.τ (a - 1) := by simp
  rw [isUnipotent, h]
  exact C.inIdeal_τ ha

/-- The twisted conjugacy equation `N_Y * τ(R) = R * N_X` (equations `(3.6)` and `(4.1)`). -/
def StepConj (NX NY U : R) : Prop := NY * C.τ U = U * NX

theorem stepConj_refl (N : R) : C.StepConj N N 1 := by
  simp [StepConj]

theorem stepConj_trans {N1 N2 N3 U V : R}
    (h1 : C.StepConj N1 N2 U) (h2 : C.StepConj N2 N3 V) :
    C.StepConj N1 N3 (V * U) := by
  unfold StepConj at *
  calc
    N3 * C.τ (V * U) = (N3 * C.τ V) * C.τ U := by rw [map_mul, mul_assoc]
    _ = (V * N2) * C.τ U := by rw [h2]
    _ = V * (N2 * C.τ U) := by rw [mul_assoc]
    _ = V * (U * N1) := by rw [h1]
    _ = (V * U) * N1 := by rw [mul_assoc]

theorem stepConj_symm {NX NY U : R} (hU : C.isUnipotent U) (h : C.StepConj NX NY U) :
    C.StepConj NY NX (C.unipotentInv U) := by
  unfold StepConj at *
  have hinvL : C.unipotentInv U * U = 1 := C.unipotentInv_mul hU
  have hinvR : U * C.unipotentInv U = 1 := C.mul_unipotentInv hU
  have hτinv : C.τ U * C.τ (C.unipotentInv U) = 1 := by
    rw [← map_mul, hinvR, map_one]
  calc
    NX * C.τ (C.unipotentInv U)
        = (C.unipotentInv U * U) * NX * C.τ (C.unipotentInv U) := by rw [hinvL, one_mul]
    _ = C.unipotentInv U * (U * NX) * C.τ (C.unipotentInv U) := by simp [mul_assoc]
    _ = C.unipotentInv U * (NY * C.τ U) * C.τ (C.unipotentInv U) := by rw [h]
    _ = C.unipotentInv U * NY * (C.τ U * C.τ (C.unipotentInv U)) := by simp [mul_assoc]
    _ = C.unipotentInv U * NY := by rw [hτinv, mul_one]

/-- Cut-convention transport (equation `(3.7)`): changing cut radii by `A_X, A_Y ∈ 1 + J`
replaces `N_X ↦ A_X N_X τ(A_X)⁻¹`, `N_Y ↦ A_Y N_Y τ(A_Y)⁻¹`, and `U ↦ A_Y U A_X⁻¹`. -/
theorem stepConj_change_convention {NX NY U AX AY : R}
    (hAX : C.isUnipotent AX) (hAY : C.isUnipotent AY)
    (h : C.StepConj NX NY U) :
    C.StepConj
      (AX * NX * C.τ (C.unipotentInv AX))
      (AY * NY * C.τ (C.unipotentInv AY))
      (AY * U * C.unipotentInv AX) := by
  have hX : C.StepConj NX (AX * NX * C.τ (C.unipotentInv AX)) AX := by
    unfold StepConj
    have hτ : C.τ (C.unipotentInv AX) * C.τ AX = 1 := by
      rw [← map_mul, C.unipotentInv_mul hAX, map_one]
    calc
      AX * NX * C.τ (C.unipotentInv AX) * C.τ AX
          = AX * NX * (C.τ (C.unipotentInv AX) * C.τ AX) := by rw [mul_assoc]
      _ = AX * NX := by rw [hτ, mul_one]
  have hY : C.StepConj NY (AY * NY * C.τ (C.unipotentInv AY)) AY := by
    unfold StepConj
    have hτ : C.τ (C.unipotentInv AY) * C.τ AY = 1 := by
      rw [← map_mul, C.unipotentInv_mul hAY, map_one]
    calc
      AY * NY * C.τ (C.unipotentInv AY) * C.τ AY
          = AY * NY * (C.τ (C.unipotentInv AY) * C.τ AY) := by rw [mul_assoc]
      _ = AY * NY := by rw [hτ, mul_one]
  have h1 := C.stepConj_trans (C.stepConj_symm hAX hX) (C.stepConj_trans h hY)
  simpa [mul_assoc] using h1

/-- Height-`m` exact deficit identity (equation `(4.3)`): when `N_Y τ(U) ≡ U N_X` and
`N_{Y*} τ(U_*) ≡ U_* N_{X*}` modulo `J^{m+1}`, with `U - U_*`, `Δ_X = N_X - N_{X*}`,
and `Δ_Y = N_Y - N_{Y*}` in `J^m`, we have
`(Δ_Y - Δ_X) - ((U - U_*) - τ(U - U_*)) ∈ J^{m+1}`. -/
theorem exact_deficit_balance {m : ℕ} {NX NY NX' NY' U U' : R}
    (hNX : C.isUnipotent NX) (hNY' : C.isUnipotent NY')
    (hU : C.isUnipotent U) (hU' : C.isUnipotent U')
    (hUdiff : C.inIdeal m (U - U'))
    (hDX : C.inIdeal m (NX - NX'))
    (hDY : C.inIdeal m (NY - NY'))
    (heq : C.inIdeal (m + 1) (NY * C.τ U - U * NX))
    (heq' : C.inIdeal (m + 1) (NY' * C.τ U' - U' * NX')) :
    C.inIdeal (m + 1) (((NY - NY') - (NX - NX')) - ((U - U') - C.τ (U - U'))) := by
  have hsub : C.inIdeal (m + 1) ((NY * C.τ U - U * NX) - (NY' * C.τ U' - U' * NX')) :=
    C.inIdeal_sub heq heq'
  have h1 : C.inIdeal (m + 1) ((NY - NY') * (C.τ U - 1)) :=
    C.inIdeal_mul hDY (C.isUnipotent_τ hU)
  have h2 : C.inIdeal (m + 1) ((NY' - 1) * C.τ (U - U')) := by
    have := C.inIdeal_mul hNY' (C.inIdeal_τ hUdiff)
    simpa [Nat.add_comm] using this
  have h3 : C.inIdeal (m + 1) ((U - U') * (NX - 1)) :=
    C.inIdeal_mul hUdiff hNX
  have h4 : C.inIdeal (m + 1) ((U' - 1) * (NX - NX')) := by
    have := C.inIdeal_mul hU' hDX
    simpa [Nat.add_comm] using this
  have hid :
      ((NY - NY') - (NX - NX')) - ((U - U') - C.τ (U - U')) =
        ((NY * C.τ U - U * NX) - (NY' * C.τ U' - U' * NX'))
        - (NY - NY') * (C.τ U - 1)
        - (NY' - 1) * C.τ (U - U')
        + (U - U') * (NX - 1)
        + (U' - 1) * (NX - NX') := by
    simp only [map_sub]
    noncomm_ring
  rw [hid]
  exact C.inIdeal_add
    (C.inIdeal_add
      (C.inIdeal_sub (C.inIdeal_sub hsub h1) h2)
      h3)
    h4

/-- Residual `τ`-invariance (Section 4.3): if two solutions `U, U₁ ∈ 1 + J` of
`N_Y τ(U) ≡ U N_X (mod J^{m+1})` agree modulo `J^m`, then `U - U₁` is `τ`-invariant
modulo `J^{m+1}`. -/
theorem residual_tau_invariant {m : ℕ} {NX NY U U1 : R}
    (hNX : C.isUnipotent NX) (hNY : C.isUnipotent NY)
    (hU : C.isUnipotent U) (hU1 : C.isUnipotent U1)
    (hdiff : C.inIdeal m (U - U1))
    (heq : C.inIdeal (m + 1) (NY * C.τ U - U * NX))
    (heq1 : C.inIdeal (m + 1) (NY * C.τ U1 - U1 * NX)) :
    C.inIdeal (m + 1) ((U - U1) - C.τ (U - U1)) := by
  have hbal := C.exact_deficit_balance hNX hNY hU hU1 hdiff
    (by simpa using C.inIdeal_zero m) (by simpa using C.inIdeal_zero m) heq heq1
  simpa using C.inIdeal_neg hbal

/-- Cycle-sum annihilation: for any element `w` of period `s` under `τ` (`τ^s w = w`),
the sum of `(1 - τ)` along its `τ`-orbit vanishes identically. -/
theorem cycle_sum_one_sub_tau (w : R) (s : ℕ) (hper : (C.τ ^ s) w = w) :
    (Finset.range s).sum (fun k => (C.τ ^ k) (w - C.τ w)) = 0 := by
  have hterm : ∀ k : ℕ, (C.τ ^ k) (w - C.τ w) = (C.τ ^ k) w - (C.τ ^ (k + 1)) w := by
    intro k
    rw [map_sub]
    have hsucc : (C.τ ^ (k + 1)) w = (C.τ ^ k) (C.τ w) := by
      rw [pow_succ]; rfl
    rw [hsucc]
  simp_rw [hterm]
  have htel : ∀ n : ℕ, (Finset.range n).sum (fun k => (C.τ ^ k) w - (C.τ ^ (k + 1)) w) =
      w - (C.τ ^ n) w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  rw [htel s, hper, sub_self]

/-- Full-period step operator `fullStep N = N * τ(N) * ⋯ * τ^{M-1}(N)` (`1 + W` in `(6.6)`). -/
def fullStep (N : R) : R :=
  (List.range C.period).foldl (fun acc k => acc * (C.τ ^ k) N) 1

/-- Twisted conjugation automorphism `Φ_N(v) = N * τ(v) * N⁻¹`. -/
def twistConj (N v : R) : R := N * C.τ v * C.unipotentInv N

lemma twistConj_iter (N : R) (hN : C.isUnipotent N) :
    ∀ k : ℕ, ∀ v : R,
      (C.twistConj N)^[k] v =
        ((List.range k).foldl (fun acc i => acc * (C.τ ^ i) N) 1) *
        (C.τ ^ k) v *
        C.unipotentInv ((List.range k).foldl (fun acc i => acc * (C.τ ^ i) N) 1) ∧
      C.isUnipotent ((List.range k).foldl (fun acc i => acc * (C.τ ^ i) N) 1) := by
  intro k
  induction k with
  | zero =>
    intro v
    have h1 : C.unipotentInv (1 : R) = 1 := by
      have h := C.mul_unipotentInv C.isUnipotent_one
      simpa using h
    simp [h1, C.isUnipotent_one]
  | succ k ih =>
    intro v
    have ⟨ih_eq, ih_uni⟩ := ih (C.twistConj N v)
    let P := (List.range k).foldl (fun acc i => acc * (C.τ ^ i) N) 1
    have hτkN : C.isUnipotent ((C.τ ^ k) N) := by
      have hsub : (C.τ ^ k) N - 1 = (C.τ ^ k) (N - 1) := by
        rw [map_sub, map_one]
      rw [isUnipotent, hsub]
      exact C.inIdeal_τ_pow hN k
    have hPsucc_eq : (List.range (k + 1)).foldl (fun acc i => acc * (C.τ ^ i) N) 1 =
        P * (C.τ ^ k) N := by
      rw [List.range_succ, List.foldl_append]
      simp [P]
    have hPsucc_uni : C.isUnipotent (P * (C.τ ^ k) N) := C.isUnipotent_mul ih_uni hτkN
    have hinv_prod : C.unipotentInv (P * (C.τ ^ k) N) =
        C.unipotentInv ((C.τ ^ k) N) * C.unipotentInv P := by
      have hleft : (P * (C.τ ^ k) N) * (C.unipotentInv ((C.τ ^ k) N) * C.unipotentInv P) = 1 := by
        calc
          (P * (C.τ ^ k) N) * (C.unipotentInv ((C.τ ^ k) N) * C.unipotentInv P)
              = P * ((C.τ ^ k) N * C.unipotentInv ((C.τ ^ k) N)) * C.unipotentInv P := by
                  simp [mul_assoc]
          _ = P * 1 * C.unipotentInv P := by rw [C.mul_unipotentInv hτkN]
          _ = P * C.unipotentInv P := by rw [mul_one]
          _ = 1 := C.mul_unipotentInv ih_uni
      calc
        C.unipotentInv (P * (C.τ ^ k) N)
            = C.unipotentInv (P * (C.τ ^ k) N) *
              ((P * (C.τ ^ k) N) * (C.unipotentInv ((C.τ ^ k) N) * C.unipotentInv P)) := by
                rw [hleft, mul_one]
        _ = (C.unipotentInv (P * (C.τ ^ k) N) * (P * (C.τ ^ k) N)) *
              (C.unipotentInv ((C.τ ^ k) N) * C.unipotentInv P) := by simp only [mul_assoc]
        _ = C.unipotentInv ((C.τ ^ k) N) * C.unipotentInv P := by
              rw [C.unipotentInv_mul hPsucc_uni, one_mul]
    have hτk_inv : (C.τ ^ k) (C.unipotentInv N) = C.unipotentInv ((C.τ ^ k) N) := by
      have hleft : (C.τ ^ k) N * (C.τ ^ k) (C.unipotentInv N) = 1 := by
        rw [← map_mul, C.mul_unipotentInv hN, map_one]
      calc
        (C.τ ^ k) (C.unipotentInv N)
            = (C.unipotentInv ((C.τ ^ k) N) * (C.τ ^ k) N) * (C.τ ^ k) (C.unipotentInv N) := by
                rw [C.unipotentInv_mul hτkN, one_mul]
        _ = C.unipotentInv ((C.τ ^ k) N) * ((C.τ ^ k) N * (C.τ ^ k) (C.unipotentInv N)) := by
              rw [mul_assoc]
        _ = C.unipotentInv ((C.τ ^ k) N) := by rw [hleft, mul_one]
    constructor
    · rw [Function.iterate_succ_apply, ih_eq, hPsucc_eq, hinv_prod]
      simp only [P, twistConj, map_mul, hτk_inv]
      have hτsucc : (C.τ ^ k) (C.τ v) = (C.τ ^ (k + 1)) v := by
        rw [pow_succ]; rfl
      rw [hτsucc]
      simp [mul_assoc]
    · rw [hPsucc_eq]; exact hPsucc_uni

/-- Surjunctivity algebraic balance theorem (Section 6.1.2, equation `(6.8)`):
if an additive functional `λ : R →+ ℚ` annihilates `N * τ(z) - z * N` for all `z ∈ J`,
then `μ(v) := λ(v * N)` is invariant under conjugation by `1 + W = fullStep N`,
commutes with `W` on `J`, and annihilates `U * W^{j+1} * U⁻¹ - W^{j+1}` whenever
this difference lies in the terminal ideal `I_1` (`v * J = 0`). -/
theorem surjunctivity_commutation_and_balance
    (N : R) (hN : C.isUnipotent N) (lam : R →+ ℚ)
    (hlam : ∀ z : R, C.inJ z → lam (N * C.τ z - z * N) = 0) :
    let W := C.fullStep N - 1
    let mu : R → ℚ := fun v => lam (v * N)
    (∀ v : R, C.inJ v → mu (W * v) = mu (v * W)) ∧
    (∀ (U : R) (j : ℕ), C.isUnipotent U →
      (∀ x : R, C.inJ x → (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) * x = 0) →
      mu (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) = 0) := by
  intro W mu
  have hfull_uni : C.isUnipotent (C.fullStep N) := (C.twistConj_iter N hN C.period 0).2
  have hstep_inv : ∀ v : R, C.inJ v → mu (C.twistConj N v) = mu v := by
    intro v hv
    have h0 := hlam v hv
    rw [map_sub, sub_eq_zero] at h0
    have hmul : C.twistConj N v * N = N * C.τ v := by
      unfold twistConj
      calc
        N * C.τ v * C.unipotentInv N * N = N * C.τ v * (C.unipotentInv N * N) := by rw [mul_assoc]
        _ = N * C.τ v := by rw [C.unipotentInv_mul hN, mul_one]
    show lam (C.twistConj N v * N) = lam (v * N)
    rw [hmul, h0]
  have hstep_inJ : ∀ v : R, C.inJ v → C.inJ (C.twistConj N v) := by
    intro v hv
    unfold twistConj
    exact C.inIdeal_mul_right (C.inIdeal_mul_left (C.inIdeal_τ hv))
  have hiter_inv : ∀ k : ℕ, ∀ v : R, C.inJ v → mu ((C.twistConj N)^[k] v) = mu v := by
    intro k
    induction k with
    | zero => intro v _; rfl
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply, ih _ (hstep_inJ v hv)]
      exact hstep_inv v hv
  have hconj_full : ∀ v : R, C.inJ v →
      mu (C.fullStep N * v * C.unipotentInv (C.fullStep N)) = mu v := by
    intro v hv
    have h1 := hiter_inv C.period v hv
    have h2 := (C.twistConj_iter N hN C.period v).1
    rw [C.τ_pow_period] at h2
    simpa [fullStep, h2] using h1
  have hcomm : ∀ v : R, C.inJ v → mu (W * v) = mu (v * W) := by
    intro v hv
    have hv' : C.inJ (v * C.fullStep N) := C.inIdeal_mul_right hv
    have h1 := hconj_full (v * C.fullStep N) hv'
    have hsimp : C.fullStep N * (v * C.fullStep N) * C.unipotentInv (C.fullStep N) =
        C.fullStep N * v := by
      calc
        C.fullStep N * (v * C.fullStep N) * C.unipotentInv (C.fullStep N)
            = C.fullStep N * v * (C.fullStep N * C.unipotentInv (C.fullStep N)) := by
                simp [mul_assoc]
        _ = C.fullStep N * v := by rw [C.mul_unipotentInv hfull_uni, mul_one]
    rw [hsimp] at h1
    have hW1 : W * v = C.fullStep N * v - v := by simp [W, sub_mul]
    have hW2 : v * W = v * C.fullStep N - v := by simp [W, mul_sub]
    have hmu_sub : ∀ a b : R, mu (a - b) = mu a - mu b := fun a b => by
      show lam ((a - b) * N) = lam (a * N) - lam (b * N)
      rw [sub_mul, map_sub]
    rw [hW1, hW2, hmu_sub, hmu_sub, h1]
  refine ⟨hcomm, ?_⟩
  intro U j hU hterm
  have hkill : (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) * (U - 1) = 0 :=
    hterm (U - 1) hU
  have heq : U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1) =
      (U - 1) * W ^ (j + 1) - W ^ (j + 1) * (U - 1) := by
    have hUinv : C.unipotentInv U * U = 1 := C.unipotentInv_mul hU
    calc
      U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)
          = (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) * U := by
              have : (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) * U -
                  (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) =
                  (U * W ^ (j + 1) * C.unipotentInv U - W ^ (j + 1)) * (U - 1) := by noncomm_ring
              rw [hkill] at this
              exact (sub_eq_zero.mp this).symm
      _ = U * W ^ (j + 1) * (C.unipotentInv U * U) - W ^ (j + 1) * U := by
            rw [sub_mul, mul_assoc]
      _ = U * W ^ (j + 1) - W ^ (j + 1) * U := by rw [hUinv, mul_one]
      _ = (U - 1) * W ^ (j + 1) - W ^ (j + 1) * (U - 1) := by noncomm_ring
  rw [heq]
  have hmu_sub : ∀ a b : R, mu (a - b) = mu a - mu b := fun a b => by
    show lam ((a - b) * N) = lam (a * N) - lam (b * N)
    rw [sub_mul, map_sub]
  rw [hmu_sub, sub_eq_zero]
  -- Commute W past (U - 1) one factor at a time
  have hpow_comm : ∀ k : ℕ, ∀ z : R, C.inJ z → mu (z * W ^ k) = mu (W ^ k * z) := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      calc
        mu (z * W ^ (k + 1))
            = mu ((z * W ^ k) * W) := by rw [pow_succ, mul_assoc]
        _ = mu (W * (z * W ^ k)) := (hcomm (z * W ^ k) (C.inIdeal_mul_right hz)).symm
        _ = mu ((W * z) * W ^ k) := by rw [mul_assoc]
        _ = mu (W ^ k * (W * z)) := ih (W * z) (C.inIdeal_mul_left hz)
        _ = mu (W ^ (k + 1) * z) := by rw [pow_succ, mul_assoc]
  exact hpow_comm (j + 1) (U - 1) hU

/-- Gap product `A_g(N) = (N - 1) * τ(N) * τ²(N) * ⋯ * τ^g(N)` from Theorem C (equation `(7.2)`). -/
def gapProduct (g : ℕ) (N : R) : R :=
  (N - 1) * (List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) N) 1

private lemma foldl_gap_unipotent (N : R) (hN : C.isUnipotent N) :
    ∀ g : ℕ, C.isUnipotent ((List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) N) 1) := by
  intro g
  induction g with
  | zero => simpa using C.isUnipotent_one
  | succ g ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine C.isUnipotent_mul ih ?_
    have hsub : (C.τ ^ (g + 1)) N - 1 = (C.τ ^ (g + 1)) (N - 1) := by rw [map_sub, map_one]
    rw [isUnipotent, hsub]
    exact C.inIdeal_τ_pow hN (g + 1)

private lemma foldl_gap_sub_mem {i : ℕ} {K N : R}
    (hdiff : C.inIdeal i (K - N)) :
    ∀ g : ℕ, C.inIdeal i
      ((List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) K) 1 -
       (List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) N) 1) := by
  intro g
  induction g with
  | zero => simpa using C.inIdeal_zero i
  | succ g ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    let AK := (List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) K) 1
    let AN := (List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) N) 1
    have hsplit : AK * (C.τ ^ (g + 1)) K - AN * (C.τ ^ (g + 1)) N =
        (AK - AN) * (C.τ ^ (g + 1)) K + AN * ((C.τ ^ (g + 1)) (K - N)) := by
      rw [map_sub]; noncomm_ring
    rw [hsplit]
    exact C.inIdeal_add (C.inIdeal_mul_right ih)
      (C.inIdeal_mul_left (C.inIdeal_τ_pow hdiff (g + 1)))

/-- Uniqueness of the one-step operator recovered from the gap-`g` mark vector (Theorem C):
if `gapProduct g K = gapProduct g N` for `K, N ∈ 1 + J`, then `K = N`. -/
theorem gapProduct_injective (g : ℕ) {K N : R}
    (hK : C.isUnipotent K) (hN : C.isUnipotent N)
    (heq : C.gapProduct g K = C.gapProduct g N) : K = N := by
  have hind : ∀ i : ℕ, C.inIdeal i (K - N) := by
    intro i
    induction i with
    | zero => exact C.inIdeal_zero_level (K - N)
    | succ i ih =>
      let PK := (List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) K) 1
      let PN := (List.range g).foldl (fun acc k => acc * (C.τ ^ (k + 1)) N) 1
      have hPK : C.isUnipotent PK := C.foldl_gap_unipotent K hK g
      have hPdiff : C.inIdeal i (PK - PN) := C.foldl_gap_sub_mem ih g
      have h0 : (K - 1) * PK - (N - 1) * PN = 0 := sub_eq_zero.mpr heq
      have hdecomp : K - N =
          ((K - 1) * PK - (N - 1) * PN)
          - (K - N) * (PK - 1)
          - (N - 1) * (PK - PN) := by noncomm_ring
      rw [hdecomp, h0, zero_sub]
      have h1 : C.inIdeal (i + 1) ((K - N) * (PK - 1)) := C.inIdeal_mul ih hPK
      have h2 : C.inIdeal (i + 1) ((N - 1) * (PK - PN)) := by
        have := C.inIdeal_mul hN hPdiff
        simpa [Nat.add_comm] using this
      exact C.inIdeal_sub (C.inIdeal_neg h1) h2
  exact sub_eq_zero.mp (C.inIdeal_top (hind (C.height + 1)))

end ContextAlgebra

/-! ### Exact `3 × 3` unitriangular criterion for the three-loop running example (equation `(1.2)`) -/

/-- Upper unitriangular `3 × 3` integer matrix `[[1, a, c], [0, 1, b], [0, 0, 1]]`. -/
def ut3 (a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![1, a, c], ![0, 1, b], ![0, 0, 1]]

/-- Exact arithmetic conjugacy criterion for the three-loop shift family (Section 1.3, equation `(1.2)`):
there exists an integer unitriangular matrix `R` with `N_{c'} R = R N_c` if and only if
`gcd(a, b) ∣ (c' - c)`. -/
theorem three_loop_conjugacy_iff (a b c c' : ℤ) :
    (∃ r s t : ℤ, ut3 a b c' * ut3 r s t = ut3 r s t * ut3 a b c) ↔
      (Int.gcd a b : ℤ) ∣ (c' - c) := by
  have hmat : ∀ r s t : ℤ,
      (ut3 a b c' * ut3 r s t = ut3 r s t * ut3 a b c) ↔ c' - c = b * r - a * s := by
    intro r s t
    constructor
    · intro h
      have h02 : (ut3 a b c' * ut3 r s t) 0 2 = (ut3 r s t * ut3 a b c) 0 2 := by rw [h]
      rw [Matrix.mul_apply, Matrix.mul_apply] at h02
      simp [ut3, Fin.sum_univ_three] at h02
      linarith
    · intro h
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;>
        simp [ut3, Fin.sum_univ_three] <;> linarith
  constructor
  · rintro ⟨r, s, t, h⟩
    have heq : c' - c = b * r - a * s := (hmat r s t).mp h
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hb r) (dvd_mul_of_dvd_left ha s)
  · rintro ⟨k, hk⟩
    have hbez : (Int.gcd a b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    refine ⟨k * Int.gcdB a b, -(k * Int.gcdA a b), 0, (hmat _ _ _).mpr ?_⟩
    calc
      c' - c = (Int.gcd a b : ℤ) * k := hk
      _ = (a * Int.gcdA a b + b * Int.gcdB a b) * k := by rw [hbez]
      _ = b * (k * Int.gcdB a b) - a * (-(k * Int.gcdA a b)) := by ring

/-- Concrete instantiation `(a, b) = (6, 10)`: `c = 0` is conjugate to `c' = 2` (even)
and not conjugate to `c' = 1` (odd). -/
theorem three_loop_6_10_parity :
    (∃ r s t : ℤ, ut3 6 10 2 * ut3 r s t = ut3 r s t * ut3 6 10 0) ∧
    ¬ (∃ r s t : ℤ, ut3 6 10 1 * ut3 r s t = ut3 r s t * ut3 6 10 0) := by
  rw [three_loop_conjugacy_iff, three_loop_conjugacy_iff]
  decide

end SoficShiftsAndVASS

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Fibonacci Polynomial-Degree Recursion for Counter Systems

This module formalizes the exact Fibonacci recurrence, the filtration-rank
update inequality `(T, S) ↦ (S + m * b, S + (m - 1) * b)` under the critical
level-gap constraint `b ≤ T`, and the exact exponent sequence `p_j` of the
sharp unit-increment counter-system family in Theorem E.
-/

namespace SoficShiftsAndVASS

/-- Standard Fibonacci sequence `f 0 = 0`, `f 1 = 1`, `f (n + 2) = f (n + 1) + f n`. -/
abbrev fib (n : ℕ) : ℕ := Nat.fib n

lemma fib_zero : fib 0 = 0 := Nat.fib_zero
lemma fib_one : fib 1 = 1 := Nat.fib_one
lemma fib_two : fib 2 = 1 := Nat.fib_two

lemma fib_add_two (n : ℕ) : fib (n + 2) = fib (n + 1) + fib n := by
  simpa [fib, add_comm] using Nat.fib_add_two (n := n)

lemma fib_mono : Monotone fib := Nat.fib_mono

lemma fib_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < fib n := Nat.fib_pos.mpr hn

/-- Exact Fibonacci polynomial-degree upper bounds for dimensions `d = 1` through `9`. -/
theorem fib_values_one_to_nine :
    fib 2 = 1 ∧ fib 3 = 2 ∧ fib 4 = 3 ∧ fib 5 = 5 ∧ fib 6 = 8 ∧
    fib 7 = 13 ∧ fib 8 = 21 ∧ fib 9 = 34 ∧ fib 10 = 55 := by
  decide

/-- Comparison with Zuleger's `2^d` upper bound: `f_{d+1} ≤ 2^d` for all `d`. -/
theorem fib_le_two_pow (d : ℕ) : fib (d + 1) ≤ 2 ^ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp
    | 1 => simp
    | d + 2 =>
      rw [fib_add_two]
      have h1 : fib (d + 1 + 1) ≤ 2 ^ (d + 1) := ih (d + 1) (by omega)
      have h2 : fib (d + 1) ≤ 2 ^ d := ih d (by omega)
      have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
      have hle : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Strict improvement over `2^d` for every dimension `d ≥ 3`. -/
theorem fib_lt_two_pow_of_ge_three {d : ℕ} (hd : 3 ≤ d) : fib (d + 1) < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [fib_add_two]
    have h1 : fib (k + 1) ≤ 2 ^ k := fib_le_two_pow k
    have h2 : fib k ≤ 2 ^ (k - 1) := by
      have hk1 : k - 1 + 1 = k := by omega
      simpa [hk1] using fib_le_two_pow (k - 1)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-- Core Fibonacci update inequality: for cumulative dimension `j` and multiplicity `m ≥ 1`,
the rank update `(T, S) ↦ (m * T + S, (m - 1) * T + S)` stays bounded by
`(f_{j + m + 1}, f_{j + m})`. -/
theorem fib_step_bound (j m : ℕ) (hm : 1 ≤ m) :
    m * fib (j + 1) + fib j ≤ fib (j + m + 1) ∧
    (m - 1) * fib (j + 1) + fib j ≤ fib (j + m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    constructor
    · have h : fib (j + 2) = fib (j + 1) + fib j := fib_add_two j
      simpa [Nat.add_assoc] using le_of_eq h.symm
    · simpa using fib_mono (Nat.le_succ j)
  | succ k hk ih =>
    rcases ih with ⟨ihT, ihS⟩
    have hmono1 : fib (j + 1) ≤ fib (j + k) := fib_mono (by omega)
    constructor
    · have hrec : fib (j + (k + 1) + 1) = fib (j + k + 1) + fib (j + k) := by
        simpa [Nat.add_assoc] using fib_add_two (j + k)
      have hmul : (k + 1) * fib (j + 1) + fib j = (k * fib (j + 1) + fib j) + fib (j + 1) := by
        ring
      omega
    · cases k with
      | zero => omega
      | succ k' =>
        have hsub : k' + 1 + 1 - 1 = k' + 1 := by omega
        have hsub0 : k' + 1 - 1 = k' := by omega
        rw [hsub]
        rw [hsub0] at ihS
        cases k' with
        | zero =>
          have h2 : fib (j + 2) = fib (j + 1) + fib j := fib_add_two j
          simpa [Nat.add_assoc] using le_of_eq h2.symm
        | succ k'' =>
          have hmul : (k'' + 1 + 1) * fib (j + 1) + fib j =
              ((k'' + 1) * fib (j + 1) + fib j) + fib (j + 1) := by ring
          have hstep : fib (j + (k'' + 1 + 1 + 1)) =
              fib (j + (k'' + 1) + 1) + fib (j + (k'' + 1)) := by
            simpa [Nat.add_assoc] using fib_add_two (j + (k'' + 1))
          have hfm : fib (j + 1) ≤ fib (j + (k'' + 1)) := fib_mono (by omega)
          omega

/-- Exact equality at multiplicity `m = 2`, showing why paired counters attain sharpness. -/
theorem fib_step_eq_two (j : ℕ) :
    2 * fib (j + 1) + fib j = fib (j + 3) ∧
    (2 - 1) * fib (j + 1) + fib j = fib (j + 2) := by
  have h1 : fib (j + 2) = fib (j + 1) + fib j := fib_add_two j
  have h2 : fib (j + 3) = fib (j + 2) + fib (j + 1) := fib_add_two (j + 1)
  omega

/-- A critical-level trace `(b_r, m_r)` satisfies the level-gap condition `b_r ≤ T`
at every step (corresponding to inequality `(9.6)` in the paper) and `m_r ≥ 1`. -/
def ValidTrace : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | T, S, (b, m) :: rest =>
      1 ≤ m ∧ b ≤ T ∧ ValidTrace (S + m * b) (S + (m - 1) * b) rest

/-- Final `(T, S)` pair produced by folding the rank updates along a trace. -/
def runTrace : ℕ → ℕ → List (ℕ × ℕ) → ℕ × ℕ
  | T, S, [] => (T, S)
  | _, S, (b, m) :: rest => runTrace (S + m * b) (S + (m - 1) * b) rest

/-- Total dimension consumed by a trace: `∑ m_r`. -/
def traceDim (tr : List (ℕ × ℕ)) : ℕ :=
  (tr.map Prod.snd).sum

/-- Inductive Fibonacci upper bound along any valid critical-level trace. -/
theorem runTrace_fib_bound_aux :
    ∀ (tr : List (ℕ × ℕ)) (j T S : ℕ),
      T ≤ fib (j + 1) → S ≤ fib j → ValidTrace T S tr →
      (runTrace T S tr).1 ≤ fib (j + traceDim tr + 1) ∧
      (runTrace T S tr).2 ≤ fib (j + traceDim tr)
  | [], j, T, S, hT, hS, _ => by
      simpa [runTrace, traceDim] using And.intro hT hS
  | (b, m) :: rest, j, T, S, hT, hS, ⟨hm, hb, hrest⟩ => by
      have hstep := fib_step_bound j m hm
      have hbT : b ≤ fib (j + 1) := le_trans hb hT
      have hT' : S + m * b ≤ fib (j + m + 1) := by
        have h1 : m * b ≤ m * fib (j + 1) := Nat.mul_le_mul_left m hbT
        omega
      have hS' : S + (m - 1) * b ≤ fib (j + m) := by
        have h1 : (m - 1) * b ≤ (m - 1) * fib (j + 1) := Nat.mul_le_mul_left (m - 1) hbT
        omega
      have ih := runTrace_fib_bound_aux rest (j + m) (S + m * b) (S + (m - 1) * b) hT' hS' hrest
      have hdim : traceDim ((b, m) :: rest) = m + traceDim rest := by
        simp [traceDim]
      simpa [runTrace, hdim, Nat.add_assoc] using ih

/-- Main Fibonacci bound for any valid critical-level trace of total dimension at most `d`. -/
theorem critical_trace_fib_bound (d : ℕ) (tr : List (ℕ × ℕ))
    (hvalid : ValidTrace 1 0 tr) (hdim : traceDim tr ≤ d) :
    (runTrace 1 0 tr).1 ≤ fib (d + 1) ∧ (runTrace 1 0 tr).2 ≤ fib d := by
  have h := runTrace_fib_bound_aux tr 0 1 0 (by simp) (by simp) hvalid
  simp only [Nat.zero_add] at h
  exact ⟨le_trans h.1 (fib_mono (Nat.add_le_add_right hdim 1)),
         le_trans h.2 (fib_mono hdim)⟩

/-- Final polynomial degree bound: if `s = 1` or `s ≤ T` at the end of a valid
critical-level trace of dimension `≤ d` (with `d ≥ 1`), then `s ≤ f_{d+1}`. -/
theorem final_degree_le_fib (d s : ℕ) (hd : 1 ≤ d) (tr : List (ℕ × ℕ))
    (hvalid : ValidTrace 1 0 tr) (hdim : traceDim tr ≤ d)
    (hs : s = 1 ∨ s ≤ (runTrace 1 0 tr).1) :
    s ≤ fib (d + 1) := by
  rcases hs with rfl | hs
  · exact le_trans (by decide : 1 ≤ fib 2) (fib_mono (by omega))
  · exact le_trans hs (critical_trace_fib_bound d tr hvalid hdim).1

/-- Phase exponent sequence `p_j` from the sharp unit-increment construction:
`p 0 = 0`, `p 1 = 1`, `p (j + 1) = p j + ∑_{i=1}^j p i` for `j ≥ 1`. -/
def phaseExp : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
      phaseExp (n + 1) +
        (Finset.Icc 1 (n + 1)).attach.sum (fun i =>
          have : i.1 < n + 2 := Nat.lt_succ_of_le (Finset.mem_Icc.mp i.2).2
          phaseExp i.1)
termination_by n => n

lemma phaseExp_zero : phaseExp 0 = 0 := by rw [phaseExp]
lemma phaseExp_one : phaseExp 1 = 1 := by rw [phaseExp]

lemma phaseExp_add_two (n : ℕ) :
    phaseExp (n + 2) = phaseExp (n + 1) + (Finset.Icc 1 (n + 1)).sum phaseExp := by
  rw [phaseExp]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) phaseExp

/-- Joint identification of `phaseExp j = f_{2j-1}` and its partial sum `= f_{2j}`. -/
theorem phaseExp_and_sum_eq_fib :
    ∀ j : ℕ, 1 ≤ j →
      phaseExp j = fib (2 * j - 1) ∧
      (Finset.Icc 1 j).sum phaseExp = fib (2 * j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    constructor
    · simp [phaseExp_one]
    · simp [Finset.Icc_self, phaseExp_one]
  | succ k hk ih =>
    rcases ih with ⟨ihp, ihs⟩
    have hpk1 : phaseExp (k + 1) = phaseExp k + (Finset.Icc 1 k).sum phaseExp := by
      cases k with
      | zero => omega
      | succ k' => exact phaseExp_add_two k'
    have hfib1 : fib (2 * (k + 1) - 1) = fib (2 * k) + fib (2 * k - 1) := by
      have hidx : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      have hidx1 : (2 * k - 1) + 1 = 2 * k := by omega
      rw [hidx, fib_add_two, hidx1]
    have hp : phaseExp (k + 1) = fib (2 * (k + 1) - 1) := by
      rw [hpk1, ihp, ihs, hfib1]; ring
    have hsum : (Finset.Icc 1 (k + 1)).sum phaseExp =
        (Finset.Icc 1 k).sum phaseExp + phaseExp (k + 1) := by
      have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
        simp [Finset.mem_Icc]
      rw [hset, Finset.sum_insert hnotmem, add_comm]
    have hfib2 : fib (2 * (k + 1)) = fib (2 * (k + 1) - 1) + fib (2 * k) := by
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      have hidx1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hidx1, hidx, fib_add_two]
    exact ⟨hp, by rw [hsum, ihs, hp, hfib2]; ring⟩

theorem phaseExp_eq_fib {j : ℕ} (hj : 1 ≤ j) : phaseExp j = fib (2 * j - 1) :=
  (phaseExp_and_sum_eq_fib j hj).1

theorem phaseExp_sum_eq_fib {j : ℕ} (hj : 1 ≤ j) :
    (Finset.Icc 1 j).sum phaseExp = fib (2 * j) :=
  (phaseExp_and_sum_eq_fib j hj).2

/-- Even dimension `d = 2h`: the top phase exponent `p_{h+1}` equals `f_{2h+1} = f_{d+1}`. -/
theorem extremal_degree_even {h : ℕ} (hh : 1 ≤ h) :
    phaseExp (h + 1) = fib (2 * h + 1) := by
  have hidx : 2 * (h + 1) - 1 = 2 * h + 1 := by omega
  simpa [hidx] using phaseExp_eq_fib (j := h + 1) (by omega)

/-- Odd dimension `d = 2h + 1`: the extra phase exponent `p_{h+1} + ∑_{i=1}^h p_i`
equals `f_{2h+2} = f_{d+1}`. -/
theorem extremal_degree_odd {h : ℕ} (hh : 1 ≤ h) :
    phaseExp (h + 1) + (Finset.Icc 1 h).sum phaseExp = fib (2 * h + 2) := by
  rw [extremal_degree_even hh, phaseExp_sum_eq_fib hh]
  simpa [Nat.add_assoc] using (fib_add_two (2 * h)).symm

end SoficShiftsAndVASS

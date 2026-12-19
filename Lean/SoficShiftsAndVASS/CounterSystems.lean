import SoficShiftsAndVASS.FibonacciBound
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Vector Addition Systems with States and Sharp Fibonacci Witnesses

This module formalizes:
1. Vector addition systems with states (VASS) with `d` counters, nonnegative
   executions, unit-increment transitions, and strong connectivity.
2. Exact run summaries `(delta, need, len)` with sequential composition and
   loop iteration, proved sound with respect to step-by-step VASS executions.
3. The concrete 6-state, 4-counter, strongly connected, unit-increment VASS of
   Figure 1, together with its exact feasible execution family of length
   `m(m+1) + 1 + r(r(m+1) + 1) = Θ(m^5)` (attaining `f_5 = 5` and `105` steps
   at `m = 4` from initial stock `17`).
4. The general `d`-counter recursive sweep length recurrence attaining exponent
   `f_{d+1}` in every dimension `d ≥ 1`.
-/

namespace SoficShiftsAndVASS

/-- A `d`-dimensional vector addition system with states over state set `Q`. -/
structure VASS (Q : Type) (d : ℕ) where
  step : Q → Q → (Fin d → ℤ) → Prop

/-- A VASS has unit increments if every transition changes each counter by `-1`, `0`, or `1`. -/
def VASS.UnitIncrements {Q : Type} {d : ℕ} (V : VASS Q d) : Prop :=
  ∀ q q' δ, V.step q q' δ → ∀ i : Fin d, -1 ≤ δ i ∧ δ i ≤ 1

/-- Control-graph reachability (ignoring counter guards). -/
inductive ControlReach {Q : Type} {d : ℕ} (V : VASS Q d) : Q → Q → Prop
  | refl (q : Q) : ControlReach V q q
  | step {q₁ q₂ q₃ : Q} {δ : Fin d → ℤ} :
      V.step q₁ q₂ δ → ControlReach V q₂ q₃ → ControlReach V q₁ q₃

lemma ControlReach.trans {Q : Type} {d : ℕ} {V : VASS Q d} {a b c : Q}
    (h1 : ControlReach V a b) (h2 : ControlReach V b c) : ControlReach V a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact ControlReach.step hs (ih h2)

/-- Strong connectivity of the underlying finite control graph. -/
def VASS.StronglyConnected {Q : Type} {d : ℕ} (V : VASS Q d) : Prop :=
  ∀ q₁ q₂ : Q, ControlReach V q₁ q₂

/-- A valid nonnegative execution of length `k` from `(q, x)` to `(q', y)`,
requiring every intermediate counter vector to remain entrywise nonnegative. -/
inductive ValidRun {Q : Type} {d : ℕ} (V : VASS Q d) :
    Q → (Fin d → ℤ) → Q → (Fin d → ℤ) → ℕ → Prop
  | nil (q : Q) (x : Fin d → ℤ) (hx : ∀ i, 0 ≤ x i) :
      ValidRun V q x q x 0
  | cons {q₁ q₂ q₃ : Q} {x y z δ : Fin d → ℤ} {k : ℕ}
      (hx : ∀ i, 0 ≤ x i)
      (hstep : V.step q₁ q₂ δ)
      (hy : y = fun i => x i + δ i)
      (hrest : ValidRun V q₂ y q₃ z k) :
      ValidRun V q₁ x q₃ z (k + 1)

lemma ValidRun.end_nonneg {Q : Type} {d : ℕ} {V : VASS Q d}
    {q₁ q₂ : Q} {x y : Fin d → ℤ} {k : ℕ}
    (h : ValidRun V q₁ x q₂ y k) : ∀ i, 0 ≤ y i := by
  induction h with
  | nil _ _ hx => exact hx
  | cons _ _ _ _ ih => exact ih

lemma ValidRun.trans {Q : Type} {d : ℕ} {V : VASS Q d}
    {q₁ q₂ q₃ : Q} {x y z : Fin d → ℤ} {k₁ k₂ : ℕ}
    (h1 : ValidRun V q₁ x q₂ y k₁) (h2 : ValidRun V q₂ y q₃ z k₂) :
    ValidRun V q₁ x q₃ z (k₁ + k₂) := by
  induction h1 with
  | nil _ _ _ => simpa using h2
  | cons hx hstep hy _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ValidRun.cons hx hstep hy (ih h2)

lemma ValidRun.shift {Q : Type} {d : ℕ} {V : VASS Q d}
    {q₁ q₂ : Q} {x y c : Fin d → ℤ} {k : ℕ}
    (hc : ∀ i, 0 ≤ c i) (h : ValidRun V q₁ x q₂ y k) :
    ValidRun V q₁ (fun i => x i + c i) q₂ (fun i => y i + c i) k := by
  induction h with
  | nil q x hx =>
    exact ValidRun.nil q (fun i => x i + c i) (fun i => add_nonneg (hx i) (hc i))
  | cons hx hstep hy _ ih =>
    refine ValidRun.cons (fun i => add_nonneg (hx i) (hc i)) hstep ?_ ih
    ext i
    rw [hy]
    ring

/-- A verified run summary from `q₁` to `q₂`: whenever the starting stock satisfies
`x i ≥ need i` for all `i`, there is a valid nonnegative execution of length `len`
ending at `q₂` with stock `x + delta`. -/
structure RunSummary {Q : Type} {d : ℕ} (V : VASS Q d) (q₁ q₂ : Q) where
  delta : Fin d → ℤ
  need : Fin d → ℤ
  len : ℕ
  need_nonneg : ∀ i, 0 ≤ need i
  sound : ∀ x : Fin d → ℤ, (∀ i, need i ≤ x i) →
    ValidRun V q₁ x q₂ (fun i => x i + delta i) len

/-- Single-edge summary for any transition `V.step q₁ q₂ δ`. -/
def RunSummary.ofEdge {Q : Type} {d : ℕ} {V : VASS Q d} {q₁ q₂ : Q}
    (δ : Fin d → ℤ) (hstep : V.step q₁ q₂ δ) : RunSummary V q₁ q₂ where
  delta := δ
  need := fun i => max 0 (-δ i)
  len := 1
  need_nonneg := fun i => le_max_left 0 (-δ i)
  sound := fun x hx => by
    have hx0 : ∀ i, 0 ≤ x i := fun i => le_trans (le_max_left 0 (-δ i)) (hx i)
    have hy0 : ∀ i, 0 ≤ x i + δ i := fun i => by
      have := le_trans (le_max_right 0 (-δ i)) (hx i)
      omega
    exact ValidRun.cons hx0 hstep rfl (ValidRun.nil q₂ _ hy0)

/-- Sequential composition of two compatible run summaries. -/
def RunSummary.comp {Q : Type} {d : ℕ} {V : VASS Q d} {q₁ q₂ q₃ : Q}
    (r₁ : RunSummary V q₁ q₂) (r₂ : RunSummary V q₂ q₃) : RunSummary V q₁ q₃ where
  delta := fun i => r₁.delta i + r₂.delta i
  need := fun i => max (r₁.need i) (r₂.need i - r₁.delta i)
  len := r₁.len + r₂.len
  need_nonneg := fun i => le_trans (r₁.need_nonneg i) (le_max_left _ _)
  sound := fun x hx => by
    have hx1 : ∀ i, r₁.need i ≤ x i := fun i => le_trans (le_max_left _ _) (hx i)
    have hx2 : ∀ i, r₂.need i ≤ x i + r₁.delta i := fun i => by
      have := le_trans (le_max_right (r₁.need i) (r₂.need i - r₁.delta i)) (hx i)
      omega
    have hrun := (r₁.sound x hx1).trans (r₂.sound (fun i => x i + r₁.delta i) hx2)
    have hend : (fun i => x i + r₁.delta i + r₂.delta i) =
        (fun i => x i + (r₁.delta i + r₂.delta i)) := by
      ext i; ring
    simpa [hend] using hrun

/-- Exact `k`-fold iteration of a closed run summary `q → q` (`k ≥ 1`). -/
def RunSummary.iter {Q : Type} {d : ℕ} {V : VASS Q d} {q : Q}
    (r : RunSummary V q q) (k : ℕ) (hk : 1 ≤ k) : RunSummary V q q where
  delta := fun i => (k : ℤ) * r.delta i
  need := fun i => r.need i + ((k - 1 : ℕ) : ℤ) * max 0 (-r.delta i)
  len := k * r.len
  need_nonneg := fun i => by
    have h1 := r.need_nonneg i
    have h2 : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * max 0 (-r.delta i) :=
      mul_nonneg (Int.natCast_nonneg _) (le_max_left 0 _)
    omega
  sound := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro x hx
      have hx' : ∀ i, r.need i ≤ x i := fun i => by simpa using hx i
      simpa using r.sound x hx'
    | succ m hm ih =>
      intro x hx
      have hx1 : ∀ i, r.need i ≤ x i := fun i => by
        have hpos : (0 : ℤ) ≤ ((m : ℕ) : ℤ) * max 0 (-r.delta i) :=
          mul_nonneg (Int.natCast_nonneg _) (le_max_left 0 _)
        have hxi := hx i
        simp only [Nat.add_sub_cancel] at hxi
        omega
      have hx2 : ∀ i, r.need i + ((m - 1 : ℕ) : ℤ) * max 0 (-r.delta i) ≤ x i + r.delta i := by
        intro i
        have hxi := hx i
        simp only [Nat.add_sub_cancel] at hxi
        have hm1 : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
        have hmax : -r.delta i ≤ max 0 (-r.delta i) := le_max_right 0 (-r.delta i)
        have hmul : ((m : ℕ) : ℤ) * max 0 (-r.delta i) =
            ((m - 1 : ℕ) : ℤ) * max 0 (-r.delta i) + max 0 (-r.delta i) := by
          rw [hm1]; ring
        linarith
      have hrun := (r.sound x hx1).trans (ih (fun i => x i + r.delta i) hx2)
      have hlen : r.len + m * r.len = (m + 1) * r.len := by ring
      have hend : (fun i => x i + r.delta i + (m : ℤ) * r.delta i) =
          (fun i => x i + ((m + 1 : ℕ) : ℤ) * r.delta i) := by
        ext i; push_cast; ring
      rw [hlen, hend] at hrun
      exact hrun

/-! ### Concrete 6-state, 4-counter, strongly connected, unit-increment VASS (Figure 1) -/

/-- The six control states of the sharp 4-counter VASS of Figure 1:
`s1, s2` form Phase 1; `s3, s4, s5, s6` form Phase 2. -/
inductive State4
  | s1 | s2 | s3 | s4 | s5 | s6
  deriving DecidableEq

/-- Transition relation of the sharp 4-counter VASS (`u, v, U, V` indexed by `Fin 4`).
- Phase 1 (`s1, s2`): every edge adds `+1` to counter `2` (`U`), while loops transfer
  between `u` (`0`) and `v` (`1`) and outer crossings spend `u`.
- Phase 2 (`s3, s4, s5, s6`): inner sweeps transfer `(u, v)` and `(U, V)` with no
  production, and outer crossings `s3 ↔ s5` spend `U`.
- Ring edges `s1 ↔ s3` spend `u`, making the control graph strongly connected. -/
def vass4 : VASS State4 4 where
  step q q' δ :=
    -- Phase 1
    (q = .s1 ∧ q' = .s1 ∧ δ = ![-1, 1, 1, 0]) ∨
    (q = .s2 ∧ q' = .s2 ∧ δ = ![1, -1, 1, 0]) ∨
    (q = .s1 ∧ q' = .s2 ∧ δ = ![-1, 0, 1, 0]) ∨
    (q = .s2 ∧ q' = .s1 ∧ δ = ![-1, 0, 1, 0]) ∨
    -- Inter-phase ring edges
    (q = .s1 ∧ q' = .s3 ∧ δ = ![-1, 0, 0, 0]) ∨
    (q = .s3 ∧ q' = .s1 ∧ δ = ![-1, 0, 0, 0]) ∨
    -- Phase 2: positive half (s3, s4) and negative half (s5, s6)
    (q = .s3 ∧ q' = .s3 ∧ δ = ![-1, 1, 0, 0]) ∨
    (q = .s4 ∧ q' = .s4 ∧ δ = ![1, -1, 0, 0]) ∨
    (q = .s3 ∧ q' = .s4 ∧ δ = ![0, 0, -1, 1]) ∨
    (q = .s4 ∧ q' = .s3 ∧ δ = ![0, 0, -1, 1]) ∨
    (q = .s5 ∧ q' = .s5 ∧ δ = ![-1, 1, 0, 0]) ∨
    (q = .s6 ∧ q' = .s6 ∧ δ = ![1, -1, 0, 0]) ∨
    (q = .s5 ∧ q' = .s6 ∧ δ = ![0, 0, 1, -1]) ∨
    (q = .s6 ∧ q' = .s5 ∧ δ = ![0, 0, 1, -1]) ∨
    (q = .s3 ∧ q' = .s5 ∧ δ = ![0, 0, -1, 0]) ∨
    (q = .s5 ∧ q' = .s3 ∧ δ = ![0, 0, -1, 0])

/-- Every transition of `vass4` has increments in `{-1, 0, 1}^4`. -/
theorem vass4_unit_increments : vass4.UnitIncrements := by
  intro q q' δ h i
  rcases h with
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    fin_cases i <;> decide

private lemma vass4_reach_s1 (q : State4) : ControlReach vass4 q .s1 := by
  cases q with
  | s1 => exact .refl _
  | s2 => exact .step (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) (.refl _)
  | s3 => exact .step (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))) (.refl _)
  | s4 =>
    exact .step (by right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
      (.step (by right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _))
  | s5 =>
    exact .step (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩)
      (.step (by right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _))
  | s6 =>
    exact .step (by right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
      (.step (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩)
        (.step (by right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _)))

private lemma vass4_reach_from_s1 (q : State4) : ControlReach vass4 .s1 q := by
  cases q with
  | s1 => exact .refl _
  | s2 => exact .step (by right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _)
  | s3 => exact .step (by right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _)
  | s4 =>
    exact .step (by right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
      (.step (by right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _))
  | s5 =>
    exact .step (by right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
      (.step (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _))
  | s6 =>
    exact .step (by right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
      (.step (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
        (.step (by right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩) (.refl _)))

/-- The control graph of `vass4` is strongly connected. -/
theorem vass4_strongly_connected : vass4.StronglyConnected :=
  fun q₁ q₂ => (vass4_reach_s1 q₁).trans (vass4_reach_from_s1 q₂)

/-- Exact feasible witness execution of Figure 1: for every `k ≥ 2` (setting `m = 2k`,
`r = 2 * ((m * (m + 1)) / 8)`), starting at state `s1` with stock `(4m + 1, 0, 0, 0)` yields
a valid nonnegative execution of `vass4` of exact length `m(m + 1) + 1 + r(r(m + 1) + 1)`. -/
theorem vass4_degree_five_witness (k : ℕ) (hk : 2 ≤ k) :
    let m : ℕ := 2 * k
    let r : ℕ := 2 * (m * (m + 1) / 8)
    ∃ y : Fin 4 → ℤ,
      ValidRun vass4 .s1 ![(4 * m + 1 : ℤ), 0, 0, 0] .s3 y
        (m * (m + 1) + 1 + r * (r * (m + 1) + 1)) := by
  intro m r
  have hm : 4 ≤ m := by omega
  have hr_half : 1 ≤ m * (m + 1) / 8 := by
    have hmul : 20 ≤ m * (m + 1) := by nlinarith
    omega
  have hr_le : 4 * r ≤ m * (m + 1) := by
    have : 8 * (m * (m + 1) / 8) ≤ m * (m + 1) := Nat.mul_div_le (m * (m + 1)) 8
    omega
  -- Build edge summaries
  let e11 := RunSummary.ofEdge (V := vass4) (q₁ := .s1) (q₂ := .s1) ![-1, 1, 1, 0] (Or.inl ⟨rfl, rfl, rfl⟩)
  let e22 := RunSummary.ofEdge (V := vass4) (q₁ := .s2) (q₂ := .s2) ![1, -1, 1, 0] (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  let e12 := RunSummary.ofEdge (V := vass4) (q₁ := .s1) (q₂ := .s2) ![-1, 0, 1, 0] (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  let e21 := RunSummary.ofEdge (V := vass4) (q₁ := .s2) (q₂ := .s1) ![-1, 0, 1, 0] (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
  let e13 := RunSummary.ofEdge (V := vass4) (q₁ := .s1) (q₂ := .s3) ![-1, 0, 0, 0] (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
  let e33 := RunSummary.ofEdge (V := vass4) (q₁ := .s3) (q₂ := .s3) ![-1, 1, 0, 0] (by right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e44 := RunSummary.ofEdge (V := vass4) (q₁ := .s4) (q₂ := .s4) ![1, -1, 0, 0] (by right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e34 := RunSummary.ofEdge (V := vass4) (q₁ := .s3) (q₂ := .s4) ![0, 0, -1, 1] (by right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e43 := RunSummary.ofEdge (V := vass4) (q₁ := .s4) (q₂ := .s3) ![0, 0, -1, 1] (by right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e55 := RunSummary.ofEdge (V := vass4) (q₁ := .s5) (q₂ := .s5) ![-1, 1, 0, 0] (by right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e66 := RunSummary.ofEdge (V := vass4) (q₁ := .s6) (q₂ := .s6) ![1, -1, 0, 0] (by right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e56 := RunSummary.ofEdge (V := vass4) (q₁ := .s5) (q₂ := .s6) ![0, 0, 1, -1] (by right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e65 := RunSummary.ofEdge (V := vass4) (q₁ := .s6) (q₂ := .s5) ![0, 0, 1, -1] (by right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e35 := RunSummary.ofEdge (V := vass4) (q₁ := .s3) (q₂ := .s5) ![0, 0, -1, 0] (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
  let e53 := RunSummary.ofEdge (V := vass4) (q₁ := .s5) (q₂ := .s3) ![0, 0, -1, 0] (by right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩)
  -- Phase 1: k pairs of (m loops at s1, cross to s2, m loops at s2, cross to s1), then cross to s3
  let p1pair := ((e11.iter m (by omega)).comp e12).comp ((e22.iter m (by omega)).comp e21)
  let phase1 := (p1pair.iter k (by omega)).comp e13
  -- Phase 2 positive sweep (s3 → s3): (r/2) pairs of (m loops at s3, cross to s4, m loops at s4, cross to s3)
  let s2posPair := ((e33.iter m (by omega)).comp e34).comp ((e44.iter m (by omega)).comp e43)
  let s2pos := s2posPair.iter (m * (m + 1) / 8) hr_half
  -- Phase 2 negative sweep (s5 → s5)
  let s2negPair := ((e55.iter m (by omega)).comp e56).comp ((e66.iter m (by omega)).comp e65)
  let s2neg := s2negPair.iter (m * (m + 1) / 8) hr_half
  -- Phase 2 outer pair and full phase 2
  let p2pair := (s2pos.comp e35).comp (s2neg.comp e53)
  let phase2 := p2pair.iter (m * (m + 1) / 8) hr_half
  let full := phase1.comp phase2
  refine ⟨fun i => (![(4 * m + 1 : ℤ), 0, 0, 0] i) + full.delta i, ?_⟩
  have hlen : full.len = m * (m + 1) + 1 + r * (r * (m + 1) + 1) := by
    simp only [full, phase1, phase2, p1pair, p2pair, s2pos, s2neg, s2posPair, s2negPair,
      RunSummary.comp, RunSummary.iter, RunSummary.ofEdge]
    change k * (m * 1 + 1 + (m * 1 + 1)) + 1 +
      (m * (m + 1) / 8) * (((m * (m + 1) / 8) * (m * 1 + 1 + (m * 1 + 1)) + 1) +
        ((m * (m + 1) / 8) * (m * 1 + 1 + (m * 1 + 1)) + 1)) =
      m * (m + 1) + 1 + r * (r * (m + 1) + 1)
    have hmdef : m = 2 * k := rfl
    have hrdef : r = 2 * (m * (m + 1) / 8) := rfl
    rw [hrdef]
    calc
      k * (m * 1 + 1 + (m * 1 + 1)) + 1 +
        (m * (m + 1) / 8) * (((m * (m + 1) / 8) * (m * 1 + 1 + (m * 1 + 1)) + 1) +
          ((m * (m + 1) / 8) * (m * 1 + 1 + (m * 1 + 1)) + 1))
          = (2 * k) * (m + 1) + 1 +
            (2 * (m * (m + 1) / 8)) * ((2 * (m * (m + 1) / 8)) * (m + 1) + 1) := by ring
      _ = m * (m + 1) + 1 +
            (2 * (m * (m + 1) / 8)) * ((2 * (m * (m + 1) / 8)) * (m + 1) + 1) := by rw [← hmdef]
  rw [← hlen]
  have hv0 : ∀ (a b c d : ℤ), ![a, b, c, d] ⟨0, by decide⟩ = a := fun _ _ _ _ => rfl
  have hv1 : ∀ (a b c d : ℤ), ![a, b, c, d] ⟨1, by decide⟩ = b := fun _ _ _ _ => rfl
  have hv2 : ∀ (a b c d : ℤ), ![a, b, c, d] ⟨2, by decide⟩ = c := fun _ _ _ _ => rfl
  have hv3 : ∀ (a b c d : ℤ), ![a, b, c, d] ⟨3, by decide⟩ = d := fun _ _ _ _ => rfl
  set q : ℕ := m * (m + 1) / 8 with hq_def
  have h4r : (4 : ℤ) * (r : ℤ) ≤ (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast hr_le
  have hkd : (m : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (rfl : m = 2 * k)
  have hrd : (r : ℤ) = 2 * (q : ℤ) := by exact_mod_cast (rfl : r = 2 * q)
  have hqpos : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hr_half
  have hp1_d : ∀ i, p1pair.delta i = ![-2, 0, 2 * (m : ℤ) + 2, 0] i := by
    intro i; fin_cases i <;>
      (simp only [p1pair, e11, e12, e22, e21, RunSummary.comp, RunSummary.iter, RunSummary.ofEdge,
        hv0, hv1, hv2, hv3]; ring)
  have hp1_n : ∀ i, p1pair.need i ≤ ![(m : ℤ) + 1, 0, 0, 0] i := by
    intro i; fin_cases i <;>
      (simp only [p1pair, e11, e12, e22, e21, RunSummary.comp, RunSummary.iter, RunSummary.ofEdge,
        hv0, hv1, hv2, hv3]; try norm_num; try omega)
  have hph1_d : ∀ i, phase1.delta i = ![-(m : ℤ) - 1, 0, (m : ℤ) * ((m : ℤ) + 1), 0] i := by
    intro i
    simp only [phase1, RunSummary.comp, RunSummary.iter, hp1_d]
    fin_cases i <;>
      (simp only [e13, RunSummary.ofEdge, hv0, hv1, hv2, hv3]; nlinarith)
  have hph1_n : ∀ i, phase1.need i ≤ ![2 * (m : ℤ), 0, 0, 0] i := by
    intro i
    simp only [phase1, RunSummary.comp, RunSummary.iter, hp1_d]
    have h1 := hp1_n i
    have hmax2 : max (0 : ℤ) (-2 + -(2 * (m : ℤ))) = 0 := max_eq_left (by omega)
    fin_cases i <;>
      (simp only [e13, RunSummary.ofEdge, hv0, hv1, hv2, hv3] at h1 ⊢;
       try norm_num at h1 ⊢;
       try rw [hmax2];
       try (constructor <;> first | omega | nlinarith);
       try omega)
  have hs2p_d : ∀ i, s2posPair.delta i = ![0, 0, -2, 2] i := by
    intro i; fin_cases i <;>
      (simp only [s2posPair, e33, e34, e44, e43, RunSummary.comp, RunSummary.iter, RunSummary.ofEdge,
        hv0, hv1, hv2, hv3]; ring)
  have hs2p_n : ∀ i, s2posPair.need i ≤ ![(m : ℤ), 0, 2, 0] i := by
    intro i; fin_cases i <;>
      (simp only [s2posPair, e33, e34, e44, e43, RunSummary.comp, RunSummary.iter, RunSummary.ofEdge,
        hv0, hv1, hv2, hv3]; try norm_num; try omega)
  have hs2n_d : ∀ i, s2negPair.delta i = ![0, 0, 2, -2] i := by
    intro i; fin_cases i <;>
      (simp only [s2negPair, e55, e56, e66, e65, RunSummary.comp, RunSummary.iter, RunSummary.ofEdge,
        hv0, hv1, hv2, hv3]; ring)
  have hs2n_n : ∀ i, s2negPair.need i ≤ ![(m : ℤ), 0, 0, 2] i := by
    intro i; fin_cases i <;>
      (simp only [s2negPair, e55, e56, e66, e65, RunSummary.comp, RunSummary.iter, RunSummary.ofEdge,
        hv0, hv1, hv2, hv3]; try norm_num; try omega)
  have hs2pos_d : ∀ i, s2pos.delta i = ![0, 0, -(r : ℤ), (r : ℤ)] i := by
    intro i
    simp only [s2pos, RunSummary.iter, hs2p_d]
    fin_cases i <;>
      (simp only [hv0, hv1, hv2, hv3]; linarith)
  have hs2pos_n : ∀ i, s2pos.need i ≤ ![(m : ℤ), 0, (r : ℤ), 0] i := by
    intro i
    simp only [s2pos, RunSummary.iter, hs2p_d]
    have h1 := hs2p_n i
    fin_cases i <;>
      (simp only [hv0, hv1, hv2, hv3] at h1 ⊢; try norm_num at h1 ⊢; try omega)
  have hs2neg_d : ∀ i, s2neg.delta i = ![0, 0, (r : ℤ), -(r : ℤ)] i := by
    intro i
    simp only [s2neg, RunSummary.iter, hs2n_d]
    fin_cases i <;>
      (simp only [hv0, hv1, hv2, hv3]; linarith)
  have hs2neg_n : ∀ i, s2neg.need i ≤ ![(m : ℤ), 0, 0, (r : ℤ)] i := by
    intro i
    simp only [s2neg, RunSummary.iter, hs2n_d]
    have h1 := hs2n_n i
    fin_cases i <;>
      (simp only [hv0, hv1, hv2, hv3] at h1 ⊢; try norm_num at h1 ⊢; try omega)
  have hp2_d : ∀ i, p2pair.delta i = ![0, 0, -2, 0] i := by
    intro i
    simp only [p2pair, RunSummary.comp, hs2pos_d, hs2neg_d]
    fin_cases i <;>
      (simp only [e35, e53, RunSummary.ofEdge, hv0, hv1, hv2, hv3]; ring)
  have hp2_n : ∀ i, p2pair.need i ≤ ![(m : ℤ), 0, (r : ℤ) + 1, 0] i := by
    intro i
    simp only [p2pair, RunSummary.comp, hs2pos_d, hs2neg_d]
    have h1 := hs2pos_n i
    have h2 := hs2neg_n i
    fin_cases i <;>
      (simp only [e35, e53, RunSummary.ofEdge, hv0, hv1, hv2, hv3] at h1 h2 ⊢;
       try norm_num at h1 h2 ⊢; try omega)
  have hph2_n : ∀ i, phase2.need i ≤ ![(m : ℤ), 0, 2 * (r : ℤ) - 1, 0] i := by
    intro i
    simp only [phase2, RunSummary.iter, hp2_d]
    have h1 := hp2_n i
    fin_cases i <;>
      (simp only [hv0, hv1, hv2, hv3] at h1 ⊢; try norm_num at h1 ⊢; try omega)
  refine full.sound ![(4 * m + 1 : ℤ), 0, 0, 0] ?_
  intro i
  simp only [full, RunSummary.comp, hph1_d]
  have h1 := hph1_n i
  have h2 := hph2_n i
  fin_cases i <;>
    (simp only [hv0, hv1, hv2, hv3] at h1 h2 ⊢; first | omega | nlinarith)

/-- Numerical specialization at `m = 4` (`k = 2`): `105` feasible steps from initial stock `17`. -/
theorem vass4_m4_exact_105 :
    ∃ y : Fin 4 → ℤ, ValidRun vass4 .s1 ![17, 0, 0, 0] .s3 y 105 := by
  simpa using vass4_degree_five_witness 2 (le_refl 2)

/-- Quintic polynomial lower bound for the 4-counter VASS witness:
for every `k ≥ 4` (`m = 2k ≥ 8`), the witness length `L` satisfies `64 * L ≥ m^5`. -/
theorem vass4_quintic_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    let m : ℕ := 2 * k
    let r : ℕ := 2 * (m * (m + 1) / 8)
    m ^ 5 ≤ 64 * (m * (m + 1) + 1 + r * (r * (m + 1) + 1)) := by
  intro m r
  have hm : 8 ≤ m := by omega
  have hdiv : m * (m + 1) - 7 ≤ 8 * (m * (m + 1) / 8) := by omega
  have hr4 : m * (m + 1) - 7 ≤ 4 * r := by omega
  have hm2 : m * m ≤ 8 * r := by
    have hmul : m * m + 7 ≤ m * (m + 1) := by nlinarith
    omega
  have hr2 : m ^ 4 ≤ 64 * (r * r) := by nlinarith
  have hr3 : m ^ 5 ≤ 64 * (r * r * (m + 1)) := by nlinarith
  nlinarith

/-! ### General `d`-counter sweep scale recurrence attaining Fibonacci exponent `f_{d+1}` -/

/-- The scale sequence `r_j(n)` of the extremal construction (Section 9.3):
`rScale n 1 = 2n`, and `rScale n (j + 1) = 2 * ((rScale n j * ∏_{i=1}^j rScale n i) / 8)`. -/
def rScale (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2 * n
  | j + 2 =>
      2 * (rScale n (j + 1) *
        ((Finset.Icc 1 (j + 1)).attach.prod (fun i =>
          have : i.1 < j + 2 := Nat.lt_succ_of_le (Finset.mem_Icc.mp i.2).2
          rScale n i.1)) / 8)
termination_by j => j

lemma rScale_zero (n : ℕ) : rScale n 0 = 1 := by rw [rScale]
lemma rScale_one (n : ℕ) : rScale n 1 = 2 * n := by rw [rScale]

lemma rScale_add_two (n j : ℕ) :
    rScale n (j + 2) = 2 * (rScale n (j + 1) * ((Finset.Icc 1 (j + 1)).prod (rScale n)) / 8) := by
  rw [rScale]
  congr 2
  congr 1
  exact Finset.prod_attach (Finset.Icc 1 (j + 1)) (rScale n)

lemma rScale_even (n : ℕ) {j : ℕ} (hj : 1 ≤ j) : Even (rScale n j) := by
  cases j with
  | zero => omega
  | succ j' =>
    cases j' with
    | zero => exact ⟨n, by rw [rScale_one]; ring⟩
    | succ j'' => exact ⟨_, by rw [rScale_add_two]; ring⟩

/-- Exact polynomial lower bound for the extremal scale recurrence:
at scale `n = 8 * m` (`m ≥ 1`), `rScale (8 * m) j ≥ 8 * m^(phaseExp j)` for all `j ≥ 1`,
and the sweep-length product satisfies `∏_{i=1}^j rScale (8 * m) i ≥ 8 * m^(f_{2j})`. -/
theorem rScale_ge_pow (m : ℕ) (hm : 1 ≤ m) :
    ∀ j : ℕ, 1 ≤ j →
      8 * m ^ phaseExp j ≤ rScale (8 * m) j ∧
      8 * m ^ ((Finset.Icc 1 j).sum phaseExp) ≤ (Finset.Icc 1 j).prod (rScale (8 * m)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    constructor
    · rw [phaseExp_one, pow_one, rScale_one]; omega
    · simp only [Finset.Icc_self, Finset.sum_singleton, Finset.prod_singleton,
        phaseExp_one, pow_one, rScale_one]; omega
  | succ k hk ih =>
    rcases ih with ⟨ihr, ihp⟩
    have hpk1 : phaseExp (k + 1) = phaseExp k + (Finset.Icc 1 k).sum phaseExp := by
      cases k with
      | zero => omega
      | succ k' => exact phaseExp_add_two k'
    have hrk1 : rScale (8 * m) (k + 1) =
        2 * (rScale (8 * m) k * ((Finset.Icc 1 k).prod (rScale (8 * m))) / 8) := by
      cases k with
      | zero => omega
      | succ k' => exact rScale_add_two (8 * m) k'
    have hprod_ge : 64 * m ^ phaseExp (k + 1) ≤
        rScale (8 * m) k * ((Finset.Icc 1 k).prod (rScale (8 * m))) := by
      rw [hpk1, pow_add]
      have hmul := Nat.mul_le_mul ihr ihp
      linarith
    have hdiv : 8 * m ^ phaseExp (k + 1) ≤
        rScale (8 * m) k * ((Finset.Icc 1 k).prod (rScale (8 * m))) / 8 := by
      omega
    have hr_next : 8 * m ^ phaseExp (k + 1) ≤ rScale (8 * m) (k + 1) := by
      rw [hrk1]; omega
    have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp [Finset.mem_Icc]
    have hsum : (Finset.Icc 1 (k + 1)).sum phaseExp =
        phaseExp (k + 1) + (Finset.Icc 1 k).sum phaseExp := by
      rw [hset, Finset.sum_insert hnotmem]
    have hprod : (Finset.Icc 1 (k + 1)).prod (rScale (8 * m)) =
        rScale (8 * m) (k + 1) * (Finset.Icc 1 k).prod (rScale (8 * m)) := by
      rw [hset, Finset.prod_insert hnotmem]
    have hprod_next : 8 * m ^ ((Finset.Icc 1 (k + 1)).sum phaseExp) ≤
        (Finset.Icc 1 (k + 1)).prod (rScale (8 * m)) := by
      rw [hsum, pow_add, hprod]
      have hmul := Nat.mul_le_mul hr_next ihp
      have h64 : 8 * m ^ phaseExp (k + 1) * (8 * m ^ (Finset.Icc 1 k).sum phaseExp) =
          64 * (m ^ phaseExp (k + 1) * m ^ (Finset.Icc 1 k).sum phaseExp) := by ring
      omega
    exact ⟨hr_next, hprod_next⟩

/-- In even dimension `d = 2h` (`h ≥ 1`), the top phase length lower bound
`rScale (8 * m) h * ∏_{i=1}^h rScale (8 * m) i` is at least `m^(f_{2h+1}) = m^(f_{d+1})`. -/
theorem extremal_length_ge_pow_even (h m : ℕ) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    m ^ fib (2 * h + 1) ≤
      rScale (8 * m) h * (Finset.Icc 1 h).prod (rScale (8 * m)) := by
  have h1 := rScale_ge_pow m hm h hh
  have hpk : phaseExp (h + 1) = phaseExp h + (Finset.Icc 1 h).sum phaseExp := by
    cases h with
    | zero => omega
    | succ h' => exact phaseExp_add_two h'
  rw [← extremal_degree_even hh, hpk, pow_add]
  have hmul := Nat.mul_le_mul h1.1 h1.2
  have h64 : 8 * m ^ phaseExp h * (8 * m ^ (Finset.Icc 1 h).sum phaseExp) =
      64 * (m ^ phaseExp h * m ^ (Finset.Icc 1 h).sum phaseExp) := by ring
  omega

/-- In odd dimension `d = 2h + 1` (`h ≥ 1`), the extra phase length lower bound
`rScale (8 * m) (h + 1) * ∏_{i=1}^h rScale (8 * m) i` is at least `m^(f_{2h+2}) = m^(f_{d+1})`. -/
theorem extremal_length_ge_pow_odd (h m : ℕ) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    m ^ fib (2 * h + 2) ≤
      rScale (8 * m) (h + 1) * (Finset.Icc 1 h).prod (rScale (8 * m)) := by
  have h1 := (rScale_ge_pow m hm (h + 1) (by omega)).1
  have h2 := (rScale_ge_pow m hm h hh).2
  rw [← extremal_degree_odd hh, pow_add]
  have hmul := Nat.mul_le_mul h1 h2
  have h64 : 8 * m ^ phaseExp (h + 1) * (8 * m ^ (Finset.Icc 1 h).sum phaseExp) =
      64 * (m ^ phaseExp (h + 1) * m ^ (Finset.Icc 1 h).sum phaseExp) := by ring
  omega

end SoficShiftsAndVASS

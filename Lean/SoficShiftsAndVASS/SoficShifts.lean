import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Two-Sided Subshifts, Sliding-Block Codes, Conjugacy Invariants, and Inclusion-Exclusion

This module formalizes:
1. Two-sided full shifts `ℤ → A`, right translation `(T x) i = x (i - 1)`,
   subshifts, sliding-block codes of radius `w`, and shift equivariance.
2. Topological conjugacy of subshifts (`ShiftConjugacy`) as an equivalence relation,
   and conjugacy invariance of periodic points (for every period `p`) and surjunctivity.
3. The exact combinatorial alternating-sum cancellation identity at the heart of
   the One-Boundary Lemma (Lemma 3.1, Section 3.1):
   `∑_{∅ ≠ S ⊆ {0, …, B}} (-1)^{|S|-1} D(min S) = D(B)`.
-/

namespace SoficShiftsAndVASS

/-- Right translation on the two-sided full shift `ℤ → A`: `(shiftRight x) i = x (i - 1)`. -/
def shiftRight {A : Type*} (x : ℤ → A) : ℤ → A := fun i => x (i - 1)

/-- Left translation inverse to `shiftRight`: `(shiftLeft x) i = x (i + 1)`. -/
def shiftLeft {A : Type*} (x : ℤ → A) : ℤ → A := fun i => x (i + 1)

lemma shiftRight_shiftLeft {A : Type*} (x : ℤ → A) : shiftRight (shiftLeft x) = x := by
  ext i; simp [shiftRight, shiftLeft]

lemma shiftLeft_shiftRight {A : Type*} (x : ℤ → A) : shiftLeft (shiftRight x) = x := by
  ext i; simp [shiftRight, shiftLeft]

lemma shiftRight_iterate {A : Type*} (x : ℤ → A) (k : ℕ) (i : ℤ) :
    shiftRight^[k] x i = x (i - k) := by
  induction k generalizing x i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftRight, Nat.cast_add, Nat.cast_one]
    congr 1; ring

/-- A two-sided subshift over alphabet `A`: a set of bi-infinite sequences invariant
under both `shiftRight` and `shiftLeft`. -/
structure Subshift (A : Type*) where
  carrier : Set (ℤ → A)
  shift_mem : ∀ {x}, x ∈ carrier → shiftRight x ∈ carrier
  shiftLeft_mem : ∀ {x}, x ∈ carrier → shiftLeft x ∈ carrier

/-- A sliding-block code of radius `w` with local block map on windows of length `2w + 1`. -/
structure SlidingBlockCode (A B : Type*) where
  radius : ℕ
  localRule : (Fin (2 * radius + 1) → A) → B

/-- Global map induced by a sliding-block code. -/
def SlidingBlockCode.eval {A B : Type*} (f : SlidingBlockCode A B) (x : ℤ → A) : ℤ → B :=
  fun i => f.localRule (fun j => x (i - f.radius + j.val))

/-- Every sliding-block code commutes with right translation. -/
theorem SlidingBlockCode.commutes_shiftRight {A B : Type*}
    (f : SlidingBlockCode A B) (x : ℤ → A) :
    f.eval (shiftRight x) = shiftRight (f.eval x) := by
  ext i
  simp only [SlidingBlockCode.eval, shiftRight]
  congr 1
  ext j
  congr 1
  ring

/-- Every sliding-block code commutes with all iterates of right translation. -/
theorem SlidingBlockCode.commutes_shiftRight_iter {A B : Type*}
    (f : SlidingBlockCode A B) (k : ℕ) (x : ℤ → A) :
    f.eval (shiftRight^[k] x) = shiftRight^[k] (f.eval x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih, f.commutes_shiftRight]

/-- Identity sliding-block code of radius `0`. -/
def SlidingBlockCode.id (A : Type*) : SlidingBlockCode A A where
  radius := 0
  localRule := fun w => w ⟨0, by omega⟩

lemma SlidingBlockCode.id_eval {A : Type*} (x : ℤ → A) :
    (SlidingBlockCode.id A).eval x = x := by
  ext i
  simp [SlidingBlockCode.id, SlidingBlockCode.eval]

/-- Composition of two sliding-block codes of radii `w₁, w₂` has radius `w₁ + w₂`. -/
def SlidingBlockCode.comp {A B C : Type*}
    (g : SlidingBlockCode B C) (f : SlidingBlockCode A B) : SlidingBlockCode A C where
  radius := g.radius + f.radius
  localRule := fun w =>
    g.localRule (fun j =>
      f.localRule (fun k =>
        w ⟨j.val + k.val, by omega⟩))

lemma SlidingBlockCode.comp_eval {A B C : Type*}
    (g : SlidingBlockCode B C) (f : SlidingBlockCode A B) (x : ℤ → A) :
    (g.comp f).eval x = g.eval (f.eval x) := by
  ext i
  simp only [SlidingBlockCode.comp, SlidingBlockCode.eval]
  congr 1
  ext j
  congr 1
  ext k
  congr 1
  push_cast
  ring

/-- A sliding-block morphism between subshifts `X` and `Y`. -/
structure ShiftMorphism {A B : Type*} (X : Subshift A) (Y : Subshift B) where
  code : SlidingBlockCode A B
  mapsTo : ∀ {x}, x ∈ X.carrier → code.eval x ∈ Y.carrier

/-- A topological conjugacy between subshifts `X` and `Y`: a pair of mutually inverse
sliding-block morphisms. -/
structure ShiftConjugacy {A B : Type*} (X : Subshift A) (Y : Subshift B) where
  toFun : ShiftMorphism X Y
  invFun : ShiftMorphism Y X
  left_inv : ∀ {x}, x ∈ X.carrier → invFun.code.eval (toFun.code.eval x) = x
  right_inv : ∀ {y}, y ∈ Y.carrier → toFun.code.eval (invFun.code.eval y) = y

def ShiftConjugacy.refl {A : Type*} (X : Subshift A) : ShiftConjugacy X X where
  toFun := ⟨SlidingBlockCode.id A, fun hx => by simpa [SlidingBlockCode.id_eval] using hx⟩
  invFun := ⟨SlidingBlockCode.id A, fun hx => by simpa [SlidingBlockCode.id_eval] using hx⟩
  left_inv := fun _ => by simp [SlidingBlockCode.id_eval]
  right_inv := fun _ => by simp [SlidingBlockCode.id_eval]

def ShiftConjugacy.symm {A B : Type*} {X : Subshift A} {Y : Subshift B}
    (e : ShiftConjugacy X Y) : ShiftConjugacy Y X where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def ShiftConjugacy.trans {A B C : Type*} {X : Subshift A} {Y : Subshift B} {Z : Subshift C}
    (e1 : ShiftConjugacy X Y) (e2 : ShiftConjugacy Y Z) : ShiftConjugacy X Z where
  toFun := ⟨e2.toFun.code.comp e1.toFun.code, fun hx => by
    rw [SlidingBlockCode.comp_eval]
    exact e2.toFun.mapsTo (e1.toFun.mapsTo hx)⟩
  invFun := ⟨e1.invFun.code.comp e2.invFun.code, fun hz => by
    rw [SlidingBlockCode.comp_eval]
    exact e1.invFun.mapsTo (e2.invFun.mapsTo hz)⟩
  left_inv := fun hx => by
    rw [SlidingBlockCode.comp_eval, SlidingBlockCode.comp_eval,
      e2.left_inv (e1.toFun.mapsTo hx), e1.left_inv hx]
  right_inv := fun hz => by
    rw [SlidingBlockCode.comp_eval, SlidingBlockCode.comp_eval,
      e1.right_inv (e2.invFun.mapsTo hz), e2.right_inv hz]

/-- Periodic points of period dividing `p` in a subshift `X`. -/
def PeriodicPoints {A : Type*} (X : Subshift A) (p : ℕ) : Set (ℤ → A) :=
  {x ∈ X.carrier | shiftRight^[p] x = x}

/-- Conjugacy invariance of periodic points: a conjugacy `X ≃ Y` induces a
shift-equivariant bijection between `PeriodicPoints X p` and `PeriodicPoints Y p`
for every period `p`. -/
def ShiftConjugacy.periodicEquiv {A B : Type*} {X : Subshift A} {Y : Subshift B}
    (e : ShiftConjugacy X Y) (p : ℕ) :
    PeriodicPoints X p ≃ PeriodicPoints Y p where
  toFun := fun ⟨x, hx, hper⟩ =>
    ⟨e.toFun.code.eval x, e.toFun.mapsTo hx, by
      rw [← e.toFun.code.commutes_shiftRight_iter p x, hper]⟩
  invFun := fun ⟨y, hy, hper⟩ =>
    ⟨e.invFun.code.eval y, e.invFun.mapsTo hy, by
      rw [← e.invFun.code.commutes_shiftRight_iter p y, hper]⟩
  left_inv := fun ⟨x, hx, _⟩ => Subtype.ext (e.left_inv hx)
  right_inv := fun ⟨y, hy, _⟩ => Subtype.ext (e.right_inv hy)

/-- A subshift `X` is surjunctive if every injective sliding-block self-map is surjective. -/
def Subshift.Surjunctive {A : Type*} (X : Subshift A) : Prop :=
  ∀ f : ShiftMorphism X X,
    (∀ {x₁ x₂}, x₁ ∈ X.carrier → x₂ ∈ X.carrier →
      f.code.eval x₁ = f.code.eval x₂ → x₁ = x₂) →
    ∀ y ∈ X.carrier, ∃ x ∈ X.carrier, f.code.eval x = y

private lemma ShiftConjugacy.surjunctive_of_conjugacy {A B : Type*} {X : Subshift A} {Y : Subshift B}
    (e : ShiftConjugacy X Y) (hX : X.Surjunctive) : Y.Surjunctive := by
  intro f hfinj y hy
  let g : ShiftMorphism X X :=
    ⟨(e.invFun.code.comp f.code).comp e.toFun.code, fun hx => by
      rw [SlidingBlockCode.comp_eval, SlidingBlockCode.comp_eval]
      exact e.invFun.mapsTo (f.mapsTo (e.toFun.mapsTo hx))⟩
  have hginj : ∀ {x₁ x₂}, x₁ ∈ X.carrier → x₂ ∈ X.carrier →
      g.code.eval x₁ = g.code.eval x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ heq
    simp only [g, SlidingBlockCode.comp_eval] at heq
    have h1 : f.code.eval (e.toFun.code.eval x₁) = f.code.eval (e.toFun.code.eval x₂) := by
      have := congrArg e.toFun.code.eval heq
      rw [e.right_inv (f.mapsTo (e.toFun.mapsTo hx₁)),
        e.right_inv (f.mapsTo (e.toFun.mapsTo hx₂))] at this
      exact this
    have h2 := hfinj (e.toFun.mapsTo hx₁) (e.toFun.mapsTo hx₂) h1
    have h3 := congrArg e.invFun.code.eval h2
    rwa [e.left_inv hx₁, e.left_inv hx₂] at h3
  obtain ⟨x, hx, hgx⟩ := hX g hginj (e.invFun.code.eval y) (e.invFun.mapsTo hy)
  refine ⟨e.toFun.code.eval x, e.toFun.mapsTo hx, ?_⟩
  simp only [g, SlidingBlockCode.comp_eval] at hgx
  have h4 := congrArg e.toFun.code.eval hgx
  rwa [e.right_inv (f.mapsTo (e.toFun.mapsTo hx)), e.right_inv hy] at h4

/-- Surjunctivity is a conjugacy invariant of subshifts. -/
theorem ShiftConjugacy.surjunctive_iff {A B : Type*} {X : Subshift A} {Y : Subshift B}
    (e : ShiftConjugacy X Y) : X.Surjunctive ↔ Y.Surjunctive :=
  ⟨e.surjunctive_of_conjugacy, e.symm.surjunctive_of_conjugacy⟩

/-! ### One-Boundary Inclusion-Exclusion Cancellation Identity (Lemma 3.1) -/

/-- Exact combinatorial identity underlying the One-Boundary Lemma (Lemma 3.1):
in any additive commutative group `M`, for any `B : ℕ` and any function `D : ℕ → M`,
the alternating sum over all nonempty subsets `S ⊆ {0, …, B}` of `(-1)^{|S| - 1} D(min S)`
equals `D(B)`. -/
theorem alternating_min_sum_eq_last {M : Type*} [AddCommGroup M] (B : ℕ) (D : ℕ → M) :
    ((Finset.range (B + 1)).powerset.filter Finset.Nonempty).sum
      (fun S => if h : S.Nonempty then ((-1 : ℤ) ^ (S.card - 1)) • D (S.min' h) else 0) =
    D B := by
  -- Partition nonempty subsets of `range (B + 1)` into:
  -- (a) the singleton `{B}`, contributing `D B`, and
  -- (b) subsets `S` with `S ≠ {B}`, paired by toggling `B` (which preserves `min' S` and flips `|S|` parity).
  let all := (Finset.range (B + 1)).powerset.filter Finset.Nonempty
  let term : Finset ℕ → M :=
    fun S => if h : S.Nonempty then ((-1 : ℤ) ^ (S.card - 1)) • D (S.min' h) else 0
  have hsingle : ({B} : Finset ℕ) ∈ all := by
    simp [all, Finset.mem_powerset]
  let rest := all.erase {B}
  have htermB : term {B} = D B := by
    simp [term]
  have hdecomp : all.sum term = D B + rest.sum term := by
    rw [← htermB, ← Finset.add_sum_erase all term hsingle]
  change all.sum term = D B
  rw [hdecomp]
  suffices hzero : rest.sum term = 0 by
    rw [hzero, add_zero]
  -- Split `rest` into subsets without `B` and subsets with `B`
  let withoutB := rest.filter (fun S => B ∉ S)
  let withB := rest.filter (fun S => B ∈ S)
  have hpart : rest.sum term = withoutB.sum term + withB.sum term := by
    rw [← Finset.sum_filter_add_sum_filter_not rest (fun S => B ∉ S) term]
    dsimp only [withoutB, withB]
    congr 1
    exact Finset.sum_congr (by ext S; simp) (fun _ _ => rfl)
  rw [hpart]
  -- Bijection `S ↦ insert B S` from `withoutB` to `withB`
  have hbij : withB.sum term = withoutB.sum (fun S => -term S) := by
    refine Finset.sum_nbij' (fun S => S.erase B) (fun S => insert B S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [withB, withoutB, rest, all, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_powerset] at hS ⊢
      rcases hS with ⟨⟨hne, hsub, _⟩, hBmem⟩
      have hneErase : (S.erase B).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxb
          have : x ∈ S.erase B := Finset.mem_erase.mpr ⟨hxb, hx⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact hBmem
      refine ⟨⟨?_, ?_, hneErase⟩, fun h => h.1 rfl⟩
      · intro heq
        have : B ∈ S.erase B := by rw [heq]; exact Finset.mem_singleton_self B
        exact Finset.notMem_erase B S this
      · exact Finset.Subset.trans (Finset.erase_subset B S) hsub
    · intro S hS
      simp only [withB, withoutB, rest, all, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_powerset] at hS ⊢
      rcases hS with ⟨⟨_, hsub, hneS⟩, hBnot⟩
      refine ⟨⟨?_, ?_, Finset.insert_nonempty B S⟩, Finset.mem_insert_self B S⟩
      · intro heq
        obtain ⟨x, hx⟩ := hneS
        have hxmem : x ∈ insert B S := Finset.mem_insert_of_mem hx
        rw [heq, Finset.mem_singleton] at hxmem
        rw [hxmem] at hx
        exact hBnot hx
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
        · exact hsub hxS
    · intro S hS
      simp only [withB, Finset.mem_filter] at hS
      exact Finset.insert_erase hS.2
    · intro S hS
      simp only [withoutB, Finset.mem_filter] at hS
      exact Finset.erase_insert hS.2
    · intro S hS
      simp only [withB, rest, all, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset] at hS
      rcases hS with ⟨⟨hne, hsub, hneS⟩, hBmem⟩
      have hneErase : (S.erase B).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxb
          have : x ∈ S.erase B := Finset.mem_erase.mpr ⟨hxb, hx⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
        · rintro rfl; exact hBmem
      have hmin_eq : S.min' hneS = (S.erase B).min' hneErase := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (Finset.erase_subset B S (Finset.min'_mem _ hneErase))
        · have hle : ∀ x ∈ S, (S.erase B).min' hneErase ≤ x := by
            intro x hx
            by_cases hxb : x = B
            · rw [hxb]
              have hm : (S.erase B).min' hneErase ∈ S :=
                Finset.erase_subset B S (Finset.min'_mem _ hneErase)
              exact Nat.le_of_lt_succ (Finset.mem_range.mp (hsub hm))
            · exact Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hxb, hx⟩)
          exact Finset.le_min' _ _ _ hle
      have hcard : S.card = (S.erase B).card + 1 := (Finset.card_erase_add_one hBmem).symm
      have hpos : 1 ≤ (S.erase B).card := Finset.Nonempty.card_pos hneErase
      simp only [term, hneS, hneErase, ↓reduceDIte, hmin_eq, hcard]
      have hpow : (-1 : ℤ) ^ ((S.erase B).card + 1 - 1) = -((-1 : ℤ) ^ ((S.erase B).card - 1)) := by
        have hexp : (S.erase B).card + 1 - 1 = ((S.erase B).card - 1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hpow, neg_zsmul]
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

end SoficShiftsAndVASS

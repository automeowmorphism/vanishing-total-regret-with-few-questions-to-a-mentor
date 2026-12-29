module

public import AskingForHelp.Defs

/-!
# A game in which every label is told

A table gives an action, or asks, for each list of earlier points with their labels and each
current point. We bound what a good table pays by `D`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology ENNReal

namespace AskingForHelp

variable {X Y : Type*}

/-- A table: earlier points with labels, oldest first, and the current point give a decision. -/
abbrev Table (X Y : Type*) := List (X × Y) → X → Option Y

/-- What a decision costs: `q` for asking, `cost` for an action. -/
def payOne [MetricSpace X] (L q : ℝ) (f : X → Y) (x : X) (o : Option Y) : ℝ :=
  o.elim q (cost L f x)

/-- What a table pays in total on a list of points, when the labels are given by `f`. -/
def pay [MetricSpace X] (L q : ℝ) (f : X → Y) : Table X Y → List X → ℝ
  | _, [] => 0
  | τ, x :: xs => payOne L q f x (τ [] x) + pay L q f (fun h ↦ τ ((x, f x) :: h)) xs

section cost

variable [MetricSpace X] {L : ℝ}

lemma cost_nonneg (f : X → Y) (x : X) (a : Y) : 0 ≤ cost L f x a := ENNReal.toReal_nonneg

lemma cost_le_one (f : X → Y) (x : X) (a : Y) : cost L f x a ≤ 1 := by
  unfold cost
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

lemma cost_self (f : X → Y) (x : X) : cost L f x (f x) = 0 := by
  unfold cost
  rw [Metric.infEDist_zero_of_mem (by simp)]
  simp

lemma cost_le_dist (hL : 0 ≤ L) (f : X → Y) (x z : X) : cost L f x (f z) ≤ L * dist x z := by
  unfold cost
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((min_le_right _ _).trans ?_)
  rw [ENNReal.ofReal_mul hL, ← edist_dist]
  gcongr
  exact Metric.infEDist_le_edist_of_mem (by simp)

/-- A number at most 1 that is below `L * dist x z` for all `z` doing `a` is below the cost. -/
lemma le_cost {f : X → Y} {x : X} {a : Y} {s : ℝ} (hL : 0 < L) (h1 : s ≤ 1)
    (h : ∀ z, f z = a → s ≤ L * dist x z) : s ≤ cost L f x a := by
  unfold cost
  rcases le_or_gt s 0 with h0 | h0
  · exact h0.trans ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))]
  refine le_min (by simpa using h1) ?_
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl (by simpa using hL)) (.inl ENNReal.ofReal_ne_top)]
  refine Metric.le_infEDist.2 fun z hz ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl (by simpa using hL)) (.inl ENNReal.ofReal_ne_top), mul_comm,
    edist_dist, ← ENNReal.ofReal_mul hL.le]
  exact ENNReal.ofReal_le_ofReal (h z hz)

end cost

section pay

variable [MetricSpace X] {L q : ℝ} {f : X → Y}

lemma payOne_nonneg (hq : 0 ≤ q) (x : X) (o : Option Y) : 0 ≤ payOne L q f x o := by
  cases o
  · exact hq
  · exact cost_nonneg ..

lemma pay_nonneg (hq : 0 ≤ q) (τ : Table X Y) (xs : List X) : 0 ≤ pay L q f τ xs := by
  induction xs generalizing τ with
  | nil => exact le_rfl
  | cons x xs ih => exact add_nonneg (payOne_nonneg hq _ _) (ih _)

/-- The labelled list of points that a table sees. -/
def labelled (f : X → Y) (xs : List X) : List (X × Y) := xs.map fun x ↦ (x, f x)

lemma pay_append (τ : Table X Y) (xs ys : List X) :
    pay L q f τ (xs ++ ys) =
      pay L q f τ xs + pay L q f (fun h ↦ τ (labelled f xs ++ h)) ys := by
  induction xs generalizing τ with
  | nil => simp [pay, labelled]
  | cons x xs ih => simp [pay, ih, labelled, add_assoc]

lemma pay_concat (τ : Table X Y) (xs : List X) (x : X) :
    pay L q f τ (xs ++ [x]) = pay L q f τ xs + payOne L q f x (τ (labelled f xs) x) := by
  simp [pay_append, pay]

end pay

end AskingForHelp

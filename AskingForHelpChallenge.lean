module

public import Mathlib
public import TauCeti.Combinatorics.SetFamily.VCDimSet

/-!
# Asking for help: when can an agent avoid every loss with few questions?

In each round an agent sees a point and either acts or asks a mentor. The mentor follows a fixed
policy from a known class. The agent never sees its payoffs. We say for which classes the expected
total regret can tend to zero, in the worst case, while the expected number of questions grows
slower than the number of rounds.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X Y : Type*}

/-! ## The game -/

/-- A randomized agent. From the past rounds, newest first, and the current point it gives the
probabilities of its next decision: `some a` plays `a`, and `none` asks the mentor. A past round
shows the point, whether the agent asked, and the action taken (the mentor's if it asked). -/
abbrev Agent (X Y : Type*) := List (X × Bool × Y) → X → PMF (Option Y)

/-- An adversary fixes the mentor's policy in `H` before play. It chooses each round's point and
payoffs from the agent's earlier decisions, newest first. Coins would not help it, because a bound
that holds for every outcome of the coins also holds on average. -/
structure Adversary [MetricSpace X] (H : Set (X → Y)) (L : ℝ) where
  mentor : X → Y
  mentor_mem : mentor ∈ H
  point : List (Option Y) → X
  payoff : List (Option Y) → X → Y → Set.Icc (0 : ℝ) 1
  /-- At `x`, what the mentor does at `z` has almost the payoff of what the mentor does at `x`,
  if `z` is near `x`. -/
  local_generalization : ∀ past x z,
    |(payoff past x (mentor x) : ℝ) - payoff past x (mentor z)| ≤ L * dist x z

/-- Additive regret adds up the differences of the mentor's and the agent's payoffs. Multiplicative
regret adds up the differences of their logarithms, for mentor's payoffs of at least `μ₀ > 0`, and
is infinite if the agent has a payoff of zero. -/
inductive Regret where
  | additive
  | multiplicative (μ₀ : Set.Ioc (0 : ℝ) 1)

section Play

variable [MetricSpace X] {H : Set (X → Y)} {L : ℝ}

/-- For multiplicative regret, the mentor's payoff has to be at least `μ₀` in every round. For
additive regret every adversary is allowed. -/
def Adversary.Allowed (d : Adversary H L) : Regret → Prop
  | .additive => True
  | .multiplicative μ₀ => ∀ past, (μ₀ : ℝ) ≤ d.payoff past (d.point past) (d.mentor (d.point past))

variable [Fintype Y]

/-- The expected total over `n` more rounds of a score that depends on the agent's decision, the
mentor's payoff and the agent's payoff. Here `past` is what the adversary has seen and `seen` is
what the agent has seen. -/
def expectedTotal (A : Agent X Y) (d : Adversary H L) (score : Option Y → ℝ → ℝ → ℝ) :
    (n : ℕ) → (past : List (Option Y)) → (seen : List (X × Bool × Y)) → ℝ
  | 0, _, _ => 0
  | n + 1, past, seen =>
    let x := d.point past
    ∑ o : Option Y,
      let a := o.getD (d.mentor x)
      (A seen x o).toReal *
        (score o (d.payoff past x (d.mentor x)) (d.payoff past x a) +
          expectedTotal A d score n (o :: past) ((x, o.isNone, a) :: seen))

/-- The expected number of questions in `T` rounds. -/
def expectedQuestions (T : ℕ) (A : Agent X Y) (d : Adversary H L) : ℝ :=
  expectedTotal A d (fun o _ _ ↦ if o = none then 1 else 0) T [] []

/-- The expected number of rounds, out of `T`, in which the agent's payoff is zero. -/
def expectedZeros (T : ℕ) (A : Agent X Y) (d : Adversary H L) : ℝ :=
  expectedTotal A d (fun _ _ a ↦ if a = 0 then 1 else 0) T [] []

/-- The expected total regret in `T` rounds. Multiplicative regret is infinite if the agent's payoff
is zero with positive probability. -/
def expectedRegret (T : ℕ) (A : Agent X Y) (d : Adversary H L) : Regret → EReal
  | .additive => (expectedTotal A d (fun _ m a ↦ m - a) T [] [] : ℝ)
  | .multiplicative _ =>
    if expectedZeros T A d = 0 then
      (expectedTotal A d (fun _ m a ↦ Real.log m - Real.log a) T [] [] : ℝ)
    else ⊤

end Play

/-- There are agents, one for each number of rounds `T`, whose expected total regret is at most
`e T → 0` and whose expected number of questions is at most `q T = o(T)`, against every allowed
adversary. -/
def Possible [MetricSpace X] [Fintype Y] (H : Set (X → Y)) (L : ℝ) (R : Regret) : Prop :=
  ∃ (A : ℕ → Agent X Y) (e q : ℕ → ℝ),
    Tendsto e atTop (𝓝 0) ∧ q =o[atTop] (fun T ↦ (T : ℝ)) ∧
    ∀ (T : ℕ) (d : Adversary H L), d.Allowed R →
      expectedRegret T (A T) d R ≤ e T ∧ expectedQuestions T (A T) d ≤ q T

/-! ## Trees -/

/-- The most that the payoff of `a` at `x` can be below the mentor's, when the mentor's policy is
`f`: `L` times the distance from `x` to the set where `f` does `a`, but at most 1. For `L > 0` it
is 1 if `f` never does `a`. -/
def cost [MetricSpace X] (L : ℝ) (f : X → Y) (x : X) (a : Y) : ℝ :=
  (min 1 (ENNReal.ofReal L * Metric.infEDist x {z | f z = a})).toReal

/-- A finite rooted tree with a policy from `H` at each leaf and a point at each internal node.
Each internal node has at least one child, and each edge to a child has an action as its label. -/
inductive Tree (H : Set (X → Y)) where
  | leaf (f : H)
  | node (x : X) (k : ℕ) (label : Fin (k + 1) → Y) (child : Fin (k + 1) → Tree H)

namespace Tree

variable {H : Set (X → Y)}

/-- The leaves of a tree, each with its policy and its depth. -/
def leaves : Tree H → List ((X → Y) × ℕ)
  | leaf f => [(f, 0)]
  | node _ _ _ child =>
    (List.ofFn fun i ↦ (child i).leaves.map fun u ↦ (u.1, u.2 + 1)).flatten

/-- The average depth of the leaves. -/
def meanDepth (t : Tree H) : ℝ≥0∞ :=
  ((t.leaves.map Prod.snd).sum : ℝ≥0∞) / t.leaves.length

/-- At each internal node, with point `x`, each leaf below does at `x` what the edge towards it
says, and for each action `a` the sum of `⌊cost / r⌋` over the leaves below is at least their
number. -/
def Balanced [MetricSpace X] (L r : ℝ) : Tree H → Prop
  | leaf _ => True
  | node x k label child =>
    let below := (node x k label child).leaves
    (∀ i, ∀ u ∈ (child i).leaves, u.1 x = label i) ∧
    (∀ a, below.length ≤ (below.map fun u ↦ ⌊cost L u.1 x a / r⌋₊).sum) ∧
    ∀ i, (child i).Balanced L r

end Tree

/-- The supremum of the average depths of the trees that are balanced at scale `r`. It can be
infinite. -/
def D [MetricSpace X] (H : Set (X → Y)) (L r : ℝ) : ℝ≥0∞ :=
  ⨆ (t : Tree H) (_ : t.Balanced L r), t.meanDepth

/-! ## The full condition -/

/-- For every class of policies on a metric space with finitely many actions, vanishing regret with
few questions is possible if and only if `r * D(r)` tends to zero as `r` does. This holds for both
regrets. -/
theorem possible_iff [MetricSpace X] [Fintype Y] (H : Set (X → Y))
    (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible H L R ↔ Tendsto (fun r ↦ ENNReal.ofReal r * D H L r) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-! ## VC dimension, for two actions -/

/-- The VC dimension of a class of policies with two actions, possibly infinite. -/
def vcDim (H : Set (X → Bool)) : ℕ∞ :=
  ((fun h : X → Bool ↦ {x | h x = true}) '' H).vcDimSet

/-- Finite VC dimension is not enough: some class of VC dimension 3 on the unit interval is not
possible, for `L = 1`. -/
theorem vc_three_not_possible :
    ∃ H : Set (unitInterval → Bool), H.Nonempty ∧ vcDim H = 3 ∧ ∀ R, ¬ Possible H 1 R := by
  sorry

/-- For some class of VC dimension 3 on the unit interval and `L = 1`, an agent whose expected
number of questions in `T` rounds is at most `q` against every adversary has expected regret at
least `(1 - q / T) / 8` against some adversary. This adversary's payoffs are all at least `1 / 2`,
and it is the same one for both regrets. -/
theorem vc_three_lower_bound :
    ∃ H : Set (unitInterval → Bool), H.Nonempty ∧ vcDim H = 3 ∧
      ∀ (T : ℕ) (A : Agent unitInterval Bool) (q : ℝ), 0 < T →
        (∀ d : Adversary H 1, expectedQuestions T A d ≤ q) →
        ∃ d : Adversary H 1, (∀ past x a, 1 / 2 ≤ (d.payoff past x a : ℝ)) ∧
          ∀ R, d.Allowed R ∧ (((1 - q / T) / 8 : ℝ) : EReal) ≤ expectedRegret T A d R := by
  sorry

/-- On a bounded subset of the line, every class of VC dimension at most 2 is possible. -/
theorem vc_two_on_line_possible (S : Set ℝ) (hS : Bornology.IsBounded S)
    (H : Set (S → Bool)) (hH : H.Nonempty) (hVC : vcDim H ≤ 2)
    (L : ℝ) (hL : 0 < L) (R : Regret) : Possible H L R := by
  sorry

/-- On a bounded subset of `ℝⁿ`, every class of VC dimension at most 1 is possible. -/
theorem vc_one_possible (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : Bornology.IsBounded S) (H : Set (S → Bool)) (hH : H.Nonempty) (hVC : vcDim H ≤ 1)
    (L : ℝ) (hL : 0 < L) (R : Regret) : Possible H L R := by
  sorry

/-- In two or more dimensions, some class of VC dimension 2 on a bounded countable set is not
possible. -/
theorem vc_two_not_possible (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded S ∧ S.Countable ∧
      ∃ H : Set (S → Bool), H.Nonempty ∧ vcDim H = 2 ∧
        ∀ L : ℝ, 0 < L → ∀ R, ¬ Possible H L R := by
  sorry

/-! ## Convex regions -/

/-- The unit cube `[0,1]ⁿ`. -/
def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc 0 1}

/-- The policies on the unit cube that do the action `true` exactly on a convex set. -/
def convexRegions (n : ℕ) : Set (cube n → Bool) :=
  {h | Convex ℝ (Subtype.val '' {x | h x = true})}

/-- The class of all convex regions is possible in at most two dimensions, and it is not possible in
three or more. -/
theorem convexRegions_possible_iff (n : ℕ) (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible (convexRegions n) L R ↔ n ≤ 2 := by
  sorry

/-- In two or more dimensions the convex regions have infinite VC dimension. So in the plane a class
can be possible although its VC dimension is infinite. -/
theorem vcDim_convexRegions (n : ℕ) (hn : 2 ≤ n) : vcDim (convexRegions n) = ⊤ := by
  sorry

/-! ## Half-spaces -/

/-- The policies on the unit cube that do one of the two actions exactly on one side of a
hyperplane, the hyperplane included. For `w = 0` they do the same action everywhere. -/
def halfSpaces (n : ℕ) : Set (cube n → Bool) :=
  {h | ∃ (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (a : Bool), ∀ x, h x = a ↔ b ≤ inner ℝ w x.1}

/-- The class of half-spaces of the unit cube is possible in every dimension. -/
theorem halfSpaces_possible (n : ℕ) (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible (halfSpaces n) L R := by
  sorry

end AskingForHelp

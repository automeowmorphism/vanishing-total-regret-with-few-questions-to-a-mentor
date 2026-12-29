module

public import AskingForHelp.Sufficient

/-!
# Trees are hard for every agent

A play along a random branch of a balanced tree costs every agent at least `r` at each internal
node. This bounds the mean depth of the tree, cut at the number of rounds, and then the full depth.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X Y : Type*} {H : Set (X → Y)}

namespace Tree

/-- The leaves of a tree, each with its policy and the points on the way to it. -/
def plays : Tree H → List ((X → Y) × List X)
  | leaf f => [(f, [])]
  | node x _ _ child => (List.ofFn fun i ↦ (child i).plays.map fun u ↦ (u.1, x :: u.2)).flatten

lemma sum_plays_node {M : Type*} [AddCommMonoid M] (φ : (X → Y) × List X → M) (x : X) (k : ℕ)
    (l : Fin (k + 1) → Y) (c : Fin (k + 1) → Tree H) :
    ((node x k l c).plays.map φ).sum =
      ∑ i, ((c i).plays.map fun u ↦ φ (u.1, x :: u.2)).sum := by
  simp [plays, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, -List.ofFn_succ]

lemma sum_leaves_node {M : Type*} [AddCommMonoid M] (φ : (X → Y) × ℕ → M) (x : X) (k : ℕ)
    (l : Fin (k + 1) → Y) (c : Fin (k + 1) → Tree H) :
    ((node x k l c).leaves.map φ).sum =
      ∑ i, ((c i).leaves.map fun u ↦ φ (u.1, u.2 + 1)).sum := by
  simp [leaves, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, -List.ofFn_succ]

lemma leaves_eq (t : Tree H) : t.leaves = t.plays.map fun u ↦ (u.1, u.2.length) := by
  induction t with
  | leaf f => rfl
  | node x k l c ih =>
    simp only [leaves, plays, List.map_flatten, List.map_ofFn]
    congr 2
    funext i
    simp [ih i, Function.comp_def]

lemma mem_of_mem_plays {t : Tree H} : ∀ u ∈ t.plays, u.1 ∈ H := by
  induction t with
  | leaf f => simp [plays]
  | node x k l c ih =>
    intro u hu
    simp only [plays, List.mem_flatten, List.mem_ofFn] at hu
    obtain ⟨_, ⟨i, rfl⟩, hu⟩ := hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ih i v hv

end Tree

variable [MetricSpace X] {L : ℝ}

section Loss

variable [Fintype Y]

/-- What an agent pays in expectation on a list of points, when the mentor's policy is `f`: `q` for
a question and `cost` for an action. -/
def loss (L q : ℝ) (A : Agent X Y) (f : X → Y) : List X → List (X × Bool × Y) → ℝ
  | [], _ => 0
  | x :: xs, seen => ∑ o, (A seen x o).toReal *
      (payOne L q f x o + loss L q A f xs ((x, o.isNone, o.getD (f x)) :: seen))

/-- Along a balanced tree every agent pays at least `r` in each round, on average. -/
lemma mul_sum_min_le_loss {q r : ℝ} (hr : 0 < r) (hrq : r ≤ q) (A : Agent X Y) {t : Tree H}
    (ht : t.Balanced L r) (n : ℕ) (seen : List (X × Bool × Y)) :
    r * ((t.leaves.map fun u ↦ min u.2 n).sum : ℕ) ≤
      (t.plays.map fun u ↦ loss L q A u.1 (u.2.take n) seen).sum := by
  induction t generalizing n seen with
  | leaf f => simp [Tree.leaves, Tree.plays, loss]
  | node x k l c ih =>
    cases n with
    | zero => simp [loss]
    | succ n =>
      obtain ⟨h1, h2, h3⟩ := ht
      rw [Tree.sum_plays_node, Tree.sum_leaves_node]
      have hl : ∀ i, ∀ u ∈ (c i).plays, u.1 x = l i := fun i u hu ↦
        h1 i (u.1, u.2.length) (by rw [Tree.leaves_eq]; exact List.mem_map_of_mem hu)
      -- a round at the root
      have hroot : ∀ o : Option Y, r * (∑ i, (c i).leaves.length : ℕ) ≤
          ∑ i, ((c i).plays.map fun u ↦ payOne L q u.1 x o).sum := by
        intro o
        have hlen : ∀ i, (c i).leaves.length = (c i).plays.length := fun i ↦ by
          rw [Tree.leaves_eq, List.length_map]
        cases o with
        | none =>
          simp only [payOne, Option.elim_none, List.map_const', List.sum_replicate, nsmul_eq_mul,
            hlen]
          rw [← Finset.sum_mul]
          push_cast
          rw [mul_comm]
          gcongr
        | some a =>
          have h4 := h2 a
          rw [Tree.length_eq_leafSum, Tree.leafSum_node] at h4
          simp_rw [← Tree.length_eq_leafSum] at h4
          rw [Tree.sum_leaves_node] at h4
          calc r * (∑ i, (c i).leaves.length : ℕ)
              ≤ r * (∑ i, ((c i).leaves.map fun u ↦ ⌊cost L u.1 x a / r⌋₊).sum : ℕ) := by gcongr
            _ = ∑ i, ((c i).plays.map fun u ↦ r * (⌊cost L u.1 x a / r⌋₊ : ℝ)).sum := by
                rw [Nat.cast_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Tree.leaves_eq, List.map_map, Nat.cast_list_sum, List.map_map,
                  ← List.sum_map_mul_left]
                rfl
            _ ≤ _ := by
                refine Finset.sum_le_sum fun i _ ↦ List.sum_le_sum fun u _ ↦ ?_
                have := Nat.floor_le (div_nonneg (cost_nonneg (L := L) u.1 x a) hr.le)
                rw [le_div_iff₀ hr] at this
                change _ ≤ cost L u.1 x a
                linarith
      have hrest : ∀ o : Option Y,
          r * (∑ i, ((c i).leaves.map fun u ↦ min u.2 n).sum : ℕ) ≤
          ∑ i, ((c i).plays.map fun u ↦
            loss L q A u.1 (u.2.take n) ((x, o.isNone, o.getD (u.1 x)) :: seen)).sum := by
        intro o
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ (ih i (h3 i) n
          ((x, o.isNone, o.getD (l i)) :: seen)).trans (le_of_eq ?_)
        congr 1
        exact List.map_congr_left fun u hu ↦ by rw [hl i u hu]
      calc r * ((∑ i, ((c i).leaves.map fun u ↦ min (u.2 + 1) (n + 1)).sum : ℕ) : ℝ)
          = ∑ o, (A seen x o).toReal * (r * (∑ i, (c i).leaves.length : ℕ) +
              r * (∑ i, ((c i).leaves.map fun u ↦ min u.2 n).sum : ℕ)) := by
            rw [← Finset.sum_mul, PMF.sum_toReal, one_mul, ← mul_add, ← Nat.cast_add,
              ← Finset.sum_add_distrib]
            congr 2
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Nat.add_min_add_right, List.sum_map_add, add_comm]
        _ ≤ ∑ o, (A seen x o).toReal *
              (∑ i, ((c i).plays.map fun u ↦ payOne L q u.1 x o).sum +
              ∑ i, ((c i).plays.map fun u ↦
                loss L q A u.1 (u.2.take n) ((x, o.isNone, o.getD (u.1 x)) :: seen)).sum) := by
            refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left
              (add_le_add (hroot o) (hrest o)) ENNReal.toReal_nonneg
        _ = _ := by
            simp only [List.take_succ_cons, loss]
            simp_rw [← Finset.sum_add_distrib, ← List.sum_map_add, Finset.mul_sum,
              ← List.sum_map_mul_left]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            generalize (c i).plays = us
            induction us with
            | nil => simp
            | cons u us ih => simp [Finset.sum_add_distrib, ih]

/-! ### The adversary of a branch -/

/-- The mentor follows `f`, the points are those in `xs` and then `x₀`, and each action has the
lowest payoff that local generalization allows when the mentor's payoff is 1. -/
def branchAdversary (hL : 0 < L) (f : X → Y) (hf : f ∈ H) (xs : List X) (x₀ : X) :
    Adversary H L where
  mentor := f
  mentor_mem := hf
  point past := xs.getD past.length x₀
  payoff _ x a := ⟨1 - cost L f x a, by linarith [cost_le_one (L := L) f x a],
    by linarith [cost_nonneg (L := L) f x a]⟩
  local_generalization _ x z := by
    simp only [cost_self, sub_zero, sub_sub_cancel]
    rw [abs_of_nonneg (cost_nonneg ..)]
    exact cost_le_dist hL.le f x z

lemma expectedTotal_mono (A : Agent X Y) (d : Adversary H L) {s₁ s₂ : Option Y → ℝ → ℝ → ℝ}
    (h : ∀ past o, s₁ o (d.payoff past (d.point past) (d.mentor (d.point past)))
        (d.payoff past (d.point past) (o.getD (d.mentor (d.point past)))) ≤
      s₂ o (d.payoff past (d.point past) (d.mentor (d.point past)))
        (d.payoff past (d.point past) (o.getD (d.mentor (d.point past)))))
    (n : ℕ) (past : List (Option Y)) (seen : List (X × Bool × Y)) :
    expectedTotal A d s₁ n past seen ≤ expectedTotal A d s₂ n past seen := by
  induction n generalizing past seen with
  | zero => exact le_rfl
  | succ n ih =>
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (add_le_add (h _ _) (ih _ _))
      ENNReal.toReal_nonneg

lemma expectedTotal_add_mul (A : Agent X Y) (d : Adversary H L) (s₁ s₂ : Option Y → ℝ → ℝ → ℝ)
    (c : ℝ) (n : ℕ) (past : List (Option Y)) (seen : List (X × Bool × Y)) :
    expectedTotal A d (fun o m a ↦ s₁ o m a + c * s₂ o m a) n past seen =
      expectedTotal A d s₁ n past seen + c * expectedTotal A d s₂ n past seen := by
  induction n generalizing past seen with
  | zero => simp [expectedTotal]
  | succ n ih =>
    simp only [expectedTotal, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ ↦ by ring

/-- The regret and the questions against the adversary of a branch make up at least the loss. -/
lemma loss_le_expectedTotal (hL : 0 < L) {q : ℝ} (hq : 0 ≤ q) (A : Agent X Y) (f : X → Y)
    (hf : f ∈ H) (xs : List X) (x₀ : X) (n : ℕ) (past : List (Option Y))
    (seen : List (X × Bool × Y)) :
    loss L q A f ((xs.drop past.length).take n) seen ≤
      expectedTotal A (branchAdversary hL f hf xs x₀)
        (fun o m a ↦ (m - a) + q * if o = none then 1 else 0) n past seen := by
  set d := branchAdversary hL f hf xs x₀ with hd
  have hs : ∀ past o, ((d.payoff past (d.point past) (d.mentor (d.point past)) : ℝ) -
      d.payoff past (d.point past) (o.getD (d.mentor (d.point past)))) +
        q * (if o = none then 1 else 0) = payOne L q f (d.point past) o := by
    intro past o
    cases o with
    | none => simp [payOne]
    | some a =>
      change (1 - cost L f (d.point past) (f (d.point past))) - (1 - cost L f (d.point past) a) +
        q * _ = cost L f (d.point past) a
      simp [cost_self]
  induction n generalizing past seen with
  | zero => simp [loss, expectedTotal]
  | succ n ih =>
    by_cases hn : past.length < xs.length
    · have hx : d.point past = xs[past.length] := by
        change xs.getD past.length x₀ = _
        simp [hn]
      rw [List.drop_eq_getElem_cons hn, List.take_succ_cons, ← hx]
      refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact add_le_add (hs past o).ge (ih (o :: past) _)
    · rw [List.drop_eq_nil_of_le (by omega), List.take_nil]
      have h0 : expectedTotal A d (fun _ _ _ ↦ (0 : ℝ)) (n + 1) past seen = 0 := by
        have := expectedTotal_add_mul A d (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 (n + 1) past seen
        simp only [mul_zero, add_zero, one_mul] at this
        linarith
      change (0 : ℝ) ≤ _
      refine h0.ge.trans (expectedTotal_mono A d (fun past o ↦ ?_) _ _ _)
      exact (hs past o).ge.trans' (payOne_nonneg hq _ _)

/-- Bounds on the regret and on the number of questions bound the loss on every branch. -/
lemma loss_le_of_bounds (hL : 0 < L) {T : ℕ} (hT : 0 < T) {A : Agent X Y} {R : Regret} {e q : ℝ}
    (h : ∀ d : Adversary H L, d.Allowed R →
      expectedRegret T A d R ≤ e ∧ expectedQuestions T A d ≤ q)
    (f : X → Y) (hf : f ∈ H) (xs : List X) (x₀ : X) :
    loss L (T : ℝ)⁻¹ A f (xs.take T) [] ≤ e + q / T := by
  set d := branchAdversary hL f hf xs x₀ with hd
  have hq : (0 : ℝ) ≤ (T : ℝ)⁻¹ := by positivity
  have hm : ∀ past, (d.payoff past (d.point past) (d.mentor (d.point past)) : ℝ) = 1 :=
      fun past ↦ by
    change 1 - cost L f (d.point past) (f (d.point past)) = 1
    rw [cost_self, sub_zero]
  have hR : d.Allowed R := by
    cases R with
    | additive => trivial
    | multiplicative μ₀ => exact fun past ↦ (hm past).symm ▸ μ₀.2.2
  obtain ⟨h1, h2⟩ := h d hR
  have h3 := loss_le_expectedTotal hL hq A f hf xs x₀ T [] []
  rw [expectedTotal_add_mul, ← hd] at h3
  change _ ≤ _ + (T : ℝ)⁻¹ * expectedQuestions T A d at h3
  have h4 : expectedTotal A d (fun _ m a ↦ m - a) T [] [] ≤ e := by
    cases R with
    | additive => exact EReal.coe_le_coe_iff.1 h1
    | multiplicative μ₀ =>
      rw [expectedRegret] at h1
      split_ifs at h1 with hz
      · refine le_trans ?_ (EReal.coe_le_coe_iff.1 h1)
        have h5 := expectedTotal_add_mul A d (fun _ m a ↦ Real.log m - Real.log a)
          (fun _ _ a ↦ if a = 0 then 1 else 0) 1 T [] []
        rw [show expectedTotal A d (fun _ _ a ↦ if a = 0 then 1 else 0) T [] [] = 0 from hz,
          mul_zero, add_zero] at h5
        rw [← h5]
        refine expectedTotal_mono A d (fun past o ↦ ?_) _ _ _
        rw [hm past]
        set a := (d.payoff past (d.point past) (o.getD (d.mentor (d.point past))) : ℝ) with ha
        have ha0 : 0 ≤ a := (d.payoff past (d.point past) _).2.1
        rcases ha0.eq_or_lt with h0 | h0
        · simp [← h0]
        · have := Real.log_le_sub_one_of_pos h0
          simp only [Real.log_one, h0.ne', ite_false, mul_zero]
          linarith
      · simp at h1
  have h5 : (T : ℝ)⁻¹ * expectedQuestions T A d ≤ q / T := by
    rw [div_eq_inv_mul]
    gcongr
  simp only [List.length_nil, List.drop_zero] at h3
  linarith

end Loss

/-! ### From cut trees to full trees -/

/-- If all balanced trees have small mean depth when cut at `T`, they have small mean depth. -/
lemma sum_sub_le {r β M : ℝ} {T : ℕ} (hT : 0 < T) (hM : β + M * β / T = M) (hM0 : 0 ≤ M)
    (h : ∀ t : Tree H, t.Balanced L r →
      (((t.leaves.map fun u ↦ min u.2 T).sum : ℕ) : ℝ) ≤ β * (t.leaves.length : ℝ))
    (t : Tree H) (ht : t.Balanced L r) (k : ℕ) :
    (((t.leaves.map fun u ↦ u.2 - k).sum : ℕ) : ℝ) ≤
      M * ((t.leaves.map fun u ↦ if k ≤ u.2 then 1 else 0).sum : ℕ) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  induction t generalizing k with
  | leaf f =>
    simp only [Tree.leaves, List.map_cons, List.map_nil, List.sum_singleton, Nat.zero_sub]
    push_cast
    positivity
  | node x j l c ih =>
    have succ : ∀ k, ((((Tree.node x j l c).leaves.map fun u ↦ u.2 - (k + 1)).sum : ℕ) : ℝ) ≤
        M * (((Tree.node x j l c).leaves.map fun u ↦ if k + 1 ≤ u.2 then 1 else 0).sum : ℕ) := by
      intro k
      rw [Tree.sum_leaves_node, Tree.sum_leaves_node]
      simp only [Nat.add_sub_add_right, Nat.add_le_add_iff_right]
      rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ ih i (ht.2.2 i) k
    cases k with
    | succ k => exact succ k
    | zero =>
      set t := Tree.node x j l c
      have h1 := succ (T - 1)
      rw [Nat.sub_add_cancel hT] at h1
      have h2 := h t ht
      have h3 : (t.leaves.map fun u ↦ u.2 - 0).sum =
          (t.leaves.map fun u ↦ min u.2 T).sum + (t.leaves.map fun u ↦ u.2 - T).sum := by
        rw [← List.sum_map_add]
        congr 1
        exact List.map_congr_left fun u _ ↦ by omega
      have h4 : T * (t.leaves.map fun u ↦ if T ≤ u.2 then 1 else 0).sum ≤
          (t.leaves.map fun u ↦ min u.2 T).sum := by
        rw [← List.sum_map_mul_left]
        exact List.sum_le_sum fun u _ ↦ by split_ifs <;> simp; omega
      have h5 : (t.leaves.map fun u ↦ if 0 ≤ u.2 then 1 else 0).sum = t.leaves.length := by simp
      rw [h3, h5]
      set N := (t.leaves.length : ℝ)
      set C := (t.leaves.map fun u ↦ if T ≤ u.2 then 1 else 0).sum
      have h6 : (C : ℝ) ≤ β * N / T := by
        rw [le_div_iff₀ hT', mul_comm]
        exact le_trans (by exact_mod_cast h4) h2
      rw [Nat.cast_add]
      calc _ ≤ β * N + M * C := add_le_add h2 h1
        _ ≤ β * N + M * (β * N / T) := by gcongr
        _ = (β + M * β / T) * N := by ring
        _ = M * N := by rw [hM]

/-- If vanishing regret with few questions is possible, then `r * D(r)` tends to zero. -/
theorem tendsto_of_possible [Fintype Y] (hL : 0 < L) {R : Regret} (h : Possible H L R) :
    Tendsto (fun r ↦ ENNReal.ofReal r * D H L r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, e, q, he, hq, h⟩ := h
  let ε (T : ℕ) : ℝ := |e T + q T / T|
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (he.add hq.tendsto_div_nhds_zero).abs
    simpa using this
  have hfl : Tendsto (fun r : ℝ ↦ ⌊r⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (2 * ε ⌊r⁻¹⌋₊)) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((hε.comp hfl).const_mul 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, hfl.eventually_ge_atTop 1,
    (hε.comp hfl).eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    nhdsWithin_le_nhds (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with r hr hT h4 hr2
  replace hr : 0 < r := hr
  simp only [Function.comp_apply] at h4
  set T := ⌊r⁻¹⌋₊
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hrT : r ≤ (T : ℝ)⁻¹ := by
    rw [le_inv_comm₀ hr hT']
    exact Nat.floor_le (by positivity)
  have hrT2 : 1 / 2 ≤ r * T := by
    have := (Nat.lt_floor_add_one r⁻¹).le
    rw [inv_le_iff_one_le_mul₀ hr] at this
    change 1 ≤ ((T : ℝ) + 1) * r at this
    linarith
  have hε0 : 0 ≤ ε T := abs_nonneg _
  set β := ε T / r with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβT : β / T ≤ 1 / 2 := by
    rw [hβ, div_div, div_le_iff₀ (by positivity)]
    linarith
  set M := β / (1 - β / T) with hM
  have hden : 0 < 1 - β / T := by linarith
  have hM0 : 0 ≤ M := by positivity
  have hMeq : β + M * β / T = M := by
    have : M * (1 - β / T) = β := div_mul_cancel₀ _ hden.ne'
    linear_combination -this
  have hM2 : r * M ≤ 2 * ε T := by
    have : M ≤ 2 * β := by
      rw [hM, div_le_iff₀ hden]
      nlinarith
    calc r * M ≤ r * (2 * β) := by gcongr
      _ = _ := by rw [hβ]; field_simp
  have hcut : ∀ t : Tree H, t.Balanced L r →
      (((t.leaves.map fun u ↦ min u.2 T).sum : ℕ) : ℝ) ≤ β * t.leaves.length := by
    intro t ht
    have h0 := mul_sum_min_le_loss hr hrT (A T) ht T []
    cases t with
    | leaf f =>
      simp only [Tree.leaves, List.map_cons, List.map_nil, List.sum_singleton, Nat.zero_min]
      push_cast
      positivity
    | node x k l c =>
      set t := Tree.node x k l c
      have h1 : (t.plays.map fun u ↦ loss L (T : ℝ)⁻¹ (A T) u.1 (u.2.take T) []).sum ≤
          t.plays.length • ε T := by
        refine List.sum_le_length_nsmul _ _ (fun y hy ↦ ?_) |>.trans (by rw [List.length_map])
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        exact (loss_le_of_bounds hL hT (h T) u.1 (Tree.mem_of_mem_plays u hu) u.2 x).trans
          (le_abs_self _)
      have h2 : t.leaves.length = t.plays.length := by rw [Tree.leaves_eq, List.length_map]
      rw [nsmul_eq_mul, ← h2] at h1
      rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
  have hD : D H L r ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun t ht ↦ ?_
    have h1 := sum_sub_le hT hMeq hM0 hcut t ht 0
    simp only [Nat.sub_zero, Nat.zero_le, ite_true, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one] at h1
    have hN : (t.leaves.length : ℝ≥0∞) ≠ 0 := by exact_mod_cast t.length_pos.ne'
    unfold Tree.meanDepth
    rw [ENNReal.div_le_iff hN (ENNReal.natCast_ne_top _), ← ENNReal.ofReal_natCast t.leaves.length,
      ← ENNReal.ofReal_mul hM0]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h1)
  calc ENNReal.ofReal r * D H L r ≤ ENNReal.ofReal r * ENNReal.ofReal M := by gcongr
    _ = ENNReal.ofReal (r * M) := (ENNReal.ofReal_mul hr.le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hM2

/-- For every class of policies on a metric space with finitely many actions, vanishing regret with
few questions is possible if and only if `r * D(r)` tends to zero as `r` does. This holds for both
regrets. -/
theorem possible_iff [Fintype Y] (H : Set (X → Y))
    (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible H L R ↔ Tendsto (fun r ↦ ENNReal.ofReal r * D H L r) (𝓝[>] 0) (𝓝 0) :=
  ⟨tendsto_of_possible hL, fun h ↦ possible_of_tendsto hL h R⟩

end AskingForHelp

module

public import AskingForHelp.Minimax

/-!
# From a table to an agent

The agent uses the table on the points at which it has asked so far. Besides asking when the table
says so, it asks with a small probability `p` in every other round.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X Y : Type*}

/-- The points at which the agent has asked, with the answers, oldest first. -/
def sampleOf (seen : List (X × Bool × Y)) : List (X × Y) :=
  ((seen.filter fun u ↦ u.2.1).map fun u ↦ (u.1, u.2.2)).reverse

lemma sampleOf_ask (x : X) (a : Y) (seen : List (X × Bool × Y)) :
    sampleOf ((x, true, a) :: seen) = sampleOf seen ++ [(x, a)] := by simp [sampleOf]

lemma sampleOf_act (x : X) (a : Y) (seen : List (X × Bool × Y)) :
    sampleOf ((x, false, a) :: seen) = sampleOf seen := by simp [sampleOf]

lemma PMF.sum_toReal {α : Type*} [Fintype α] (P : PMF α) : ∑ o, (P o).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun o _ ↦ P.apply_ne_top o, ← tsum_fintype (L := .unconditional _),
    P.tsum_coe, ENNReal.toReal_one]

variable [MetricSpace X] [Fintype Y] {H : Set (X → Y)} {L : ℝ}

/-- If each round costs at most `α` times what the table pays there plus `β`, and the agent asks
with probability at least `p` in every round, then the expected total is at most
`α b / p + β n`, where `b` bounds what the table pays on every play. -/
lemma mul_expectedTotal_le {A : Agent X Y} {d : Adversary H L} {score : Option Y → ℝ → ℝ → ℝ}
    {τ : Table X Y} {q α β b p : ℝ} {T : ℕ} (hq : 0 ≤ q) (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hb : ∀ xs : List X, xs.length ≤ T → pay L q d.mentor τ xs ≤ b)
    (hask : ∀ seen x, p ≤ (A seen x none).toReal)
    (hstep : ∀ past seen xs, sampleOf seen = labelled d.mentor xs → xs.length < T →
      ∑ o, (A seen (d.point past) o).toReal * score o
          (d.payoff past (d.point past) (d.mentor (d.point past)))
          (d.payoff past (d.point past) (o.getD (d.mentor (d.point past)))) ≤
        α * payOne L q d.mentor (d.point past) (τ (sampleOf seen) (d.point past)) + β)
    (n : ℕ) (past : List (Option Y)) (seen : List (X × Bool × Y)) (xs : List X)
    (hxs : sampleOf seen = labelled d.mentor xs) (hn : xs.length + n ≤ T) :
    p * expectedTotal A d score n past seen ≤ α * (b - pay L q d.mentor τ xs) + p * β * n := by
  induction n generalizing past seen xs with
  | zero =>
    have := hb xs (by omega)
    simp only [expectedTotal, mul_zero, CharP.cast_eq_zero, add_zero]
    exact mul_nonneg hα (by linarith)
  | succ n ih =>
    set x := d.point past with hx
    set Z := payOne L q d.mentor x (τ (sampleOf seen) x) with hZ
    have hZ0 : 0 ≤ Z := payOne_nonneg hq _ _
    set R := α * (b - pay L q d.mentor τ xs) + p * β * n with hR
    let rest (o : Option Y) : ℝ := expectedTotal A d score n (o :: past)
      ((x, o.isNone, o.getD (d.mentor x)) :: seen)
    have h1 : ∀ a, p * rest (some a) ≤ R := fun a ↦
      ih _ _ xs (by simpa [sampleOf_act] using hxs) (by omega)
    have h2 : p * rest none ≤ R - α * Z := by
      have := ih (none :: past) ((x, true, d.mentor x) :: seen) (xs ++ [x])
        (by rw [sampleOf_ask, hxs]; simp [labelled]) (by simp; omega)
      rw [pay_concat, ← hxs] at this
      change p * rest none ≤ _ at this
      linarith
    have h3 := hstep past seen xs hxs (by omega)
    have h4 := hask seen x
    have h5 := PMF.sum_toReal (A seen x)
    have h6 : p * ∑ o, (A seen x o).toReal * rest o ≤ R - (A seen x none).toReal * (α * Z) := by
      rw [Finset.mul_sum]
      calc ∑ o, p * ((A seen x o).toReal * rest o) = ∑ o, (A seen x o).toReal * (p * rest o) :=
            Finset.sum_congr rfl fun o _ ↦ by ring
        _ ≤ ∑ o, (A seen x o).toReal * (R - if o = none then α * Z else 0) := by
            refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            cases o with
            | none => simpa using h2
            | some a => simpa using h1 a
        _ = (∑ o, (A seen x o).toReal) * R - (A seen x none).toReal * (α * Z) := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            simp
        _ = _ := by rw [h5, one_mul]
    have h7 : expectedTotal A d score (n + 1) past seen =
        ∑ o, (A seen x o).toReal * score o (d.payoff past x (d.mentor x))
          (d.payoff past x (o.getD (d.mentor x))) + ∑ o, (A seen x o).toReal * rest o := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ mul_add _ _ _
    rw [h7, mul_add]
    have h8 := mul_le_mul_of_nonneg_left h3 hp
    have h9 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hα hZ0)
    push_cast
    change _ ≤ α * (b - pay L q d.mentor τ xs) + p * β * (n + 1)
    linarith

/-- The agent that asks with probability `p`, and otherwise follows the table on the points at which
it has asked. -/
def tableAgent (τ : Table X Y) (p : unitInterval) : Agent X Y := fun seen x ↦
  open Classical in
  PMF.ofFintype (fun o ↦ (if o = none then ENNReal.ofReal p else 0) +
    if o = τ (sampleOf seen) x then ENNReal.ofReal (1 - p) else 0) (by
      classical
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' .univ, Finset.sum_ite_eq' .univ]
      simp only [Finset.mem_univ, ite_true]
      rw [← ENNReal.ofReal_add p.2.1 (by linarith [p.2.2])]
      simp)

omit [MetricSpace X] in
lemma sum_tableAgent (τ : Table X Y) (p : unitInterval) (seen : List (X × Bool × Y)) (x : X)
    (φ : Option Y → ℝ) :
    ∑ o, (tableAgent τ p seen x o).toReal * φ o =
      p * φ none + (1 - p) * φ (τ (sampleOf seen) x) := by
  classical
  have : ∀ o, (tableAgent τ p seen x o).toReal =
      (if o = none then (p : ℝ) else 0) + if o = τ (sampleOf seen) x then 1 - (p : ℝ) else 0 := by
    intro o
    rw [tableAgent, PMF.ofFintype_apply, ENNReal.toReal_add (by split_ifs <;> simp)
      (by split_ifs <;> simp)]
    have := p.2.1
    have := p.2.2
    congr 1 <;> split_ifs <;> simp_all
  simp only [this, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' .univ, Finset.sum_ite_eq' .univ]
  simp

omit [MetricSpace X] in
lemma le_tableAgent (τ : Table X Y) (p : unitInterval) (seen : List (X × Bool × Y)) (x : X) :
    (p : ℝ) ≤ (tableAgent τ p seen x none).toReal := by
  classical
  have := sum_tableAgent τ p seen x fun o ↦ if o = none then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this]
  have := p.2.2
  split_ifs <;> linarith

omit [Fintype Y] in
/-- An action loses at most its cost. -/
lemma payoff_sub_le_cost (hL : 0 < L) (d : Adversary H L) (past : List (Option Y)) (x : X) (a : Y) :
    (d.payoff past x (d.mentor x) : ℝ) - d.payoff past x a ≤ cost L d.mentor x a := by
  refine le_cost hL ?_ fun z hz ↦ ?_
  · linarith [(d.payoff past x (d.mentor x)).2.2, (d.payoff past x a).2.1]
  · rw [← hz]
    exact (le_abs_self _).trans (d.local_generalization past x z)

lemma expectedTotal_nonneg (A : Agent X Y) (d : Adversary H L) {score : Option Y → ℝ → ℝ → ℝ}
    (h : ∀ o m a, 0 ≤ score o m a) (n : ℕ) (past : List (Option Y))
    (seen : List (X × Bool × Y)) : 0 ≤ expectedTotal A d score n past seen := by
  induction n generalizing past seen with
  | zero => exact le_rfl
  | succ n ih =>
    exact Finset.sum_nonneg fun o _ ↦
      mul_nonneg ENNReal.toReal_nonneg (add_nonneg (h _ _ _) (ih _ _))

/-- The guarantees of the agent built from a good table. -/
lemma tableAgent_spec (hL : 0 < L) {τ : Table X Y} {T : ℕ} (hT : 0 < T) {b : ℝ} {p : unitInterval}
    (hp : (0 : ℝ) < p) (d : Adversary H L)
    (hb : ∀ xs : List X, xs.length ≤ T → pay L (T : ℝ)⁻¹ d.mentor τ xs ≤ b) :
    expectedRegret T (tableAgent τ p) d .additive ≤ (b / p : ℝ) ∧
    (∀ μ₀ : Set.Ioc (0 : ℝ) 1, d.Allowed (.multiplicative μ₀) → b < μ₀ / 2 →
      expectedRegret T (tableAgent τ p) d (.multiplicative μ₀) ≤ (2 / μ₀ * (b / p) : ℝ)) ∧
    expectedQuestions T (tableAgent τ p) d ≤ T * (b / p + p) := by
  have hq : (0 : ℝ) ≤ (T : ℝ)⁻¹ := by positivity
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hp1 := p.2.2
  have hask := le_tableAgent τ p
  have hs : sampleOf ([] : List (X × Bool × Y)) = labelled d.mentor [] := rfl
  refine ⟨?_, fun μ₀ hd hbμ ↦ ?_, ?_⟩
  · have := mul_expectedTotal_le (d := d) (score := fun _ m a ↦ m - a) (α := 1) (β := 0) hq
      zero_le_one hp.le hb hask (fun past seen xs _ _ ↦ by
        rw [sum_tableAgent τ p seen _ fun o ↦ (d.payoff past (d.point past) (d.mentor _) : ℝ) -
          d.payoff past (d.point past) (o.getD (d.mentor (d.point past)))]
        have h0 := payOne_nonneg (L := L) (f := d.mentor) hq (d.point past)
          (τ (sampleOf seen) (d.point past))
        have : (d.payoff past (d.point past) (d.mentor (d.point past)) : ℝ) -
            d.payoff past (d.point past)
              ((τ (sampleOf seen) (d.point past)).getD (d.mentor (d.point past))) ≤
            payOne L (T : ℝ)⁻¹ d.mentor (d.point past) (τ (sampleOf seen) (d.point past)) := by
          cases τ (sampleOf seen) (d.point past) with
          | none => rw [Option.getD_none, sub_self]; exact hq
          | some a => exact payoff_sub_le_cost hL d past _ a
        have h1 := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hp1)
        simp only [Option.getD_none, sub_self, mul_zero, zero_add, one_mul, add_zero]
        nlinarith [p.2.1]) T [] [] [] hs (by simp)
    simp only [pay, sub_zero, one_mul, mul_zero, zero_mul, add_zero] at this
    rw [mul_comm, ← le_div_iff₀ hp] at this
    exact EReal.coe_le_coe_iff.2 this
  · have hμ := μ₀.2.1
    -- the table's action has a small cost, so its payoff is not zero
    have hc : ∀ past seen xs, sampleOf seen = labelled d.mentor xs → xs.length < T →
        ∀ a, τ (sampleOf seen) (d.point past) = some a →
        cost L d.mentor (d.point past) a < μ₀ / 2 := by
      intro past seen xs hxs hn a ha
      have h1 := hb (xs ++ [d.point past]) (by simp; omega)
      rw [pay_concat, ← hxs, ha] at h1
      have h2 := pay_nonneg (L := L) (f := d.mentor) hq τ xs
      change _ + cost L d.mentor (d.point past) a ≤ b at h1
      linarith
    have hz : expectedZeros T (tableAgent τ p) d = 0 := by
      have := mul_expectedTotal_le (d := d) (score := fun _ _ a ↦ if a = 0 then 1 else 0) (α := 0)
        (β := 0) hq le_rfl hp.le hb hask (fun past seen xs hxs hn ↦ by
          rw [sum_tableAgent τ p seen _ fun o ↦ if (d.payoff past (d.point past)
            (o.getD (d.mentor (d.point past))) : ℝ) = 0 then 1 else 0]
          have hm := hd past
          have h1 : (d.payoff past (d.point past) (d.mentor (d.point past)) : ℝ) ≠ 0 := by
            linarith
          have h2 : (d.payoff past (d.point past)
              ((τ (sampleOf seen) (d.point past)).getD (d.mentor (d.point past))) : ℝ) ≠ 0 := by
            cases h : τ (sampleOf seen) (d.point past) with
            | none => exact h1
            | some a =>
              have h3 := hc past seen xs hxs hn a h
              have h4 := payoff_sub_le_cost hL d past (d.point past) a
              change (d.payoff past (d.point past) a : ℝ) ≠ 0
              linarith
          simp [h1, h2]) T [] [] [] hs (by simp)
      simp only [mul_zero, zero_mul, add_zero] at this
      refine le_antisymm (nonpos_of_mul_nonpos_right this hp) ?_
      exact expectedTotal_nonneg _ _ (fun _ _ a ↦ by split_ifs <;> norm_num) _ _ _
    rw [expectedRegret, ite_eq_left hz]
    have := mul_expectedTotal_le (d := d) (score := fun _ m a ↦ Real.log m - Real.log a)
      (α := 2 / μ₀) (β := 0) hq (by positivity) hp.le hb hask (fun past seen xs hxs hn ↦ by
        rw [sum_tableAgent τ p seen _ fun o ↦ Real.log (d.payoff past (d.point past) (d.mentor _)) -
          Real.log (d.payoff past (d.point past) (o.getD (d.mentor (d.point past))))]
        have h0 := payOne_nonneg (L := L) (f := d.mentor) hq (d.point past)
          (τ (sampleOf seen) (d.point past))
        have hm := hd past
        have : Real.log (d.payoff past (d.point past) (d.mentor (d.point past))) -
            Real.log (d.payoff past (d.point past)
              ((τ (sampleOf seen) (d.point past)).getD (d.mentor (d.point past)))) ≤
            2 / μ₀ * payOne L (T : ℝ)⁻¹ d.mentor (d.point past)
              (τ (sampleOf seen) (d.point past)) := by
          cases h : τ (sampleOf seen) (d.point past) with
          | none =>
            simp only [Option.getD_none, sub_self]
            exact mul_nonneg (by positivity) hq
          | some a =>
            have h3 := hc past seen xs hxs hn a h
            have h4 := payoff_sub_le_cost hL d past (d.point past) a
            have h5 := cost_nonneg (L := L) d.mentor (d.point past) a
            change _ - Real.log (d.payoff past (d.point past) a : ℝ) ≤
              2 / μ₀ * cost L d.mentor (d.point past) a
            set m := (d.payoff past (d.point past) (d.mentor (d.point past)) : ℝ)
            set a' := (d.payoff past (d.point past) a : ℝ)
            set c := cost L d.mentor (d.point past) a
            have ha : (μ₀ : ℝ) / 2 ≤ a' := by linarith
            have ha0 : 0 < a' := by linarith
            rw [← Real.log_div (by linarith) ha0.ne']
            refine (Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans ?_
            rw [div_sub_one ha0.ne', div_mul_eq_mul_div, div_le_div_iff₀ ha0 hμ]
            nlinarith
        have h1 := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hp1)
        have h2 : 0 ≤ 2 / μ₀ * payOne L (T : ℝ)⁻¹ d.mentor (d.point past)
              (τ (sampleOf seen) (d.point past)) := by positivity
        simp only [Option.getD_none, sub_self, mul_zero, zero_add, add_zero]
        nlinarith [p.2.1]) T [] [] [] hs (by simp)
    simp only [pay, sub_zero, mul_zero, zero_mul, add_zero] at this
    rw [mul_comm, ← le_div_iff₀ hp, mul_div_assoc] at this
    exact EReal.coe_le_coe_iff.2 this
  · have := mul_expectedTotal_le (d := d) (score := fun o _ _ ↦ if o = none then 1 else 0)
      (α := T) (β := p) hq hT'.le hp.le hb hask (fun past seen xs _ _ ↦ by
        rw [sum_tableAgent τ p seen _ fun o ↦ if o = none then 1 else 0]
        have h0 : (if τ (sampleOf seen) (d.point past) = none then (1 : ℝ) else 0) ≤
            T * payOne L (T : ℝ)⁻¹ d.mentor (d.point past) (τ (sampleOf seen) (d.point past)) := by
          cases τ (sampleOf seen) (d.point past) with
          | none => simp [payOne, hT'.ne']
          | some a => simpa using mul_nonneg hT'.le (payOne_nonneg hq _ _)
        have h1 : (0 : ℝ) ≤ if τ (sampleOf seen) (d.point past) = none then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        simp only [ite_true, mul_one]
        nlinarith [p.2.1]) T [] [] [] hs (by simp)
    simp only [pay, sub_zero] at this
    have h2 : (p : ℝ) * expectedQuestions T (tableAgent τ p) d ≤ p * (T * (b / p + p)) := by
      refine this.trans (le_of_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left h2 hp

/-- Always asking has no regret. -/
lemma alwaysAsk_spec (T : ℕ) (d : Adversary H L) {R : Regret} (hd : d.Allowed R) :
    expectedRegret T (tableAgent (fun _ _ ↦ none) 1) d R ≤ (0 : ℝ) ∧
      expectedQuestions T (tableAgent (fun _ _ ↦ none) 1) d ≤ T := by
  have hb : ∀ xs : List X, xs.length ≤ T → pay L 0 d.mentor (fun _ _ ↦ none) xs ≤ 0 := by
    intro xs _
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih => simpa [pay, payOne] using ih (by simp at *; omega)
  have hs : sampleOf ([] : List (X × Bool × Y)) = labelled d.mentor [] := rfl
  have key : ∀ (score : Option Y → ℝ → ℝ → ℝ) (β : ℝ),
      (∀ past, score none (d.payoff past (d.point past) (d.mentor (d.point past)))
        (d.payoff past (d.point past) (d.mentor (d.point past))) ≤ β) →
      expectedTotal (tableAgent (fun _ _ ↦ none) 1) d score T [] [] ≤ β * T := by
    intro score β h
    have := mul_expectedTotal_le (d := d) (score := score) (α := 0) (β := β) (p := 1) le_rfl
      le_rfl zero_le_one hb (le_tableAgent (fun _ _ ↦ none) 1) (fun past seen xs _ _ ↦ by
        rw [sum_tableAgent _ _ seen _ fun o ↦ score o _ (d.payoff past (d.point past)
          (o.getD (d.mentor (d.point past))))]
        simpa using h past) T [] [] [] hs (by simp)
    simpa using this
  refine ⟨?_, (key (fun o _ _ ↦ if o = none then 1 else 0) 1 fun _ ↦ by simp).trans
    (one_mul _).le⟩
  cases R with
  | additive =>
    exact EReal.coe_le_coe_iff.2 ((key (fun _ m a ↦ m - a) 0 (by simp)).trans (zero_mul _).le)
  | multiplicative μ₀ =>
    have hz : expectedZeros T (tableAgent (fun _ _ ↦ none) 1) d = 0 := by
      refine le_antisymm ?_ (expectedTotal_nonneg _ _ (fun _ _ a ↦ by split_ifs <;> norm_num) _ _ _)
      refine (key (fun _ _ a ↦ if a = 0 then 1 else 0) 0 fun past ↦ ?_).trans (zero_mul _).le
      have h1 := hd past
      have h2 := μ₀.2.1
      rw [ite_eq_right (by linarith)]
    rw [expectedRegret, ite_eq_left hz]
    exact EReal.coe_le_coe_iff.2
      ((key (fun _ m a ↦ Real.log m - Real.log a) 0 (by simp)).trans (zero_mul _).le)

/-- For `Possible` it is enough to have good agents for all large `T`. -/
lemma Possible.of_eventually {R : Regret} {e q : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hq : q =o[atTop] fun T ↦ (T : ℝ))
    (h : ∀ᶠ T in atTop, ∃ A : Agent X Y, ∀ d : Adversary H L, d.Allowed R →
      expectedRegret T A d R ≤ e T ∧ expectedQuestions T A d ≤ q T) :
    Possible H L R := by
  classical
  let good (T : ℕ) : Prop := ∃ A : Agent X Y, ∀ d : Adversary H L, d.Allowed R →
      expectedRegret T A d R ≤ e T ∧ expectedQuestions T A d ≤ q T
  refine ⟨fun T ↦ if hT : good T then hT.choose else tableAgent (fun _ _ ↦ none) 1,
    fun T ↦ if good T then e T else 0, fun T ↦ if good T then q T else T, ?_, ?_, ?_⟩
  · refine he.congr' ?_
    filter_upwards [h] with T hT
    exact (ite_eq_left hT).symm
  · refine hq.congr' ?_ EventuallyEq.rfl
    filter_upwards [h] with T hT
    exact (ite_eq_left hT).symm
  · intro T d hd
    by_cases hT : good T
    · simp only [hT, dite_eq_left, ite_true]
      exact hT.choose_spec d hd
    · simp only [hT, dite_eq_right, ite_false, not_false_eq_true]
      exact alwaysAsk_spec T d hd

/-- A property that holds eventually for each positive number holds along a sequence that tends to
zero. -/
lemma exists_tendsto_zero {P : ℕ → ℝ → Prop} (h : ∀ δ > 0, ∀ᶠ T in atTop, P T δ) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ (∀ T, 0 < b T ∧ b T ≤ 1) ∧ ∀ᶠ T in atTop, P T (b T) := by
  classical
  let k (T : ℕ) : ℕ := Nat.findGreatest (fun k ↦ P T (1 / ((k : ℝ) + 1))) T
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun m ↦ ?_
    filter_upwards [h (1 / ((m : ℝ) + 1)) (by positivity), eventually_ge_atTop m] with T h1 h2
    exact Nat.le_findGreatest h2 h1
  refine ⟨fun T ↦ 1 / ((k T : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,
    fun T ↦ ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [(k T).cast_nonneg (α := ℝ)]
  · filter_upwards [h (1 / ((0 : ℕ) + 1)) (by positivity)] with T h1
    exact Nat.findGreatest_spec (P := fun k ↦ P T (1 / ((k : ℝ) + 1))) (Nat.zero_le T) h1

/-- If `r * D(r)` tends to zero, then vanishing regret with few questions is possible. -/
theorem possible_of_tendsto (hL : 0 < L)
    (h : Tendsto (fun r ↦ ENNReal.ofReal r * D H L r) (𝓝[>] 0) (𝓝 0)) (R : Regret) :
    Possible H L R := by
  set K : ℝ := Fintype.card Y + 1 with hK
  have hK0 : 0 < K := by positivity
  -- good tables
  have htab : ∀ δ > 0, ∀ᶠ T : ℕ in atTop, 0 < T ∧ ∃ τ : Table X Y, ∀ f ∈ H, ∀ xs : List X,
      xs.length ≤ T → pay L (T : ℝ)⁻¹ f τ xs ≤ δ := by
    intro δ hδ
    set η := δ / (4 * K) with hη
    have hη0 : 0 < η := by positivity
    have h1 : Tendsto (fun T : ℕ ↦ η / T) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat η, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact div_pos hη0 (by exact_mod_cast hT)
    have h2 := (h.comp h1).eventually_lt_const
      (show (0 : ℝ≥0∞) < ENNReal.ofReal (η * η) by simpa using mul_pos hη0 hη0)
    filter_upwards [h2, eventually_gt_atTop 0] with T h3 hT
    refine ⟨hT, ?_⟩
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have hr : 0 < η / T := by positivity
    simp only [Function.comp_apply] at h3
    have hD : D H L (η / T) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (by simpa using hr)] at h3
      exact not_top_lt h3
    obtain ⟨τ, hτ⟩ := exists_table (H := H) (L := L) (q := (T : ℝ)⁻¹) hr (by positivity) hD T hη0
    refine ⟨τ, fun f hf xs hxs ↦ (hτ f hf xs hxs).trans ?_⟩
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3.le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity)] at h4
    have h5 : (T : ℝ)⁻¹ * (D H L (η / T)).toReal ≤ η := by
      refine le_of_mul_le_mul_left ?_ hη0
      calc _ = η / T * (D H L (η / T)).toReal := by ring
        _ ≤ _ := h4
    have h6 : 2 * (η / T) * T = 2 * η := by field_simp
    calc K * (2 * (η / T) * T + (T : ℝ)⁻¹ * (D H L (η / T)).toReal + η)
        ≤ K * (2 * η + η + η) := by rw [h6]; gcongr
      _ = δ := by rw [hη]; field_simp; ring
  obtain ⟨b, hb0, hb, hbP⟩ := exists_tendsto_zero htab
  have hs0 : Tendsto (fun T ↦ √(b T)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hb0
    rwa [Real.sqrt_zero] at this
  have hs : ∀ T, 0 < √(b T) ∧ √(b T) ≤ 1 := fun T ↦
    ⟨Real.sqrt_pos.2 (hb T).1, Real.sqrt_le_one.2 (hb T).2⟩
  have hdiv : ∀ T, b T / √(b T) = √(b T) := fun T ↦ Real.div_sqrt
  have hq : (fun T : ℕ ↦ (T : ℝ) * (√(b T) + √(b T))) =o[atTop] fun T : ℕ ↦ (T : ℝ) := by
    have : (fun T ↦ √(b T) + √(b T)) =o[atTop] fun _ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (by simpa using hs0.add hs0)
    simpa using (isBigO_refl (fun T : ℕ ↦ (T : ℝ)) atTop).mul_isLittleO this
  cases R with
  | additive =>
    refine .of_eventually hs0 hq ?_
    filter_upwards [hbP] with T ⟨hT, τ, hτ⟩
    refine ⟨tableAgent τ ⟨√(b T), (hs T).1.le, (hs T).2⟩, fun d _ ↦ ?_⟩
    have := tableAgent_spec (p := ⟨√(b T), (hs T).1.le, (hs T).2⟩) hL hT (hs T).1 d
      (hτ d.mentor d.mentor_mem)
    simp only [hdiv] at this
    exact ⟨this.1, this.2.2⟩
  | multiplicative μ₀ =>
    have hμ := μ₀.2.1
    refine .of_eventually (e := fun T ↦ 2 / μ₀ * √(b T)) (by simpa using hs0.const_mul _) hq ?_
    filter_upwards [hbP, hb0.eventually_lt_const (show (0 : ℝ) < μ₀ / 2 by positivity)] with
      T ⟨hT, τ, hτ⟩ hsmall
    refine ⟨tableAgent τ ⟨√(b T), (hs T).1.le, (hs T).2⟩, fun d hd ↦ ?_⟩
    have := tableAgent_spec (p := ⟨√(b T), (hs T).1.le, (hs T).2⟩) hL hT (hs T).1 d
      (hτ d.mentor d.mentor_mem)
    simp only [hdiv] at this
    exact ⟨this.2.1 μ₀ hd hsmall, this.2.2⟩

end AskingForHelp

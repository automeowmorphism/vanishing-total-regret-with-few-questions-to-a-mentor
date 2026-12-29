module

public import AskingForHelp.Cells
public import AskingForHelp.VCThree

/-!
# VC dimension at most 1 is enough in every dimension

Two small cells that are still undecided below the two sides of a node are different, so the number
of undecided cells halves on one side of each node.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X : Type*} {H : Set (X → Bool)}

/-- A class of VC dimension at most 1 doesn't have all four patterns on two points. -/
lemma not_shatter_two (h : vcDim H ≤ 1) {x z : X} (hxz : x ≠ z) :
    ¬ ∀ b c, ∃ f ∈ H, f x = b ∧ f z = c := by
  classical
  intro hall
  have h1 := le_vcDim (H := H) {x, z} fun u _ ↦ by
    obtain ⟨f, hf, h2, h3⟩ := hall (decide (x ∈ u)) (decide (z ∈ u))
    exact ⟨f, hf, by simp [h2, h3]⟩
  rw [Finset.card_pair hxz] at h1
  exact absurd (h1.trans h) (by decide)

variable [MetricSpace X] {L r s : ℝ} {κ κ' : Type*}

/-- Below `t` the policies with either label on the whole cell `k` still occur. -/
def Mixed (cell : X → κ) (t : Tree H) (k : κ) : Prop :=
  ∃ y, cell y = k ∧ ∀ b, ∃ u ∈ t.leaves, ∀ y', cell y' = k → u.1 y' = b

omit [MetricSpace X] in
lemma Mixed.node {cell : X → κ} {x : X} {k : ℕ} {l : Fin (k + 1) → Bool}
    {c : Fin (k + 1) → Tree H} {i : Fin (k + 1)} {m : κ} (h : Mixed cell (c i) m) :
    Mixed cell (Tree.node x k l c) m := by
  obtain ⟨y, hy, h⟩ := h
  refine ⟨y, hy, fun b ↦ ?_⟩
  obtain ⟨u, hu, h⟩ := h b
  exact ⟨_, Tree.mem_leaves_node.2 ⟨i, u, hu, rfl⟩, h⟩

lemma ne_of_pos_cost {Y : Type*} {f : X → Y} {x : X} {a : Y} (hr : 0 < r)
    (h : r ≤ cost L f x a) : f x ≠ a := by
  rintro rfl
  rw [cost_self] at h
  linarith

/-- The cell of the point of a balanced node is undecided there. -/
lemma mixed_root {cell : X → κ} (hc : Fine L r cell) (hL : 0 ≤ L) (hr : 0 < r) {x : X} {k : ℕ}
    {l : Fin (k + 1) → Bool} {c : Fin (k + 1) → Tree H} (h : (Tree.node x k l c).Balanced L r) :
    Mixed cell (Tree.node x k l c) (cell x) := by
  refine ⟨x, rfl, fun b ↦ ?_⟩
  obtain ⟨i, u, hu, h1⟩ := h.exists_le_cost hr (!b)
  refine ⟨_, Tree.mem_leaves_node.2 ⟨i, u, hu, rfl⟩, fun y hy ↦ ?_⟩
  simpa using hc.ne_of_le_cost hL h1 hy.symm

open Classical in
/-- The number of undecided cells. -/
def undecided [Fintype κ] (cell : X → κ) (t : Tree H) : ℕ :=
  (Finset.univ.filter (Mixed cell t)).card

/-- The bound on the depth of balanced trees. In `W` are the coarse cells with a point where all
policies below `t` have the same known label. -/
lemma depthSum_le_of_vcDim_le_one [Fintype κ] [Fintype κ'] (hVC : vcDim H ≤ 1) (hL : 0 ≤ L)
    (hr : 0 < r) (hrs : r ≤ s) {fine : X → κ} {coarse : X → κ'} (hf : Fine L r fine)
    (hc : Fine L s coarse) (t : Tree H) (ht : t.Balanced L r) (W : Finset (κ' × Bool))
    (hW : ∀ p ∈ W, ∃ y, coarse y = p.1 ∧ ∀ u ∈ t.leaves, u.1 y = p.2) :
    (t.depthSum : ℝ) ≤ t.leaves.length * (s / r * Real.logb 2 (undecided fine t + 1) +
      (2 * Fintype.card κ' - W.card)) := by
  classical
  have hsr : 1 ≤ s / r := (one_le_div hr).2 hrs
  induction t generalizing W with
  | leaf f =>
    have h1 : W.card ≤ Fintype.card κ' * 2 := by simpa using W.card_le_univ
    have h1' : (W.card : ℝ) ≤ Fintype.card κ' * 2 := by exact_mod_cast h1
    have h2 : 0 ≤ Real.logb 2 (undecided fine (Tree.leaf f) + 1) :=
      Real.logb_nonneg (by norm_num)
        (by linarith [(undecided fine (Tree.leaf f)).cast_nonneg (α := ℝ)])
    rw [Tree.depthSum_leaf]
    push_cast
    have := mul_nonneg (by linarith : 0 ≤ s / r) h2
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  | node x k l c ih =>
    set t := Tree.node x k l c
    -- the cells that are undecided on the side of the label `b`
    let C (b : Bool) : Finset κ := Finset.univ.filter fun m ↦ ∃ i, l i = b ∧ Mixed fine (c i) m
    have hroot := mixed_root hf hL hr ht
    have hlab : ∀ i, ∀ u ∈ (c i).leaves, u.1 x = l i := ht.1
    have hnot : ∀ b, fine x ∉ C b := by
      intro b hb
      obtain ⟨i, -, y, -, hm⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨u, hu, h1⟩ := hm (!(l i))
      have := h1 x rfl
      rw [hlab i u hu] at this
      revert this; cases l i <;> simp
    have hdisj : Disjoint (C false) (C true) := by
      refine Finset.disjoint_left.2 fun m h0 h1 ↦ ?_
      obtain ⟨i, hi, y, hy, hmi⟩ := (Finset.mem_filter.1 h0).2
      obtain ⟨j, hj, -, -, hmj⟩ := (Finset.mem_filter.1 h1).2
      have hxy : x ≠ y := by
        rintro rfl
        exact hnot false (hy ▸ h0)
      refine not_shatter_two hVC hxy fun b a ↦ ?_
      cases b with
      | false =>
        obtain ⟨u, hu, h⟩ := hmi a
        exact ⟨u.1, Tree.mem_of_mem_leaves hu, (hlab i u hu).trans hi, h y hy⟩
      | true =>
        obtain ⟨u, hu, h⟩ := hmj a
        exact ⟨u.1, Tree.mem_of_mem_leaves hu, (hlab j u hu).trans hj, h y hy⟩
    have hcount : (C false).card + (C true).card + 1 ≤ undecided fine t := by
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_insert_of_notMem (a := fine x)
        (by simp [hnot])]
      refine Finset.card_le_card fun m hm ↦ ?_
      rw [Finset.mem_insert, Finset.mem_union] at hm
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hm with rfl | hm | hm
      · exact hroot
      · obtain ⟨i, -, h⟩ := (Finset.mem_filter.1 hm).2
        exact h.node
      · obtain ⟨i, -, h⟩ := (Finset.mem_filter.1 hm).2
        exact h.node
    -- the side with fewer undecided cells
    obtain ⟨b, hb⟩ : ∃ b, 2 * ((C b).card + 1) ≤ undecided fine t + 1 := by
      rcases le_total (C false).card (C true).card with h | h
      · exact ⟨false, by omega⟩
      · exact ⟨true, by omega⟩
    set A := Real.logb 2 (undecided fine t + 1) with hA
    have hund : ∀ i, undecided fine (c i) ≤ (C (l i)).card := fun i ↦
      Finset.card_le_card fun m hm ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, i, rfl, (Finset.mem_filter.1 hm).2⟩
    have hAi : ∀ i, Real.logb 2 (undecided fine (c i) + 1) ≤ if l i = b then A - 1 else A := by
      intro i
      split_ifs with hi
      · have h1 : 2 * ((undecided fine (c i) : ℝ) + 1) ≤ undecided fine t + 1 := by
          have := hund i
          rw [hi] at this
          exact_mod_cast (by omega : 2 * (undecided fine (c i) + 1) ≤ undecided fine t + 1)
        rw [le_sub_iff_add_le, hA]
        have h2 : Real.logb 2 (undecided fine (c i) + 1) + 1 =
            Real.logb 2 (2 * ((undecided fine (c i) : ℝ) + 1)) := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
            add_comm]
        rw [h2]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      · refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
        have h1 : undecided fine (c i) ≤ undecided fine t := by
          have := hund i
          have h2 : (C (l i)).card ≤ (C false).card + (C true).card := by
            cases l i <;> omega
          omega
        gcongr
    have hWc : ∀ i, ∀ p ∈ W, ∃ y, coarse y = p.1 ∧ ∀ u ∈ (c i).leaves, u.1 y = p.2 := by
      intro i p hp
      obtain ⟨y, hy, h⟩ := hW p hp
      exact ⟨y, hy, fun u hu ↦
        h (u.1, u.2 + 1) (Tree.mem_leaves_node.2 ⟨i, u, hu, rfl⟩)⟩
    set M : ℝ := 2 * Fintype.card κ' - W.card with hM
    set N : ℝ := (t.leaves.length : ℝ) with hN
    have hNsum : N = ∑ i, ((c i).leaves.length : ℝ) := by
      rw [hN, Tree.length_node]; push_cast; rfl
    have hds : (t.depthSum : ℝ) = N + ∑ i, ((c i).depthSum : ℝ) := by
      rw [Tree.depthSum_node']; push_cast; rfl
    by_cases hhigh : ∃ i, ∃ u ∈ (c i).leaves, s ≤ cost L u.1 x (!b)
    · -- some policy with the label `b` has a high cost
      obtain ⟨i₀, u₀, hu₀, hs⟩ := hhigh
      have hnew : (coarse x, !b) ∉ W := by
        intro hmem
        obtain ⟨y, hy, h⟩ := hW _ hmem
        exact hc.ne_of_le_cost hL hs hy.symm
          (h (u₀.1, u₀.2 + 1) (Tree.mem_leaves_node.2 ⟨i₀, u₀, hu₀, rfl⟩))
      have hstep : ∀ i, ((c i).depthSum : ℝ) ≤ (c i).leaves.length * (s / r * A + M - 1) := by
        intro i
        by_cases hi : l i = b
        · refine (ih i (ht.2.2 i) W (hWc i)).trans ?_
          have := hAi i
          rw [ite_eq_left hi] at this
          have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ s / r)
          gcongr
          linarith
        · refine (ih i (ht.2.2 i) (insert (coarse x, !b) W) fun p hp ↦ ?_).trans ?_
          · rcases Finset.mem_insert.1 hp with rfl | hp
            · refine ⟨x, rfl, fun u hu ↦ ?_⟩
              rw [hlab i u hu]
              revert hi; cases l i <;> cases b <;> simp
            · exact hWc i p hp
          · have := hAi i
            rw [ite_eq_right hi] at this
            have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ s / r)
            rw [Finset.card_insert_of_notMem hnew]
            push_cast
            gcongr
            linarith
      rw [hds]
      have h1 : ∑ i, ((c i).depthSum : ℝ) ≤ N * (s / r * A + M - 1) := by
        rw [hNsum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hstep i
      linarith
    · -- all policies with the label `b` have a small cost, so they are not rare
      push Not at hhigh
      have h1 := ht.length_le_of_cost_lt hr (!b) fun i _ u hu ↦ (hhigh i u hu).le
      have hstep : ∀ i, ((c i).depthSum : ℝ) ≤ (c i).leaves.length * (s / r * A + M) -
          s / r * (if l i = !b then 0 else ((c i).leaves.length : ℝ)) := by
        intro i
        refine (ih i (ht.2.2 i) W (hWc i)).trans ?_
        have h2 := hAi i
        have h3 : (0 : ℝ) ≤ (c i).leaves.length := Nat.cast_nonneg _
        by_cases hi : l i = b
        · rw [ite_eq_left hi] at h2
          have hi' : l i ≠ !b := by rw [hi]; cases b <;> simp
          rw [ite_eq_right hi']
          have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ s / r)
          have h5 := mul_le_mul_of_nonneg_left h4 h3
          linarith
        · rw [ite_eq_right hi] at h2
          have hi' : l i = !b := by revert hi; cases l i <;> cases b <;> simp
          rw [ite_eq_left hi']
          have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ s / r)
          have h5 := mul_le_mul_of_nonneg_left h4 h3
          linarith
      rw [hds]
      have h2 : ∑ i, ((c i).depthSum : ℝ) ≤ N * (s / r * A + M) -
          s / r * ∑ i, (if l i = !b then 0 else ((c i).leaves.length : ℝ)) := by
        rw [hNsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hstep i
      have h3 : N ≤ s / r * ∑ i, (if l i = !b then 0 else ((c i).leaves.length : ℝ)) := by
        convert h1
      linarith

set_option linter.unusedVariables false in
/-- On a bounded subset of `ℝⁿ`, every class of VC dimension at most 1 is possible. -/
theorem vc_one_possible (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : Bornology.IsBounded S) (H : Set (S → Bool)) (hH : H.Nonempty) (hVC : vcDim H ≤ 1)
    (L : ℝ) (hL : 0 < L) (R : Regret) : Possible H L R := by
  obtain ⟨K, hK, hcell⟩ := exists_cells n hS L hL
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [possible_iff H L hL R]
  set a : ℝ := 1 / (n + 2) with ha
  have ha0 : 0 < a := by positivity
  have han : a * (n + 2) = 1 := by rw [ha]; field_simp
  let G (r : ℝ) : ℝ := 2 * K * (r ^ a * (1 + n * Real.logb 2 (2 * K ^ 2)) +
    n * (r ^ a * Real.logb 2 r⁻¹)) + 2 * (2 * K) ^ n * r ^ (2 * a)
  have hpow : ∀ b : ℝ, 0 < b → Tendsto (fun r : ℝ ↦ r ^ b) (𝓝[>] 0) (𝓝 0) := by
    intro b hb
    have := (Real.continuousAt_rpow_const 0 b (.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun r : ℝ ↦ r ^ a * Real.logb 2 r⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_log_mul_rpow_nhdsGT_zero ha0).const_mul (-(Real.log 2)⁻¹)
    rw [mul_zero] at this
    refine this.congr fun r ↦ ?_
    rw [Real.logb, Real.log_inv]
    ring
  have hG : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have := (((hpow a ha0).mul_const (1 + n * Real.logb 2 (2 * K ^ 2))).add
      (hlog.const_mul (n : ℝ))).const_mul (2 * (K : ℝ)) |>.add
      ((hpow (2 * a) (by positivity)).const_mul (2 * (2 * (K : ℝ)) ^ n))
    simp only [zero_mul, mul_zero, add_zero] at this
    exact this
  refine tendsto_of_depthSum_le (M := fun r ↦ G r / r) (hG.congr' ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds one_pos),
    (hpow (1 - a) (by nlinarith [n.cast_nonneg (α := ℝ)])).eventually_le_const
      (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr hr1 hr2
  replace hr : 0 < r := hr
  have hra : 0 < r ^ a := Real.rpow_pos_of_pos hr a
  have hra1 : r ^ a ≤ 1 := Real.rpow_le_one hr.le hr1 ha0.le
  have hlogr : 0 ≤ Real.logb 2 r⁻¹ := Real.logb_nonneg (by norm_num) (one_le_inv_iff₀.2 ⟨hr, hr1⟩)
  have hlogK : 0 ≤ Real.logb 2 (2 * (K : ℝ) ^ 2) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hG0 : 0 ≤ G r := by positivity
  refine ⟨by positivity, fun t ht ↦ ?_⟩
  -- the two partitions
  set j := ⌈(r ^ a)⁻¹⌉₊ with hj
  set k := ⌈K / r⌉₊ with hk
  have hj0 : 0 < j := Nat.ceil_pos.2 (by positivity)
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hj1 : (r ^ a)⁻¹ ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) ≤ 2 * (r ^ a)⁻¹ := by
    have := (Nat.ceil_lt_add_one (inv_nonneg.2 hra.le)).le
    have h1 : 1 ≤ (r ^ a)⁻¹ := one_le_inv_iff₀.2 ⟨hra, hra1⟩
    linarith
  have hk1 : K / r ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) ≤ 2 * (K / r) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ (K : ℝ) / r by positivity)).le
    have h1 : 1 ≤ K / r := (one_le_div hr).2 (hr1.trans hK1)
    linarith
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  obtain ⟨fine, hf⟩ := hcell k hk0
  obtain ⟨coarse, hc⟩ := hcell j hj0
  have hf' : Fine L r fine := fun x y h ↦ (hf x y h).trans_le (by
    rw [div_le_iff₀ hk']
    rwa [div_le_iff₀ hr, mul_comm] at hk1)
  have hrs : r ≤ K / j := by
    rw [le_div_iff₀ hj']
    have h1 : r * (r ^ a)⁻¹ = r ^ (1 - a) := by
      rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
    calc r * j ≤ r * (2 * (r ^ a)⁻¹) := by gcongr
      _ = 2 * r ^ (1 - a) := by rw [← h1]; ring
      _ ≤ K := by linarith
  have h := depthSum_le_of_vcDim_le_one hVC hL.le hr hrs hf' hc t ht ∅ (by simp)
  refine h.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ hr]
  have hcard : ∀ m : ℕ, (Fintype.card (Fin n → Fin (K * m)) : ℝ) = (K * m) ^ n := fun m ↦ by simp
  have h1 : Real.logb 2 (undecided fine t + 1) ≤
      1 + n * (Real.logb 2 (2 * K ^ 2) + Real.logb 2 r⁻¹) := by
    have h2 : (undecided fine t : ℝ) ≤ (K * k) ^ n := by
      rw [← hcard k]
      exact_mod_cast Finset.card_le_univ _
    have h3 : (K * k : ℝ) ≤ 2 * K ^ 2 * r⁻¹ := by
      calc (K * k : ℝ) ≤ K * (2 * (K / r)) := by gcongr
        _ = _ := by ring
    have h4 : 1 ≤ 2 * (K : ℝ) ^ 2 * r⁻¹ := by
      have : 1 ≤ r⁻¹ := one_le_inv_iff₀.2 ⟨hr, hr1⟩
      nlinarith
    calc Real.logb 2 (undecided fine t + 1) ≤ Real.logb 2 (2 * (2 * K ^ 2 * r⁻¹) ^ n) := by
          refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
          have h5 := pow_le_pow_left₀ (by positivity) h3 n
          have h6 := one_le_pow₀ h4 (n := n)
          linarith
      _ = _ := by
          rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
            Real.logb_pow, Real.logb_mul (by positivity) (by positivity)]
  have h2 : (K : ℝ) / j ≤ K * r ^ a := by
    rw [div_eq_mul_inv]
    gcongr
    exact inv_le_of_inv_le₀ hra hj1
  have h3 : r * (K * j : ℝ) ^ n ≤ (2 * K) ^ n * r ^ (2 * a) := by
    calc r * (K * j : ℝ) ^ n ≤ r * (K * (2 * (r ^ a)⁻¹)) ^ n := by gcongr
      _ = (2 * K) ^ n * (r * ((r ^ a)⁻¹) ^ n) := by rw [← mul_assoc, mul_pow]; ring
      _ = _ := by
          congr 1
          rw [← Real.rpow_neg hr.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
          nth_rewrite 1 [← Real.rpow_one r]
          rw [← Real.rpow_add hr]
          congr 1
          linarith
  have h4 : 0 ≤ Real.logb 2 (undecided fine t + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [(undecided fine t).cast_nonneg (α := ℝ)])
  rw [hcard, Finset.card_empty, Nat.cast_zero, sub_zero]
  calc (K / j / r * Real.logb 2 (undecided fine t + 1) + 2 * (K * j) ^ n) * r
      = K / j * Real.logb 2 (undecided fine t + 1) + 2 * (r * (K * j) ^ n) := by field_simp
    _ ≤ K * r ^ a * (1 + n * (Real.logb 2 (2 * K ^ 2) + Real.logb 2 r⁻¹)) +
        2 * ((2 * K) ^ n * r ^ (2 * a)) := by gcongr
    _ ≤ G r := by
        have : 0 ≤ K * r ^ a * (1 + n * (Real.logb 2 (2 * K ^ 2) + Real.logb 2 r⁻¹)) := by
          positivity
        simp only [G]
        linarith

end AskingForHelp

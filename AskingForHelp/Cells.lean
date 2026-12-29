module

public import AskingForHelp.Necessary

/-!
# Partitions into small cells

If two points are in the same small cell, then a policy with a high cost at one of them does the
same at the other.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X Y : Type*} {H : Set (X → Y)}

namespace Tree

lemma mem_leaves_node {x : X} {k : ℕ} {l : Fin (k + 1) → Y} {c : Fin (k + 1) → Tree H}
    {u : (X → Y) × ℕ} :
    u ∈ (node x k l c).leaves ↔ ∃ i, ∃ v ∈ (c i).leaves, (v.1, v.2 + 1) = u := by
  simp only [leaves, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and, List.mem_map]

lemma mem_of_mem_leaves {t : Tree H} {u : (X → Y) × ℕ} (hu : u ∈ t.leaves) : u.1 ∈ H := by
  rw [leaves_eq] at hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  exact mem_of_mem_plays v hv

lemma exists_mem_leaves (t : Tree H) : ∃ u, u ∈ t.leaves :=
  List.exists_mem_of_length_pos t.length_pos

lemma length_node (x : X) (k : ℕ) (l : Fin (k + 1) → Y) (c : Fin (k + 1) → Tree H) :
    (node x k l c).leaves.length = ∑ i, (c i).leaves.length := by
  rw [length_eq_leafSum, leafSum_node]
  simp_rw [← length_eq_leafSum]

lemma depthSum_node' (x : X) (k : ℕ) (l : Fin (k + 1) → Y) (c : Fin (k + 1) → Tree H) :
    (node x k l c).depthSum = (node x k l c).leaves.length + ∑ i, (c i).depthSum := by
  rw [depthSum_node, length_node, Finset.sum_add_distrib, add_comm]

end Tree

variable [MetricSpace X] {L r s : ℝ}

/-- Points in the same cell are at distance less than `s / L`. -/
def Fine {κ : Type*} (L s : ℝ) (cell : X → κ) : Prop :=
  ∀ x y, cell x = cell y → L * dist x y < s

lemma Fine.ne_of_le_cost {κ : Type*} {cell : X → κ} (hc : Fine L s cell) (hL : 0 ≤ L) {f : X → Y}
    {x y : X} {a : Y} (h : s ≤ cost L f x a) (hxy : cell x = cell y) : f y ≠ a := by
  rintro rfl
  exact absurd (h.trans (cost_le_dist hL f x y)) (not_le.2 (hc x y hxy))

/-- At a balanced node every action costs some policy at least `r`. -/
lemma Tree.Balanced.exists_le_cost {x : X} {k : ℕ} {l : Fin (k + 1) → Y} {c : Fin (k + 1) → Tree H}
    (h : (Tree.node x k l c).Balanced L r) (hr : 0 < r) (a : Y) :
    ∃ i, ∃ u ∈ (c i).leaves, r ≤ cost L u.1 x a := by
  by_contra! hlt
  have h1 := h.2.1 a
  have h2 : ((Tree.node x k l c).leaves.map fun u ↦ ⌊cost L u.1 x a / r⌋₊).sum = 0 := by
    refine List.sum_eq_zero_iff.2 fun n hn ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn
    obtain ⟨i, v, hv, rfl⟩ := Tree.mem_leaves_node.1 hu
    exact Nat.floor_eq_zero.2 ((div_lt_one hr).2 (hlt i v hv))
  have := (Tree.node x k l c).length_pos
  omega

/-- If the policies with another label than `a` at `x` have cost less than `s` for `a`, then their
share is at least `r / s`. -/
lemma Tree.Balanced.length_le_of_cost_lt {x : X} {k : ℕ} {l : Fin (k + 1) → Y}
    {c : Fin (k + 1) → Tree H} (h : (Tree.node x k l c).Balanced L r) (hr : 0 < r) (a : Y)
    (hs : ∀ i, l i ≠ a → ∀ u ∈ (c i).leaves, cost L u.1 x a ≤ s) :
    ((Tree.node x k l c).leaves.length : ℝ) ≤
      s / r * ∑ i, open Classical in if l i = a then 0 else ((c i).leaves.length : ℝ) := by
  classical
  have h1 : ((Tree.node x k l c).leaves.length : ℝ) ≤
      (∑ i, ((c i).leaves.map fun u ↦ ⌊cost L u.1 x a / r⌋₊).sum : ℕ) := by
    have := h.2.1 a
    rw [Tree.sum_leaves_node] at this
    exact_mod_cast this
  refine h1.trans ?_
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · have : ((c i).leaves.map fun u ↦ ⌊cost L u.1 x a / r⌋₊).sum = 0 := by
      refine List.sum_eq_zero_iff.2 fun n hn ↦ ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn
      have h2 : u.1 x = a := (h.1 i u hu).trans hi
      rw [← h2, cost_self]
      simp
    simp [this]
  · rw [Nat.cast_list_sum, List.map_map, mul_comm, ← nsmul_eq_mul]
    refine (List.sum_le_length_nsmul _ (s / r) fun y hy ↦ ?_).trans (by rw [List.length_map])
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    have h3 : 0 ≤ cost L u.1 x a / r := div_nonneg (cost_nonneg ..) hr.le
    exact (Nat.floor_le h3).trans (by gcongr; exact hs i hi u hu)

/-- A bound on the depth sums of all balanced trees bounds `D`. -/
lemma D_le_of_depthSum_le {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : Tree H, t.Balanced L r → (t.depthSum : ℝ) ≤ M * t.leaves.length) :
    D H L r ≤ ENNReal.ofReal M := by
  refine iSup₂_le fun t ht ↦ ?_
  have hN : (t.leaves.length : ℝ≥0∞) ≠ 0 := by exact_mod_cast t.length_pos.ne'
  unfold Tree.meanDepth
  rw [ENNReal.div_le_iff hN (ENNReal.natCast_ne_top _), ← ENNReal.ofReal_natCast t.leaves.length,
    ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (h t ht)

/-- A bound `M r` on the mean depths with `r * M r → 0` gives the condition. -/
lemma tendsto_of_depthSum_le {M : ℝ → ℝ} (hM : Tendsto (fun r ↦ r * M r) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ r in 𝓝[>] 0, 0 ≤ M r ∧
      ∀ t : Tree H, t.Balanced L r → (t.depthSum : ℝ) ≤ M r * t.leaves.length) :
    Tendsto (fun r ↦ ENNReal.ofReal r * D H L r) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r ↦ ENNReal.ofReal (r * M r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h, self_mem_nhdsWithin] with r ⟨h2, h3⟩ hr
  rw [ENNReal.ofReal_mul (le_of_lt hr)]
  gcongr
  exact D_le_of_depthSum_le h2 h3

/-- A bounded set in `ℝⁿ` has partitions into `(K j + K) ^ n` cells of size less than
`K' / j`. -/
lemma exists_cells (n : ℕ) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S)
    (L : ℝ) (hL : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j → ∃ cell : S → (Fin n → Fin (K * j)),
      Fine L (K / j) cell := by
  obtain ⟨B, hB⟩ := hS.exists_norm_le
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * |B| + 3) (L * (n + 1)))
  have hK1 : 2 * |B| + 3 < K := (le_max_left _ _).trans_lt hK
  have hK2 : L * (n + 1) < K := (le_max_right _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := by linarith [abs_nonneg B]
  refine ⟨K, by exact_mod_cast hK0, fun j hj ↦ ?_⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hco : ∀ (x : S) (i : Fin n), 0 ≤ (x.1 i + |B| + 1) * j ∧ (x.1 i + |B| + 1) * j < K * j := by
    intro x i
    have h1 : |x.1 i| ≤ |B| := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x.1 i).trans ((hB x.1 x.2).trans (le_abs_self B))
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
  refine ⟨fun x i ↦ ⟨⌊(x.1 i + |B| + 1) * j⌋₊, ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [Nat.floor_lt (hco x i).1]
    push_cast
    exact (hco x i).2
  · have h1 : ∀ i, |x.1 i - y.1 i| ≤ 1 / j := by
      intro i
      have h2 : ⌊(x.1 i + |B| + 1) * j⌋₊ = ⌊(y.1 i + |B| + 1) * j⌋₊ :=
        congrArg Fin.val (congrFun hxy i)
      have h3 := Nat.floor_le (hco x i).1
      have h4 := Nat.lt_floor_add_one ((x.1 i + |B| + 1) * j)
      have h5 := Nat.floor_le (hco y i).1
      have h6 := Nat.lt_floor_add_one ((y.1 i + |B| + 1) * j)
      rw [h2] at h3 h4
      rw [abs_le, le_div_iff₀ (by linarith), ← neg_div, div_le_iff₀ (by linarith)]
      constructor <;> linarith
    have h2 : dist x y ≤ (n + 1) * (1 / j) := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc ∑ i, dist (x.1 i) (y.1 i) ^ 2 ≤ ∑ _i : Fin n, (1 / (j : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.dist_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
        _ = n * (1 / (j : ℝ)) ^ 2 := by simp
        _ ≤ ((n + 1) * (1 / (j : ℝ))) ^ 2 := by
            rw [mul_pow]
            gcongr
            nlinarith [n.cast_nonneg (α := ℝ)]
    calc L * dist x y ≤ L * ((n + 1) * (1 / j)) := by gcongr
      _ = L * (n + 1) / j := by ring
      _ < K / j := by gcongr

end AskingForHelp

module

public import AskingForHelp.VCOne

/-!
# Counting nodes by entropy

Let `Z` record some labels of a policy. The entropy of `Z` at a random leaf bounds the number of
nodes on a random branch at which some value of `Z` that isn't rare decides the label.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace AskingForHelp

variable {X : Type*} {H : Set (X → Bool)}

namespace Tree

/-- The internal nodes, each with the tree below it. -/
def nodes : Tree H → List (Tree H)
  | leaf _ => []
  | node x k l c => node x k l c :: (List.ofFn fun i ↦ (c i).nodes).flatten

lemma sum_nodes_node (φ : Tree H → ℝ) (x : X) (k : ℕ) (l : Fin (k + 1) → Bool)
    (c : Fin (k + 1) → Tree H) :
    ((node x k l c).nodes.map φ).sum = φ (node x k l c) + ∑ i, ((c i).nodes.map φ).sum := by
  simp [nodes, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, -List.ofFn_succ]

lemma mem_nodes_node {x : X} {k : ℕ} {l : Fin (k + 1) → Bool} {c : Fin (k + 1) → Tree H}
    {t : Tree H} : t ∈ (node x k l c).nodes ↔ t = node x k l c ∨ ∃ i, t ∈ (c i).nodes := by
  simp only [nodes, List.mem_cons, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and]

lemma Balanced.of_mem_nodes [MetricSpace X] {L r : ℝ} {t s : Tree H} (ht : t.Balanced L r)
    (hs : s ∈ t.nodes) : s.Balanced L r := by
  induction t with
  | leaf f => simp [nodes] at hs
  | node x k l c ih =>
    rcases mem_nodes_node.1 hs with rfl | ⟨i, hi⟩
    · exact ht
    · exact ih i (ht.2.2 i) hi

end Tree

variable {ζ : Type*} [Fintype ζ]

/-- The number of leaves below `t` whose policy has the property `p`. -/
def share (p : (X → Bool) → Prop) (t : Tree H) : ℕ :=
  open Classical in t.leafSum fun f ↦ if p f then 1 else 0

lemma share_node (p : (X → Bool) → Prop) (x : X) (k : ℕ) (l : Fin (k + 1) → Bool)
    (c : Fin (k + 1) → Tree H) : share p (Tree.node x k l c) = ∑ i, share p (c i) :=
  Tree.leafSum_node ..

lemma share_mono {p q : (X → Bool) → Prop} {t : Tree H} (h : ∀ u ∈ t.leaves, p u.1 → q u.1) :
    share p t ≤ share q t := by
  classical
  refine List.sum_le_sum fun u hu ↦ ?_
  have := h u hu
  dsimp only
  split_ifs <;> simp_all

lemma share_le (p : (X → Bool) → Prop) (t : Tree H) : share p t ≤ t.leaves.length := by
  classical
  rw [Tree.length_eq_leafSum]
  exact List.sum_le_sum fun u _ ↦ by dsimp only; split_ifs <;> simp

lemma share_eq_zero {p : (X → Bool) → Prop} {t : Tree H} (h : ∀ u ∈ t.leaves, ¬ p u.1) :
    share p t = 0 := by
  classical
  refine List.sum_eq_zero_iff.2 fun n hn ↦ ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn
  exact ite_eq_right (h u hu)

lemma sum_share (Z : (X → Bool) → ζ) (q : ζ → Prop) (t : Tree H) :
    (∑ z, open Classical in if q z then share (fun f ↦ Z f = z) t else 0) =
      share (fun f ↦ q (Z f)) t := by
  classical
  unfold share Tree.leafSum
  induction t.leaves with
  | nil => simp
  | cons u us ih =>
    have h1 : (if q (Z u.1) then 1 else 0) =
        ∑ z, if q z then (if Z u.1 = z then 1 else 0) else 0 := by
      rw [Finset.sum_eq_single (Z u.1) (fun z _ h ↦ by simp [h.symm]) (by simp)]
      simp
    simp only [List.map_cons, List.sum_cons]
    dsimp only at ih ⊢
    rw [← ih, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp

/-- The log sum inequality. -/
lemma sum_mul_log_div_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    ∑ i ∈ s, a i * Real.log (b i / a i) ≤
      (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, b i) / ∑ i ∈ s, a i) := by
  set A := ∑ i ∈ s, a i with hA
  set B := ∑ i ∈ s, b i with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg ha
  have hAB : A ≤ B := Finset.sum_le_sum hab
  rcases hA0.eq_or_lt with h0 | h0
  · have hz : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 h0.symm
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_mul], ← h0, zero_mul]
  have hB0 : 0 < B := h0.trans_le hAB
  have key : ∀ i ∈ s, a i * Real.log (b i / a i) ≤
      a i * Real.log (B / A) + (b i * (A / B) - a i) := by
    intro i hi
    rcases (ha i hi).eq_or_lt with h1 | h1
    · rw [← h1]
      have : 0 ≤ b i * (A / B) := mul_nonneg ((ha i hi).trans (hab i hi)) (by positivity)
      simpa using this
    · have h2 : 0 < b i := h1.trans_le (hab i hi)
      have h3 := Real.log_le_sub_one_of_pos (show 0 < b i / a i / (B / A) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 h1.le
      have h5 : a i * (b i / a i / (B / A) - 1) = b i * (A / B) - a i := by field_simp
      rw [h5] at h4
      linarith
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA,
    ← hB]
  field_simp
  ring

/-- The number of leaves times the entropy of `Z` at a random leaf. -/
def entropy (Z : (X → Bool) → ζ) (t : Tree H) : ℝ :=
  ∑ z, (share (fun f ↦ Z f = z) t : ℝ) * Real.log (t.leaves.length / share (fun f ↦ Z f = z) t)

lemma entropy_nonneg (Z : (X → Bool) → ζ) (t : Tree H) : 0 ≤ entropy Z t := by
  refine Finset.sum_nonneg fun z _ ↦ ?_
  rcases Nat.eq_zero_or_pos (share (fun f ↦ Z f = z) t) with h | h
  · simp [h]
  · refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    rw [one_le_div (by exact_mod_cast h)]
    exact_mod_cast share_le _ t

/-- The entropy is at most the logarithm of the number of values. -/
lemma entropy_le (Z : (X → Bool) → ζ) (V : Finset ζ) (hV : ∀ f ∈ H, Z f ∈ V) (t : Tree H) :
    entropy Z t ≤ t.leaves.length * Real.log V.card := by
  classical
  have hz : ∀ z ∉ V, share (fun f ↦ Z f = z) t = 0 := fun z hz ↦
    share_eq_zero fun u hu h ↦ hz (h ▸ hV u.1 (Tree.mem_of_mem_leaves hu))
  have hN : (0 : ℝ) < t.leaves.length := by exact_mod_cast t.length_pos
  have hsum : ∑ z ∈ V, (share (fun f ↦ Z f = z) t : ℝ) = t.leaves.length := by
    rw [Finset.sum_subset (Finset.subset_univ V) fun z _ h ↦ by rw [hz z h, Nat.cast_zero]]
    have := sum_share Z (fun _ ↦ True) t
    simp only [ite_true] at this
    rw [← Nat.cast_sum, this]
    simp [share, ← Tree.length_eq_leafSum]
  unfold entropy
  rw [← Finset.sum_subset (Finset.subset_univ V) fun z _ h ↦ by
    rw [hz z h, Nat.cast_zero, zero_mul]]
  refine (sum_mul_log_div_le V _ (fun _ ↦ (t.leaves.length : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    fun z _ ↦ by exact_mod_cast share_le _ t).trans (le_of_eq ?_)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_div_assoc, div_self hN.ne', mul_one]

/-- At `t` the values of `Z` in some set are not rare and give the label `b`, and the other label
is not rare either. -/
def Decided (Z : (X → Bool) → ζ) (α : ℝ) : Tree H → Prop
  | .leaf _ => False
  | .node x k l c => ∃ (q : ζ → Prop) (b : Bool),
      (∀ u ∈ (Tree.node x k l c).leaves, q (Z u.1) → u.1 x = b) ∧
      α * (Tree.node x k l c).leaves.length ≤ share (fun f ↦ q (Z f)) (Tree.node x k l c) ∧
      α * (Tree.node x k l c).leaves.length ≤ share (fun f ↦ f x ≠ b) (Tree.node x k l c)

open Classical in
/-- The entropy bounds the number of decided nodes. -/
lemma sum_decided_le [MetricSpace X] {L r : ℝ} (Z : (X → Bool) → ζ) {α : ℝ} (hα : 0 ≤ α)
    (t : Tree H) (ht : t.Balanced L r) :
    α ^ 2 * (t.nodes.map fun v ↦ if Decided Z α v then (v.leaves.length : ℝ) else 0).sum ≤
      entropy Z t := by
  induction t with
  | leaf f => simpa [Tree.nodes] using entropy_nonneg Z _
  | node x k l c ih =>
    set t := Tree.node x k l c with htdef
    set N : ℝ := (t.leaves.length : ℝ) with hN
    have hN0 : 0 < N := Nat.cast_pos.2 t.length_pos
    have hNsum : N = ∑ i, ((c i).leaves.length : ℝ) := by
      rw [hN, Tree.length_node]; push_cast; rfl
    have hn : ∀ z, (share (fun f ↦ Z f = z) t : ℝ) =
        ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) := fun z ↦ by
      rw [share_node]; push_cast; rfl
    rw [Tree.sum_nodes_node, mul_add, Finset.mul_sum]
    have h1 : ∑ i, α ^ 2 * ((c i).nodes.map fun v ↦
        if Decided Z α v then (v.leaves.length : ℝ) else 0).sum ≤ ∑ i, entropy Z (c i) :=
      Finset.sum_le_sum fun i _ ↦ ih i (ht.2.2 i)
    have hcomm : ∑ i, entropy Z (c i) = ∑ z, ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) *
        Real.log ((c i).leaves.length / share (fun f ↦ Z f = z) (c i)) := Finset.sum_comm
    -- one value of `Z`
    have hz : ∀ z, ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) *
        Real.log ((c i).leaves.length / share (fun f ↦ Z f = z) (c i)) ≤
        share (fun f ↦ Z f = z) t * Real.log (N / share (fun f ↦ Z f = z) t) := by
      intro z
      rw [hn, hNsum]
      exact sum_mul_log_div_le _ _ _ (fun _ _ ↦ Nat.cast_nonneg _)
        fun i _ ↦ by exact_mod_cast share_le _ _
    by_cases hd : Decided Z α t
    · rw [ite_eq_left hd]
      obtain ⟨q, b, hq, hq1, hq2⟩ := hd
      -- the leaves with the label `b`
      set Nb : ℝ := ∑ i with l i = b, ((c i).leaves.length : ℝ) with hNb
      have hNb1 : Nb ≤ (1 - α) * N := by
        have h2 : (share (fun f ↦ f x ≠ b) t : ℝ) ≤
            ∑ i with ¬ l i = b, ((c i).leaves.length : ℝ) := by
          rw [share_node, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun i ↦ l i = b),
            Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ l i = b), zero_add]
          · exact Finset.sum_le_sum fun i _ ↦ by exact_mod_cast share_le _ _
          · intro i hi
            rw [share_eq_zero, Nat.cast_zero]
            intro u hu
            rw [not_not, ht.1 i u hu]
            exact (Finset.mem_filter.1 hi).2
        have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ l i = b)
          fun i ↦ ((c i).leaves.length : ℝ)
        rw [← hNsum] at h3
        linarith
      have hgain : ∀ z, q z → ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) *
          Real.log ((c i).leaves.length / share (fun f ↦ Z f = z) (c i)) ≤
          share (fun f ↦ Z f = z) t * Real.log (N / share (fun f ↦ Z f = z) t) -
            α * share (fun f ↦ Z f = z) t := by
        intro z hqz
        have h0 : ∀ i, ¬ l i = b → share (fun f ↦ Z f = z) (c i) = 0 := fun i hi ↦
          share_eq_zero fun u hu h ↦ hi (by
            rw [← ht.1 i u hu]
            exact hq (u.1, u.2 + 1) (Tree.mem_leaves_node.2 ⟨i, u, hu, rfl⟩) (h ▸ hqz))
        have h2 : (share (fun f ↦ Z f = z) t : ℝ) =
            ∑ i with l i = b, (share (fun f ↦ Z f = z) (c i) : ℝ) := by
          rw [hn, Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with hi
            · rfl
            · rw [h0 i hi, Nat.cast_zero]
        have h3 : ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) *
            Real.log ((c i).leaves.length / share (fun f ↦ Z f = z) (c i)) ≤
            share (fun f ↦ Z f = z) t * Real.log (Nb / share (fun f ↦ Z f = z) t) := by
          rw [h2, hNb]
          refine le_trans (le_of_eq ?_) (sum_mul_log_div_le (Finset.univ.filter fun i ↦ l i = b)
            (fun i ↦ (share (fun f ↦ Z f = z) (c i) : ℝ)) (fun i ↦ ((c i).leaves.length : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by exact_mod_cast share_le _ _)
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with hi
            · rfl
            · rw [h0 i hi, Nat.cast_zero, zero_mul]
        refine h3.trans ?_
        rcases Nat.eq_zero_or_pos (share (fun f ↦ Z f = z) t) with h4 | h4
        · simp [h4]
        have h4' : (0 : ℝ) < share (fun f ↦ Z f = z) t := by exact_mod_cast h4
        have h5 : (share (fun f ↦ Z f = z) t : ℝ) ≤ Nb := by
          rw [h2]
          exact Finset.sum_le_sum fun i _ ↦ by exact_mod_cast share_le _ _
        have h6 : 0 < Nb := h4'.trans_le h5
        have h7 : Real.log (Nb / share (fun f ↦ Z f = z) t) ≤
            Real.log (N / share (fun f ↦ Z f = z) t) - α := by
          rw [Real.log_div h6.ne' h4'.ne', Real.log_div hN0.ne' h4'.ne']
          have h8 := Real.log_le_sub_one_of_pos (show 0 < Nb / N by positivity)
          rw [Real.log_div h6.ne' hN0.ne'] at h8
          have h9 : Nb / N ≤ 1 - α := by rwa [div_le_iff₀ hN0]
          linarith
        calc _ ≤ (share (fun f ↦ Z f = z) t : ℝ) *
              (Real.log (N / share (fun f ↦ Z f = z) t) - α) := by gcongr
          _ = _ := by ring
      have h2 : ∑ i, entropy Z (c i) ≤ entropy Z t - α * share (fun f ↦ q (Z f)) t := by
        rw [hcomm, ← sum_share Z q t, Nat.cast_sum, Finset.mul_sum, entropy,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs with hqz
        · exact hgain z hqz
        · simpa using hz z
      have h3 := mul_le_mul_of_nonneg_left hq1 hα
      nlinarith
    · rw [ite_eq_right hd, mul_zero, zero_add]
      exact h1.trans (hcomm.le.trans (Finset.sum_le_sum fun z _ ↦ hz z))

end AskingForHelp

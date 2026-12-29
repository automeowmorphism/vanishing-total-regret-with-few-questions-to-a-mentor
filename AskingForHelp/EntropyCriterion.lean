module

public import AskingForHelp.Entropy
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Classes with few certificates are possible

A certificate at scale `s` is a function of the policy with finitely many values, which determines
the action of the policy at each point where the other action costs at least `s`. If the logarithm
of the number of values grows slowly enough as `s` tends to zero, then the class is possible.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X : Type*} {H : Set (X → Bool)}

/-- `Z` determines the action of a policy at each point where the other one costs at least `s`. -/
def Certifies [MetricSpace X] {β : Type*} (H : Set (X → Bool)) (L s : ℝ) (Z : (X → Bool) → β) :
    Prop :=
  ∀ f ∈ H, ∀ f' ∈ H, Z f = Z f' → ∀ x, s ≤ cost L f x (!f x) → f' x = f x

namespace Tree

lemma leafSum_le (g g' : (X → Bool) → ℕ) (t : Tree H) (h : ∀ u ∈ t.leaves, g u.1 ≤ g' u.1) :
    t.leafSum g ≤ t.leafSum g' := List.sum_le_sum h

lemma sum_leafSum {β : Type*} (S : Finset β) (g : β → (X → Bool) → ℕ) (t : Tree H) :
    ∑ z ∈ S, t.leafSum (g z) = t.leafSum fun f ↦ ∑ z ∈ S, g z f := by
  unfold leafSum
  induction t.leaves with
  | nil => simp
  | cons u us ih => simp [Finset.sum_add_distrib, ih]

end Tree

variable [MetricSpace X] {L r s : ℝ}

open Classical in
/-- The number of leaves whose policy does `b` at `x`, where the other action costs at least `s`. -/
def robust (L s : ℝ) (t : Tree H) (x : X) (b : Bool) : ℕ :=
  t.leafSum fun f ↦ if f x = b ∧ s ≤ cost L f x (!b) then 1 else 0

/-- The label at a node uses up entropy if it is the rarer one and is certified. -/
lemma entropy_node {β : Type*} [Fintype β] {Z : (X → Bool) → β} (hZ : Certifies H L s Z)
    {x : X} {k : ℕ} {l : Fin (k + 1) → Bool} {c : Fin (k + 1) → Tree H}
    (hlab : ∀ i, ∀ u ∈ (c i).leaves, u.1 x = l i) (b : Bool)
    (hb : 2 * ∑ i, (if l i = b then ((c i).leaves.length : ℝ) else 0) ≤
      (Tree.node x k l c).leaves.length) :
    ∑ i, entropy Z (c i) + Real.log 2 * robust L s (Tree.node x k l c) x b ≤
      entropy Z (Tree.node x k l c) := by
  classical
  set t := Tree.node x k l c with ht
  have hshare : ∀ z, (share (fun f ↦ Z f = z) t : ℝ) =
      ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) := fun z ↦ by
    unfold share
    rw [ht, Tree.leafSum_node]
    push_cast; rfl
  have hlen : (t.leaves.length : ℝ) = ∑ i, ((c i).leaves.length : ℝ) := by
    rw [ht, Tree.length_node]; push_cast; rfl
  have hN : (0 : ℝ) < t.leaves.length := by exact_mod_cast t.length_pos
  -- the certified leaves with the value `z`
  let e (z : β) : ℕ := t.leafSum fun f ↦
    if Z f = z then (if f x = b ∧ s ≤ cost L f x (!b) then 1 else 0) else 0
  have he : (robust L s t x b : ℝ) = ∑ z, (e z : ℝ) := by
    rw [← Nat.cast_sum]
    simp only [e, Tree.sum_leafSum]
    simp [robust]
  have hes : ∀ z, e z ≤ share (fun f ↦ Z f = z) t := fun z ↦
    Tree.leafSum_le _ _ _ fun u _ ↦ by split_ifs <;> simp
  unfold entropy
  rw [Finset.sum_comm, he, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : e z = 0
  · rw [hz, Nat.cast_zero, mul_zero, add_zero, hshare, hlen]
    exact sum_mul_log_div_le _ _ _ (fun _ _ ↦ Nat.cast_nonneg _)
      fun i _ ↦ by exact_mod_cast share_le _ _
  -- some certified policy has the value `z`, so all of them do `b`
  obtain ⟨u, hu, hu1⟩ : ∃ u ∈ t.leaves, Z u.1 = z ∧ u.1 x = b ∧ s ≤ cost L u.1 x (!b) := by
    by_contra! hno
    refine hz (List.sum_eq_zero_iff.2 fun n hn ↦ ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn
    dsimp only
    split_ifs with h1 h2
    · exact absurd h2.2 (not_le.2 (hno u hu h1 h2.1))
    · rfl
    · rfl
  obtain ⟨hz1, hub, hus⟩ := hu1
  have hzero : ∀ i, l i ≠ b → share (fun f ↦ Z f = z) (c i) = 0 := by
    intro i hi
    refine List.sum_eq_zero_iff.2 fun n hn ↦ ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hn
    dsimp only
    rw [ite_eq_right]
    intro hvz
    apply hi
    rw [← hlab i v hv, ← hub]
    refine hZ u.1 (Tree.mem_of_mem_leaves hu) v.1 (Tree.mem_of_mem_leaves hv)
      (hz1.trans hvz.symm) x ?_
    rwa [hub]
  have h1 := sum_mul_log_div_le Finset.univ (fun i ↦ (share (fun f ↦ Z f = z) (c i) : ℝ))
    (fun i ↦ if l i = b then ((c i).leaves.length : ℝ) else 0) (fun _ _ ↦ Nat.cast_nonneg _)
    fun i _ ↦ by
      by_cases hi : l i = b
      · rw [ite_eq_left hi]
        exact_mod_cast share_le _ _
      · rw [ite_eq_right hi, hzero i hi, Nat.cast_zero]
  have h2 : ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) *
        Real.log ((c i).leaves.length / share (fun f ↦ Z f = z) (c i)) =
      ∑ i, (share (fun f ↦ Z f = z) (c i) : ℝ) *
        Real.log ((if l i = b then ((c i).leaves.length : ℝ) else 0) /
          share (fun f ↦ Z f = z) (c i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : l i = b
    · rw [ite_eq_left hi]
    · rw [hzero i hi]; simp
  rw [← hshare] at h1
  rw [h2]
  refine (add_le_add_left h1 _).trans ?_
  set Nb := ∑ i, if l i = b then ((c i).leaves.length : ℝ) else 0
  have hpos : (0 : ℝ) < share (fun f ↦ Z f = z) t := by
    exact_mod_cast (Nat.pos_of_ne_zero hz).trans_le (hes z)
  have hNb : (0 : ℝ) < Nb := by
    have h3 : (share (fun f ↦ Z f = z) t : ℝ) ≤ Nb := by
      rw [hshare]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : l i = b
      · rw [ite_eq_left hi]
        exact_mod_cast share_le _ _
      · rw [ite_eq_right hi, hzero i hi, Nat.cast_zero]
    linarith
  have h4 : Real.log (Nb / share (fun f ↦ Z f = z) t) + Real.log 2 ≤
      Real.log (t.leaves.length / share (fun f ↦ Z f = z) t) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  have h5 : Real.log 2 * (e z : ℝ) ≤ share (fun f ↦ Z f = z) t * Real.log 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hes z) (Real.log_nonneg (by norm_num))
  have h6 := mul_le_mul_of_nonneg_left h4 hpos.le
  linarith

/-- A number between `r` and `1 / 8 ^ J` is at most 8 times some `1 / 8 ^ j` below it. -/
lemma exists_scale {J J' : ℕ} {y : ℝ} (h1 : (1 / 8 : ℝ) ^ J' ≤ y) (h2 : y < (1 / 8 : ℝ) ^ J) :
    ∃ j ∈ Finset.Ioc J J', (1 / 8 : ℝ) ^ j ≤ y ∧ y ≤ 8 * (1 / 8 : ℝ) ^ j := by
  classical
  have hex : ∃ j, (1 / 8 : ℝ) ^ j ≤ y := ⟨J', h1⟩
  set j := Nat.find hex with hj
  have h3 : (1 / 8 : ℝ) ^ j ≤ y := Nat.find_spec hex
  have h4 : J < j := by
    by_contra! h
    exact absurd (h3.trans_lt h2) (not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) h))
  refine ⟨j, Finset.mem_Ioc.2 ⟨h4, Nat.find_min' hex h1⟩, h3, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h5 := Nat.find_min hex (m := m) (by omega)
  rw [hm, pow_succ]
  linarith

/-- The bound on the depth of balanced trees. In `W` are the coarse cells with a point where all
policies below `t` have the same known label. -/
lemma depthSum_le_of_certifies {κ : Type*} [Fintype κ] (hL : 0 ≤ L) (hr : 0 < r) {J J' : ℕ}
    (hJ : (1 / 8 : ℝ) ^ J' ≤ r) {coarse : X → κ} (hc : Fine L ((1 / 8 : ℝ) ^ J) coarse)
    {β : ℕ → Type*} [∀ j, Fintype (β j)] (Z : (j : ℕ) → (X → Bool) → β j)
    (hZ : ∀ j, Certifies H L ((1 / 8 : ℝ) ^ j) (Z j)) (t : Tree H) (ht : t.Balanced L r)
    (W : Finset (κ × Bool))
    (hW : ∀ p ∈ W, ∃ y, coarse y = p.1 ∧ ∀ u ∈ t.leaves, u.1 y = p.2) :
    (t.depthSum : ℝ) ≤ t.leaves.length * (2 * (2 * Fintype.card κ - W.card)) +
      ∑ j ∈ Finset.Ioc J J', 8 * (1 / 8 : ℝ) ^ j / (r * Real.log 2) * entropy (Z j) t := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : ∀ j : ℕ, 0 ≤ 8 * (1 / 8 : ℝ) ^ j / (r * Real.log 2) := fun j ↦ by positivity
  induction t generalizing W with
  | leaf f =>
    have h1 : W.card ≤ Fintype.card κ * 2 := by simpa using W.card_le_univ
    have h1' : (W.card : ℝ) ≤ Fintype.card κ * 2 := by exact_mod_cast h1
    rw [Tree.depthSum_leaf, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (entropy_nonneg _ _))
  | node x k l c ih =>
    set t := Tree.node x k l c
    have hlab : ∀ i, ∀ u ∈ (c i).leaves, u.1 x = l i := ht.1
    have hNsum : (t.leaves.length : ℝ) = ∑ i, ((c i).leaves.length : ℝ) := by
      rw [Tree.length_node]; push_cast; rfl
    have hds : (t.depthSum : ℝ) = t.leaves.length + ∑ i, ((c i).depthSum : ℝ) := by
      rw [Tree.depthSum_node']; push_cast; rfl
    let Nb (b : Bool) : ℝ := ∑ i, if l i = b then ((c i).leaves.length : ℝ) else 0
    have hNb : Nb false + Nb true = t.leaves.length := by
      simp only [Nb]
      rw [hNsum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by cases l i <;> simp
    -- the rarer label
    obtain ⟨b, hb⟩ : ∃ b, 2 * Nb b ≤ t.leaves.length := by
      rcases le_total (Nb false) (Nb true) with h | h
      · exact ⟨false, by linarith⟩
      · exact ⟨true, by linarith⟩
    have hb' : (t.leaves.length : ℝ) ≤ 2 * Nb (!b) := by cases b <;> simp at hb ⊢ <;> linarith
    have hWc : ∀ i, ∀ p ∈ W, ∃ y, coarse y = p.1 ∧ ∀ u ∈ (c i).leaves, u.1 y = p.2 := by
      intro i p hp
      obtain ⟨y, hy, h⟩ := hW p hp
      exact ⟨y, hy, fun u hu ↦ h (u.1, u.2 + 1) (Tree.mem_leaves_node.2 ⟨i, u, hu, rfl⟩)⟩
    set M : ℝ := 2 * (2 * Fintype.card κ - W.card) with hM
    let w (j : ℕ) : ℝ := 8 * (1 / 8 : ℝ) ^ j / (r * Real.log 2)
    have hent : ∀ j, ∑ i, entropy (Z j) (c i) +
        Real.log 2 * robust L ((1 / 8 : ℝ) ^ j) t x b ≤ entropy (Z j) t := fun j ↦
      entropy_node (hZ j) hlab b hb
    have hswap : ∑ i, ∑ j ∈ Finset.Ioc J J', w j * entropy (Z j) (c i) =
        ∑ j ∈ Finset.Ioc J J', w j * ∑ i, entropy (Z j) (c i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    by_cases hhigh : ∃ i, ∃ u ∈ (c i).leaves, u.1 x = b ∧ (1 / 8 : ℝ) ^ J ≤ cost L u.1 x (!b)
    · obtain ⟨i₀, u₀, hu₀, -, hs⟩ := hhigh
      have hnew : (coarse x, !b) ∉ W := by
        intro hmem
        obtain ⟨y, hy, h⟩ := hW _ hmem
        exact hc.ne_of_le_cost hL hs hy.symm
          (h (u₀.1, u₀.2 + 1) (Tree.mem_leaves_node.2 ⟨i₀, u₀, hu₀, rfl⟩))
      have hstep : ∀ i, ((c i).depthSum : ℝ) ≤ (c i).leaves.length * M -
          2 * (if l i = !b then ((c i).leaves.length : ℝ) else 0) +
          ∑ j ∈ Finset.Ioc J J', w j * entropy (Z j) (c i) := by
        intro i
        by_cases hi : l i = !b
        · refine (ih i (ht.2.2 i) (insert (coarse x, !b) W) fun p hp ↦ ?_).trans ?_
          · rcases Finset.mem_insert.1 hp with rfl | hp
            · exact ⟨x, rfl, fun u hu ↦ (hlab i u hu).trans hi⟩
            · exact hWc i p hp
          · rw [Finset.card_insert_of_notMem hnew, ite_eq_left hi]
            push_cast
            refine le_of_eq ?_
            rw [hM]
            simp only [w]
            ring
        · rw [ite_eq_right hi, mul_zero, sub_zero]
          exact ih i (ht.2.2 i) W (hWc i)
      have h1 : ∑ i, ((c i).depthSum : ℝ) ≤ t.leaves.length * M - 2 * Nb (!b) +
          ∑ j ∈ Finset.Ioc J J', w j * ∑ i, entropy (Z j) (c i) := by
        rw [← hswap, hNsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ hstep i
      have h2 : ∑ j ∈ Finset.Ioc J J', w j * ∑ i, entropy (Z j) (c i) ≤
          ∑ j ∈ Finset.Ioc J J', w j * entropy (Z j) t := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw j)
        have h3 : (0 : ℝ) ≤ Real.log 2 * robust L ((1 / 8 : ℝ) ^ j) t x b := by positivity
        linarith [hent j]
      rw [hds]
      linarith
    · push Not at hhigh
      -- the costs of the rarer label pay for the node
      have hpay : (t.leaves.length : ℝ) ≤ ∑ j ∈ Finset.Ioc J J',
          8 * (1 / 8 : ℝ) ^ j / r * robust L ((1 / 8 : ℝ) ^ j) t x b := by
        have h1 : (t.leaves.length : ℝ) ≤
            (t.leaves.map fun u ↦ (⌊cost L u.1 x (!b) / r⌋₊ : ℝ)).sum := by
          have := ht.2.1 (!b)
          have h2 : (t.leaves.length : ℝ) ≤
            ((t.leaves.map fun u ↦ ⌊cost L u.1 x (!b) / r⌋₊).sum : ℕ) := by exact_mod_cast this
          rwa [Nat.cast_list_sum, List.map_map] at h2
        refine h1.trans ?_
        have h3 : ∑ j ∈ Finset.Ioc J J', 8 * (1 / 8 : ℝ) ^ j / r *
            (robust L ((1 / 8 : ℝ) ^ j) t x b : ℝ) =
            (t.leaves.map fun u ↦ ∑ j ∈ Finset.Ioc J J', 8 * (1 / 8 : ℝ) ^ j / r *
              if u.1 x = b ∧ (1 / 8 : ℝ) ^ j ≤ cost L u.1 x (!b) then 1 else 0).sum := by
          unfold robust Tree.leafSum
          induction t.leaves with
          | nil => simp
          | cons u us ih =>
            rw [List.map_cons, List.sum_cons, ← ih, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [List.map_cons, List.sum_cons]
            push_cast
            ring
        rw [h3]
        refine List.sum_le_sum fun u hu ↦ ?_
        have hterm : ∀ j ∈ Finset.Ioc J J', 0 ≤ 8 * (1 / 8 : ℝ) ^ j / r *
            if u.1 x = b ∧ (1 / 8 : ℝ) ^ j ≤ cost L u.1 x (!b) then (1 : ℝ) else 0 := by
          intro j _
          split_ifs <;> positivity
        have hsum0 := Finset.sum_nonneg hterm
        by_cases hcr : cost L u.1 x (!b) < r
        · rw [Nat.floor_eq_zero.2 ((div_lt_one hr).2 hcr), Nat.cast_zero]
          exact hsum0
        push Not at hcr
        have hub : u.1 x = b := by
          by_contra hne
          have h4 : u.1 x = !b := by revert hne; cases u.1 x <;> cases b <;> simp
          rw [← h4, cost_self] at hcr
          linarith
        obtain ⟨i, v, hv, rfl⟩ := Tree.mem_leaves_node.1 hu
        obtain ⟨j, hj, h5, h6⟩ := exists_scale (hJ.trans hcr) (hhigh i v hv hub)
        refine (Nat.floor_le (div_nonneg (cost_nonneg ..) hr.le)).trans ?_
        refine le_trans ?_ (Finset.single_le_sum hterm hj)
        rw [ite_eq_left ⟨hub, h5⟩, mul_one]
        gcongr
      have h1 : ∑ i, ((c i).depthSum : ℝ) ≤ t.leaves.length * M +
          ∑ j ∈ Finset.Ioc J J', w j * ∑ i, entropy (Z j) (c i) := by
        rw [← hswap, hNsum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦ ih i (ht.2.2 i) W (hWc i)
      have h2 : ∑ j ∈ Finset.Ioc J J', w j * ∑ i, entropy (Z j) (c i) +
          ∑ j ∈ Finset.Ioc J J', 8 * (1 / 8 : ℝ) ^ j / r * robust L ((1 / 8 : ℝ) ^ j) t x b ≤
          ∑ j ∈ Finset.Ioc J J', w j * entropy (Z j) t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h3 := mul_le_mul_of_nonneg_left (hent j) (hw j)
        have h4 : w j * (Real.log 2 * robust L ((1 / 8 : ℝ) ^ j) t x b) =
            8 * (1 / 8 : ℝ) ^ j / r * robust L ((1 / 8 : ℝ) ^ j) t x b := by
          simp only [w]
          field_simp
        rw [mul_add] at h3
        change w j * _ + w j * _ ≤ w j * _ at h3
        linarith
      rw [hds]
      linarith

/-- A family that shatters no set with more than `d` elements is small. -/
lemma card_le_of_shatters_le {α : Type*} [Fintype α] [DecidableEq α] (𝒜 : Finset (Finset α))
    (d : ℕ) (h : ∀ T, 𝒜.Shatters T → T.card ≤ d) : 𝒜.card ≤ (Fintype.card α + 1) ^ d := by
  have hd : 𝒜.vcDim ≤ d := Finset.sup_le fun T hT ↦ h T (Finset.mem_shatterer.1 hT)
  calc 𝒜.card ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Finset.Iic 𝒜.vcDim, (Fintype.card α).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic d, (Fintype.card α).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hd)
    _ ≤ ∑ k ∈ Finset.range (d + 1), Fintype.card α ^ k * 1 ^ (d - k) * d.choose k := by
        rw [Nat.range_succ_eq_Iic]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [one_pow, mul_one]
        exact (Nat.choose_le_pow _ _).trans
          (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Finset.mem_Iic.1 hk)))
    _ = (Fintype.card α + 1) ^ d := (add_pow _ _ _).symm

/-- If at each scale `8⁻ʲ` there are finitely many certificates, with logarithm at most `b j`, and
the sum of `8⁻ʲ * b j` converges, then the class is possible. -/
theorem possible_of_certifies (H : Set (X → Bool)) (hL : 0 < L)
    (hcell : ∀ s : ℝ, 0 < s → ∃ (M : ℕ) (cell : X → Fin M), Fine L s cell)
    {β : ℕ → Type*} [∀ j, Fintype (β j)] (Z : (j : ℕ) → (X → Bool) → β j)
    (hZ : ∀ j, Certifies H L ((1 / 8 : ℝ) ^ j) (Z j)) (b : ℕ → ℝ)
    (hb : ∀ j, Real.log (Fintype.card (β j)) ≤ b j)
    (hsum : Summable fun j ↦ (1 / 8 : ℝ) ^ j * b j) (R : Regret) : Possible H L R := by
  rw [possible_iff H L hL R, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
  obtain ⟨F, hF⟩ := (summable_iff_vanishing_norm.1 hsum) (δ / 24) (by positivity)
  set J := F.sup id with hJ
  obtain ⟨M, coarse, hc⟩ := hcell ((1 / 8 : ℝ) ^ J) (by positivity)
  have hlog : 2 / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hr0 : (0 : ℝ) < δ / (8 * M + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds hr0)] with r hr hr1
  replace hr : 0 < r := hr
  refine le_trans ?_ hδε
  obtain ⟨J', hJ'⟩ := exists_pow_lt_of_lt_one hr (show (1 / 8 : ℝ) < 1 by norm_num)
  set A := ∑ j ∈ Finset.Ioc J J', (1 / 8 : ℝ) ^ j * b j with hA
  have hA1 : A ≤ δ / 24 := by
    refine (le_abs_self _).trans (hF _ (Finset.disjoint_left.2 fun j hj hj' ↦ ?_)).le
    have h1 : j ≤ J := Finset.le_sup (f := id) hj'
    exact absurd (Finset.mem_Ioc.1 hj).1 (by omega)
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ (Real.log_natCast_nonneg _).trans (hb j)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hb0 j)
  have hD : D H L r ≤ ENNReal.ofReal (4 * M + 12 * A / r) := by
    refine D_le_of_depthSum_le (by positivity) fun t ht ↦ ?_
    refine (depthSum_le_of_certifies hL.le hr hJ'.le hc Z hZ t ht ∅ (by simp)).trans ?_
    have hN : (0 : ℝ) ≤ t.leaves.length := Nat.cast_nonneg _
    have h1 : ∑ j ∈ Finset.Ioc J J', 8 * (1 / 8 : ℝ) ^ j / (r * Real.log 2) * entropy (Z j) t ≤
        ∑ j ∈ Finset.Ioc J J', 12 / r * t.leaves.length * ((1 / 8 : ℝ) ^ j * b j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h2 := (entropy_le (Z j) Finset.univ (fun _ _ ↦ Finset.mem_univ _) t).trans
        (mul_le_mul_of_nonneg_left (hb j) hN)
      have h3 : 8 * (1 / 8 : ℝ) ^ j / (r * Real.log 2) ≤ 12 / r * (1 / 8 : ℝ) ^ j := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hr]
        have h4 : 0 < (1 / 8 : ℝ) ^ j * r := by positivity
        nlinarith
      calc _ ≤ 12 / r * (1 / 8 : ℝ) ^ j * (t.leaves.length * b j) :=
            mul_le_mul h3 h2 (entropy_nonneg _ _) (by positivity)
        _ = _ := by ring
    rw [← Finset.mul_sum, ← hA] at h1
    simp only [Finset.card_empty, Fintype.card_fin, Nat.cast_zero, sub_zero]
    calc _ ≤ t.leaves.length * (2 * (2 * (M : ℝ))) + 12 / r * t.leaves.length * A := by gcongr
      _ = _ := by ring
  calc ENNReal.ofReal r * D H L r ≤ ENNReal.ofReal r * ENNReal.ofReal (4 * M + 12 * A / r) := by
        gcongr
    _ = ENNReal.ofReal (r * (4 * M + 12 * A / r)) := (ENNReal.ofReal_mul hr.le).symm
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : r * (4 * M + 12 * A / r) = r * (4 * M) + 12 * A := by field_simp
        have h2 : r * (8 * M + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 hr1
        rw [h1]
        nlinarith

end AskingForHelp

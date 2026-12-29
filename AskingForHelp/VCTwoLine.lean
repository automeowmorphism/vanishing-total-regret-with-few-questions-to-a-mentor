module

public import AskingForHelp.Entropy

/-!
# VC dimension at most 2 is enough on the line

Nodes with a policy of very high cost are few, because their points are far apart. At the other
nodes neither label is rare. If there are many of them, three of them lie in the same small cell
and, by the count of the entropy, all eight patterns occur on their points.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {X : Type*} {H : Set (X → Bool)}

/-- A class of VC dimension at most 2 doesn't have all eight patterns on three points. -/
lemma not_shatter_three (h : vcDim H ≤ 2) {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ ∀ a b c, ∃ f ∈ H, f x = a ∧ f y = b ∧ f z = c := by
  classical
  intro hall
  have h1 := le_vcDim (H := H) {x, y, z} fun u _ ↦ by
    obtain ⟨f, hf, h1, h2, h3⟩ := hall (decide (x ∈ u)) (decide (y ∈ u)) (decide (z ∈ u))
    exact ⟨f, hf, by simp [h1, h2, h3]⟩
  rw [Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at h1
  exact absurd (h1.trans h) (by decide)

/-- If the policies with the same label `b` at `p` and `q` all do `b` at `x`, then `x` is between
`p` and `q`. -/
def Between (H : Set (X → Bool)) (x p q : X) : Prop :=
  ∃ b, ∀ f ∈ H, f p = b → f q = b → f x = b

/-- Of three points at which both constant patterns occur, one is between the others. -/
lemma between_of_vcDim_le_two (h : vcDim H ≤ 2) {x y z : X}
    (hconst : ∀ b, ∃ f ∈ H, f x = b ∧ f y = b ∧ f z = b) :
    Between H x y z ∨ Between H y x z ∨ Between H z x y := by
  by_contra! hne
  obtain ⟨h1, h2, h3⟩ := hne
  simp only [Between, not_exists, not_forall] at h1 h2 h3
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨f, _, h4, h5, h6⟩ := h1 true
    exact h6 h4
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨f, _, h4, h5, h6⟩ := h1 true
    exact h6 h5
  have hyz : y ≠ z := by
    rintro rfl
    obtain ⟨f, _, h4, h5, h6⟩ := h2 true
    exact h6 h5
  refine not_shatter_three h hxy hxz hyz fun a b c ↦ ?_
  have hne : ∀ {u v : Bool}, ¬ u = !v → u = v := by decide
  by_cases hab : a = b
  · by_cases hbc : b = c
    · subst hab hbc
      exact hconst a
    · subst hab
      obtain ⟨f, hf, h4, h5, h6⟩ := h3 a
      exact ⟨f, hf, h4, h5, by revert h6 hbc; cases f z <;> cases a <;> cases c <;> simp⟩
  · by_cases hac : a = c
    · subst hac
      obtain ⟨f, hf, h4, h5, h6⟩ := h2 a
      exact ⟨f, hf, h4, by revert h6 hab; cases f y <;> cases a <;> cases b <;> simp, h5⟩
    · obtain ⟨f, hf, h4, h5, h6⟩ := h1 b
      refine ⟨f, hf, by revert h6 hab; cases f x <;> cases a <;> cases b <;> simp, h4, ?_⟩
      rw [h5]; revert hab hac; cases a <;> cases b <;> cases c <;> simp

/-- If in each triple one element is related to the other two, then some pair is related to a third
of all elements, by weight. -/
lemma exists_probes {ι : Type*} [Nonempty ι] (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (B : ι → ι → ι → Prop)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, B i j k ∨ B j i k ∨ B k i j) :
    ∃ p q, (I.Nonempty → p ∈ I ∧ q ∈ I) ∧
      ∑ i ∈ I, w i ≤ 3 * ∑ i ∈ I, open Classical in if B i p q then w i else 0 := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨Classical.arbitrary ι, Classical.arbitrary ι, by simp, by simp⟩
  by_contra! hne
  set W := ∑ i ∈ I, w i with hWdef
  have hlt : ∀ p ∈ I, ∀ q ∈ I, 3 * ∑ i ∈ I, (if B i p q then w i else 0) < W :=
    fun p hp q hq ↦ hne p q fun _ ↦ ⟨hp, hq⟩
  obtain ⟨i₀, hi₀⟩ := hI
  have hW : 0 < W := by
    refine lt_of_le_of_lt ?_ (hlt i₀ hi₀ i₀ hi₀)
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi ↦ by
      split_ifs
      · exact hw i hi
      · exact le_rfl)
  let F (i p q : ι) : ℝ := w i * w p * w q * if B i p q then 1 else 0
  set S := ∑ i ∈ I, ∑ p ∈ I, ∑ q ∈ I, F i p q with hS
  have h1 : 3 * S < W * W * W := by
    have h2 : 3 * S = ∑ p ∈ I, ∑ q ∈ I, w p * w q *
        (3 * ∑ i ∈ I, if B i p q then w i else 0) := by
      rw [hS, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [F]
      split_ifs <;> ring
    have h3 : W * W * W = ∑ p ∈ I, ∑ q ∈ I, w p * w q * W := by
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_mul_sum]
    rw [h2, h3]
    obtain ⟨p, hp, hp0⟩ : ∃ p ∈ I, 0 < w p := by
      by_contra! hall
      exact absurd (Finset.sum_nonpos hall) (not_le.2 hW)
    have hle : ∀ p ∈ I, ∀ q ∈ I, w p * w q * (3 * ∑ i ∈ I, if B i p q then w i else 0) ≤
        w p * w q * W := fun p hp q hq ↦
      mul_le_mul_of_nonneg_left (hlt p hp q hq).le (mul_nonneg (hw p hp) (hw q hq))
    refine Finset.sum_lt_sum (fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hle p hp q hq) ⟨p, hp, ?_⟩
    exact Finset.sum_lt_sum (fun q hq ↦ hle p hp q hq)
      ⟨p, hp, mul_lt_mul_of_pos_left (hlt p hp p hp) (mul_pos hp0 hp0)⟩
  have h2 : W * W * W ≤ 3 * S := by
    have h3 : W * W * W = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, w i * w j * w k := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.sum_mul_sum]
    have h4 : ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, F j i k = S := by rw [hS, Finset.sum_comm]
    have h5 : ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, F k i j = S := by
      rw [hS]
      calc _ = ∑ i ∈ I, ∑ k ∈ I, ∑ j ∈ I, F k i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    have h6 : 3 * S = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, (F i j k + F j i k + F k i j) := by
      simp_rw [Finset.sum_add_distrib]
      rw [h4, h5]
      ring
    rw [h3, h6]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
    have h7 : 0 ≤ w i * w j * w k := mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hw k hk)
    have e1 : w j * w i * w k = w i * w j * w k := by ring
    have e2 : w k * w i * w j = w i * w j * w k := by ring
    simp only [F, e1, e2, mul_ite, mul_one, mul_zero]
    rcases h i hi j hj k hk with hB | hB | hB <;> rw [ite_eq_left hB] <;> split_ifs <;> linarith
  linarith

/-- The number of label vectors of a class of VC dimension at most 2 on `2 m` probes. -/
lemma card_patterns_le {κ : Type*} [Fintype κ] (h : vcDim H ≤ 2) (P : κ → X × X) :
    ∃ V : Finset (κ → Bool × Bool), (∀ f ∈ H, (fun m ↦ (f (P m).1, f (P m).2)) ∈ V) ∧
      V.card ≤ (2 * Fintype.card κ + 1) ^ 2 := by
  classical
  let Z (f : X → Bool) : κ → Bool × Bool := fun m ↦ (f (P m).1, f (P m).2)
  let V : Finset (κ → Bool × Bool) := Finset.univ.filter fun z ↦ ∃ f ∈ H, Z f = z
  refine ⟨V, fun f hf ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, f, hf, rfl⟩, ?_⟩
  let pt (a : κ × Bool) : X := if a.2 then (P a.1).1 else (P a.1).2
  let φ (z : κ → Bool × Bool) : Finset (κ × Bool) :=
    Finset.univ.filter fun a ↦ (if a.2 then (z a.1).1 else (z a.1).2) = true
  have hφ : Function.Injective φ := by
    intro z z' hzz
    funext m
    have h1 := Finset.ext_iff.1 hzz (m, true)
    have h2 := Finset.ext_iff.1 hzz (m, false)
    simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and, ite_true, Bool.false_eq_true,
      ite_false] at h1 h2
    exact Prod.ext (Bool.eq_iff_iff.2 h1) (Bool.eq_iff_iff.2 h2)
  have hmem : ∀ f a, a ∈ φ (Z f) ↔ f (pt a) = true := by
    rintro f ⟨m, _ | _⟩ <;> simp [φ, Z, pt]
  rw [← Finset.card_image_of_injective V hφ]
  set 𝒜 := V.image φ with h𝒜
  have hshat : ∀ s, 𝒜.Shatters s → s.card ≤ 2 := by
    intro s hs
    have hinj : Set.InjOn pt s := by
      intro a ha b hb hab
      by_contra hne
      obtain ⟨u, hu, h1⟩ := hs (t := {a}) (by simpa using ha)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨f, -, rfl⟩ := (Finset.mem_filter.1 hz).2
      have h2 : a ∈ s ∩ φ (Z f) := by rw [h1]; simp
      have h3 : b ∈ s ∩ φ (Z f) := Finset.mem_inter.2
        ⟨hb, (hmem f b).2 (hab ▸ (hmem f a).1 (Finset.mem_inter.1 h2).2)⟩
      rw [h1, Finset.mem_singleton] at h3
      exact hne h3.symm
    have h1 := le_vcDim (H := H) (s.image pt) fun u hu ↦ by
      obtain ⟨v, hv, h1⟩ := hs (t := s.filter fun a ↦ pt a ∈ u) (Finset.filter_subset _ _)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨f, hf, rfl⟩ := (Finset.mem_filter.1 hz).2
      refine ⟨f, hf, fun x hx ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have h2 := Finset.ext_iff.1 h1 a
      simp only [Finset.mem_inter, ha, true_and, Finset.mem_filter, hmem] at h2
      exact h2
    rw [Finset.card_image_of_injOn hinj] at h1
    exact_mod_cast h1.trans h
  have hdim : 𝒜.vcDim ≤ 2 := Finset.sup_le fun s hs ↦ hshat s (Finset.mem_shatterer.1 hs)
  refine (𝒜.card_le_card_shatterer.trans Finset.card_shatterer_le_sum_vcDim).trans ?_
  refine (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hdim)).trans ?_
  have hcard : Fintype.card (κ × Bool) = 2 * Fintype.card κ := by simp [mul_comm]
  rw [hcard, show Finset.Iic 2 = {0, 1, 2} from rfl]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true,
    Nat.choose_zero_right, Nat.choose_one_right]
  have := Nat.choose_le_pow_div (α := ℚ) 2 (2 * Fintype.card κ)
  have h3 : (2 * Fintype.card κ).choose 2 ≤ (2 * Fintype.card κ) ^ 2 := Nat.choose_le_pow _ _
  nlinarith

variable [MetricSpace X] {L r s s' : ℝ}

/-- An internal node at which all costs are less than `s'`. -/
def Low (L s' : ℝ) : Tree H → Prop
  | .leaf _ => False
  | .node x k l c => ∀ u ∈ (Tree.node x k l c).leaves, ∀ a, cost L u.1 x a < s'

open Classical in
/-- The nodes with high costs are few. In `W` and `W'` are the cells with a point where all policies
below `t` have the same label, in `W'` together with the label. -/
lemma depthSum_le_low {κ κ' : Type*} [Fintype κ] [Fintype κ'] (hL : 0 ≤ L) (hr : 0 < r)
    (hrs : r ≤ s) (hss : s ≤ s') {cell : X → κ} {cell' : X → κ'} (hc : Fine L s cell)
    (hc' : Fine L s' cell') (t : Tree H) (ht : t.Balanced L r)
    (W : Finset κ) (hW : ∀ m ∈ W, ∃ y b, cell y = m ∧ ∀ u ∈ t.leaves, u.1 y = b)
    (W' : Finset (κ' × Bool)) (hW' : ∀ p ∈ W', ∃ y, cell' y = p.1 ∧ ∀ u ∈ t.leaves, u.1 y = p.2) :
    (t.depthSum : ℝ) ≤ t.leaves.length * ((Fintype.card κ - W.card) +
      s / r * (2 * Fintype.card κ' - W'.card)) +
      (t.nodes.map fun v ↦ if Low L s' v then (v.leaves.length : ℝ) else 0).sum := by
  have hsr : 1 ≤ s / r := (one_le_div hr).2 hrs
  induction t generalizing W W' with
  | leaf f =>
    have h1 : (W.card : ℝ) ≤ Fintype.card κ := by exact_mod_cast W.card_le_univ
    have h2 : (W'.card : ℝ) ≤ Fintype.card κ' * 2 := by
      have := W'.card_le_univ
      rw [Fintype.card_prod, Fintype.card_bool] at this
      exact_mod_cast this
    rw [Tree.depthSum_leaf]
    simp only [Tree.nodes, List.map_nil, List.sum_nil, add_zero, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith)
      (mul_nonneg (by linarith) (by linarith)))
  | node x k l c ih =>
    set t := Tree.node x k l c
    have hup : ∀ {i} {u : (X → Bool) × ℕ}, u ∈ (c i).leaves → (u.1, u.2 + 1) ∈ t.leaves :=
      fun {i u} hu ↦ Tree.mem_leaves_node.2 ⟨i, u, hu, rfl⟩
    have hWc : ∀ i, ∀ m ∈ W, ∃ y b, cell y = m ∧ ∀ u ∈ (c i).leaves, u.1 y = b := by
      intro i m hm
      obtain ⟨y, b, hy, h⟩ := hW m hm
      exact ⟨y, b, hy, fun u hu ↦ h (u.1, u.2 + 1) (hup hu)⟩
    have hWc' : ∀ i, ∀ p ∈ W', ∃ y, cell' y = p.1 ∧ ∀ u ∈ (c i).leaves, u.1 y = p.2 := by
      intro i p hp
      obtain ⟨y, hy, h⟩ := hW' p hp
      exact ⟨y, hy, fun u hu ↦ h (u.1, u.2 + 1) (hup hu)⟩
    set M : ℝ := Fintype.card κ - W.card with hM
    set M' : ℝ := 2 * Fintype.card κ' - W'.card with hM'
    set N : ℝ := (t.leaves.length : ℝ) with hN
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hNsum : N = ∑ i, ((c i).leaves.length : ℝ) := by
      rw [hN, Tree.length_node]; push_cast; rfl
    have hds : (t.depthSum : ℝ) = N + ∑ i, ((c i).depthSum : ℝ) := by
      rw [Tree.depthSum_node']; push_cast; rfl
    let Λ (i : Fin (k + 1)) : ℝ :=
      ((c i).nodes.map fun v ↦ if Low L s' v then (v.leaves.length : ℝ) else 0).sum
    have hΛ : (t.nodes.map fun v ↦ if Low L s' v then (v.leaves.length : ℝ) else 0).sum =
      (if Low L s' t then N else 0) + ∑ i, Λ i := Tree.sum_nodes_node ..
    rw [hds, hΛ]
    by_cases h1 : ∀ a, ∃ i, ∃ u ∈ (c i).leaves, s ≤ cost L u.1 x a
    · -- both labels have a policy of high cost, so the cell of `x` is new
      have hnew : cell x ∉ W := by
        intro hmem
        obtain ⟨y, b, hy, h⟩ := hW _ hmem
        obtain ⟨i, u, hu, h2⟩ := h1 b
        exact hc.ne_of_le_cost hL h2 hy.symm (h (u.1, u.2 + 1) (hup hu))
      have hstep : ∀ i, ((c i).depthSum : ℝ) ≤
          (c i).leaves.length * (M - 1 + s / r * M') + Λ i := by
        intro i
        have := ih i (ht.2.2 i) (insert (cell x) W) (fun m hm ↦ by
          rcases Finset.mem_insert.1 hm with rfl | hm
          · exact ⟨x, l i, rfl, ht.1 i⟩
          · exact hWc i m hm) W' (hWc' i)
        rw [Finset.card_insert_of_notMem hnew] at this
        push_cast at this
        rwa [show (Fintype.card κ : ℝ) - (W.card + 1) = M - 1 by rw [hM]; ring] at this
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hNsum] at h2
      have h3 : 0 ≤ if Low L s' t then N else 0 := by split_ifs <;> [exact hN0; exact le_rfl]
      linarith
    · push Not at h1
      obtain ⟨a, ha⟩ := h1
      by_cases h2 : ∃ i, ∃ u ∈ (c i).leaves, s' ≤ cost L u.1 x !a
      · -- the other label has a policy of very high cost
        obtain ⟨i₀, u₀, hu₀, h2⟩ := h2
        have hnew : (cell' x, !a) ∉ W' := by
          intro hmem
          obtain ⟨y, hy, h⟩ := hW' _ hmem
          exact hc'.ne_of_le_cost hL h2 hy.symm (h (u₀.1, u₀.2 + 1) (hup hu₀))
        have h3 := ht.length_le_of_cost_lt hr a fun i _ u hu ↦ (ha i u hu).le
        have hstep : ∀ i, ((c i).depthSum : ℝ) ≤ (c i).leaves.length * (M + s / r * M') -
            s / r * (if l i = a then 0 else ((c i).leaves.length : ℝ)) + Λ i := by
          intro i
          by_cases hi : l i = a
          · have := ih i (ht.2.2 i) W (hWc i) W' (hWc' i)
            rw [ite_eq_left hi, mul_zero, sub_zero]
            exact this
          · have := ih i (ht.2.2 i) W (hWc i) (insert (cell' x, !a) W') fun p hp ↦ by
              rcases Finset.mem_insert.1 hp with rfl | hp
              · refine ⟨x, rfl, fun u hu ↦ (ht.1 i u hu).trans ?_⟩
                revert hi; cases l i <;> cases a <;> simp
              · exact hWc' i p hp
            rw [Finset.card_insert_of_notMem hnew] at this
            push_cast at this
            rw [ite_eq_right hi]
            refine this.trans (le_of_eq ?_)
            rw [hM, hM']
            ring
        have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hNsum,
          ← Finset.mul_sum] at h4
        have h5 : 0 ≤ if Low L s' t then N else 0 := by split_ifs <;> [exact hN0; exact le_rfl]
        have h6 : N ≤ s / r * ∑ i, (if l i = a then 0 else ((c i).leaves.length : ℝ)) := by
          convert h3
        linarith
      · -- all costs are low
        push Not at h2
        have hlow : Low L s' t := by
          intro u hu b
          obtain ⟨i, v, hv, rfl⟩ := Tree.mem_leaves_node.1 hu
          by_cases hb : b = a
          · subst hb
            exact (ha i v hv).trans_le hss
          · have : b = !a := by revert hb; cases a <;> cases b <;> simp
            rw [this]
            exact h2 i v hv
        rw [ite_eq_left hlow]
        have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          ih i (ht.2.2 i) W (hWc i) W' (hWc' i)
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hNsum] at h4
        linarith

/-- At a node with low costs a policy that has the label `b` at `x` and a cost of at least `r` for
the other action is not rare. -/
lemma Low.length_le_share {x : X} {k : ℕ} {l : Fin (k + 1) → Bool} {c : Fin (k + 1) → Tree H}
    (h : Low L s' (Tree.node x k l c)) (ht : (Tree.node x k l c).Balanced L r) (hr : 0 < r)
    (a : Bool) : ((Tree.node x k l c).leaves.length : ℝ) ≤
      s' / r * share (fun f ↦ r ≤ cost L f x a) (Tree.node x k l c) := by
  classical
  have h1 : ((Tree.node x k l c).leaves.length : ℝ) ≤
      (((Tree.node x k l c).leaves.map fun u ↦ ⌊cost L u.1 x a / r⌋₊).sum : ℕ) := by
    exact_mod_cast ht.2.1 a
  refine h1.trans ?_
  unfold share Tree.leafSum
  rw [Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun u hu ↦ ?_
  have h0 : 0 ≤ cost L u.1 x a / r := div_nonneg (cost_nonneg ..) hr.le
  simp only [Function.comp_apply]
  split_ifs with h2
  · rw [Nat.cast_one, mul_one]
    exact (Nat.floor_le h0).trans (by gcongr; exact (h u hu a).le)
  · rw [Nat.floor_eq_zero.2 ((div_lt_one hr).2 (not_le.1 h2))]
    simp

/-- The point of the root, or `x₀` for a leaf. -/
def rootPoint (x₀ : X) : Tree H → X
  | .leaf _ => x₀
  | .node x _ _ _ => x

open Classical in
/-- For a class of VC dimension at most 2 the nodes with low costs are few. -/
lemma sum_low_le {κ : Type*} [Fintype κ] (hVC : vcDim H ≤ 2) (hL : 0 ≤ L) (hr : 0 < r)
    (hs : 0 < s') {cell : X → κ} (hc : Fine L r cell) (t : Tree H) (ht : t.Balanced L r) :
    (t.nodes.map fun v ↦ if Low L s' v then (v.leaves.length : ℝ) else 0).sum ≤
      t.leaves.length * (3 * (s' / r) ^ 2 * (2 * Real.log (2 * Fintype.card κ + 1))) := by
  have hlog : 0 ≤ Real.log (2 * Fintype.card κ + 1) :=
    Real.log_nonneg (by linarith [(Fintype.card κ).cast_nonneg (α := ℝ)])
  obtain ⟨x₀, hne⟩ : ∃ x₀ : Option X, x₀ = none → t.nodes = [] := by
    cases t with
    | leaf f => exact ⟨none, fun _ ↦ rfl⟩
    | node x k l c => exact ⟨some x, by simp⟩
  cases x₀ with
  | none =>
    rw [hne rfl]
    simp only [List.map_nil, List.sum_nil]
    positivity
  | some x₀ =>
  rcases eq_or_ne t.nodes [] with h0 | h0
  · rw [h0]
    simp only [List.map_nil, List.sum_nil]
    positivity
  let v (i : Fin t.nodes.length) : Tree H := t.nodes.get i
  let pt (i : Fin t.nodes.length) : X := rootPoint x₀ (v i)
  have hne' : Nonempty (Fin t.nodes.length) := ⟨⟨0, List.length_pos_iff.2 h0⟩⟩
  have hbal : ∀ i, (v i).Balanced L r := fun i ↦ ht.of_mem_nodes (List.get_mem _ i)
  have key : ∀ φ : Tree H → ℝ, (t.nodes.map φ).sum = ∑ i, φ (v i) := fun φ ↦ by
    rw [← List.sum_ofFn]
    congr 1
    exact (by rw [List.ofFn_get] : t.nodes.map φ = (List.ofFn t.nodes.get).map φ).trans
      (List.map_ofFn (f := t.nodes.get) (g := φ))
  let I (m : κ) : Finset (Fin t.nodes.length) :=
    Finset.univ.filter fun i ↦ Low L s' (v i) ∧ cell (pt i) = m
  -- both constant patterns occur on the cell of a node
  have hconst : ∀ i, Low L s' (v i) → ∀ b, ∃ f ∈ H, ∀ y, cell y = cell (pt i) → f y = b := by
    intro i hi b
    have h1 := hbal i
    simp only [pt]
    revert hi h1
    cases v i with
    | leaf f => exact fun h ↦ h.elim
    | node x k l c =>
      intro _ h1
      obtain ⟨j, u, hu, h2⟩ := h1.exists_le_cost hr (!b)
      exact ⟨u.1, Tree.mem_of_mem_leaves hu, fun y hy ↦ by
        simpa using hc.ne_of_le_cost hL h2 (Eq.symm hy)⟩
  choose p q hpq hsum using fun m ↦ exists_probes (I m) (fun i ↦ ((v i).leaves.length : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (fun i j k ↦ Between H (pt i) (pt j) (pt k)) (by
      intro i hi j hj k hk
      refine between_of_vcDim_le_two hVC fun b ↦ ?_
      obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨f, hf, h⟩ := hconst i hi1 b
      exact ⟨f, hf, h _ rfl, h _ ((Finset.mem_filter.1 hj).2.2.trans hi2.symm),
        h _ ((Finset.mem_filter.1 hk).2.2.trans hi2.symm)⟩)
  let P (m : κ) : X × X := (pt (p m), pt (q m))
  let Z (f : X → Bool) : κ → Bool × Bool := fun m ↦ (f (P m).1, f (P m).2)
  set α := r / s' with hα
  have hα0 : 0 < α := by positivity
  have hdec : ∀ m, ∀ i ∈ I m, Between H (pt i) (pt (p m)) (pt (q m)) → Decided Z α (v i) := by
    intro m i hi hB
    obtain ⟨hlow, hcell⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨hp, hq⟩ := hpq m ⟨i, hi⟩
    have hp' := (Finset.mem_filter.1 hp).2.2
    have hq' := (Finset.mem_filter.1 hq).2.2
    have h1 := hbal i
    simp only [pt] at hB hcell
    change cell (P m).1 = m at hp'
    change cell (P m).2 = m at hq'
    change ∃ b, ∀ f ∈ H, f (P m).1 = b → f (P m).2 = b → _ at hB
    revert hlow hB hcell h1
    cases v i with
    | leaf f => exact fun h ↦ h.elim
    | node x k l c =>
      intro hlow hcell h1 ⟨b, hb⟩
      change cell x = m at hcell
      change ∀ f ∈ H, f (P m).1 = b → f (P m).2 = b → f x = b at hb
      have hsh : ∀ a, α * (Tree.node x k l c).leaves.length ≤
          share (fun f ↦ r ≤ cost L f x a) (Tree.node x k l c) := fun a ↦ by
        have := mul_le_mul_of_nonneg_left (hlow.length_le_share h1 hr a) hα0.le
        rwa [← mul_assoc, hα, div_mul_div_cancel₀ hs.ne', div_self hr.ne', one_mul] at this
      refine ⟨fun z ↦ z m = (b, b), b, fun u hu h ↦ ?_, (hsh (!b)).trans ?_, (hsh b).trans ?_⟩
      · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
        exact hb u.1 (Tree.mem_of_mem_leaves hu) h2 h3
      · refine Nat.cast_le.2 (share_mono fun u _ h ↦ ?_)
        have h2 := hc.ne_of_le_cost hL h (hcell.trans hp'.symm)
        have h3 := hc.ne_of_le_cost hL h (hcell.trans hq'.symm)
        exact Prod.ext (by simpa using h2) (by simpa using h3)
      · exact Nat.cast_le.2 (share_mono fun u _ h ↦ ne_of_pos_cost hr h)
  obtain ⟨V, hV, hVcard⟩ := card_patterns_le hVC P
  have h1 := sum_decided_le Z hα0.le t ht
  have h2 := entropy_le Z V hV t
  have h3 : Real.log V.card ≤ 2 * Real.log (2 * Fintype.card κ + 1) := by
    have hV0 : 0 < V.card := by
      obtain ⟨u, hu⟩ := t.exists_mem_leaves
      exact Finset.card_pos.2 ⟨_, hV u.1 (Tree.mem_of_mem_leaves hu)⟩
    calc Real.log V.card ≤ Real.log ((2 * Fintype.card κ + 1) ^ 2) :=
          Real.log_le_log (by exact_mod_cast hV0) (by exact_mod_cast hVcard)
      _ = _ := by rw [Real.log_pow]; norm_num
  -- a third of the low nodes are decided
  have h4 : (t.nodes.map fun v ↦ if Low L s' v then (v.leaves.length : ℝ) else 0).sum ≤
      3 * (t.nodes.map fun v ↦ if Decided Z α v then (v.leaves.length : ℝ) else 0).sum := by
    rw [key, key]
    calc ∑ i, (if Low L s' (v i) then ((v i).leaves.length : ℝ) else 0)
        = ∑ m, ∑ i ∈ I m, ((v i).leaves.length : ℝ) := by
          rw [← Finset.sum_filter, ← Finset.sum_fiberwise _ fun i ↦ cell (pt i)]
          simp only [Finset.filter_filter, I]
      _ ≤ ∑ m, 3 * ∑ i ∈ I m, (if Decided Z α (v i) then ((v i).leaves.length : ℝ) else 0) := by
          refine Finset.sum_le_sum fun m _ ↦ (hsum m).trans ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
          by_cases hB : Between H (pt i) (pt (p m)) (pt (q m))
          · rw [ite_eq_left hB, ite_eq_left (hdec m i hi hB)]
          · rw [ite_eq_right hB]
            split_ifs
            · exact Nat.cast_nonneg _
            · exact le_rfl
      _ = 3 * ∑ i ∈ Finset.univ.filter (fun i ↦ Low L s' (v i)),
            (if Decided Z α (v i) then ((v i).leaves.length : ℝ) else 0) := by
          rw [← Finset.mul_sum, ← Finset.sum_fiberwise (Finset.univ.filter _) fun i ↦ cell (pt i)]
          simp only [Finset.filter_filter, I]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i _ _ ↦ ?_) (by norm_num)
          split_ifs
          · exact Nat.cast_nonneg _
          · exact le_rfl
  set Sd := (t.nodes.map fun v ↦ if Decided Z α v then (v.leaves.length : ℝ) else 0).sum
  have h5 : Sd ≤ (s' / r) ^ 2 * (t.leaves.length * (2 * Real.log (2 * Fintype.card κ + 1))) := by
    have h6 : α ^ 2 * Sd ≤ t.leaves.length * (2 * Real.log (2 * Fintype.card κ + 1)) :=
      h1.trans (h2.trans (by gcongr))
    have h7 : (s' / r) ^ 2 * α ^ 2 = 1 := by rw [hα]; field_simp
    calc Sd = (s' / r) ^ 2 * (α ^ 2 * Sd) := by rw [← mul_assoc, h7, one_mul]
      _ ≤ _ := by gcongr
  calc _ ≤ 3 * Sd := h4
    _ ≤ 3 * ((s' / r) ^ 2 * (t.leaves.length * (2 * Real.log (2 * Fintype.card κ + 1)))) := by
        gcongr
    _ = _ := by ring

/-- A bounded set on the line has partitions into `K j` cells of size less than `K / j`. -/
lemma exists_cells_line {S : Set ℝ} (hS : Bornology.IsBounded S) (L : ℝ) (hL : 0 < L) :
    ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j → ∃ cell : S → Fin (K * j), Fine L (K / j) cell := by
  obtain ⟨B, hB⟩ := hS.exists_norm_le
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 * |B| + 1) L)
  have hK1 : 2 * |B| + 1 < K := (le_max_left _ _).trans_lt hK
  have hK2 : L < K := (le_max_right _ _).trans_lt hK
  have hK0 : (0 : ℝ) < K := hL.trans hK2
  refine ⟨K, by exact_mod_cast hK0, fun j hj ↦ ?_⟩
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hco : ∀ x : S, 0 ≤ (x.1 + |B|) * j ∧ (x.1 + |B|) * j < K * j := by
    intro x
    have h1 : |x.1| ≤ |B| := (hB x.1 x.2).trans (le_abs_self B)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    exact ⟨mul_nonneg (by linarith) hj'.le, mul_lt_mul_of_pos_right (by linarith) hj'⟩
  refine ⟨fun x ↦ ⟨⌊(x.1 + |B|) * j⌋₊, ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [Nat.floor_lt (hco x).1]
    push_cast
    exact (hco x).2
  · have h2 : ⌊(x.1 + |B|) * j⌋₊ = ⌊(y.1 + |B|) * j⌋₊ := congrArg Fin.val hxy
    have h3 := Nat.floor_le (hco x).1
    have h4 := Nat.lt_floor_add_one ((x.1 + |B|) * j)
    have h5 := Nat.floor_le (hco y).1
    have h6 := Nat.lt_floor_add_one ((y.1 + |B|) * j)
    rw [h2] at h3 h4
    have h7 : dist x y ≤ 1 / j := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le, le_div_iff₀ hj', ← neg_div, div_le_iff₀ hj']
      constructor <;> linarith
    calc L * dist x y ≤ L * (1 / j) := by gcongr
      _ = L / j := by ring
      _ < K / j := by gcongr

set_option linter.unusedVariables false in
/-- On a bounded subset of the line, every class of VC dimension at most 2 is possible. -/
theorem vc_two_on_line_possible (S : Set ℝ) (hS : Bornology.IsBounded S)
    (H : Set (S → Bool)) (hH : H.Nonempty) (hVC : vcDim H ≤ 2)
    (L : ℝ) (hL : 0 < L) (R : Regret) : Possible H L R := by
  obtain ⟨K, hK, hcell⟩ := exists_cells_line hS L hL
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [possible_iff H L hL R, ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | h
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, (ENNReal.ofReal_toReal h).le⟩
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (3 * K ^ 2 / δ))
  have hB1 : (1 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hB2 : 3 * (K : ℝ) ^ 2 / B < δ := by
    rw [div_lt_iff₀ hB0, ← div_lt_iff₀' hδ0]
    exact (le_max_right _ _).trans_lt hB
  let G (r : ℝ) : ℝ := 3 * K ^ 2 / B + (1 + 2 * B) * K * r +
    3 * (B ^ 2) ^ 2 * (2 * (r * Real.log (5 * K ^ 2) - Real.log r * r))
  have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hG : Tendsto G (𝓝[>] 0) (𝓝 (3 * K ^ 2 / B)) := by
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero one_pos
    simp only [Real.rpow_one] at h1
    have := ((tendsto_const_nhds (x := 3 * (K : ℝ) ^ 2 / B)).add
      (hid.const_mul ((1 + 2 * (B : ℝ)) * K))).add
      ((((hid.mul_const (Real.log (5 * (K : ℝ) ^ 2))).sub h1).const_mul 2).const_mul
        (3 * ((B : ℝ) ^ 2) ^ 2))
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at this
    exact this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_le_nhds one_pos),
    hG.eventually_lt_const hB2] with r hr hr1 hGr
  replace hr : 0 < r := hr
  -- cells of size `b r`
  have hcells : ∀ b : ℝ, 0 < b → ∃ (m : ℕ) (cell : S → Fin m), Fine L (b * r) cell ∧
      r * m ≤ K ^ 2 / b + K * r := by
    intro b hb
    set j := ⌈K / (b * r)⌉₊ with hj
    have hj0 : 0 < j := Nat.ceil_pos.2 (by positivity)
    obtain ⟨cell, hc⟩ := hcell j hj0
    refine ⟨K * j, cell, fun x y h ↦ (hc x y h).trans_le ?_, ?_⟩
    · have h1 : K / (b * r) ≤ j := Nat.le_ceil _
      rw [div_le_iff₀ (by exact_mod_cast hj0)]
      rwa [div_le_iff₀ (by positivity), mul_comm] at h1
    · have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (K : ℝ) / (b * r) by positivity)).le
      push_cast
      calc r * (K * (j : ℝ)) ≤ r * (K * (K / (b * r) + 1)) := by gcongr
        _ = _ := by field_simp
  obtain ⟨m₁, cell₁, hc₁, hm₁⟩ := hcells B hB0
  obtain ⟨m₂, cell₂, hc₂, hm₂⟩ := hcells (B ^ 2) (by positivity)
  obtain ⟨m₀, cell₀, hc₀, hm₀⟩ := hcells 1 one_pos
  rw [one_mul] at hc₀
  have hG0 : 0 ≤ G r := by
    have h1 : Real.log r * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hr.le hr1) hr.le
    have h2 : 0 ≤ Real.log (5 * (K : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    have h3 : 0 ≤ r * Real.log (5 * (K : ℝ) ^ 2) - Real.log r * r := by
      have := mul_nonneg hr.le h2
      linarith
    positivity
  have hD : D H L r ≤ ENNReal.ofReal (G r / r) := by
    refine D_le_of_depthSum_le (by positivity) fun t ht ↦ ?_
    have h1 := depthSum_le_low hL.le hr (by nlinarith : r ≤ B * r)
      (by nlinarith [mul_pos hB0 hr] : B * r ≤ B ^ 2 * r) hc₁ hc₂ t ht ∅ (by simp) ∅ (by simp)
    have h2 := sum_low_le hVC hL.le hr (by positivity : 0 < (B : ℝ) ^ 2 * r) hc₀ t ht
    refine (h1.trans (add_le_add_right h2 _)).trans ?_
    rw [← mul_add, mul_comm (G r / r)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [le_div_iff₀ hr]
    simp only [Fintype.card_fin, Finset.card_empty, Nat.cast_zero, sub_zero]
    have e1 : (B : ℝ) * r / r = B := by field_simp
    have e2 : (B : ℝ) ^ 2 * r / r = B ^ 2 := by field_simp
    rw [e1, e2]
    have h3 : Real.log (2 * m₀ + 1) ≤ Real.log (5 * K ^ 2) - Real.log r := by
      rw [← Real.log_div (by positivity) hr.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [le_div_iff₀ hr]
      rw [div_one] at hm₀
      have h4 : K * r ≤ (K : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 hr.le
    have h5 := mul_le_mul_of_nonneg_left h4
      (show (0 : ℝ) ≤ 3 * (B ^ 2) ^ 2 * 2 by positivity)
    have h6 := mul_le_mul_of_nonneg_left hm₂ (show (0 : ℝ) ≤ B * 2 by positivity)
    have h7 : (B : ℝ) * 2 * (K ^ 2 / B ^ 2 + K * r) = 2 * (K ^ 2 / B) + 2 * B * K * r := by
      field_simp
    rw [h7] at h6
    have h8 : 3 * (K : ℝ) ^ 2 / B = K ^ 2 / B + 2 * (K ^ 2 / B) := by ring
    simp only [G]
    rw [h8]
    linarith
  calc ENNReal.ofReal r * D H L r ≤ ENNReal.ofReal r * ENNReal.ofReal (G r / r) := by gcongr
    _ = ENNReal.ofReal (G r) := by
        rw [← ENNReal.ofReal_mul hr.le]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hGr.le
    _ ≤ ε := hδ

end AskingForHelp

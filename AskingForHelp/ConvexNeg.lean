module

public import AskingForHelp.VCThree

/-!
# Convex regions: infinite VC dimension, and not possible in three or more dimensions

The convex sets here are intersections of half-spaces above tangent planes of a paraboloid. For
points on a grid, slightly above the paraboloid, each half-space can be moved up on its own, which
changes the label of its own point only.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology ENNReal

namespace AskingForHelp

/-! ## Bit trees -/

section BitTree

variable {X : Type*} {H : Set (X → Bool)}

/-- The complete binary tree that asks for the labels of the points `xs` in order. -/
def bitTree : List X → (List Bool → H) → Tree H
  | [], f => .leaf (f [])
  | x :: xs, f => .node x 1 (fun i ↦ i = 1) fun i ↦ bitTree xs fun l ↦ f ((i = 1 : Bool) :: l)

lemma mem_bitTree (xs : List X) (f : List Bool → H) : ∀ u ∈ (bitTree xs f).leaves,
    u.2 = xs.length ∧ ∃ l, l.length = xs.length ∧ u.1 = f l := by
  induction xs generalizing f with
  | nil => simp [bitTree, Tree.leaves]
  | cons x xs ih =>
    intro u hu
    simp only [bitTree, Tree.leaves, List.mem_flatten, List.mem_ofFn] at hu
    obtain ⟨_, ⟨i, rfl⟩, hu⟩ := hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    obtain ⟨h1, l, h2, h3⟩ := ih _ v hv
    exact ⟨by simp [h1], _ :: l, by simp [h2], h3⟩

lemma length_bitTree (xs : List X) (f : List Bool → H) :
    (bitTree xs f).leaves.length = 2 ^ xs.length := by
  induction xs generalizing f with
  | nil => simp [bitTree, Tree.leaves]
  | cons x xs ih =>
    rw [Tree.length_eq_leafSum, bitTree, Tree.leafSum_node]
    simp_rw [← Tree.length_eq_leafSum, ih]
    simp [pow_succ, mul_comm]

lemma balanced_bitTree [MetricSpace X] {L r : ℝ} (hr : 0 < r) (xs : List X) (f : List Bool → H)
    (h : ∀ l, l.length = xs.length →
      List.Forall₂ (fun x b ↦ (f l).1 x = b ∧ 2 * r ≤ cost L (f l).1 x !b) xs l) :
    (bitTree xs f).Balanced L r := by
  induction xs generalizing f with
  | nil => trivial
  | cons x xs ih =>
    have h0 : ∀ i : Fin 2, ∀ u ∈ (bitTree xs fun l ↦ f ((i = 1 : Bool) :: l)).leaves,
        u.1 x = (i = 1 : Bool) ∧ 2 * r ≤ cost L u.1 x !(i = 1 : Bool) := by
      intro i u hu
      obtain ⟨-, l, h2, h3⟩ := mem_bitTree _ _ u hu
      rw [h3]
      exact (List.forall₂_cons.1 (h (_ :: l) (by simp [h2]))).1
    refine ⟨fun i u hu ↦ (h0 i u hu).1, fun a ↦ ?_, fun i ↦ ih _ fun l hl ↦
      (List.forall₂_cons.1 (h (_ :: l) (by simp [hl]))).2⟩
    change (bitTree (x :: xs) f).leaves.length ≤
      (bitTree (x :: xs) f).leafSum fun g ↦ ⌊cost L g x a / r⌋₊
    rw [length_bitTree, bitTree, Tree.leafSum_node]
    -- the half of the leaves with the other label pays twice
    let i : Fin 2 := if a then 0 else 1
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have h1 : ∀ y ∈ (bitTree xs fun l ↦ f ((i = 1 : Bool) :: l)).leaves.map
        (fun u ↦ ⌊cost L u.1 x a / r⌋₊), 2 ≤ y := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      have h2 := (h0 i u hu).2
      have h3 : (!(i = 1 : Bool)) = a := by cases a <;> simp [i]
      rw [h3] at h2
      exact Nat.le_floor (by rw [le_div_iff₀ hr]; exact_mod_cast h2)
    have h4 := List.length_nsmul_le_sum _ 2 h1
    rw [List.length_map, length_bitTree] at h4
    simpa [Tree.leafSum, pow_succ] using h4

/-- If for infinitely many `N` some `N` points can be labelled in all ways, with costs of order at
least `1 / N`, then the class is not possible. -/
lemma not_possible_of_bits [MetricSpace X] {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (h : ∀ M : ℕ, ∃ N : ℕ, M < N ∧ ∃ (x : Fin N → X) (f : (Fin N → Bool) → H),
      ∀ c i, (f c).1 (x i) = c i ∧ κ / N ≤ cost L (f c).1 (x i) !(c i)) (R : Regret) :
    ¬ Possible H L R := by
  intro hP
  have h1 := (tendsto_of_possible hL hP).eventually_lt_const
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (κ / 2) by simpa using hκ)
  obtain ⟨ε, hε, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 h1)
  replace hε : 0 < ε := hε
  obtain ⟨M, hM⟩ := exists_nat_gt (κ / 2 / ε)
  obtain ⟨N, hMN, x, f, hf⟩ := h M
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt hMN
  set r := κ / 2 / N with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by
    rw [hr, div_lt_iff₀ hN]
    rw [div_lt_iff₀ hε] at hM
    have : (M : ℝ) < N := by exact_mod_cast hMN
    nlinarith
  have h3 : ENNReal.ofReal r * D H L r < ENNReal.ofReal (κ / 2) := h2 ⟨hr0, hrε⟩
  set t := bitTree (List.ofFn x) fun l ↦ f fun i ↦ l.getD i false with ht
  have hbal : t.Balanced L r := by
    refine balanced_bitTree hr0 _ _ fun l hl ↦ ?_
    rw [List.length_ofFn] at hl
    refine List.forall₂_iff_get.2 ⟨by simp [hl], fun i h1 h2 ↦ ?_⟩
    have hi : i < N := by simpa using h1
    have := hf (fun i ↦ l.getD i false) ⟨i, hi⟩
    have h5 : 2 * r = κ / N := by rw [hr]; ring
    simpa [h5, h2] using this
  have hmean : t.meanDepth = N := by
    have h4 : t.leaves.map Prod.snd = List.replicate t.leaves.length N :=
      List.eq_replicate_iff.2 ⟨by simp, fun y hy ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
        simpa using (mem_bitTree _ _ u hu).1⟩
    have hl : (t.leaves.length : ℝ≥0∞) ≠ 0 := by exact_mod_cast t.length_pos.ne'
    unfold Tree.meanDepth
    rw [h4, List.sum_replicate, smul_eq_mul, Nat.cast_mul, mul_comm,
      ENNReal.mul_div_cancel_right hl (ENNReal.natCast_ne_top _)]
  have h5 : (N : ℝ≥0∞) ≤ D H L r := hmean ▸ le_iSup₂_of_le t hbal le_rfl
  refine absurd h3 (not_lt.2 (le_trans (le_of_eq ?_) (mul_le_mul_right h5 _)))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr0.le, hr]
  congr 1
  field_simp

end BitTree

/-! ## Convex sets in the cube -/

variable {n : ℕ}

lemma convex_cube : Convex ℝ (cube n) := by
  intro x hx y hy s t hs ht hst i
  have h1 := hx i
  have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply]
  exact convex_Icc (0 : ℝ) 1 h1 h2 hs ht hst

open Classical in
/-- The policy that does `true` on the points of the cube in `C`. -/
def region (C : Set (EuclideanSpace ℝ (Fin n))) (x : cube n) : Bool := decide (x.1 ∈ C)

lemma region_mem {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C) :
    region C ∈ convexRegions n := by
  have : Subtype.val '' {x : cube n | region C x = true} = cube n ∩ C := by
    ext x
    simp [region, and_comm]
  change Convex ℝ _
  rw [this]
  exact convex_cube.inter hC

lemma region_eq_true {C : Set (EuclideanSpace ℝ (Fin n))} {x : cube n} :
    region C x = true ↔ x.1 ∈ C := by simp [region]

lemma abs_sub_le_dist (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

/-! ## Infinite VC dimension -/

/-- In two or more dimensions the convex regions have infinite VC dimension. So in the plane a class
can be possible although its VC dimension is infinite. -/
theorem vcDim_convexRegions (n : ℕ) (hn : 2 ≤ n) : vcDim (convexRegions n) = ⊤ := by
  classical
  refine ENat.eq_top_iff_forall_ge.2 fun N ↦ ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁]
  have ha : ∀ k : Fin N, (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast k.2.le) (by positivity)⟩
  let a (k : Fin N) : ℝ := k / N
  -- points on a parabola
  let p (k : Fin N) : cube n := ⟨WithLp.toLp 2 fun i ↦ if i = i₀ then a k else
    if i = i₁ then a k ^ 2 else 0, fun i ↦ by
      have h1 := ha k
      change (if i = i₀ then a k else if i = i₁ then a k ^ 2 else 0) ∈ Set.Icc (0 : ℝ) 1
      split_ifs
      · exact h1
      · exact ⟨by positivity, pow_le_one₀ h1.1 h1.2⟩
      · simp⟩
  have p0 : ∀ k, (p k).1 i₀ = a k := fun k ↦ by simp [p]
  have p1 : ∀ k, (p k).1 i₁ = a k ^ 2 := fun k ↦ by simp [p, h01]
  have ainj : ∀ j k, a j = a k → j = k := fun j k h ↦ by
    have hN : (N : ℝ) ≠ 0 := by have := j.2; exact_mod_cast (by omega : N ≠ 0)
    have : (j : ℝ) = k := by simpa [a, div_left_inj₀ hN] using h
    exact Fin.ext (by exact_mod_cast this)
  have pinj : Function.Injective p := fun j k h ↦ ainj j k (by rw [← p0, ← p0, h])
  have := le_vcDim (H := convexRegions n) (Finset.univ.map ⟨p, pinj⟩) fun u _ ↦ by
    let C : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ k : {k : Fin N // p k ∉ u}, {x | -(a k ^ 2) < x i₁ - 2 * a k * x i₀}
    have hC : Convex ℝ C := convex_iInter fun k ↦ convex_halfSpace_gt
      ⟨fun x y ↦ by simp only [PiLp.add_apply]; ring,
        fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring⟩ _
    refine ⟨region C, region_mem hC, fun x hx ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
    change region C (p j) = true ↔ p j ∈ u
    rw [region_eq_true]
    constructor
    · intro h
      by_contra hj
      have := Set.mem_iInter.1 h ⟨j, hj⟩
      simp only [Set.mem_ofPred_eq, p0, p1] at this
      nlinarith
    · intro h
      refine Set.mem_iInter.2 fun ⟨k, hk⟩ ↦ ?_
      have hne : a j - a k ≠ 0 := fun h0 ↦ hk (ainj j k (by linarith) ▸ h)
      have := pow_pos (abs_pos.2 hne) 2
      rw [sq_abs] at this
      simp only [Set.mem_ofPred_eq, p0, p1]
      nlinarith
  simpa using this

/-! ## Three or more dimensions -/

/-- The class of convex regions is not possible in three or more dimensions. -/
theorem convexRegions_not_possible (n : ℕ) (hn : 3 ≤ n) (L : ℝ) (hL : 0 < L) (R : Regret) :
    ¬ Possible (convexRegions n) L R := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁]
  have h02 : i₂ ≠ i₀ := by simp [i₀, i₂]
  have h12 : i₂ ≠ i₁ := by simp [i₁, i₂]
  refine not_possible_of_bits (κ := min 1 (L / 12)) hL (by positivity) (fun M ↦ ?_) R
  set m := M + 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [M.cast_nonneg (α := ℝ)]
  have hm0 : (0 : ℝ) < m := by linarith
  refine ⟨m * m, by nlinarith, ?_⟩
  set δ : ℝ := 1 / (4 * (m * m)) with hδ
  have hδ0 : 0 < δ := by positivity
  let e : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
  let a (k : Fin m) : ℝ := k / m
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by positivity
  have ha1 : ∀ k, a k ≤ 1 - 1 / m := fun k ↦ by
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast k.2
    rw [le_sub_iff_add_le, ← add_div, div_le_one hm0]
    exact this
  have hinv : 0 < 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ 1 := ⟨by positivity, by rwa [div_le_one hm0]⟩
  have hδm : 4 * δ = (1 / m) ^ 2 := by rw [hδ]; field_simp
  -- points on a grid, slightly above a paraboloid
  let g (k : Fin m × Fin m) : ℝ := (a k.1 ^ 2 + a k.2 ^ 2) / 2
  have hg : ∀ k, 0 ≤ g k + δ ∧ g k + δ ≤ 1 := fun k ↦ by
    have h1 := ha0 k.1; have h2 := ha0 k.2; have h3 := ha1 k.1; have h4 := ha1 k.2
    refine ⟨by positivity, ?_⟩
    have h5 : a k.1 ^ 2 ≤ (1 - 1 / m) ^ 2 := by gcongr
    have h6 : a k.2 ^ 2 ≤ (1 - 1 / m) ^ 2 := by gcongr
    change (a k.1 ^ 2 + a k.2 ^ 2) / 2 + δ ≤ 1
    nlinarith [hinv.1, hinv.2]
  let p (k : Fin m × Fin m) : cube n := ⟨WithLp.toLp 2 fun i ↦ if i = i₀ then a k.1 else
    if i = i₁ then a k.2 else if i = i₂ then g k + δ else 0, fun i ↦ by
      change (if i = i₀ then a k.1 else if i = i₁ then a k.2 else if i = i₂ then g k + δ else 0) ∈
        Set.Icc (0 : ℝ) 1
      split_ifs
      · exact ⟨ha0 _, by linarith [ha1 k.1, hinv.1]⟩
      · exact ⟨ha0 _, by linarith [ha1 k.2, hinv.1]⟩
      · exact hg k
      · simp⟩
  have p0 : ∀ k, (p k).1 i₀ = a k.1 := fun k ↦ by simp [p]
  have p1 : ∀ k, (p k).1 i₁ = a k.2 := fun k ↦ by simp [p, h01]
  have p2 : ∀ k, (p k).1 i₂ = g k + δ := fun k ↦ by simp [p, h02, h12]
  -- the height above the tangent plane at `k`
  let φ (k : Fin m × Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    x i₂ - a k.1 * x i₀ - a k.2 * x i₁
  have hφ : ∀ k x y, φ k x - φ k y ≤ 3 * dist x y := by
    intro k x y
    have h0 := abs_le.1 (abs_sub_le_dist x y i₀)
    have h1 := abs_le.1 (abs_sub_le_dist x y i₁)
    have h2 := abs_le.1 (abs_sub_le_dist x y i₂)
    have h3 : a k.1 ≤ 1 := by linarith [ha1 k.1, hinv.1]
    have h4 : a k.2 ≤ 1 := by linarith [ha1 k.2, hinv.1]
    have h5 := mul_le_mul_of_nonneg_left h0.1 (ha0 k.1)
    have h6 := mul_le_mul_of_nonneg_left h1.1 (ha0 k.2)
    have h7 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := x) (y := y))
    have h8 := mul_le_mul_of_nonneg_right h4 (dist_nonneg (x := x) (y := y))
    change x i₂ - a k.1 * x i₀ - a k.2 * x i₁ - (y i₂ - a k.1 * y i₀ - a k.2 * y i₁) ≤ _
    linarith [h2.2]
  have hself : ∀ k, φ k (p k).1 = -g k + δ := fun k ↦ by
    simp only [φ, p0, p1, p2, g]; ring
  have hsep : ∀ j k : Fin m, j ≠ k → 4 * δ ≤ (a j - a k) ^ 2 := by
    intro j k hjk
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by
        intro h; exact hjk (Fin.ext (by exact_mod_cast h))))
      exact_mod_cast this
    have h2 : a j - a k = ((j : ℝ) - k) * (1 / m) := by simp only [a]; ring
    rw [hδm, h2, mul_pow, ← sq_abs ((j : ℝ) - k)]
    nlinarith [pow_pos hinv.1 2, one_le_pow₀ h1 (n := 2)]
  have hother : ∀ j k, j ≠ k → -g k + 3 * δ ≤ φ k (p j).1 := by
    intro j k hjk
    have h1 : φ k (p j).1 = -g k + δ + ((a j.1 - a k.1) ^ 2 + (a j.2 - a k.2) ^ 2) / 2 := by
      simp only [φ, p0, p1, p2, g]; ring
    have h2 : j.1 ≠ k.1 ∨ j.2 ≠ k.2 := by
      by_contra! h
      exact hjk (Prod.ext h.1 h.2)
    rw [h1]
    rcases h2 with h2 | h2
    · linarith [hsep _ _ h2, sq_nonneg (a j.2 - a k.2)]
    · linarith [hsep _ _ h2, sq_nonneg (a j.1 - a k.1)]
  -- each half-space moves up on its own
  let C (c : Fin (m * m) → Bool) : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ k, {x | -g k + (if c (e k) then 0 else 2 * δ) ≤ φ k x}
  have hC : ∀ c, Convex ℝ (C c) := fun c ↦ convex_iInter fun k ↦ convex_halfSpace_ge
    ⟨fun x y ↦ by simp only [φ, PiLp.add_apply]; ring,
      fun s x ↦ by simp only [φ, PiLp.smul_apply, smul_eq_mul]; ring⟩ _
  refine ⟨fun i ↦ p (e.symm i), fun c ↦ ⟨region (C c), region_mem (hC c)⟩, fun c i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  change region (C c) (p (e.symm (e j))) = c (e j) ∧ min 1 (L / 12) / ((m * m : ℕ) : ℝ) ≤
    cost L (region (C c)) (p (e.symm (e j))) !(c (e j))
  rw [e.symm_apply_apply]
  -- a point at distance less than `δ / 3` has the same label
  have key : ∀ z : cube n, 3 * dist (p j) z < δ → region (C c) z = c (e j) := by
    intro z hz
    replace hz : 3 * dist (p j).1 z.1 < δ := hz
    cases hc : c (e j) with
    | false =>
      by_contra h
      have h := Set.mem_iInter.1 (region_eq_true.1 (by simpa using h)) j
      simp only [Set.mem_ofPred_eq, hc] at h
      have h1 := hφ j z.1 (p j).1
      rw [hself, dist_comm] at h1
      simp at h
      linarith
    | true =>
      refine region_eq_true.2 (Set.mem_iInter.2 fun k ↦ ?_)
      have h1 := hφ k (p j).1 z.1
      simp only [Set.mem_ofPred_eq]
      by_cases hk : j = k
      · subst hk
        rw [hself] at h1
        simp only [hc, ite_true]
        linarith
      · have h2 := hother j k hk
        split_ifs <;> linarith
  refine ⟨key (p j) (by simpa using hδ0), ?_⟩
  have hκ : min 1 (L / 12) / ((m * m : ℕ) : ℝ) ≤ L * (δ / 3) := by
    have : L * (δ / 3) = L / 12 / (m * m) := by rw [hδ]; field_simp; norm_num
    rw [this]
    push_cast
    gcongr
    exact min_le_right _ _
  refine le_cost hL ?_ fun z hz ↦ hκ.trans ?_
  · refine div_le_one_of_le₀ ((min_le_left _ _).trans ?_) (by positivity)
    push_cast
    nlinarith
  · gcongr
    by_contra! h
    have := key z (by linarith)
    rw [show region (C c) z = !c (e j) from hz] at this
    simp at this

end AskingForHelp

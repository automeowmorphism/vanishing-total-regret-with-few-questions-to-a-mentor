module

public import AskingForHelp.EntropyCriterion
public import AskingForHelp.ConvexPosPlane
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Convex regions in dimension at most two

The certificate of a convex region is the set of grid cells that it meets. By the Sauer–Shelah
lemma there are few certificates, since few cells can be shattered.
-/

@[expose] public section

noncomputable section

open Finset

namespace AskingForHelp

variable {n : ℕ}

/-- A point is in a convex set that has a point in each closed orthant around it. -/
lemma mem_of_orthants {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n))
    (h : ∀ σ : Fin n → Bool, ∃ q ∈ C, ∀ i, if σ i then x i ≤ q i else q i ≤ x i) : x ∈ C := by
  classical
  suffices h' : ∀ S : Finset (Fin n), ∀ σ : Fin n → Bool, ∃ q ∈ C, (∀ i ∈ S, q i = x i) ∧
      ∀ i, if σ i then x i ≤ q i else q i ≤ x i by
    obtain ⟨q, hq, h1, -⟩ := h' univ fun _ ↦ true
    have : q = x := by ext i; exact h1 i (mem_univ i)
    rwa [← this]
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert i S _ ih =>
    intro σ
    obtain ⟨p, hp, hpS, hpσ⟩ := ih (Function.update σ i true)
    obtain ⟨q, hq, hqS, hqσ⟩ := ih (Function.update σ i false)
    have h1 : x i ≤ p i := by simpa using hpσ i
    have h2 : q i ≤ x i := by simpa using hqσ i
    obtain ⟨a, b, ha, hb, hab, habx⟩ : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        a * p i + b * q i = x i := by
      obtain ⟨b, a, hb, ha, hab, h3⟩ := (segment_eq_Icc (h2.trans h1) ▸ ⟨h2, h1⟩ :
        x i ∈ segment ℝ (q i) (p i))
      exact ⟨a, b, ha, hb, by linarith, by simp only [smul_eq_mul] at h3; linarith⟩
    refine ⟨a • p + b • q, hC hp hq ha hb hab, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · simpa using habx
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpS j hj, hqS j hj]
        rw [← add_mul, hab, one_mul]
    · intro j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases eq_or_ne j i with rfl | hj
      · rw [habx]; split_ifs <;> exact le_rfl
      · have h3 := hpσ j
        have h4 := hqσ j
        rw [Function.update_of_ne hj] at h3 h4
        have h5 : x j = a * x j + b * x j := by rw [← add_mul, hab, one_mul]
        split_ifs at h3 h4 ⊢
        · rw [h5]; gcongr
        · conv_rhs => rw [h5]
          gcongr

open Classical in
/-- The closed grid cells with side `1 / M` that the region of `f` meets. The faces of the cube
have cells of their own. -/
def cellsOf (M : ℕ) (f : cube n → Bool) : Finset (Fin n → Fin (M + 2)) :=
  univ.filter fun c ↦ ∃ x, f x = true ∧ ∀ i, ((c i : ℕ) : ℝ) - 1 ≤ M * x.1 i ∧ M * x.1 i ≤ (c i : ℕ)

lemma mem_cellsOf {M : ℕ} {f : cube n → Bool} {c : Fin n → Fin (M + 2)} : c ∈ cellsOf M f ↔
    ∃ x, f x = true ∧ ∀ i, ((c i : ℕ) : ℝ) - 1 ≤ M * x.1 i ∧ M * x.1 i ≤ (c i : ℕ) := by
  classical
  simp [cellsOf]

lemma dist_le_of_coord (hn : n ≤ 2) {x y : cube n} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |x.1 i - y.1 i| ≤ δ) : dist x y ≤ 2 * δ := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, dist (x.1 i) (y.1 i) ^ 2 ≤ ∑ _i : Fin n, δ ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n * δ ^ 2 := by simp
    _ ≤ (2 * δ) ^ 2 := by
        have : (n : ℝ) ≤ 2 := by exact_mod_cast hn
        nlinarith [sq_nonneg δ]

lemma certifies_cellsOf (hn : n ≤ 2) {L s : ℝ} (hL : 0 < L) {M : ℕ} (hM : 0 < M)
    (hs : L * (2 * (1 / M)) < s) : Certifies (convexRegions n) L s (cellsOf M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- the other action is not taken near `x`
  have hnear : ∀ (f : cube n → Bool) (x y : cube n), s ≤ cost L f x (!f x) →
      (∀ i, |x.1 i - y.1 i| ≤ 1 / M) → f y = f x := by
    intro f x y hx hy
    by_contra hne
    have h1 : f y = !f x := by revert hne; cases f y <;> cases f x <;> simp
    have h2 := cost_le_dist hL.le f x y
    rw [h1] at h2
    have h3 := mul_le_mul_of_nonneg_left (dist_le_of_coord hn (by positivity) hy) hL.le
    linarith
  intro f hf f' hf' hZ x hx
  cases hfx : f x with
  | false =>
    by_contra hne
    have hx0 : ∀ i, 0 ≤ M * x.1 i := fun i ↦ mul_nonneg hM'.le (x.2 i).1
    have hc : (fun i ↦ (⟨⌈M * x.1 i⌉₊, by
        have : ⌈M * x.1 i⌉₊ ≤ M := Nat.ceil_le.2 (mul_le_of_le_one_right hM'.le (x.2 i).2)
        omega⟩ : Fin (M + 2))) ∈ cellsOf M f' :=
      mem_cellsOf.2 ⟨x, by simpa using hne, fun i ↦
        ⟨by linarith [Nat.ceil_lt_add_one (hx0 i)], Nat.le_ceil _⟩⟩
    rw [← hZ] at hc
    obtain ⟨y, hy, hyc⟩ := mem_cellsOf.1 hc
    have h1 := hnear f x y hx fun i ↦ by
      have h2 := hyc i
      have h3 := Nat.ceil_lt_add_one (hx0 i)
      have h4 := Nat.le_ceil (M * x.1 i)
      simp only at h2
      rw [abs_le, neg_le, div_eq_mul_inv, one_mul, ← mul_le_mul_iff_right₀ hM',
        ← mul_le_mul_iff_right₀ hM' (b := x.1 i - y.1 i), mul_inv_cancel₀ hM'.ne']
      constructor <;> linarith [h2.1, h2.2]
    rw [hy, hfx] at h1
    exact absurd h1 (by simp)
  | true =>
    suffices h : x.1 ∈ Subtype.val '' {y | f' y = true} by
      obtain ⟨y, hy, hyx⟩ := h
      rwa [← Subtype.ext hyx]
    refine mem_of_orthants hf' x.1 fun σ ↦ ?_
    -- a grid point next to `x` in this orthant
    let g (i : Fin n) : ℕ := if σ i then ⌈M * x.1 i⌉₊ else ⌊M * x.1 i⌋₊
    have hx0 : ∀ i, 0 ≤ M * x.1 i := fun i ↦ mul_nonneg hM'.le (x.2 i).1
    have hgM : ∀ i, g i ≤ M := fun i ↦ by
      have h1 : M * x.1 i ≤ M := mul_le_of_le_one_right hM'.le (x.2 i).2
      have h2 : ⌈M * x.1 i⌉₊ ≤ M := Nat.ceil_le.2 h1
      have h3 := Nat.floor_le_ceil (M * x.1 i)
      simp only [g]; split_ifs <;> omega
    have hgx : ∀ i, |M * x.1 i - g i| ≤ 1 := fun i ↦ by
      have h1 := Nat.ceil_lt_add_one (hx0 i)
      have h2 := Nat.le_ceil (M * x.1 i)
      have h3 := Nat.lt_floor_add_one (M * x.1 i)
      have h4 := Nat.floor_le (hx0 i)
      simp only [g]; rw [abs_le]; split_ifs <;> constructor <;> linarith
    let z : cube n := ⟨WithLp.toLp 2 fun i ↦ (g i : ℝ) / M, fun i ↦
      ⟨by simp only; positivity, (div_le_one hM').2 (by exact_mod_cast hgM i)⟩⟩
    have hMz : ∀ i, M * z.1 i = g i := fun i ↦ by simp only [z]; field_simp
    have hz : f z = true := by
      rw [← hfx]
      refine hnear f x z hx fun i ↦ ?_
      have h1 := hgx i
      rw [← hMz, ← mul_sub, abs_mul, abs_of_pos hM'] at h1
      rwa [le_div_iff₀' hM']
    have hc : (fun i ↦ (⟨if σ i then g i + 1 else g i, by have := hgM i; split_ifs <;> omega⟩ :
        Fin (M + 2))) ∈ cellsOf M f := by
      refine mem_cellsOf.2 ⟨z, hz, fun i ↦ ?_⟩
      rw [hMz]
      simp only
      split_ifs <;> push_cast <;> constructor <;> linarith
    rw [hZ] at hc
    obtain ⟨y, hy, hyc⟩ := mem_cellsOf.1 hc
    refine ⟨y.1, ⟨y, hy, rfl⟩, fun i ↦ ?_⟩
    have h1 := hyc i
    simp only [g] at h1
    split_ifs at h1 ⊢ with hσ
    · push_cast at h1
      exact le_of_mul_le_mul_left ((Nat.le_ceil _).trans (by linarith [h1.1])) hM'
    · exact le_of_mul_le_mul_left (h1.2.trans (Nat.floor_le (hx0 i))) hM'

/-- The coordinate `i` of `x`, or zero if there is none. -/
def pad {α : Type*} [Zero α] (x : Fin n → α) (i : ℕ) : α := if h : i < n then x ⟨i, h⟩ else 0

open Classical in
/-- The certificates of the convex regions. -/
def certs (n M : ℕ) : Finset (Finset (Fin n → Fin (M + 2))) :=
  univ.filter fun A ↦ ∃ f ∈ convexRegions n, cellsOf M f = A

lemma card_le_of_shatters (hn : n ≤ 2) {M w c : ℕ} (hc : 5 * (M + 1) ≤ w * c) (hw : 0 < w)
    (T : Finset (Fin n → Fin (M + 2))) (hT : (certs n M).Shatters T) :
    T.card ≤ 2 * (w * (2 * w + 1) + c + 1) := by
  classical
  let e (a : Fin n → Fin (M + 2)) : ℤ × ℤ :=
    (pad (fun i ↦ ((a i : ℕ) : ℤ)) 0, pad (fun i ↦ ((a i : ℕ) : ℤ)) 1)
  have he : Function.Injective e := by
    intro a b h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    ext i
    obtain ⟨i, hi⟩ := i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa [pad, hi] using h0
    · simpa [pad, hi] using h1
  have hrange : ∀ (a : Fin n → Fin (M + 2)) i, 0 ≤ pad (fun i ↦ ((a i : ℕ) : ℤ)) i ∧
      pad (fun i ↦ ((a i : ℕ) : ℤ)) i ≤ (M + 1 : ℕ) := by
    intro a i
    unfold pad
    split_ifs with h
    · have := (a ⟨i, h⟩).2
      dsimp only
      omega
    · omega
  let π (x : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ := (M * pad x.ofLp 0, M * pad x.ofLp 1)
  have hπ : IsLinearMap ℝ π := by
    constructor
    · intro x y
      ext <;> simp only [π, pad, Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp [mul_add]
    · intro t x
      ext <;> simp only [π, pad, Prod.smul_fst, Prod.smul_snd] <;> split_ifs <;>
        simp [mul_left_comm]
  have hmeets : ∀ (f : cube n → Bool) (a : Fin n → Fin (M + 2)),
      Meets (π '' (Subtype.val '' {x | f x = true})) (e a) ↔ a ∈ cellsOf M f := by
    intro f a
    rw [mem_cellsOf]
    have hco : ∀ (x : cube n) (i : ℕ), (M * pad x.1.ofLp i ∈
        Set.Icc ((pad (fun i ↦ ((a i : ℕ) : ℤ)) i : ℤ) - 1 : ℝ)
          (pad (fun i ↦ ((a i : ℕ) : ℤ)) i : ℤ)) ↔ ∀ h : i < n,
        ((a ⟨i, h⟩ : ℕ) : ℝ) - 1 ≤ M * x.1 ⟨i, h⟩ ∧ M * x.1 ⟨i, h⟩ ≤ (a ⟨i, h⟩ : ℕ) := by
      intro x i
      unfold pad
      by_cases h : i < n <;> simp [h]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h0, h1⟩
      refine ⟨x, hx, fun ⟨i, hi⟩ ↦ ?_⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (hco x 0).1 h0 hi
      · exact (hco x 1).1 h1 hi
    · rintro ⟨x, hx, h⟩
      exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, (hco x 0).2 fun hi ↦ h _, (hco x 1).2 fun hi ↦ h _⟩
  have := card_le_of_separated (Nat.succ_pos M) hc hw (T.image e)
    (fun p hp ↦ by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      exact ⟨hrange a 0, hrange a 1⟩)
    fun p hp ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
      obtain ⟨u, hu, hTu⟩ := hT (erase_subset a T)
      obtain ⟨f, hf, rfl⟩ := (mem_filter.1 hu).2
      refine ⟨_, Convex.is_linear_image hf hπ, ?_, ?_⟩
      · intro q hq hne
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hq
        rw [hmeets]
        have : b ∈ T ∩ cellsOf M f := by
          rw [hTu]
          exact mem_erase.2 ⟨fun h ↦ hne (by rw [h]), hb⟩
        exact (mem_inter.1 this).2
      · rw [hmeets]
        intro h
        have : a ∈ T ∩ cellsOf M f := mem_inter.2 ⟨ha, h⟩
        rw [hTu] at this
        exact (mem_erase.1 this).1 rfl
  rwa [card_image_of_injective _ he] at this

/-- Convex regions are possible in dimension at most two. -/
theorem convexRegions_possible (n : ℕ) (hn : n ≤ 2) (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible (convexRegions n) L R := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * L)
  have hK0 : 0 < K := by exact_mod_cast (by linarith : (0 : ℝ) < K)
  let M (j : ℕ) : ℕ := K * 8 ^ j
  have hM : ∀ j, 0 < M j := fun j ↦ by positivity
  let d (j : ℕ) : ℕ := 2 * (5 * K + 9) * 4 ^ j
  have hempty : ∀ j, cellsOf (M j) (fun _ : cube n ↦ false) ∈ certs n (M j) := fun j ↦
    mem_filter.2 ⟨mem_univ _, _, by simp [convexRegions, convex_empty], rfl⟩
  let Z (j : ℕ) (f : cube n → Bool) : certs n (M j) :=
    if h : cellsOf (M j) f ∈ certs n (M j) then ⟨_, h⟩ else ⟨_, hempty j⟩
  have hZ : ∀ j, ∀ f ∈ convexRegions n, (Z j f).1 = cellsOf (M j) f := fun j f hf ↦ by
    have h : cellsOf (M j) f ∈ certs n (M j) := mem_filter.2 ⟨mem_univ _, f, hf, rfl⟩
    simp only [Z, dite_eq_left h]
  have hcard : ∀ j, (certs n (M j)).card ≤ ((K + 3) ^ 2 * 64 ^ j) ^ d j := by
    intro j
    refine (card_le_of_shatters_le _ (d j) fun T hT ↦ ?_).trans (Nat.pow_le_pow_left ?_ _)
    · have h8 : 8 ^ j = 2 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
      have h4 : 4 ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
      have h1 : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
      refine (card_le_of_shatters hn (w := 2 ^ j) (c := 5 * (K + 1) * 4 ^ j) ?_ (by positivity)
        T hT).trans ?_
      · calc 5 * (M j + 1) ≤ 5 * (K * 8 ^ j + 8 ^ j) := by simp only [M]; omega
          _ = 2 ^ j * (5 * (K + 1) * 4 ^ j) := by rw [h8]; ring
      · simp only [d]
        rw [h4]
        nlinarith
    · have h1 : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
      have h64 : 64 ^ j = 8 ^ j * 8 ^ j := by rw [← mul_pow]; norm_num
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      calc (M j + 2) ^ n + 1 ≤ (M j + 2) ^ 2 + 1 :=
            Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hn) 1
        _ ≤ (M j + 3) ^ 2 := by ring_nf; omega
        _ ≤ ((K + 3) * 8 ^ j) ^ 2 := Nat.pow_le_pow_left (by rw [add_mul]; simp only [M]; omega) 2
        _ = _ := by rw [h64]; ring
  refine possible_of_certifies (convexRegions n) hL ?_ Z (fun j f hf f' hf' h ↦ ?_)
    (fun j ↦ (2 * (5 * K + 9) * (2 * Real.log (K + 3) + Real.log 64)) * (4 ^ j * (j + 1 : ℝ)))
    (fun j ↦ ?_) ?_ R
  · intro s hs
    obtain ⟨K', hK', h⟩ := exists_cells n (S := cube n) (by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2)).subset
        fun x hx ↦ ?_
      have := dist_le_of_coord hn (x := ⟨x, hx⟩) (y := ⟨0, fun i ↦ by simp⟩) zero_le_one
        fun i ↦ by simpa [abs_le] using ⟨by linarith [(hx i).1], (hx i).2⟩
      rwa [Subtype.dist_eq, mul_one] at this) L hL
    obtain ⟨m, hm⟩ := exists_nat_gt (K' / s)
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
    obtain ⟨cell, hcell⟩ := h m (by exact_mod_cast hm0)
    refine ⟨_, fun x ↦ Fintype.equivFin _ (cell x), fun x y hxy ↦ ?_⟩
    refine (hcell x y ((Fintype.equivFin _).injective hxy)).trans ?_
    rw [div_lt_iff₀ hm0]
    rwa [div_lt_iff₀ hs, mul_comm] at hm
  · refine certifies_cellsOf hn hL (hM j) ?_ f hf f' hf' ?_
    · have h8 : (0 : ℝ) < 8 ^ j := by positivity
      have hK1 : (0 : ℝ) < K := by exact_mod_cast hK0
      simp only [M]
      push_cast
      rw [one_div_pow, mul_one_div, mul_div_assoc', div_lt_div_iff₀ (by positivity) h8]
      nlinarith
    · rw [← hZ j f hf, ← hZ j f' hf', h]
  · have h1 : (0 : ℝ) < Fintype.card (certs n (M j)) := by
      rw [Fintype.card_coe]
      exact_mod_cast card_pos.2 ⟨_, hempty j⟩
    have h2 : (Fintype.card (certs n (M j)) : ℝ) ≤ (((K : ℝ) + 3) ^ 2 * 64 ^ j) ^ d j := by
      rw [Fintype.card_coe]
      exact_mod_cast hcard j
    refine (Real.log_le_log h1 h2).trans ?_
    have h3 : 0 ≤ Real.log ((K : ℝ) + 3) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K])
    have h4 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    simp only [d]
    push_cast
    have h5 : 2 * Real.log ((K : ℝ) + 3) + j * Real.log 64 ≤
        (2 * Real.log (K + 3) + Real.log 64) * (j + 1) := by
      nlinarith [mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) j)]
    calc _ ≤ 2 * (5 * (K : ℝ) + 9) * 4 ^ j * ((2 * Real.log (K + 3) + Real.log 64) * (j + 1)) := by
          gcongr
      _ = _ := by ring
  · have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)).add
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    refine (h1.mul_left (2 * (5 * K + 9) * (2 * Real.log (K + 3) + Real.log 64))).congr fun j ↦ ?_
    have h2 : (1 / 2 : ℝ) ^ j = (1 / 8) ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
    rw [h2, pow_one]
    ring

end AskingForHelp

module

public import AskingForHelp.EntropyCriterion
public import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Half-spaces are possible in every dimension

The certificate of a half-space at scale `s` is its trace on a grid with mesh of order `s`. By
Radon's theorem and the Sauer-Shelah lemma the number of traces is polynomial in the size of the
grid.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

variable {n : ℕ}

/-- The point of the cube with coordinates `g i / k`. -/
def gridPoint (n k : ℕ) (g : Fin n → Fin (k + 1)) : cube n :=
  ⟨WithLp.toLp 2 fun i ↦ (g i : ℝ) / k, fun i ↦
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.1 (g i).2)
      (Nat.cast_nonneg _)⟩⟩

lemma exists_near {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    ∃ i : Fin (k + 1), |t - i / k| ≤ 1 / k ∧ w * (i / k) ≤ w * t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ t * k := mul_nonneg ht.1 hk'.le
  have h1 : t * k ≤ k := mul_le_of_le_one_left hk'.le ht.2
  have h2 := Nat.floor_le h0
  have h3 := (Nat.lt_floor_add_one (t * k)).le
  have h4 := Nat.le_ceil (t * k)
  have h5 := (Nat.ceil_lt_add_one h0).le
  have key : ∀ m : ℕ, |t - m / k| = |t * k - m| / k := fun m ↦ by
    rw [← abs_of_pos hk', ← abs_div, abs_of_pos hk']
    congr 1
    field_simp
  rcases le_total 0 w with hw | hw
  · refine ⟨⟨⌊t * k⌋₊, Nat.lt_succ_iff.2 (Nat.floor_le_of_le h1)⟩, ?_, ?_⟩
    · rw [key]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hk').2 h2) hw
  · refine ⟨⟨⌈t * k⌉₊, Nat.lt_succ_iff.2 (Nat.ceil_le.2 h1)⟩, ?_, ?_⟩
    · rw [key]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact mul_le_mul_of_nonpos_left ((le_div_iff₀ hk').2 h4) hw

/-- Near each point of the cube, some grid point is at least as low in a given direction. -/
lemma exists_gridPoint {k : ℕ} (hk : 0 < k) (x : cube n) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ g, dist x (gridPoint n k g) ≤ (n + 1) / k ∧
      inner ℝ w (gridPoint n k g).1 ≤ inner ℝ w x.1 := by
  choose g hg1 hg2 using fun i ↦ exists_near hk (x.2 i) (w i)
  refine ⟨g, ?_, ?_⟩
  · rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, dist (x.1 i) ((gridPoint n k g).1 i) ^ 2 ≤ ∑ _i : Fin n, (1 / k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have := hg1 i
          rw [← Real.dist_eq] at this
          exact pow_le_pow_left₀ dist_nonneg this 2
      _ = n * (1 / k : ℝ) ^ 2 := by simp
      _ ≤ (n + 1) ^ 2 * (1 / k : ℝ) ^ 2 := by
          gcongr
          nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      _ = _ := by ring
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm, mul_comm (x.1 i)]
    exact hg2 i

open Classical in
/-- The grid points at which a policy does `true`. -/
def trace (n k : ℕ) (f : cube n → Bool) : Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter fun g ↦ f (gridPoint n k g) = true

open Classical in
/-- The traces of the half-spaces. -/
def traces (n k : ℕ) : Finset (Finset (Fin n → Fin (k + 1))) :=
  Finset.univ.filter fun u ↦ ∃ f ∈ halfSpaces n, trace n k f = u

lemma card_le_of_shatters_traces {k : ℕ} {s : Finset (Fin n → Fin (k + 1))}
    (hs : (traces n k).Shatters s) : s.card ≤ n + 1 := by
  classical
  by_contra! hlt
  have hdep : ¬ AffineIndependent ℝ fun g : s ↦ (gridPoint n k g).1 := fun h ↦ by
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun g : s ↦ (gridPoint n k g).1))
    rw [finrank_euclideanSpace_fin] at h2
    rw [Fintype.card_coe] at h1
    omega
  obtain ⟨I, p, hp1, hp2⟩ := Convex.radon_partition hdep
  obtain ⟨u, hu, h1⟩ :=
    hs (t := s.filter fun g ↦ ∃ h : g ∈ s, ⟨g, h⟩ ∈ I) (Finset.filter_subset _ _)
  obtain ⟨f, ⟨w, b, a, hf⟩, rfl⟩ := (Finset.mem_filter.1 hu).2
  have hmem : ∀ g : s, f (gridPoint n k g) = true ↔ g ∈ I := fun g ↦ by
    simpa [trace] using Finset.ext_iff.1 h1 g.1
  -- the common point of the two hulls is on both sides of the hyperplane
  obtain ⟨J, J', hJ, hJ', hpJ, hpJ'⟩ : ∃ J J' : Set s, (∀ g ∈ J, f (gridPoint n k g) = a) ∧
      (∀ g ∈ J', f (gridPoint n k g) ≠ a) ∧
      p ∈ convexHull ℝ ((fun g : s ↦ (gridPoint n k g).1) '' J) ∧
      p ∈ convexHull ℝ ((fun g : s ↦ (gridPoint n k g).1) '' J') := by
    cases a with
    | true => exact ⟨I, Iᶜ, fun g ↦ (hmem g).2, fun g hg ↦ mt (hmem g).1 hg, hp1, hp2⟩
    | false =>
      exact ⟨Iᶜ, I, fun g hg ↦ by simpa using mt (hmem g).1 hg,
        fun g hg ↦ by simpa using (hmem g).2 hg, hp2, hp1⟩
  have h2 : p ∈ {y | b ≤ inner ℝ w y} := by
    refine convexHull_min ?_ (convex_halfSpace_ge (innerₛₗ ℝ w).isLinear b) hpJ
    rintro _ ⟨g, hg, rfl⟩
    exact (hf _).1 (hJ g hg)
  have h3 : p ∈ {y | inner ℝ w y < b} := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₛₗ ℝ w).isLinear b) hpJ'
    rintro _ ⟨g, hg, rfl⟩
    exact not_le.1 (mt (hf _).2 (hJ' g hg))
  exact not_lt.2 (show b ≤ inner ℝ w p from h2) h3

/-- The number of traces is polynomial in the number of grid points. -/
lemma card_traces_le (n k : ℕ) : (traces n k).card ≤ (2 * (k + 1) ^ n) ^ (n + 1) := by
  refine (card_le_of_shatters_le _ _ fun _ ↦ card_le_of_shatters_traces).trans
    (Nat.pow_le_pow_left ?_ _)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have := Nat.one_le_pow n (k + 1) (by omega)
  omega

lemma empty_mem_traces (n k : ℕ) : ∅ ∈ traces n k := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ ↦ false, ⟨0, 1, true, by simp⟩, ?_⟩
  simp [trace]

open Classical in
/-- The trace of a half-space, as its certificate. -/
def certificate (n k : ℕ) (f : cube n → Bool) : traces n k :=
  if h : trace n k f ∈ traces n k then ⟨_, h⟩ else ⟨∅, empty_mem_traces n k⟩

lemma certifies_certificate {L s : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k)
    (hs : L * ((n + 1) / k) < s) : Certifies (halfSpaces n) L s (certificate n k) := by
  classical
  intro f hf f' hf' hZ x hx
  have hmem : ∀ f ∈ halfSpaces n, trace n k f ∈ traces n k := fun f hf ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, f, hf, rfl⟩
  simp only [certificate, dite_eq_left (hmem f hf), dite_eq_left (hmem f' hf'),
    Subtype.mk.injEq] at hZ
  have hag : ∀ g, f' (gridPoint n k g) = f (gridPoint n k g) := fun g ↦ by
    have := Finset.ext_iff.1 hZ g
    simp only [trace, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (Bool.eq_iff_iff.2 this).symm
  -- near `x` the policy `f` does the same as at `x`
  have hnear : ∀ g, dist x (gridPoint n k g) ≤ (n + 1) / k → f (gridPoint n k g) = f x := by
    intro g hg
    by_contra hne
    have h1 : f (gridPoint n k g) = !f x := by
      revert hne
      cases f x <;> cases f (gridPoint n k g) <;> simp
    have h2 := cost_le_dist hL f x (gridPoint n k g)
    rw [h1] at h2
    linarith [mul_le_mul_of_nonneg_left hg hL]
  obtain ⟨w, b, a, hw⟩ := hf'
  by_cases hfx : f x = a
  · obtain ⟨g, hg1, hg2⟩ := exists_gridPoint hk x w
    rw [hfx]
    exact (hw x).2 (((hw _).1 ((hag g).trans ((hnear g hg1).trans hfx))).trans hg2)
  · obtain ⟨g, hg1, hg2⟩ := exists_gridPoint hk x (-w)
    rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at hg2
    have h1 : f' x ≠ a := fun h ↦
      hfx ((hnear g hg1).symm.trans ((hag g).symm.trans ((hw _).2 (((hw x).1 h).trans hg2))))
    revert h1 hfx
    cases f' x <;> cases f x <;> cases a <;> simp

/-- The class of half-spaces of the unit cube is possible in every dimension. -/
theorem halfSpaces_possible (n : ℕ) (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible (halfSpaces n) L R := by
  obtain ⟨K, hK⟩ := exists_nat_gt (L * (n + 1))
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 0 < K := by exact_mod_cast hK0
  have hbdd : Bornology.IsBounded (cube n) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := n + 1)).subset
      fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
          exact pow_le_one₀ (hx i).1 (hx i).2
      _ ≤ _ := by simp; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine possible_of_certifies _ hL (fun s hs ↦ ?_) (fun j ↦ certificate n (K * 8 ^ j))
    (fun j ↦ certifies_certificate hL.le (by positivity) ?_)
    (fun j ↦ (n + 1) * (Real.log 2 + n * (Real.log (2 * K) + j * Real.log 8))) (fun j ↦ ?_) ?_ R
  · obtain ⟨M, hM, h⟩ := exists_cells n hbdd L hL
    obtain ⟨j, hj⟩ := exists_nat_gt (M / s)
    have hj0 : (0 : ℝ) < j := lt_of_le_of_lt (by positivity) hj
    obtain ⟨cell, hc⟩ := h j (by exact_mod_cast hj0)
    refine ⟨_, fun x ↦ Fintype.equivFin _ (cell x), fun x y hxy ↦ ?_⟩
    refine (hc x y ((Fintype.equivFin _).injective hxy)).trans ?_
    rw [div_lt_iff₀ hj0]
    rwa [div_lt_iff₀ hs, mul_comm] at hj
  · push_cast
    rw [← mul_div_assoc, one_div, inv_pow, ← one_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (show (0 : ℝ) < 8 by norm_num) j]
  · rw [Fintype.card_coe]
    have h1 : 0 < (traces n (K * 8 ^ j)).card := Finset.card_pos.2 ⟨_, empty_mem_traces _ _⟩
    have h2 : ((traces n (K * 8 ^ j)).card : ℝ) ≤
        (2 * (2 * K * 8 ^ j) ^ n) ^ (n + 1) := by
      refine (Nat.cast_le.2 (card_traces_le n (K * 8 ^ j))).trans ?_
      push_cast
      have h3 : (1 : ℝ) ≤ K * 8 ^ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
      gcongr
      linarith
    refine (Real.log_le_log (by exact_mod_cast h1) h2).trans (le_of_eq ?_)
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  · have h1 := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 8 by norm_num) (by norm_num)
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(1 / 8 : ℝ)‖ < 1 by rw [Real.norm_eq_abs, abs_lt]; norm_num)
    refine ((h1.mul_right ((n + 1) * (Real.log 2 + n * Real.log (2 * K)))).add
      (h2.mul_right ((n + 1) * (n * Real.log 8)))).congr fun j ↦ ?_
    ring

end AskingForHelp

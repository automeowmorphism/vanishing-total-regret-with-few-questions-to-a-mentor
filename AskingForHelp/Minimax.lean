module

public import AskingForHelp.Forest

/-!
# One table for all plays

From the average over finitely many plays we pass to a random table (by separating convex sets),
then to one table (by taking the most likely decision in each entry), and then to all plays at once
(by compactness).
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal

namespace AskingForHelp

variable {X Y : Type*} {H : Set (X → Y)}

/-- If every weighted average of the coordinates is at most `A` at some point of `P`, then some
mixture of points of `P` has all coordinates below `A + ε`. -/
lemma exists_mixture {ι : Type*} [Fintype ι] (P : Set (ι → ℝ)) (hP : P.Nonempty) (A ε : ℝ)
    (hε : 0 < ε)
    (h : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∃ p ∈ P, ∑ i, w i * p i ≤ A) :
    ∃ p ∈ convexHull ℝ P, ∀ i, p i < A + ε := by
  classical
  by_contra! hne
  have hopen : IsOpen {v : ι → ℝ | ∀ i, v i < A + ε} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
  have hconv : Convex ℝ {v : ι → ℝ | ∀ i, v i < A + ε} := by
    simp only [Set.ofPred_forall]
    exact convex_iInter fun i ↦ convex_halfSpace_lt (LinearMap.isLinear (LinearMap.proj i)) _
  obtain ⟨g, u, h1, h2⟩ := geometric_hahn_banach_open hconv hopen (convex_convexHull ℝ P)
    (Set.disjoint_left.2 fun v hv hv' ↦ by
      obtain ⟨i, hi⟩ := hne v hv'
      exact absurd (hv i) (not_lt.2 hi))
  set w : ι → ℝ := fun i ↦ g (Pi.single i 1) with hw
  have hg : ∀ v, g v = ∑ i, w i * v i := fun v ↦ by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Pi.single i (v i) = v i • (Pi.single i 1 : ι → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  -- the weights are not negative
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    by_contra! hi
    set c : ι → ℝ := fun _ ↦ A
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - g c) / (-w i))
    have := h1 (c - (n : ℝ) • Pi.single i 1) fun j ↦ by
      have : 0 ≤ (n : ℝ) * (Pi.single i 1 : ι → ℝ) j :=
        mul_nonneg n.cast_nonneg (by by_cases h : j = i <;> simp [h])
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
      linarith
    rw [map_sub, map_smul, smul_eq_mul] at this
    rw [div_lt_iff₀ (by linarith)] at hn
    change g c - n * w i < u at this
    linarith
  obtain ⟨p₀, hp₀⟩ := hP
  have hW : 0 < ∑ i, w i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hw0 i) fun h0 ↦ ?_
    have hz : ∀ i, w i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hw0 i).1 h0.symm i (Finset.mem_univ i)
    have a1 := h1 (fun _ ↦ A) fun i ↦ by linarith
    have a2 := h2 p₀ (subset_convexHull ℝ P hp₀)
    rw [hg] at a1 a2
    simp only [hz, zero_mul, Finset.sum_const_zero] at a1 a2
    linarith
  obtain ⟨p, hp, hpA⟩ := h (fun i ↦ w i / ∑ j, w j) (fun i ↦ div_nonneg (hw0 i) hW.le)
    (by rw [← Finset.sum_div, div_self hW.ne'])
  have a1 := h1 (fun _ ↦ A + ε / 2) fun i ↦ by linarith
  have a2 := h2 p (subset_convexHull ℝ P hp)
  rw [hg] at a1 a2
  simp only [div_mul_eq_mul_div] at hpA
  rw [← Finset.sum_div, div_le_iff₀ hW] at hpA
  rw [← Finset.sum_mul] at a1
  nlinarith

variable [MetricSpace X] {L q : ℝ}

/-- Taking the most likely decision in each entry of a random table costs at most a factor. -/
lemma exists_majority [Fintype Y] (hq : 0 ≤ q) {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (hc : ∀ k ∈ s, 0 ≤ c k) (hc1 : ∑ k ∈ s, c k = 1) (τ : κ → Table X Y) :
    ∃ σ : Table X Y, ∀ (f : X → Y) (xs : List X),
      pay L q f σ xs ≤ (Fintype.card Y + 1) * ∑ k ∈ s, c k * pay L q f (τ k) xs := by
  classical
  have hex : ∀ h x, ∃ o : Option Y,
      1 ≤ ((Fintype.card Y : ℝ) + 1) * ∑ k ∈ s with τ k h x = o, c k := by
    intro h x
    by_contra! hlt
    have h1 : ∑ o : Option Y, ((Fintype.card Y : ℝ) + 1) * ∑ k ∈ s with τ k h x = o, c k <
        ∑ _o : Option Y, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun o _ ↦ hlt o
    rw [← Finset.mul_sum, Finset.sum_fiberwise, hc1] at h1
    simp at h1
  choose σ hσ using hex
  refine ⟨σ, fun f xs ↦ ?_⟩
  induction xs generalizing σ τ with
  | nil => simp [pay]
  | cons x xs ih =>
    have h1 := ih (fun k h ↦ τ k ((x, f x) :: h)) (fun h ↦ σ ((x, f x) :: h))
      (fun h y ↦ hσ ((x, f x) :: h) y)
    have h2 : payOne L q f x (σ [] x) ≤
        (Fintype.card Y + 1) * ∑ k ∈ s, c k * payOne L q f x (τ k [] x) := by
      calc _ ≤ (((Fintype.card Y : ℝ) + 1) * ∑ k ∈ s with τ k [] x = σ [] x, c k) *
            payOne L q f x (σ [] x) :=
            le_mul_of_one_le_left (payOne_nonneg hq _ _) (hσ [] x)
        _ = (Fintype.card Y + 1) * ∑ k ∈ s with τ k [] x = σ [] x,
            c k * payOne L q f x (τ k [] x) := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [(Finset.mem_filter.1 hk).2]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun k hk _ ↦ mul_nonneg (hc k hk) (payOne_nonneg (f := f) hq x (τ k [] x))
    simp only [pay, mul_add, Finset.sum_add_distrib]
    exact add_le_add h2 h1

/-- Tables that work for finitely many plays at a time give a table for all plays. -/
lemma exists_table_of_finite [Finite Y] (S : Set ((X → Y) × List X)) (B : ℝ)
    (h : ∀ I : Finset ((X → Y) × List X), ↑I ⊆ S →
      ∃ τ : Table X Y, ∀ i ∈ I, pay L q i.1 τ i.2 ≤ B) :
    ∃ τ : Table X Y, ∀ i ∈ S, pay L q i.1 τ i.2 ≤ B := by
  classical
  have h' : ∀ I : Finset S, ∃ τ : Table X Y, ∀ i ∈ I, pay L q i.1.1 τ i.1.2 ≤ B := fun I ↦ by
    obtain ⟨τ, hτ⟩ := h (I.map (Function.Embedding.subtype _)) (by simp)
    exact ⟨τ, fun i hi ↦ hτ i.1 (Finset.mem_map_of_mem _ hi)⟩
  choose τ hτ using h'
  let U : Ultrafilter (Finset S) := Ultrafilter.of atTop
  have hU : ∀ h x, ∃ o : Option Y, ∀ᶠ I in (U : Filter (Finset S)), τ I h x = o := by
    intro h x
    have : ∀ᶠ I in (U : Filter (Finset S)), ∃ o : Option Y, τ I h x = o :=
      Eventually.of_forall fun I ↦ ⟨_, rfl⟩
    exact Ultrafilter.eventually_exists_iff.1 this
  choose σ hσ using hU
  refine ⟨σ, fun i hi ↦ ?_⟩
  have key : ∀ (f : X → Y) (xs : List X) (τ : Finset S → Table X Y) (σ : Table X Y),
      (∀ h x, ∀ᶠ I in (U : Filter (Finset S)), τ I h x = σ h x) →
      ∀ᶠ I in (U : Filter (Finset S)), pay L q f (τ I) xs = pay L q f σ xs := by
    intro f xs
    induction xs with
    | nil => intro τ σ _; exact Eventually.of_forall fun _ ↦ rfl
    | cons x xs ih =>
      intro τ σ hh
      filter_upwards [hh [] x, ih (fun I h ↦ τ I ((x, f x) :: h)) (fun h ↦ σ ((x, f x) :: h))
        fun h y ↦ hh _ y] with I h1 h2
      simp only [pay, h1, h2]
  have h1 := key i.1 i.2 τ σ hσ
  have h2 : ∀ᶠ I in (U : Filter (Finset S)), ({⟨i, hi⟩} : Finset S) ≤ I :=
    (Ultrafilter.of_le atTop) (eventually_ge_atTop _)
  obtain ⟨I, h3, h4⟩ := (h1.and h2).exists
  rw [← h3]
  exact hτ I ⟨i, hi⟩ (Finset.singleton_subset_iff.1 h4)

/-- Some table pays little on every play of length at most `n`. -/
theorem exists_table [Fintype Y] {r : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hD : D H L r ≠ ⊤) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : Table X Y, ∀ f ∈ H, ∀ xs : List X, xs.length ≤ n →
      pay L q f τ xs ≤ (Fintype.card Y + 1) * (2 * r * n + q * (D H L r).toReal + ε) := by
  classical
  set A := 2 * r * n + q * (D H L r).toReal with hA
  have hA0 : 0 ≤ A := by positivity
  suffices ∃ τ : Table X Y, ∀ i ∈ {i : (X → Y) × List X | i.1 ∈ H ∧ i.2.length ≤ n},
      pay L q i.1 τ i.2 ≤ (Fintype.card Y + 1) * (A + ε) by
    obtain ⟨τ, hτ⟩ := this
    exact ⟨τ, fun f hf xs hxs ↦ hτ (f, xs) ⟨hf, hxs⟩⟩
  refine exists_table_of_finite _ _ fun I hI ↦ ?_
  let P : Set (I → ℝ) := Set.range fun (τ : Table X Y) (i : I) ↦ pay L q i.1.1 τ i.1.2
  obtain ⟨p, hp, hpA⟩ := exists_mixture P (Set.range_nonempty_iff_nonempty.2 ⟨fun _ _ ↦ none⟩)
    (A + ε / 2) (ε / 2) (by positivity) fun w hw hw1 ↦ by
    -- round the weights to whole numbers of copies
    obtain ⟨N, hN⟩ := exists_nat_gt (A * I.card / (ε / 2))
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    let m (i : I) : ℕ := ⌈N * w i⌉₊
    obtain ⟨τ, hτ⟩ := exists_table_average (H := H) (L := L) hr hq hD
      (ι := (i : I) × Fin (m i)) (fun j ↦ ⟨j.1.1.1, (hI j.1.2).1⟩) n Finset.univ
      (fun j ↦ j.1.1.2) fun j _ ↦ (hI j.1.2).2
    refine ⟨_, ⟨τ, rfl⟩, ?_⟩
    rw [Fintype.sum_sigma] at hτ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Fintype.card_sigma] at hτ
    have h1 : N * ∑ i, w i * pay L q i.1.1 τ i.1.2 ≤ ∑ i, (m i : ℝ) * pay L q i.1.1 τ i.1.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (pay_nonneg hq _ _)
    have h2 : ((∑ i, m i : ℕ) : ℝ) ≤ N + I.card := by
      push_cast
      calc ∑ i, (m i : ℝ) ≤ ∑ i : I, (N * w i + 1) :=
            Finset.sum_le_sum fun i _ ↦ (Nat.ceil_lt_add_one (by have := hw i; positivity)).le
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1]
            simp
    rw [div_lt_iff₀ (by positivity)] at hN
    have h3 := mul_le_mul_of_nonneg_left h2 hA0
    have : N * ∑ i, w i * pay L q i.1.1 τ i.1.2 ≤ N * (A + ε / 2) := by
      rw [← hA] at hτ
      nlinarith
    exact le_of_mul_le_mul_left this hN0
  rw [mem_convexHull_iff_exists_fintype] at hp
  obtain ⟨κ, _, c, z, hc, hc1, hz, rfl⟩ := hp
  choose τ hτ using hz
  obtain ⟨σ, hσ⟩ := exists_majority (L := L) hq Finset.univ c (fun k _ ↦ hc k) hc1 τ
  refine ⟨σ, fun i hi ↦ (hσ i.1 i.2).trans ?_⟩
  gcongr
  have := hpA ⟨i, hi⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hτ] at this
  linarith

end AskingForHelp

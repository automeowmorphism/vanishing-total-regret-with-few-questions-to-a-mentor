module

public import AskingForHelp.Defs

/-!
# Unit squares of a grid that convex sets of the plane can tell apart

If for each square of a set `T` of grid squares some convex set meets the other squares of `T` and
misses this one, then `T` has few squares.
-/

@[expose] public section

noncomputable section

namespace AskingForHelp

/-- A strictly concave chain of grid points in a box of size `N` has at most about `N ^ (2 / 3)`
points. -/
lemma chain_le {m N w c : ℕ} (hc : 5 * N ≤ w * c) (hw : 0 < w) (k r : ℕ → ℤ)
    (hk : ∀ i j, i < j → j ≤ m → k i < k j) (hk0 : ∀ i ≤ m, 0 ≤ k i ∧ k i ≤ N)
    (hr0 : ∀ i ≤ m, -N ≤ r i ∧ r i ≤ N)
    (hconc : ∀ i j l, i < j → j < l → l ≤ m →
      (k l - k j) * (r j - r i) > (k j - k i) * (r l - r j)) :
    m ≤ w * (2 * w + 1) + c := by
  classical
  let a (i : ℕ) : ℤ := k (i + 1) - k i
  let b (i : ℕ) : ℤ := r (i + 1) - r i
  have ha : ∀ i < m, 0 < a i := fun i hi ↦ sub_pos.2 (hk i (i + 1) (by omega) hi)
  have hslope : ∀ i j, i < j → j < m → b j * a i < b i * a j := by
    intro i j hij hj
    rcases Nat.lt_or_ge (i + 1) j with h | h
    · have h1 := hconc i (i + 1) j (by omega) h hj.le
      have h2 := hconc (i + 1) j (j + 1) h (by omega) hj
      have h3 := hk (i + 1) j h hj.le
      have h4 := ha i (by omega)
      have h5 := ha j hj
      simp only [a, b] at *
      by_contra! h6
      have h7 := mul_le_mul_of_nonneg_left h6 (sub_pos.2 h3).le
      have h8 := mul_lt_mul_of_pos_right h1 h5
      have h9 := mul_lt_mul_of_pos_right h2 h4
      nlinarith
    · obtain rfl : j = i + 1 := by omega
      have h1 := hconc i (i + 1) (i + 1 + 1) (by omega) (by omega) hj
      simp only [a, b]
      linarith
  have hsa : ∑ i ∈ Finset.range m, a i = k m - k 0 := Finset.sum_range_sub k m
  have hsb : ∀ n ≤ m, ∑ i ∈ Finset.range n, |b i| = r n - r 0 ∨
      (0 < n ∧ b (n - 1) < 0 ∧ ∑ i ∈ Finset.range n, |b i| ≤ 2 * N - r 0 - r n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hrn := hr0 n (by omega)
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      have hbn : b n = r (n + 1) - r n := rfl
      rcases ih (by omega) with h | ⟨h0, h1, h2⟩
      · rcases le_or_gt 0 (b n) with h3 | h3
        · left; rw [abs_of_nonneg h3]; linarith
        · right; refine ⟨by omega, h3, ?_⟩; rw [abs_of_neg h3]; linarith
      · have h3 := hslope (n - 1) n (by omega) hn
        have h4 := ha (n - 1) (by omega)
        have h5 := ha n hn
        have h6 : b n < 0 := by
          by_contra! h7
          nlinarith [mul_nonneg h7 h4.le, mul_pos_of_neg_of_neg h1 (neg_lt_zero.2 h5)]
        right; refine ⟨by omega, h6, ?_⟩; rw [abs_of_neg h6]; linarith
  have htot : ∑ i ∈ Finset.range m, (a i + |b i|) ≤ 5 * N := by
    rw [Finset.sum_add_distrib, hsa]
    have h1 := hk0 0 (by omega)
    have h2 := hk0 m le_rfl
    have h3 := hr0 0 (by omega)
    have h4 := hr0 m le_rfl
    rcases hsb m le_rfl with h | ⟨-, -, h⟩ <;> linarith
  -- short steps are distinct vectors, and there are few long steps
  have hshort : ((Finset.range m).filter fun i ↦ a i + |b i| ≤ w).card ≤ w * (2 * w + 1) := by
    have h1 : (Finset.Icc (1 : ℤ) w ×ˢ Finset.Icc (-w : ℤ) w).card = w * (2 * w + 1) := by
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      congr 1 <;> omega
    rw [← h1]
    refine Finset.card_le_card_of_injOn (fun i ↦ (a i, b i)) ?_ ?_
    · intro i hi
      obtain ⟨hi, h2⟩ := Finset.mem_filter.1 hi
      have h3 := ha i (Finset.mem_range.1 hi)
      have h4 := abs_nonneg (b i)
      have h5 := abs_le.1 (show |b i| ≤ w by linarith)
      exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h3, by linarith⟩, Finset.mem_Icc.2 h5⟩
    · intro i hi j hj hij
      have hi := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have hj := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      obtain ⟨h1, h2⟩ := Prod.mk.inj hij
      rcases lt_trichotomy i j with h | h | h
      · have := hslope i j h hj
        rw [h1, h2] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := hslope j i h hi
        rw [h1, h2] at this
        exact absurd this (lt_irrefl _)
  have hlong : ((Finset.range m).filter fun i ↦ ¬a i + |b i| ≤ w).card ≤ c := by
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) hw
    have h1 : ((Finset.range m).filter fun i ↦ ¬a i + |b i| ≤ w).card • (w : ℤ) ≤
        ∑ i ∈ (Finset.range m).filter (fun i ↦ ¬a i + |b i| ≤ w), (a i + |b i|) :=
      Finset.card_nsmul_le_sum _ _ _ fun i hi ↦ (not_le.1 (Finset.mem_filter.1 hi).2).le
    have h2 : ∑ i ∈ (Finset.range m).filter (fun i ↦ ¬a i + |b i| ≤ w), (a i + |b i|) ≤
        ∑ i ∈ Finset.range m, (a i + |b i|) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ ↦
        add_nonneg (ha i (Finset.mem_range.1 hi)).le (abs_nonneg _)
    have h3 := h1.trans (h2.trans htot)
    rw [nsmul_eq_mul, mul_comm] at h3
    exact_mod_cast h3
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range m)
    (fun i ↦ a i + |b i| ≤ w)
  rw [Finset.card_range] at h
  omega

/-- The set `E` meets the closed unit square with upper right corner `p`. -/
def Meets (E : Set (ℝ × ℝ)) (p : ℤ × ℤ) : Prop :=
  ∃ x ∈ E, x.1 ∈ Set.Icc (p.1 - 1 : ℝ) p.1 ∧ x.2 ∈ Set.Icc (p.2 - 1 : ℝ) p.2

/-- The squares of `S` can be missed from below: some convex set meets the other squares and runs
below this one. -/
def MissedBelow (S : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Prop :=
  ∃ E : Set (ℝ × ℝ), Convex ℝ E ∧ (∀ q ∈ S, q ≠ p → Meets E q) ∧
    ∀ x ∈ E, x.1 ∈ Set.Icc (p.1 - 1 : ℝ) p.1 → x.2 < p.2 - 1

lemma interp_lt {u v U V d e : ℝ} (hU : 0 < U) (hu : U ≤ u) (hv0 : 0 ≤ v) (hv : v ≤ V)
    (hd : 0 ≤ d) (h : u * d < e * (u + v)) : U * d < e * (U + V) := by
  have hu0 : 0 < u := hU.trans_le hu
  have he : 0 < e := by
    by_contra! h1
    nlinarith [mul_nonneg hu0.le hd, mul_nonneg (neg_nonneg.2 h1) (add_nonneg hu0.le hv0)]
  have h1 : U * v ≤ u * V := mul_le_mul hu hv hv0 hu0.le
  have h2 := mul_lt_mul_of_pos_left h hU
  have h3 := mul_le_mul_of_nonneg_left h1 he.le
  by_contra! h4
  have h5 := mul_le_mul_of_nonneg_left h4 hu0.le
  nlinarith

/-- Squares that can be missed from below form a strictly concave chain. -/
lemma MissedBelow.concave {S : Finset (ℤ × ℤ)} {p q s : ℤ × ℤ} (hq : MissedBelow S q) (hp : p ∈ S) (hs : s ∈ S)
    (hpq : p.1 < q.1) (hqs : q.1 < s.1) :
    (s.1 - q.1) * (q.2 - p.2) > (q.1 - p.1) * (s.2 - q.2) := by
  obtain ⟨E, hE, hmeet, hlow⟩ := hq
  obtain ⟨x, hx, hx1, hx2⟩ := hmeet p hp (by rintro rfl; exact lt_irrefl _ hpq)
  obtain ⟨y, hy, hy1, hy2⟩ := hmeet s hs (by rintro rfl; exact lt_irrefl _ hqs)
  have h1 : (p.1 : ℝ) + 1 ≤ q.1 := by exact_mod_cast hpq
  have h2 : (q.1 : ℝ) + 1 ≤ s.1 := by exact_mod_cast hqs
  obtain ⟨hx1, hx1'⟩ := hx1
  obtain ⟨hy1, hy1'⟩ := hy1
  have hx2 := hx2.1
  have hy2 := hy2.1
  have hD : 0 < y.1 - x.1 := by linarith
  -- the point of the segment above `X`
  have key : ∀ X : ℝ, q.1 - 1 ≤ X → X ≤ q.1 →
      (y.1 - X) * p.2 + (X - x.1) * s.2 < q.2 * (y.1 - x.1) := by
    intro X hX hX'
    have h3 : 0 ≤ (y.1 - X) / (y.1 - x.1) := div_nonneg (by linarith) hD.le
    have h4 : 0 ≤ (X - x.1) / (y.1 - x.1) := div_nonneg (by linarith) hD.le
    have h5 := hE hx hy h3 h4 (by field_simp; ring)
    have h6 := hlow _ h5 (by
      have : (y.1 - X) / (y.1 - x.1) * x.1 + (X - x.1) / (y.1 - x.1) * y.1 = X := by
        field_simp; ring
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, this]
      exact ⟨hX, hX'⟩)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h6
    have h7 := mul_lt_mul_of_pos_right h6 hD
    have h8 : ((y.1 - X) / (y.1 - x.1) * x.2 + (X - x.1) / (y.1 - x.1) * y.2) * (y.1 - x.1) =
        (y.1 - X) * x.2 + (X - x.1) * y.2 := by field_simp
    rw [h8] at h7
    have h9 := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ y.1 - X by linarith)
    have h10 := mul_le_mul_of_nonneg_left hy2 (show 0 ≤ X - x.1 by linarith)
    linarith
  suffices h : (s.1 - q.1 : ℝ) * (q.2 - p.2) > (q.1 - p.1) * (s.2 - q.2) by exact_mod_cast h
  rcases le_total (p.2 : ℝ) s.2 with h | h
  · have h3 := key q.1 (by linarith) le_rfl
    have h4 := interp_lt (u := q.1 - x.1) (v := y.1 - q.1) (U := q.1 - p.1) (V := s.1 - q.1)
      (d := s.2 - p.2) (e := q.2 - p.2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith
  · have h3 := key (q.1 - 1) le_rfl (by linarith)
    have h4 := interp_lt (u := y.1 - (q.1 - 1)) (v := q.1 - 1 - x.1) (U := s.1 - q.1)
      (V := q.1 - p.1) (d := p.2 - s.2) (e := q.2 - s.2) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

lemma card_le_of_missedBelow {N w c : ℕ} (hc : 5 * N ≤ w * c) (hw : 0 < w) (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 ≤ N) ∧ -N ≤ p.2 ∧ p.2 ≤ N) (hlow : ∀ p ∈ S, MissedBelow S p) :
    S.card ≤ w * (2 * w + 1) + c + 1 := by
  classical
  have hcol : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → ¬p.2 < q.2 := by
    intro p hp q hq h1 h2
    obtain ⟨E, -, hmeet, h⟩ := hlow p hp
    obtain ⟨x, hx, hx1, hx2⟩ := hmeet q hq (by rintro rfl; exact lt_irrefl _ h2)
    have h3 := h x hx (by rwa [h1])
    have h4 : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast h2
    linarith [hx2.1]
  have hinj : Set.InjOn Prod.fst (S : Set (ℤ × ℤ)) := fun p hp q hq h ↦
    Prod.ext h (le_antisymm (not_lt.1 (hcol q hq p hp h.symm)) (not_lt.1 (hcol p hp q hq h)))
  have hcard := Finset.card_image_of_injOn hinj
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · omega
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  let e := (S.image Prod.fst).orderEmbOfFin (hcard.trans hm)
  have he : ∀ i, ∃ p ∈ S, p.1 = e i := fun i ↦
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ _ i)
  choose g hg hge using he
  let f (i : ℕ) : ℤ × ℤ := g (Fin.ofNat (m + 1) i)
  have hf : ∀ i, f i ∈ S := fun i ↦ hg _
  have hmono : ∀ i j, i < j → j ≤ m → (f i).1 < (f j).1 := by
    intro i j hij hj
    simp only [f, hge]
    refine e.strictMono (Fin.lt_def.2 ?_)
    simp only [Fin.val_ofNat]
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have := chain_le (m := m) hc hw (fun i ↦ (f i).1) (fun i ↦ (f i).2) hmono
    (fun i _ ↦ (hS _ (hf i)).1) (fun i _ ↦ (hS _ (hf i)).2) fun i j l hij hjl hl ↦
      (hlow _ (hf j)).concave (hf i) (hf l) (hmono i j hij (by omega)) (hmono j l hjl hl)
  omega

/-- If each square of `T` can be missed by a convex set that meets the others, `T` is small. -/
lemma card_le_of_separated {N w c : ℕ} (hN : 0 < N) (hc : 5 * N ≤ w * c) (hw : 0 < w)
    (T : Finset (ℤ × ℤ)) (hT : ∀ p ∈ T, (0 ≤ p.1 ∧ p.1 ≤ N) ∧ 0 ≤ p.2 ∧ p.2 ≤ N)
    (hsep : ∀ p ∈ T, ∃ E : Set (ℝ × ℝ), Convex ℝ E ∧ (∀ q ∈ T, q ≠ p → Meets E q) ∧ ¬Meets E p) :
    T.card ≤ 2 * (w * (2 * w + 1) + c + 1) := by
  classical
  let flip (p : ℤ × ℤ) : ℤ × ℤ := (p.1, 1 - p.2)
  have hflip : Function.Injective flip := fun p q h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by omega)
  -- the convex set runs below or above the square that it misses
  have hcases : ∀ p ∈ T, MissedBelow T p ∨ MissedBelow (T.image flip) (flip p) := by
    intro p hp
    obtain ⟨E, hE, hmeet, hmiss⟩ := hsep p hp
    by_cases h : ∀ x ∈ E, x.1 ∈ Set.Icc (p.1 - 1 : ℝ) p.1 → x.2 < p.2 - 1
    · exact .inl ⟨E, hE, hmeet, h⟩
    push Not at h
    obtain ⟨y, hy, hy1, hy2⟩ := h
    have hy3 : p.2 < y.2 := by
      by_contra! h
      exact hmiss ⟨y, hy, hy1, hy2, h⟩
    refine .inr ⟨(fun x : ℝ × ℝ ↦ (x.1, -x.2)) '' E, hE.is_linear_image
      ⟨fun a b ↦ by ext <;> simp [add_comm], fun a b ↦ by ext <;> simp⟩, ?_, ?_⟩
    · intro q hq hne
      obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨x, hx, hx1, hx2⟩ := hmeet q hqT fun h ↦ hne (by rw [h])
      refine ⟨_, ⟨x, hx, rfl⟩, hx1, ?_⟩
      simp only [flip, Set.mem_Icc]
      push_cast
      exact ⟨by linarith [hx2.2], by linarith [hx2.1]⟩
    · rintro _ ⟨x, hx, rfl⟩ hx1
      simp only [flip] at hx1 ⊢
      push_cast
      by_contra! hx2
      have hD : 0 < y.2 - x.2 := by linarith
      refine hmiss ⟨_, hE hx hy (a := (y.2 - p.2) / (y.2 - x.2)) (b := (p.2 - x.2) / (y.2 - x.2))
        (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le) (by field_simp; ring),
        ?_, ?_⟩
      · exact convex_Icc _ _ hx1 hy1 (div_nonneg (by linarith) hD.le)
          (div_nonneg (by linarith) hD.le) (by field_simp; ring)
      · have : (y.2 - p.2) / (y.2 - x.2) * x.2 + (p.2 - x.2) / (y.2 - x.2) * y.2 = p.2 := by
          field_simp; ring
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, this]
        exact ⟨by linarith, le_rfl⟩
  have hmono : ∀ {S S' : Finset (ℤ × ℤ)} {p}, S ⊆ S' → MissedBelow S' p → MissedBelow S p :=
    fun h ⟨E, hE, h1, h2⟩ ↦ ⟨E, hE, fun q hq ↦ h1 q (h hq), h2⟩
  have h1 := card_le_of_missedBelow hc hw (T.filter (MissedBelow T))
    (fun p hp ↦ by have := hT p (Finset.mem_filter.1 hp).1; omega)
    fun p hp ↦ hmono (Finset.filter_subset _ _) (Finset.mem_filter.1 hp).2
  have h2 := card_le_of_missedBelow hc hw ((T.filter fun p ↦ ¬MissedBelow T p).image flip)
    (fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      have := hT q (Finset.mem_filter.1 hq).1
      simp only [flip]
      omega)
    fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hq, hq'⟩ := Finset.mem_filter.1 hq
      exact hmono (Finset.image_subset_image (Finset.filter_subset _ _))
        ((hcases q hq).resolve_left hq')
  rw [Finset.card_image_of_injective _ hflip] at h2
  have h := Finset.card_filter_add_card_filter_not (s := T) (MissedBelow T)
  omega

end AskingForHelp

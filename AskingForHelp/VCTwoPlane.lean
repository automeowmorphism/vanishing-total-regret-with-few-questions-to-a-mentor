module

public import AskingForHelp.VCThree

/-!
# A class of VC dimension 2 in two or more dimensions that is not possible

For each `k` the square is cut into `k` columns and `k` rows. A word `w` with letters at most `k` is
read column by column, and the letter `k` stops the word. The policy of `w` does `false` in the
cells below the letters of `w`, but only at the points that know the letters so far, and everywhere
from the column where `w` stops onwards.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

namespace VCTwo

/-! ## Weighted binary trees -/

/-- A binary tree with a policy at each leaf. A node has a point `x`, the probability `p` of the
branch where the label at `x` is `true`, and the two branches. -/
inductive WTree (X : Type*) where
  | leaf (f : X → Bool)
  | node (x : X) (p : ℝ) (t₁ t₀ : WTree X)

namespace WTree

variable {X : Type*}

/-- The average of `φ` over the leaves, where `φ` sees the policy and the points on the way. -/
def avg : WTree X → ((X → Bool) → List X → ℝ) → ℝ
  | leaf f, φ => φ f []
  | node x p t₁ t₀, φ =>
    p * t₁.avg (fun f xs ↦ φ f (x :: xs)) + (1 - p) * t₀.avg (fun f xs ↦ φ f (x :: xs))

/-- A property of all leaves, with the points on the way. -/
def All : WTree X → ((X → Bool) → List X → Prop) → Prop
  | leaf f, P => P f []
  | node x _ t₁ t₀, P => t₁.All (fun f xs ↦ P f (x :: xs)) ∧ t₀.All (fun f xs ↦ P f (x :: xs))

/-- The probabilities are between 0 and 1. -/
def IsProb : WTree X → Prop
  | leaf _ => True
  | node _ p t₁ t₀ => 0 ≤ p ∧ p ≤ 1 ∧ t₁.IsProb ∧ t₀.IsProb

lemma All.imp {t : WTree X} {P Q : (X → Bool) → List X → Prop} (h : ∀ f xs, P f xs → Q f xs)
    (ht : t.All P) : t.All Q := by
  induction t generalizing P Q with
  | leaf f => exact h _ _ ht
  | node x p t₁ t₀ h₁ h₀ =>
    exact ⟨h₁ (fun f xs ↦ h f (x :: xs)) ht.1, h₀ (fun f xs ↦ h f (x :: xs)) ht.2⟩

lemma avg_mono {t : WTree X} (hp : t.IsProb) {φ ψ : (X → Bool) → List X → ℝ}
    (h : t.All fun f xs ↦ φ f xs ≤ ψ f xs) : t.avg φ ≤ t.avg ψ := by
  induction t generalizing φ ψ with
  | leaf f => exact h
  | node x p t₁ t₀ h₁ h₀ =>
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁ h3 h.1) h1)
      (mul_le_mul_of_nonneg_left (h₀ h4 h.2) (by linarith))

lemma avg_congr {t : WTree X} {φ ψ : (X → Bool) → List X → ℝ}
    (h : t.All fun f xs ↦ φ f xs = ψ f xs) : t.avg φ = t.avg ψ := by
  induction t generalizing φ ψ with
  | leaf f => exact h
  | node x p t₁ t₀ h₁ h₀ => simp only [avg, h₁ h.1, h₀ h.2]

lemma avg_const (t : WTree X) (c : ℝ) : (t.avg fun _ _ ↦ c) = c := by
  induction t with
  | leaf f => rfl
  | node x p t₁ t₀ h₁ h₀ => simp only [avg, h₁, h₀]; ring

lemma avg_add (t : WTree X) (φ ψ : (X → Bool) → List X → ℝ) :
    (t.avg fun f xs ↦ φ f xs + ψ f xs) = t.avg φ + t.avg ψ := by
  induction t generalizing φ ψ with
  | leaf f => rfl
  | node x p t₁ t₀ h₁ h₀ => simp only [avg, h₁, h₀]; ring

lemma avg_mul (t : WTree X) (c : ℝ) (φ : (X → Bool) → List X → ℝ) :
    (t.avg fun f xs ↦ c * φ f xs) = c * t.avg φ := by
  induction t generalizing φ with
  | leaf f => rfl
  | node x p t₁ t₀ h₁ h₀ => simp only [avg, h₁, h₀]; ring

lemma avg_sum {ι : Type*} (s : Finset ι) (t : WTree X) (φ : ι → (X → Bool) → List X → ℝ) :
    (t.avg fun f xs ↦ ∑ i ∈ s, φ i f xs) = ∑ i ∈ s, t.avg (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | insert i s hi ih => simp only [Finset.sum_insert hi, avg_add, ih]

variable [MetricSpace X]

/-- At each node the labels are right, and each action costs at least `r` on average. -/
def Good (L r : ℝ) : WTree X → Prop
  | leaf _ => True
  | node x p t₁ t₀ =>
    t₁.All (fun f _ ↦ f x = true) ∧ t₀.All (fun f _ ↦ f x = false) ∧
    (∀ a, r ≤ (node x p t₁ t₀).avg fun f _ ↦ cost L f x a) ∧ t₁.Good L r ∧ t₀.Good L r

/-- Along a good tree every agent pays at least `r` in each round, on average. -/
lemma mul_avg_length_le {L q r : ℝ} (hrq : r ≤ q) (A : Agent X Bool) {t : WTree X}
    (hp : t.IsProb) (ht : t.Good L r) (seen : List (X × Bool × Bool)) :
    r * (t.avg fun _ xs ↦ (xs.length : ℝ)) ≤ t.avg fun f xs ↦ loss L q A f xs seen := by
  induction t generalizing seen with
  | leaf f => simp [avg, loss]
  | node x p t₁ t₀ h₁ h₀ =>
    obtain ⟨hp0, hp1, hp3, hp4⟩ := hp
    obtain ⟨hl₁, hl₀, hc, hg₁, hg₀⟩ := ht
    have hround : ∀ o, r ≤ (node x p t₁ t₀).avg fun f _ ↦ payOne L q f x o := by
      intro o
      cases o with
      | none => simpa [payOne, avg_const] using hrq
      | some a => exact hc a
    have key : ((node x p t₁ t₀).avg fun f xs ↦ loss L q A f xs seen) =
        ∑ o, (A seen x o).toReal * (((node x p t₁ t₀).avg fun f _ ↦ payOne L q f x o) +
          (p * (t₁.avg fun f xs ↦ loss L q A f xs ((x, o.isNone, o.getD true) :: seen)) +
          (1 - p) * t₀.avg fun f xs ↦ loss L q A f xs ((x, o.isNone, o.getD false) :: seen))) := by
      have hb : ∀ (t : WTree X) (b : Bool), t.All (fun f _ ↦ f x = b) →
          (t.avg fun f xs ↦ loss L q A f (x :: xs) seen) =
          ∑ o, (A seen x o).toReal * ((t.avg fun f _ ↦ payOne L q f x o) +
            t.avg fun f xs ↦ loss L q A f xs ((x, o.isNone, o.getD b) :: seen)) := by
        intro t b hb
        simp only [loss]
        rw [avg_sum]
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [avg_mul, avg_add]
        congr 2
        exact avg_congr (hb.imp fun f xs h ↦ by rw [h])
      simp only [avg]
      rw [hb t₁ true hl₁, hb t₀ false hl₀, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun o _ ↦ by ring
    rw [key]
    have hlen : ((node x p t₁ t₀).avg fun _ xs ↦ (xs.length : ℝ)) =
        1 + (p * (t₁.avg fun _ xs ↦ (xs.length : ℝ)) +
          (1 - p) * t₀.avg fun _ xs ↦ (xs.length : ℝ)) := by
      simp only [avg, List.length_cons, Nat.cast_add, Nat.cast_one, avg_add, avg_const]
      ring
    calc _ = ∑ o, (A seen x o).toReal * (r + (p * (r * t₁.avg fun _ xs ↦ (xs.length : ℝ)) +
          (1 - p) * (r * t₀.avg fun _ xs ↦ (xs.length : ℝ)))) := by
          rw [← Finset.sum_mul, PMF.sum_toReal, hlen]; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact add_le_add (hround o) (add_le_add
            (mul_le_mul_of_nonneg_left (h₁ hp3 hg₁ _) hp0)
            (mul_le_mul_of_nonneg_left (h₀ hp4 hg₀ _) (by linarith)))

end WTree

/-! ## The points -/

/-- The number of the point with history `h` in row `i`, at scale `k`. -/
def index (k : ℕ) (h : List ℕ) (i : ℕ) : ℕ := Nat.pair k (Encodable.encode (h, i))

/-- The first coordinate. The small term keeps all points apart. -/
def pos (k : ℕ) (h : List ℕ) (i : ℕ) : ℝ :=
  (h.length + 1 / 2) / k + √2 * (1 / (16 * (index k h i + 1)))

variable {n : ℕ}

/-- The point with history `h` in row `i`, at scale `k`, in the first two coordinates. -/
def pt (n k : ℕ) (h : List ℕ) (i : ℕ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 fun c ↦ if c = 0 then pos k h i else if c = 1 then ((i : ℝ) + 1 / 2) / k else 0

lemma pt_zero (k : ℕ) (h : List ℕ) (i : ℕ) : pt n k h i 0 = pos k h i := by simp [pt]

lemma pt_one (k : ℕ) (h : List ℕ) (i : ℕ) : pt n k h i 1 = ((i : ℝ) + 1 / 2) / k := by simp [pt]

lemma pos_bounds {k : ℕ} (hk : 0 < k) (h : List ℕ) (i : ℕ) :
    (h.length + 1 / 2) / k < pos k h i ∧ pos k h i < (h.length + 5 / 8) / k := by
  have hm : (0 : ℝ) < k := by exact_mod_cast hk
  have hi : (k : ℝ) ≤ index k h i := by exact_mod_cast Nat.left_le_pair _ _
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2' : 0 < √2 := by positivity
  constructor
  · unfold pos
    have : 0 < √2 * (1 / (16 * ((index k h i : ℝ) + 1))) := by positivity
    linarith
  · unfold pos
    have h3 : √2 * (1 / (16 * ((index k h i : ℝ) + 1))) < 1 / 8 / k := by
      rw [mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ < ((h.length : ℝ) + 1 / 2) / k + 1 / 8 / k := by linarith
      _ = _ := by ring

lemma pos_inj {k k' : ℕ} {h h' : List ℕ} {i i' : ℕ} (hp : pos k h i = pos k' h' i') :
    k = k' ∧ h = h' ∧ i = i' := by
  have h2 : (index k h i : ℝ) = index k' h' i' := by
    by_contra hne
    set s : ℚ := 1 / (16 * (index k h i + 1)) with hs
    set s' : ℚ := 1 / (16 * (index k' h' i' + 1)) with hs'
    have hss : s - s' ≠ 0 := by
      intro h0
      apply hne
      have := sub_eq_zero.1 h0
      rw [hs, hs', one_div, one_div, inv_inj] at this
      have : (index k h i : ℚ) = index k' h' i' := by linarith
      exact_mod_cast this
    refine (irrational_sqrt_two.mul_ratCast hss).ne_rat
      ((h'.length + 1 / 2) / k' - (h.length + 1 / 2) / k) ?_
    unfold pos at hp
    rw [hs, hs']
    push_cast
    linarith
  have h3 : index k h i = index k' h' i' := by exact_mod_cast h2
  have := Nat.pair_eq_pair.1 h3
  have h4 := Encodable.encode_injective this.2
  exact ⟨this.1, (Prod.ext_iff.1 h4).1, (Prod.ext_iff.1 h4).2⟩

/-- All points. -/
def dom (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  {x | ∃ k h i, List.length h < k ∧ i < k ∧ x = pt n k h i}

lemma dom_countable : (dom n).Countable := by
  refine (Set.countable_range fun u : ℕ × List ℕ × ℕ ↦ pt n u.1 u.2.1 u.2.2).mono ?_
  rintro _ ⟨k, h, i, -, -, rfl⟩
  exact ⟨(k, h, i), rfl⟩

lemma dom_bounded : Bornology.IsBounded (dom n) := by
  refine (Metric.isBounded_closedBall (x := 0) (r := √(n + 2 : ℕ))).subset ?_
  rintro _ ⟨k, h, i, hh, hi, rfl⟩
  have hk : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hc : ∀ c, ‖pt n k h i c‖ ^ 2 ≤ 1 := by
    intro c
    have h0 : 0 ≤ pt n k h i c ∧ pt n k h i c ≤ 1 := by
      change 0 ≤ (if c = 0 then _ else if c = 1 then _ else (0 : ℝ)) ∧
        (if c = 0 then _ else if c = 1 then _ else (0 : ℝ)) ≤ 1
      have h1 : (h.length : ℝ) + 1 ≤ k := by exact_mod_cast hh
      have h2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
      split_ifs
      · obtain ⟨h3, h4⟩ := pos_bounds hk h i
        refine ⟨(by positivity : (0 : ℝ) ≤ (h.length + 1 / 2) / k).trans h3.le, h4.le.trans ?_⟩
        rw [div_le_one hk']; linarith
      · refine ⟨by positivity, ?_⟩
        rw [div_le_one hk']; linarith
      · simp
    rw [Real.norm_of_nonneg h0.1]
    exact pow_le_one₀ h0.1 h0.2
  calc ∑ c, ‖pt n k h i c‖ ^ 2 ≤ ∑ _c : Fin (n + 2), (1 : ℝ) := Finset.sum_le_sum fun c _ ↦ hc c
    _ = _ := by simp

/-! ## The class -/

/-- The point `x` lies in a cell below a letter of `w` and knows the letters before it. -/
def Below (k : ℕ) (w : List ℕ) (x : dom n) : Prop :=
  ∃ h i c, (h ++ [c]) <+: w ∧ i < c ∧ x.1 = pt n k h i

/-- The point `x` lies in or to the right of a column where `w` stops. -/
def Right (k : ℕ) (w : List ℕ) (x : dom n) : Prop :=
  ∃ u, (u ++ [k]) <+: w ∧ (u.length : ℝ) / k ≤ x.1 0

open Classical in
/-- The policy of the word `w` at scale `k`. -/
def policy (k : ℕ) (w : List ℕ) (x : dom n) : Bool :=
  if Below k w x ∨ Right k w x then false else true

/-- All these policies. -/
def policies (n : ℕ) : Set (dom n → Bool) := {f | ∃ k w, f = policy k w}

lemma policy_eq_false {k : ℕ} {w : List ℕ} {x : dom n} :
    policy k w x = false ↔ Below k w x ∨ Right k w x := by
  unfold policy; split_ifs with h <;> simp [h]

lemma policy_eq_true {k : ℕ} {w : List ℕ} {x : dom n} :
    policy k w x = true ↔ ¬(Below k w x ∨ Right k w x) := by
  unfold policy; split_ifs with h <;> simp [h]

lemma pt_inj {k k' : ℕ} {h h' : List ℕ} {i i' : ℕ} (hp : pt n k h i = pt n k' h' i') :
    k = k' ∧ h = h' ∧ i = i' :=
  pos_inj (by rw [← pt_zero (n := n), hp, pt_zero])

lemma below_iff {k : ℕ} {w h : List ℕ} {i : ℕ} {x : dom n} (hx : x.1 = pt n k h i) :
    Below k w x ↔ ∃ c, (h ++ [c]) <+: w ∧ i < c := by
  constructor
  · rintro ⟨h', i', c, h1, h2, h3⟩
    obtain ⟨-, rfl, rfl⟩ := pt_inj (hx.symm.trans h3)
    exact ⟨c, h1, h2⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨h, i, c, h1, h2, hx⟩

lemma right_iff {k : ℕ} (hk : 0 < k) {w h : List ℕ} {i : ℕ} {x : dom n} (hx : x.1 = pt n k h i) :
    Right k w x ↔ ∃ u, (u ++ [k]) <+: w ∧ u.length ≤ h.length := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h3, h4⟩ := pos_bounds hk h i
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [hx, pt_zero]
  constructor
  · intro h5
    have := h5.trans_lt h4
    rw [div_lt_div_iff_of_pos_right hk'] at this
    have : (u.length : ℝ) < h.length + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · intro h5
    refine le_trans ?_ h3.le
    have : (u.length : ℝ) ≤ h.length := by exact_mod_cast h5
    gcongr
    linarith

/-! ## The VC dimension -/

/-- Being below a letter: two points cannot show all three patterns with some point below. -/
lemma laminar {a b : dom n} {k₁ k₂ k₃ : ℕ} {w₁ w₂ w₃ : List ℕ} (ha₁ : Below k₁ w₁ a)
    (hb₁ : Below k₁ w₁ b) (ha₂ : Below k₂ w₂ a) (hb₂ : ¬Below k₂ w₂ b)
    (ha₃ : ¬Below k₃ w₃ a) (hb₃ : Below k₃ w₃ b) : False := by
  obtain ⟨h, i, c, h1, h2, hxa⟩ := ha₁
  obtain ⟨h', i', c', h1', h2', hxb⟩ := hb₁
  obtain ⟨g, j, d, h3, h4, hxa'⟩ := ha₂
  obtain ⟨rfl, rfl, rfl⟩ := pt_inj (hxa.symm.trans hxa')
  obtain ⟨g', j', d', h3', h4', hxb'⟩ := hb₃
  obtain ⟨rfl, rfl, rfl⟩ := pt_inj (hxb.symm.trans hxb')
  rw [below_iff hxb] at hb₂
  rw [below_iff hxa] at ha₃
  rcases lt_trichotomy h.length h'.length with hl | hl | hl
  · have h5 : (h ++ [c]) <+: h' := List.prefix_of_prefix_length_le h1
      ((List.prefix_append _ _).trans h1') (by simpa using hl)
    exact ha₃ ⟨c, h5.trans ((List.prefix_append _ _).trans h3'), h2⟩
  · have h5 : h = h' := (List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h1)
      ((List.prefix_append _ _).trans h1') hl.le).eq_of_length hl
    subst h5
    rcases le_total i i' with hi | hi
    · exact ha₃ ⟨d', h3', by omega⟩
    · exact hb₂ ⟨d, h3, by omega⟩
  · have h5 : (h' ++ [c']) <+: h := List.prefix_of_prefix_length_le h1'
      ((List.prefix_append _ _).trans h1) (by simpa using hl)
    exact hb₂ ⟨c', h5.trans ((List.prefix_append _ _).trans h3), h2'⟩

lemma vcDim_policies_le : vcDim (policies n) ≤ 2 := by
  classical
  refine vcDim_le fun s hs ↦ ?_
  by_contra! hcard
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨c, hc, hmax⟩ := s.exists_max_image (fun x ↦ x.1 0) hne
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
    (show 1 < (s.erase c).card by rw [Finset.card_erase_of_mem hc]; omega)
  obtain ⟨hac, ha⟩ := Finset.mem_erase.1 ha
  obtain ⟨hbc, hb⟩ := Finset.mem_erase.1 hb
  -- if `c` has the label `true`, the other two have `false` only below a letter
  have key : ∀ k w, policy k w c = true → ∀ x ∈ s, (policy k w x = false ↔ Below k w x) := by
    intro k w h x hx
    rw [policy_eq_false]
    refine or_iff_left ?_
    rintro ⟨u, hu, hux⟩
    exact policy_eq_true.1 h (.inr ⟨u, hu, hux.trans (hmax x hx)⟩)
  obtain ⟨_, ⟨k₁, w₁, rfl⟩, h₁⟩ := hs {c} (by simpa using hc)
  obtain ⟨_, ⟨k₂, w₂, rfl⟩, h₂⟩ := hs {c, b} (by simp [Finset.insert_subset_iff, hc, hb])
  obtain ⟨_, ⟨k₃, w₃, rfl⟩, h₃⟩ := hs {c, a} (by simp [Finset.insert_subset_iff, hc, ha])
  have e₁ := key _ _ ((h₁ c hc).2 (by simp))
  have e₂ := key _ _ ((h₂ c hc).2 (by simp))
  have e₃ := key _ _ ((h₃ c hc).2 (by simp))
  refine laminar (a := a) (b := b) ((e₁ a ha).1 ?_) ((e₁ b hb).1 ?_) ((e₂ a ha).1 ?_)
    (mt (e₂ b hb).2 ?_) (mt (e₃ a ha).2 ?_) ((e₃ b hb).1 ?_)
  · rw [← Bool.not_eq_true, h₁ a ha]; simpa using hac
  · rw [← Bool.not_eq_true, h₁ b hb]; simpa using hbc
  · rw [← Bool.not_eq_true, h₂ a ha]; simp [hac, hab]
  · rw [Bool.not_eq_false, h₂ b hb]; simp
  · rw [Bool.not_eq_false, h₃ a ha]; simp
  · rw [← Bool.not_eq_true, h₃ b hb]; simp [hbc, hab.symm]

lemma two_le_vcDim_policies : 2 ≤ vcDim (policies n) := by
  classical
  let x (j : ℕ) : dom n := ⟨pt n 2 [j] 0, 2, [j], 0, by simp, by simp, rfl⟩
  have hx : ∀ j, (x j).1 = pt n 2 [j] 0 := fun _ ↦ rfl
  have hne : x 0 ≠ x 1 := fun h ↦ by
    have := (pt_inj (congrArg Subtype.val h)).2.1
    simp at this
  have hval : ∀ w j, policy 2 w (x j) = true ↔
      ¬((∃ c, [j, c] <+: w ∧ 0 < c) ∨ ∃ u, (u ++ [2]) <+: w ∧ u.length ≤ 1) := by
    intro w j
    rw [policy_eq_true, below_iff (hx j), right_iff two_pos (hx j)]
    rfl
  have hno : ∀ w : List ℕ, 2 ∉ w → ¬∃ u, (u ++ [2]) <+: w ∧ u.length ≤ 1 := by
    rintro w hw ⟨u, hu, -⟩
    exact hw (hu.subset (by simp))
  have hall : ∀ b₀ b₁ : Bool, ∃ f ∈ policies n, f (x 0) = b₀ ∧ f (x 1) = b₁ := by
    have h1 : ∀ w j, 2 ∉ w → (policy 2 w (x j) = true ↔ ¬∃ c, [j, c] <+: w ∧ 0 < c) := by
      intro w j hw
      rw [hval, or_iff_left (hno w hw)]
    intro b₀ b₁
    cases b₀ <;> cases b₁
    · refine ⟨_, ⟨2, [2], rfl⟩, ?_, ?_⟩ <;>
      · rw [← Bool.not_eq_true, hval, not_not]
        exact .inr ⟨[], by simp, by simp⟩
    · refine ⟨_, ⟨2, [0, 1], rfl⟩, ?_, ?_⟩
      · rw [← Bool.not_eq_true, h1 _ _ (by simp), not_not]
        exact ⟨1, by simp, by simp⟩
      · rw [h1 _ _ (by simp)]
        simp [List.cons_prefix_cons]
    · refine ⟨_, ⟨2, [1, 1], rfl⟩, ?_, ?_⟩
      · rw [h1 _ _ (by simp)]
        simp [List.cons_prefix_cons]
      · rw [← Bool.not_eq_true, h1 _ _ (by simp), not_not]
        exact ⟨1, by simp, by simp⟩
    · refine ⟨_, ⟨2, [], rfl⟩, ?_, ?_⟩ <;>
      · rw [h1 _ _ (by simp)]
        simp
  have := le_vcDim (H := policies n) {x 0, x 1} fun u _ ↦ by
    obtain ⟨f, hf, h0, h1⟩ := hall (decide (x 0 ∈ u)) (decide (x 1 ∈ u))
    refine ⟨f, hf, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simp [h0]
    · rw [Finset.mem_singleton.1 hy]; simp [h1]
  rwa [Finset.card_pair hne] at this

/-! ## Margins -/

lemma abs_sub_le_dist (x y : EuclideanSpace ℝ (Fin (n + 2))) (c : Fin (n + 2)) :
    |x c - y c| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le x y c

/-- A policy that does `true` at the point does so all around it. -/
lemma le_cost_false {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {h w : List ℕ} {i : ℕ}
    (hkh : k ∉ h ++ [i]) (hw : (h ++ [i]) <+: w) {x : dom n} (hx : x.1 = pt n k h i) :
    min 1 L / (4 * k) ≤ cost L (policy k w) x false := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : 0 < min 1 L := lt_min one_pos hL
  obtain ⟨h3, h4⟩ := pos_bounds hk h i
  refine le_cost hL ?_ fun z hz ↦ ?_
  · rw [div_le_one (by positivity)]
    linarith [min_le_left 1 L]
  suffices 1 / (4 * (k : ℝ)) ≤ dist x z by
    calc _ = min 1 L * (1 / (4 * (k : ℝ))) := by ring
      _ ≤ _ := mul_le_mul (min_le_right _ _) this (by positivity) hL.le
  have hzero := abs_sub_le_dist x.1 z.1 0
  have hone := abs_sub_le_dist x.1 z.1 1
  rw [hx, pt_zero] at hzero
  rw [hx, pt_one] at hone
  rw [Subtype.dist_eq, hx]
  rcases policy_eq_false.1 hz with ⟨h', i', c, h5, h6, h7⟩ | ⟨u, h5, h6⟩
  · rw [h7, pt_zero] at hzero
    rw [h7, pt_one] at hone
    rw [h7]
    obtain ⟨h8, h9⟩ := pos_bounds hk h' i'
    rcases lt_trichotomy h.length h'.length with hl | hl | hl
    · refine le_trans ?_ ((neg_le_abs _).trans hzero)
      have : (h.length : ℝ) + 1 ≤ h'.length := by exact_mod_cast hl
      have h10 : ((h.length : ℝ) + 5 / 8) / k + 1 / (4 * k) ≤ (h'.length + 1 / 2) / k := by
        rw [div_add_div _ _ hk'.ne' (by positivity), div_le_div_iff₀ (by positivity) hk']
        nlinarith [mul_pos hk' hk']
      linarith
    · have h10 : h' ++ [c] = h ++ [i] := (List.prefix_of_prefix_length_le h5 hw
        (by simp [hl])).eq_of_length (by simp [hl])
      have h11 := List.append_inj' h10 rfl
      have h12 : c = i := by simpa using h11.2
      refine le_trans ?_ ((le_abs_self _).trans hone)
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : i' + 1 ≤ i)
      rw [← sub_div, div_le_div_iff₀ (by positivity) hk']
      nlinarith
    · refine le_trans ?_ ((le_abs_self _).trans hzero)
      have : (h'.length : ℝ) + 1 ≤ h.length := by exact_mod_cast hl
      have h10 : ((h'.length : ℝ) + 5 / 8) / k + 1 / (4 * k) ≤ (h.length + 1 / 2) / k := by
        rw [div_add_div _ _ hk'.ne' (by positivity), div_le_div_iff₀ (by positivity) hk']
        nlinarith [mul_pos hk' hk']
      linarith
  · have h7 : h.length + 1 ≤ u.length := by
      by_contra! hlt
      have := List.prefix_of_prefix_length_le h5 hw (by simp; omega)
      exact hkh (this.subset (by simp))
    refine le_trans ?_ ((neg_le_abs _).trans hzero)
    have : (h.length : ℝ) + 1 ≤ u.length := by exact_mod_cast h7
    have h10 : ((h.length : ℝ) + 5 / 8) / k + 1 / (4 * k) ≤ u.length / k := by
      rw [div_add_div _ _ hk'.ne' (by positivity), div_le_div_iff₀ (by positivity) hk']
      nlinarith [mul_pos hk' hk']
    linarith

/-- A policy that stops in the column of the point does `false` all around it. -/
lemma le_cost_true {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {h : List ℕ} {i : ℕ}
    {x : dom n} (hx : x.1 = pt n k h i) :
    min 1 L / (4 * k) ≤ cost L (policy k (h ++ [k])) x true := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h3, h4⟩ := pos_bounds hk h i
  refine le_cost hL ?_ fun z hz ↦ ?_
  · rw [div_le_one (by positivity)]
    linarith [min_le_left 1 L]
  suffices 1 / (4 * (k : ℝ)) ≤ dist x z by
    calc _ = min 1 L * (1 / (4 * (k : ℝ))) := by ring
      _ ≤ _ := mul_le_mul (min_le_right _ _) this (by positivity) hL.le
  have hzero := abs_sub_le_dist x.1 z.1 0
  rw [hx, pt_zero] at hzero
  rw [Subtype.dist_eq, hx]
  have h5 : z.1 0 < h.length / k := by
    by_contra! h6
    exact policy_eq_true.1 hz (.inr ⟨h, List.prefix_rfl, h6⟩)
  refine le_trans ?_ ((le_abs_self _).trans hzero)
  have h6 : ((h.length : ℝ) + 1 / 2) / k = h.length / k + 1 / 2 / k := by ring
  have h7 : 1 / (4 * (k : ℝ)) ≤ 1 / 2 / k := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-! ## The trees -/

/-- The point of `pt`, or some other point if there is none. -/
def spt (n k : ℕ) (h : List ℕ) (i : ℕ) : dom n :=
  open Classical in
  if hh : h.length < k ∧ i < k then ⟨pt n k h i, k, h, i, hh.1, hh.2, rfl⟩
  else ⟨pt n 1 [] 0, 1, [], 0, by simp, by simp, rfl⟩

lemma coe_spt {k : ℕ} {h : List ℕ} {i : ℕ} (hh : h.length < k) (hi : i < k) :
    (spt n k h i).1 = pt n k h i := by simp [spt, hh, hi]

/-- One column: show the points `x i`, `x (i + 1)`, ... until the first label `true`, then go on
with `g`. After `j` labels `false` stop. The remaining letters are equally likely. -/
def rows {X : Type*} (x : ℕ → X) (g : ℕ → WTree X) (stop : X → Bool) : ℕ → ℕ → WTree X
  | 0, _ => .leaf stop
  | j + 1, i => .node (x i) (1 / (j + 2)) (g i) (rows x g stop j (i + 1))

/-- The tree for `m` more columns after the letters `h`. -/
def cols (n k : ℕ) : ℕ → List ℕ → WTree (dom n)
  | 0, h => .leaf (policy k h)
  | m + 1, h => rows (spt n k h) (fun i ↦ cols n k m (h ++ [i])) (policy k (h ++ [k])) k 0

section rows

variable {X : Type*} {x : ℕ → X} {g : ℕ → WTree X} {stop : X → Bool}

lemma rows_isProb (hg : ∀ i, (g i).IsProb) (j i : ℕ) : (rows x g stop j i).IsProb := by
  induction j generalizing i with
  | zero => trivial
  | succ j ih =>
    refine ⟨by positivity, ?_, hg i, ih _⟩
    rw [div_le_one (by positivity)]
    linarith [j.cast_nonneg (α := ℝ)]

lemma rows_all {P : (X → Bool) → Prop} (hs : P stop) (j i : ℕ)
    (hg : ∀ i', i ≤ i' → i' < i + j → (g i').All fun f _ ↦ P f) :
    (rows x g stop j i).All fun f _ ↦ P f := by
  induction j generalizing i with
  | zero => exact hs
  | succ j ih =>
    exact ⟨hg i le_rfl (by omega), ih (i + 1) fun i' h1 h2 ↦ hg i' (by omega) (by omega)⟩

lemma rows_length {M : ℕ} (j i : ℕ) (hg : ∀ i, (g i).All fun _ xs ↦ xs.length ≤ M) :
    (rows x g stop j i).All fun _ xs ↦ xs.length ≤ j + M := by
  induction j generalizing i with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    exact ⟨(hg i).imp fun _ _ h ↦ by simp; omega, (ih _).imp fun _ _ h ↦ by simp; omega⟩

/-- The word stops with probability at least `1 / (j + 1)`. -/
lemma le_avg_rows (hg : ∀ i, (g i).IsProb) {φ : (X → Bool) → ℝ} (hφ : ∀ f, 0 ≤ φ f) (j i : ℕ) :
    1 / (j + 1) * φ stop ≤ (rows x g stop j i).avg fun f _ ↦ φ f := by
  induction j generalizing i with
  | zero => simp [rows, WTree.avg]
  | succ j ih =>
    have h1 : 0 ≤ (g i).avg fun f _ ↦ φ f := by
      rw [← (g i).avg_const 0]
      refine WTree.avg_mono (hg i) ?_
      generalize g i = t
      clear ih hg
      induction t with
      | leaf f => exact hφ f
      | node x p t₁ t₀ h₁ h₀ => exact ⟨h₁, h₀⟩
    have h2 : (1 : ℝ) - 1 / (j + 2) = (j + 1) / (j + 2) := by field_simp; ring
    simp only [rows, WTree.avg]
    rw [h2]
    calc 1 / (((j + 1 : ℕ) : ℝ) + 1) * φ stop
        = (j + 1) / (j + 2) * (1 / (j + 1) * φ stop) := by push_cast; field_simp; ring
      _ ≤ (j + 1) / (j + 2) * (rows x g stop j (i + 1)).avg fun f _ ↦ φ f := by
          gcongr; exact ih _
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The mean length of a column and what follows. -/
lemma le_avg_rows_length {δ : ℝ} (hg : ∀ i, δ ≤ (g i).avg fun _ xs ↦ (xs.length : ℝ)) (j i : ℕ) :
    j / 2 + j / (j + 1) * δ ≤ (rows x g stop j i).avg fun _ xs ↦ (xs.length : ℝ) := by
  induction j generalizing i with
  | zero => simp [rows, WTree.avg]
  | succ j ih =>
    have h2 : (1 : ℝ) - 1 / (j + 2) = (j + 1) / (j + 2) := by field_simp; ring
    simp only [rows, WTree.avg, List.length_cons, Nat.cast_add, Nat.cast_one, WTree.avg_add,
      WTree.avg_const]
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left (hg i) (show (0 : ℝ) ≤ 1 / (j + 2) by positivity)
    have h4 := mul_le_mul_of_nonneg_left (ih (i + 1))
      (show (0 : ℝ) ≤ (j + 1) / (j + 2) by positivity)
    have h5 : ((j : ℝ) + 1) / 2 + (j + 1) / (j + 1 + 1) * δ ≤
        1 + 1 / (j + 2) * δ + (j + 1) / (j + 2) * (j / 2 + j / (j + 1) * δ) := by
      have : 1 + 1 / (j + 2) * δ + (j + 1) / (j + 2) * (j / 2 + j / (j + 1) * δ) -
          (((j : ℝ) + 1) / 2 + (j + 1) / (j + 1 + 1) * δ) = 1 / (j + 2) := by
        rw [show (j : ℝ) + 1 + 1 = j + 2 by ring]
        field_simp
        ring
      have h6 : (0 : ℝ) ≤ 1 / (j + 2) := by positivity
      linarith
    have h6 : 1 / ((j : ℝ) + 2) + (j + 1) / (j + 2) = 1 := by field_simp; ring
    linarith

end rows

lemma cols_isProb (k m : ℕ) (h : List ℕ) : (cols n k m h).IsProb := by
  induction m generalizing h with
  | zero => trivial
  | succ m ih => exact rows_isProb (fun i ↦ ih _) _ _

lemma cols_length (k m : ℕ) (h : List ℕ) : (cols n k m h).All fun _ xs ↦ xs.length ≤ m * k := by
  induction m generalizing h with
  | zero => simp [cols, WTree.All]
  | succ m ih =>
    have := rows_length (x := spt n k h) (stop := policy k (h ++ [k])) k 0 fun i ↦ ih (h ++ [i])
    rwa [show (m + 1) * k = k + m * k by ring]

lemma cols_all (k m : ℕ) (h : List ℕ) :
    (cols n k m h).All fun f _ ↦ ∃ w, h <+: w ∧ f = policy k w := by
  induction m generalizing h with
  | zero => exact ⟨h, List.prefix_rfl, rfl⟩
  | succ m ih =>
    refine rows_all (P := fun f ↦ ∃ w, h <+: w ∧ f = policy k w)
      ⟨_, List.prefix_append _ _, rfl⟩ _ _ fun i _ _ ↦ (ih (h ++ [i])).imp ?_
    rintro _ _ ⟨w, hw, rfl⟩
    exact ⟨w, (List.prefix_append _ _).trans hw, rfl⟩

lemma le_avg_cols_length {k : ℕ} (m : ℕ) (h : List ℕ) :
    (k : ℝ) / 2 * (m - m ^ 2 / (k + 1)) ≤ (cols n k m h).avg fun _ xs ↦ (xs.length : ℝ) := by
  induction m generalizing h with
  | zero => simp [cols, WTree.avg]
  | succ m ih =>
    refine le_trans ?_ (le_avg_rows_length (fun i ↦ ih (h ++ [i])) k 0)
    have hk : (0 : ℝ) < k + 1 := by positivity
    have : (k : ℝ) / 2 + k / (k + 1) * (k / 2 * (m - m ^ 2 / (k + 1))) -
        k / 2 * ((m + 1 : ℕ) - ((m + 1 : ℕ) : ℝ) ^ 2 / (k + 1)) =
        k / 2 * ((m + 1) / (k + 1) + m ^ 2 / (k + 1) ^ 2) := by
      push_cast
      field_simp
      ring
    have h2 : (0 : ℝ) ≤ k / 2 * ((m + 1) / (k + 1) + m ^ 2 / (k + 1) ^ 2) := by positivity
    linarith

lemma cols_good {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) (m : ℕ) (h : List ℕ)
    (hm : h.length + m ≤ k) (hh : k ∉ h) :
    (cols n k m h).Good L (min 1 L / (4 * k) / (k + 1)) := by
  induction m generalizing h with
  | zero => trivial
  | succ m ih =>
    set s := min 1 L / (4 * (k : ℝ)) with hs
    have hs0 : 0 ≤ s := div_nonneg (le_min zero_le_one hL.le) (by positivity)
    have hprob : ∀ i, (cols n k m (h ++ [i])).IsProb := fun i ↦ cols_isProb _ _ _
    have main : ∀ j i, i + j = k → (rows (spt n k h) (fun i ↦ cols n k m (h ++ [i]))
        (policy k (h ++ [k])) j i).Good L (s / (k + 1)) := by
      intro j
      induction j with
      | zero => intro i _; trivial
      | succ j ihj =>
        intro i hij
        have hx : (spt n k h i).1 = pt n k h i := coe_spt (by omega) (by omega)
        have hki : k ∉ h ++ [i] := by simp [hh]; omega
        have hj : s / (k + 1) ≤ 1 / ((j + 1 : ℕ) + 1) * s := by
          rw [one_div_mul_eq_div]
          have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : j + 1 ≤ k)
          gcongr
        refine ⟨(cols_all k m _).imp ?_, ?_, ?_, ih _ (by simp; omega) hki, ihj _ (by omega)⟩
        · rintro _ _ ⟨w, hw, rfl⟩
          rw [policy_eq_true, below_iff hx, right_iff hk hx]
          rintro (⟨c, h1, h2⟩ | ⟨u, h1, h2⟩)
          · have h3 := (List.prefix_of_prefix_length_le h1 hw (by simp)).eq_of_length (by simp)
            have h4 : c = i := by simpa using h3
            omega
          · exact hki ((List.prefix_of_prefix_length_le h1 hw (by simp; omega)).subset (by simp))
        · refine rows_all (P := fun f ↦ f (spt n k h i) = false) ?_ _ _ fun i' h1 h2 ↦
            (cols_all k m _).imp ?_
          · rw [policy_eq_false, below_iff hx]
            exact .inl ⟨k, List.prefix_rfl, by omega⟩
          · rintro _ _ ⟨w, hw, rfl⟩
            rw [policy_eq_false, below_iff hx]
            exact .inl ⟨i', hw, by omega⟩
        · intro a
          cases a with
          | true =>
            refine le_trans (hj.trans ?_) (le_avg_rows (x := spt n k h) (g := fun i ↦
              cols n k m (h ++ [i])) (stop := policy k (h ++ [k])) hprob
              (φ := fun f ↦ cost L f (spt n k h i) true) (fun f ↦ cost_nonneg ..) (j + 1) i)
            gcongr
            exact le_cost_true hL hk hx
          | false =>
            simp only [WTree.avg]
            have h1 : s ≤ (cols n k m (h ++ [i])).avg fun f _ ↦ cost L f (spt n k h i) false := by
              rw [← (cols n k m (h ++ [i])).avg_const s]
              refine WTree.avg_mono (hprob i) ((cols_all k m _).imp ?_)
              rintro _ _ ⟨w, hw, rfl⟩
              exact le_cost_false hL hk hki hw hx
            have h2 : 0 ≤ (rows (spt n k h) (fun i ↦ cols n k m (h ++ [i]))
                (policy k (h ++ [k])) j (i + 1)).avg fun f _ ↦ cost L f (spt n k h i) false :=
              le_trans (mul_nonneg (by positivity) (cost_nonneg ..))
                (le_avg_rows hprob (φ := fun f ↦ cost L f (spt n k h i) false)
                  (fun f ↦ cost_nonneg ..) j (i + 1))
            have h3 : (0 : ℝ) ≤ 1 - 1 / (j + 2) := by
              rw [sub_nonneg, div_le_one (by positivity)]
              linarith [j.cast_nonneg (α := ℝ)]
            push_cast at hj
            calc s / (k + 1) ≤ 1 / (j + 2) * s := by
                  rwa [show (j : ℝ) + 1 + 1 = j + 2 by ring] at hj
              _ ≤ 1 / (j + 2) * _ := by gcongr
              _ ≤ _ := le_add_of_nonneg_right (mul_nonneg h3 h2)
    exact main k 0 (by omega)

/-! ## The class is not possible -/

lemma not_possible {L : ℝ} (hL : 0 < L) (R : Regret) : ¬Possible (policies n) L R := by
  rintro ⟨A, e, q, he, hq, h⟩
  -- the horizon for `m` columns at scale `2 m`
  let T (m : ℕ) : ℕ := m * (2 * m)
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (Nat.le_mul_self m).trans
      (Nat.mul_le_mul_left m (by omega))) tendsto_id
  have h0 : Tendsto (fun m ↦ e (T m) + q (T m) / (T m : ℝ)) atTop (𝓝 0) := by
    have := (he.add hq.tendsto_div_nhds_zero).comp hT
    rw [add_zero] at this
    exact this
  have hmin : 0 < min 1 L := lt_min one_pos hL
  have h1 : min 1 L / 48 ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hTm : 0 < T m := by positivity
    have hTr : ((T m : ℕ) : ℝ) = m * (2 * m) := by simp [T]
    set t := cols n (2 * m) m [] with ht
    set r := min 1 L / (4 * ((2 * m : ℕ) : ℝ)) / ((2 * m : ℕ) + 1) with hr
    have hgood : t.Good L r := cols_good hL (by omega) m [] (by simp; omega) (by simp)
    have hrq : r ≤ ((T m : ℕ) : ℝ)⁻¹ := by
      rw [hr, hTr, div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [min_le_left 1 L]
    have h2 := WTree.mul_avg_length_le hrq (A (T m)) (cols_isProb _ _ _) hgood []
    have h3 : (t.avg fun f xs ↦ loss L ((T m : ℕ) : ℝ)⁻¹ (A (T m)) f xs []) ≤
        e (T m) + q (T m) / T m := by
      rw [← t.avg_const (e (T m) + q (T m) / T m)]
      refine WTree.avg_mono (cols_isProb _ _ _) ?_
      have key : ∀ (t : WTree (dom n)) (P Q : (dom n → Bool) → List (dom n) → Prop),
          t.All P → t.All Q → t.All fun f xs ↦ P f xs ∧ Q f xs := by
        intro t
        induction t with
        | leaf f => exact fun _ _ h h' ↦ ⟨h, h'⟩
        | node x p t₁ t₀ h₁ h₀ => exact fun _ _ h h' ↦ ⟨h₁ _ _ h.1 h'.1, h₀ _ _ h.2 h'.2⟩
      refine (key t _ _ (cols_all _ _ _) (cols_length _ _ _)).imp ?_
      rintro _ xs ⟨⟨w, -, rfl⟩, hlen⟩
      have := loss_le_of_bounds hL hTm (h (T m)) (policy (2 * m) w) ⟨_, _, rfl⟩ xs (spt n 1 [] 0)
      rwa [List.take_of_length_le hlen] at this
    refine le_trans ?_ (h2.trans h3)
    have h4 := le_avg_cols_length (n := n) (k := 2 * m) m []
    have hr0 : 0 ≤ r := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hr0)
    have h5 : (m : ℝ) / 2 ≤ m - m ^ 2 / ((2 * m : ℕ) + 1) := by
      have : (m : ℝ) ^ 2 / ((2 * m : ℕ) + 1) ≤ m / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]
        push_cast
        nlinarith
      linarith
    calc min 1 L / 48 ≤ r * (((2 * m : ℕ) : ℝ) / 2 * (m / 2)) := by
          have : r * (((2 * m : ℕ) : ℝ) / 2 * (m / 2)) = min 1 L * (m / (16 * (2 * m + 1))) := by
            rw [hr]; push_cast; field_simp; ring
          rw [this, div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ hmin.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ ≤ _ := by gcongr
  linarith

end VCTwo

/-- In two or more dimensions, some class of VC dimension 2 on a bounded countable set is not
possible. -/
theorem vc_two_not_possible (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded S ∧ S.Countable ∧
      ∃ H : Set (S → Bool), H.Nonempty ∧ vcDim H = 2 ∧
        ∀ L : ℝ, 0 < L → ∀ R, ¬ Possible H L R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨VCTwo.dom n, VCTwo.dom_bounded, VCTwo.dom_countable, VCTwo.policies n, ⟨_, 0, [], rfl⟩,
    le_antisymm VCTwo.vcDim_policies_le VCTwo.two_le_vcDim_policies,
    fun _ hL R ↦ VCTwo.not_possible hL R⟩

end AskingForHelp

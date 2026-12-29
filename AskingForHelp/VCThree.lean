module

public import AskingForHelp.Necessary

/-!
# A class of VC dimension 3 on the unit interval that is not possible

For each length `m` there is a binary tree of points: a point for each word of fewer than `m` bits,
near `(k + 1/2) / m` for a word of `k` bits. The policy of a bit `b` and a word `w` of `m` bits
does `b` everywhere, except at the points on the path of `w` where `w` has the other bit.
-/

@[expose] public section

noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace AskingForHelp

/-! ## VC dimension -/

section VC

variable {X : Type*}

lemma vcDim_le {H : Set (X → Bool)} {d : ℕ}
    (h : ∀ s : Finset X, (∀ u ⊆ s, ∃ f ∈ H, ∀ x ∈ s, f x = true ↔ x ∈ u) → s.card ≤ d) :
    vcDim H ≤ d := by
  refine Set.vcDimSet_le_iff.2 fun s hs ↦ ENat.natCast_le_natCast.2 (h s fun u hu ↦ ?_)
  obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := hs u hu
  exact ⟨f, hf, h⟩

lemma le_vcDim {H : Set (X → Bool)} (s : Finset X)
    (h : ∀ u ⊆ s, ∃ f ∈ H, ∀ x ∈ s, f x = true ↔ x ∈ u) : (s.card : ℕ∞) ≤ vcDim H :=
  Set.card_le_vcDimSet fun u hu ↦ by
    obtain ⟨f, hf, h⟩ := h u hu
    exact ⟨_, ⟨f, hf, rfl⟩, h⟩

end VC

section Questions

variable {X Y : Type*} [MetricSpace X] {H : Set (X → Y)} {L : ℝ}

/-- The same adversary with all payoffs equal to 1. -/
def Adversary.onePayoffs (d : Adversary H L) (hL : 0 ≤ L) : Adversary H L where
  mentor := d.mentor
  mentor_mem := d.mentor_mem
  point := d.point
  payoff _ _ _ := 1
  local_generalization _ x z := by simpa using mul_nonneg hL dist_nonneg

/-- The agent never sees payoffs, so they do not change its questions. -/
lemma expectedQuestions_onePayoffs [Fintype Y] (T : ℕ) (A : Agent X Y) (d : Adversary H L)
    (hL : 0 ≤ L) : expectedQuestions T A (d.onePayoffs hL) = expectedQuestions T A d := by
  unfold expectedQuestions
  generalize ([] : List (Option Y)) = past, ([] : List (X × Bool × Y)) = seen
  induction T generalizing past seen with
  | zero => rfl
  | succ T ih =>
    simp only [expectedTotal, ih]
    rfl

end Questions

namespace VCThree

/-! ## The points -/

/-- The number of the word `u` in the tree of length `m`. -/
def index (m : ℕ) (u : List Bool) : ℕ := Nat.pair m (Encodable.encode u)

/-- The position of the point of the word `u` in the tree of length `m`. The small term keeps all
points apart. -/
def pos (m : ℕ) (u : List Bool) : ℝ :=
  (u.length + 1 / 2) / m + √2 * (1 / (8 * (index m u + 1)))

/-- The point of the word `u` in the tree of length `m`. -/
def pt (m : ℕ) (u : List Bool) : unitInterval := Set.projIcc 0 1 zero_le_one (pos m u)

lemma pos_bounds {m : ℕ} {u : List Bool} (hu : u.length < m) :
    (u.length + 1 / 2) / m < pos m u ∧ pos m u < (u.length + 3 / 4) / m := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt hu
  have hi : (m : ℝ) ≤ index m u := by exact_mod_cast Nat.left_le_pair _ _
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2' : 0 < √2 := by positivity
  constructor
  · unfold pos
    have : 0 < √2 * (1 / (8 * ((index m u : ℝ) + 1))) := by positivity
    linarith
  · unfold pos
    have h3 : √2 * (1 / (8 * ((index m u : ℝ) + 1))) < 1 / 4 / m := by
      rw [mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ < ((u.length : ℝ) + 1 / 2) / m + 1 / 4 / m := by linarith
      _ = _ := by ring

lemma pos_mem {m : ℕ} {u : List Bool} (hu : u.length < m) : pos m u ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt hu
  obtain ⟨h1, h2⟩ := pos_bounds hu
  refine ⟨(by positivity : (0 : ℝ) ≤ (u.length + 1 / 2) / m).trans h1.le, h2.le.trans ?_⟩
  rw [div_le_one hm]
  have : (u.length : ℝ) + 1 ≤ m := by exact_mod_cast hu
  linarith

lemma coe_pt {m : ℕ} {u : List Bool} (hu : u.length < m) : (pt m u : ℝ) = pos m u := by
  rw [pt, Set.projIcc_of_mem _ (pos_mem hu)]

lemma pt_inj {m m' : ℕ} {u u' : List Bool} (hu : u.length < m) (hu' : u'.length < m')
    (h : pt m u = pt m' u') : m = m' ∧ u = u' := by
  have h1 : pos m u = pos m' u' := by rw [← coe_pt hu, ← coe_pt hu', h]
  have h2 : (index m u : ℝ) = index m' u' := by
    by_contra hne
    set s : ℚ := 1 / (8 * (index m u + 1)) with hs
    set s' : ℚ := 1 / (8 * (index m' u' + 1)) with hs'
    have hss : s - s' ≠ 0 := by
      intro h0
      apply hne
      have := sub_eq_zero.1 h0
      rw [hs, hs', one_div, one_div, inv_inj] at this
      have : (index m u : ℚ) = index m' u' := by linarith
      exact_mod_cast this
    refine (irrational_sqrt_two.mul_ratCast hss).ne_rat
      ((u'.length + 1 / 2) / m' - (u.length + 1 / 2) / m) ?_
    unfold pos at h1
    rw [hs, hs']
    push_cast
    linarith
  have h3 : index m u = index m' u' := by exact_mod_cast h2
  have := Nat.pair_eq_pair.1 h3
  exact ⟨this.1, Encodable.encode_injective this.2⟩

lemma dist_pt {m : ℕ} {u u' : List Bool} (hu : u.length < m) (hu' : u'.length < m)
    (h : u.length ≠ u'.length) : 1 / (2 * m) ≤ dist (pt m u) (pt m u') := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt hu
  wlog hlt : u.length < u'.length generalizing u u'
  · rw [dist_comm]
    exact this hu' hu h.symm (by omega)
  obtain ⟨-, h1⟩ := pos_bounds hu
  obtain ⟨h2, -⟩ := pos_bounds hu'
  rw [Subtype.dist_eq, coe_pt hu, coe_pt hu', dist_comm, Real.dist_eq]
  refine le_trans ?_ (le_abs_self _)
  have h3 : (u.length : ℝ) + 1 ≤ u'.length := by exact_mod_cast hlt
  have h4 : ((u.length : ℝ) + 3 / 2) / m ≤ (u'.length + 1 / 2) / m :=
    div_le_div_of_nonneg_right (by linarith) hm.le
  have h5 : ((u.length : ℝ) + 3 / 2) / m - (u.length + 3 / 4) / m = 3 / 4 / m := by ring
  have h6 : 1 / (2 * (m : ℝ)) ≤ 3 / 4 / m := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

/-! ## The class -/

open Classical in
/-- The policy of the bit `b` and the word `w`. -/
def policy (b : Bool) (w : List Bool) (x : unitInterval) : Bool :=
  if ∃ u, (u ++ [!b]) <+: w ∧ x = pt w.length u then !b else b

/-- All these policies. -/
def policies : Set (unitInterval → Bool) := {h | ∃ b w, h = policy b w}

lemma length_lt {u w : List Bool} {c : Bool} (h : (u ++ [c]) <+: w) : u.length < w.length := by
  have := h.length_le
  simp at this
  omega

lemma policy_eq_not {b : Bool} {w : List Bool} {x : unitInterval} :
    policy b w x = !b ↔ ∃ u, (u ++ [!b]) <+: w ∧ x = pt w.length u := by
  unfold policy
  split_ifs with h
  · simpa using h
  · simpa using h

lemma policy_pt {b : Bool} {u v : List Bool} {c : Bool} :
    policy b (u ++ c :: v) (pt (u ++ c :: v).length u) = c := by
  by_cases hc : c = !b
  · subst hc
    exact policy_eq_not.2 ⟨u, ⟨v, by simp⟩, rfl⟩
  · have hc' : c = b := by revert hc; cases b <;> cases c <;> simp
    subst hc'
    by_contra hne
    have : policy c (u ++ c :: v) (pt (u ++ c :: v).length u) = !c := by
      revert hne; generalize policy _ _ _ = y; cases y <;> cases c <;> simp
    obtain ⟨u', h1, h2⟩ := policy_eq_not.1 this
    obtain ⟨-, rfl⟩ := pt_inj (by simp) (length_lt h1) h2
    rw [List.prefix_append_right_inj] at h1
    simp at h1

/-- Where the word agrees with `b`, doing the other action costs at least `1 / (2 m)`. -/
lemma le_cost_policy {b : Bool} {u v : List Bool} :
    1 / (2 * ((u ++ b :: v).length : ℝ)) ≤
      cost 1 (policy b (u ++ b :: v)) (pt (u ++ b :: v).length u) !b := by
  set w := u ++ b :: v with hw
  have hlen : (1 : ℝ) ≤ w.length := by
    have : 1 ≤ w.length := by simp [hw]; omega
    exact_mod_cast this
  refine le_cost one_pos ?_ fun z hz ↦ ?_
  · rw [div_le_one (by positivity)]
    linarith
  · obtain ⟨u', h1, rfl⟩ := policy_eq_not.1 hz
    rw [one_mul]
    refine dist_pt (by simp [hw]) (length_lt h1) fun hl ↦ ?_
    have h2 : u <+: w := ⟨b :: v, rfl⟩
    have h3 : u' = u := by
      have := List.prefix_of_prefix_length_le ((List.prefix_append u' [!b]).trans h1) h2 hl.ge
      exact this.eq_of_length hl.symm
    subst h3
    rw [hw, List.prefix_append_right_inj] at h1
    simp at h1

/-! ## The VC dimension -/

lemma vcDim_policies_le : vcDim policies ≤ 3 := by
  classical
  refine vcDim_le fun s hs ↦ ?_
  -- the points of `s` on the path to `x`
  let E (b : Bool) (x : unitInterval) : Finset unitInterval :=
    s.filter fun x' ↦ ∃ m u u', u.length < m ∧ x = pt m u ∧ x' = pt m u' ∧
      (u' ++ [!b]) <+: (u ++ [!b])
  have key : ∀ b w, s.filter (fun x ↦ policy b w x = !b) ∈ insert ∅ (s.image (E b)) := by
    intro b w
    rcases (s.filter fun x ↦ policy b w x = !b).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ?_)
    have h1 : ∀ x : unitInterval, ∃ u, x ∈ s.filter (fun x ↦ policy b w x = !b) →
        (u ++ [!b]) <+: w ∧ x = pt w.length u := by
      intro x
      by_cases hx : x ∈ s.filter fun x ↦ policy b w x = !b
      · obtain ⟨u, hu⟩ := policy_eq_not.1 (Finset.mem_filter.1 hx).2
        exact ⟨u, fun _ ↦ hu⟩
      · exact ⟨[], fun h ↦ absurd h hx⟩
    choose u hu using h1
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (fun x ↦ (u x).length) h0
    refine ⟨x, (Finset.mem_filter.1 hx).1, ?_⟩
    ext y
    simp only [E, Finset.mem_filter, and_congr_right_iff]
    intro hy
    constructor
    · rintro ⟨m, v, v', hv, hxv, rfl, hvv⟩
      obtain ⟨rfl, rfl⟩ := pt_inj hv (length_lt (hu x hx).1) (hxv.symm.trans (hu x hx).2)
      exact policy_eq_not.2 ⟨v', hvv.trans (hu x hx).1, rfl⟩
    · intro h
      have hy' : y ∈ s.filter fun x ↦ policy b w x = !b := Finset.mem_filter.2 ⟨hy, h⟩
      refine ⟨w.length, u x, u y, length_lt (hu x hx).1, (hu x hx).2, (hu y hy').2, ?_⟩
      refine List.prefix_of_prefix_length_le (hu y hy').1 (hu x hx).1 ?_
      simpa using hmax y hy'
  have hsub : s.powerset ⊆ insert ∅ (s.image (E false)) ∪
      (insert ∅ (s.image (E true))).image fun t ↦ s \ t := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    obtain ⟨_, ⟨b, w, rfl⟩, h⟩ := hs t ht
    cases b with
    | false =>
      refine Finset.mem_union_left _ ?_
      convert key false w using 1
      ext x
      simp only [Finset.mem_filter, Bool.not_false]
      exact ⟨fun hx ↦ ⟨ht hx, (h x (ht hx)).2 hx⟩, fun hx ↦ (h x hx.1).1 hx.2⟩
    | true =>
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, key true w, ?_⟩)
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_filter, Bool.not_true, not_and, Bool.not_eq_false]
      exact ⟨fun hx ↦ (h x hx.1).1 (hx.2 hx.1), fun hx ↦ ⟨ht hx, fun _ ↦ (h x (ht hx)).2 hx⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_powerset] at hcard
  have h1 : ∀ b, (insert ∅ (s.image (E b))).card ≤ s.card + 1 := fun b ↦
    (Finset.card_insert_le _ _).trans (by gcongr; exact Finset.card_image_le)
  have h2 := hcard.trans ((Finset.card_union_le _ _).trans
    (add_le_add (h1 false) (Finset.card_image_le.trans (h1 true))))
  by_contra! h4
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h4
  rw [hk] at h2
  have h5 : k < 2 ^ k := Nat.lt_two_pow_self
  rw [show 3 + 1 + k = k + 4 by ring, pow_add] at h2
  omega

lemma three_le_vcDim_policies : 3 ≤ vcDim policies := by
  classical
  -- the roots of three trees
  have hinj : Function.Injective fun i : Fin 3 ↦ pt (i.1 + 1) [] := fun i j h ↦ by
    have := (pt_inj (by simp) (by simp) h).1
    exact Fin.ext (by omega)
  have hroot : ∀ (b : Bool) (i j : Fin 3),
      policy b ((!b) :: List.replicate i.1 b) (pt (j.1 + 1) []) = if j = i then !b else b := by
    intro b i j
    split_ifs with h
    · subst h
      exact policy_eq_not.2 ⟨[], by simp, by simp⟩
    · by_contra hne
      have h1 : policy b ((!b) :: List.replicate i.1 b) (pt (j.1 + 1) []) = !b := by
        revert hne; generalize policy _ _ _ = y; cases y <;> cases b <;> simp
      obtain ⟨u, h1, h2⟩ := policy_eq_not.1 h1
      have := (pt_inj (by simp) (length_lt h1) h2).1
      simp at this
      exact h (Fin.ext this)
  have hconst : ∀ b x, policy b [] x = b := by
    intro b x
    unfold policy
    rw [ite_eq_right]
    rintro ⟨u, hu, -⟩
    simp at hu
  have hmain : ∀ c : Fin 3 → Bool, ∃ f ∈ policies, ∀ j : Fin 3, f (pt (j.1 + 1) []) = c j := by
    intro c
    have : ∃ b, (∀ j, c j = b) ∨ ∃ i, ∀ j, c j = if j = i then !b else b := by
      revert c; decide
    obtain ⟨b, h | ⟨i, h⟩⟩ := this
    · exact ⟨_, ⟨b, [], rfl⟩, fun j ↦ by rw [hconst, h]⟩
    · exact ⟨_, ⟨b, _, rfl⟩, fun j ↦ by rw [hroot b i j, h]⟩
  have := le_vcDim (H := policies) (Finset.univ.map ⟨_, hinj⟩) fun u _ ↦ by
    obtain ⟨f, hf, h⟩ := hmain fun j ↦ decide (pt (j.1 + 1) [] ∈ u)
    refine ⟨f, hf, fun x hx ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
    simp [h]
  simpa using this

/-! ## The lower bound -/

/-- What an agent pays along the word `v` after the word `u`: `κ / 4` for a question, and `κ` for
the action `!b` where the word has `b`. -/
def bitLoss (κ : ℝ) (A : Agent unitInterval Bool) (m : ℕ) (b : Bool) :
    List Bool → List Bool → List (unitInterval × Bool × Bool) → ℝ
  | _, [], _ => 0
  | u, c :: v, seen => ∑ o, (A seen (pt m u) o).toReal *
      ((if o = none then κ / 4 else 0) + (if o = some !b ∧ c = b then κ else 0) +
        bitLoss κ A m b (u ++ [c]) v ((pt m u, o.isNone, o.getD c) :: seen))

/-- On average over `b` and the word, each round costs at least `κ / 4`. -/
lemma sum_bitLoss {κ : ℝ} (A : Agent unitInterval Bool) (m n : ℕ) (u : List Bool)
    (seen : List (unitInterval × Bool × Bool)) :
    ∑ v : Fin n → Bool, ∑ b, bitLoss κ A m b u (List.ofFn v) seen =
      2 ^ (n + 1) * (n * (κ / 4)) := by
  induction n generalizing u seen with
  | zero => simp [bitLoss]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, bitLoss]
    calc _ = ∑ o, (A seen (pt m u) o).toReal *
          ∑ c : Bool, ∑ v : Fin n → Bool, ∑ b,
            ((if o = none then κ / 4 else 0) + (if o = some !b ∧ c = b then κ else 0) +
            bitLoss κ A m b (u ++ [c]) (List.ofFn v) ((pt m u, o.isNone, o.getD c) :: seen)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Option Bool)))]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Option Bool)))]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ o, (A seen (pt m u) o).toReal * (2 ^ (n + 1 + 1) * ((n + 1) * (κ / 4))) := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          congr 1
          simp_rw [Finset.sum_add_distrib, ih]
          rcases o with _ | _ | _ <;> simp <;> ring
      _ = _ := by
          rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
          push_cast; rfl

/-- The adversary of `b` and `w` walks down the path of `w`. The payoffs are at least `1 / 2`. -/
def adversary (b : Bool) (w : List Bool) : Adversary policies 1 where
  mentor := policy b w
  mentor_mem := ⟨b, w, rfl⟩
  point past := pt w.length (w.take past.length)
  payoff _ x a := ⟨1 - min (1 / 2) (cost 1 (policy b w) x a),
    by linarith [min_le_left (1 / 2) (cost 1 (policy b w) x a)],
    by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) (cost_nonneg (L := 1) (policy b w) x a)]⟩
  local_generalization _ x z := by
    simp only [cost_self, sub_sub_sub_cancel_left]
    rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), sub_zero, abs_of_nonneg
      (le_min (by norm_num) (cost_nonneg ..))]
    exact (min_le_right _ _).trans (cost_le_dist zero_le_one _ x z)

lemma bitLoss_le (A : Agent unitInterval Bool) (b : Bool) (w u v : List Bool) (hw : w = u ++ v)
    (past : List (Option Bool)) (hu : u.length = past.length)
    (seen : List (unitInterval × Bool × Bool)) :
    bitLoss (1 / (2 * w.length)) A w.length b u v seen ≤
      expectedTotal A (adversary b w)
        (fun o m a ↦ (m - a) + 1 / (8 * w.length) * if o = none then 1 else 0)
        v.length past seen := by
  induction v generalizing u past seen with
  | nil => exact le_rfl
  | cons c v ih =>
    have hx : (adversary b w).point past = pt w.length u := by
      change pt w.length (w.take past.length) = _
      rw [← hu, hw, List.take_left]
    have hm : (adversary b w).mentor (pt w.length u) = c := by
      change policy b w _ = c
      rw [hw, policy_pt]
    have hlen : (1 : ℝ) ≤ w.length := by
      have : 1 ≤ w.length := by simp [hw]; omega
      exact_mod_cast this
    simp only [bitLoss, List.length_cons, expectedTotal]
    rw [hx, hm]
    refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine add_le_add ?_ (ih (u ++ [c]) (by simp [hw]) (o :: past) (by simp [hu]) _)
    have hc : cost 1 (policy b w) (pt w.length u) c = 0 := by
      have := cost_self (L := 1) (policy b w) (pt w.length u)
      rwa [show policy b w (pt w.length u) = c from hm] at this
    change _ ≤ (1 - min (1 / 2) (cost 1 (policy b w) (pt w.length u) c)) -
      (1 - min (1 / 2) (cost 1 (policy b w) (pt w.length u) (o.getD c))) + _
    rw [hc, min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    cases o with
    | none =>
      simp only [ite_true, Option.getD_none, hc]
      rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have : (1 : ℝ) / (2 * w.length) / 4 = 1 / (8 * w.length) := by field_simp; norm_num
      rw [this]
      simp
    | some a =>
      have h0 : 0 ≤ min (1 / 2) (cost 1 (policy b w) (pt w.length u) a) :=
        le_min (by norm_num) (cost_nonneg ..)
      by_cases h : a = !b ∧ c = b
      · obtain ⟨rfl, rfl⟩ := h
        have h1 := le_cost_policy (b := c) (u := u) (v := v)
        rw [← hw] at h1
        have h2 : 1 / (2 * (w.length : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have := le_min h2 h1
        simp only [reduceCtorEq, ite_false, and_self, ite_true, Option.getD_some]
        linarith
      · have h' : ¬(some a = some !b ∧ c = b) := by simpa using h
        simp only [reduceCtorEq, ite_false, h', Option.getD_some]
        linarith

/-- If the mentor's payoff is always 1, the additive regret is the smaller one. -/
lemma additive_le_expectedRegret {X Y : Type*} [MetricSpace X] [Fintype Y] {H : Set (X → Y)} {L : ℝ}
    (T : ℕ) (A : Agent X Y) (d : Adversary H L)
    (hm : ∀ past, (d.payoff past (d.point past) (d.mentor (d.point past)) : ℝ) = 1) (R : Regret) :
    ((expectedTotal A d (fun _ m a ↦ m - a) T [] [] : ℝ) : EReal) ≤ expectedRegret T A d R := by
  cases R with
  | additive => exact le_rfl
  | multiplicative μ₀ =>
    rw [expectedRegret]
    split_ifs with hz
    · refine EReal.coe_le_coe_iff.2 ?_
      have h5 := expectedTotal_add_mul A d (fun _ m a ↦ Real.log m - Real.log a)
        (fun _ _ a ↦ if a = 0 then 1 else 0) 1 T [] []
      rw [show expectedTotal A d (fun _ _ a ↦ if a = 0 then 1 else 0) T [] [] = 0 from hz,
        mul_zero, add_zero] at h5
      rw [← h5]
      refine expectedTotal_mono A d (fun past o ↦ ?_) _ _ _
      rw [hm past]
      set a := (d.payoff past (d.point past) (o.getD (d.mentor (d.point past))) : ℝ)
      have ha0 : 0 ≤ a := (d.payoff past (d.point past) _).2.1
      rcases ha0.eq_or_lt with h0 | h0
      · simp [← h0]
      · have := Real.log_le_sub_one_of_pos h0
        simp only [Real.log_one, h0.ne', ite_false, mul_zero]
        linarith
    · exact le_top

theorem lower_bound (T : ℕ) (A : Agent unitInterval Bool) (q : ℝ) (hT : 0 < T)
    (hq : ∀ d : Adversary policies 1, expectedQuestions T A d ≤ q) :
    ∃ d : Adversary policies 1, (∀ past x a, 1 / 2 ≤ (d.payoff past x a : ℝ)) ∧
      ∀ R, d.Allowed R ∧ (((1 - q / T) / 8 : ℝ) : EReal) ≤ expectedRegret T A d R := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum := sum_bitLoss (κ := 1 / (2 * T)) A T T [] []
  -- some `b` and `w` do at least as badly as the average
  obtain ⟨v, b, hv⟩ : ∃ v : Fin T → Bool, ∃ b,
      1 / 8 ≤ bitLoss (1 / (2 * T)) A T b [] (List.ofFn v) [] := by
    by_contra! hlt
    have h1 : ∑ v : Fin T → Bool, ∑ b, bitLoss (1 / (2 * T)) A T b [] (List.ofFn v) [] <
        ∑ _v : Fin T → Bool, ∑ _b : Bool, (1 / 8 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hlt v b
    rw [hsum] at h1
    have h2 : (T : ℝ) * (1 / (2 * T) / 4) = 1 / 8 := by field_simp; norm_num
    rw [h2] at h1
    simp [pow_succ] at h1
    linarith
  set w := List.ofFn v with hw
  have hlen : w.length = T := by simp [hw]
  have h1 := bitLoss_le A b w [] w rfl [] rfl []
  rw [hlen] at h1
  rw [expectedTotal_add_mul] at h1
  have h2 := hq (adversary b w)
  change _ ≤ _ + 1 / (8 * (T : ℝ)) * expectedQuestions T A (adversary b w) at h1
  have hm : ∀ past, ((adversary b w).payoff past ((adversary b w).point past)
      ((adversary b w).mentor ((adversary b w).point past)) : ℝ) = 1 := fun past ↦ by
    change 1 - min (1 / 2) (cost 1 (policy b w) _ (policy b w _)) = 1
    rw [cost_self, min_eq_right (by norm_num), sub_zero]
  refine ⟨adversary b w, fun past x a ↦ ?_, fun R ↦ ⟨?_, ?_⟩⟩
  · change 1 / 2 ≤ 1 - min (1 / 2) (cost 1 (policy b w) x a)
    linarith [min_le_left (1 / 2) (cost 1 (policy b w) x a)]
  · cases R with
    | additive => trivial
    | multiplicative μ₀ => exact fun past ↦ (hm past).symm ▸ μ₀.2.2
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (additive_le_expectedRegret T A _ hm R)
    have h3 : 1 / (8 * (T : ℝ)) * expectedQuestions T A (adversary b w) ≤ 1 / (8 * T) * q := by
      gcongr
    have h4 : (1 - q / T) / 8 = 1 / 8 - 1 / (8 * T) * q := by field_simp
    rw [h4]
    linarith

end VCThree

/-- For some class of VC dimension 3 on the unit interval and `L = 1`, an agent whose expected
number of questions in `T` rounds is at most `q` against every adversary has expected regret at
least `(1 - q / T) / 8` against some adversary. This adversary's payoffs are all at least `1 / 2`,
and it is the same one for both regrets. -/
theorem vc_three_lower_bound :
    ∃ H : Set (unitInterval → Bool), H.Nonempty ∧ vcDim H = 3 ∧
      ∀ (T : ℕ) (A : Agent unitInterval Bool) (q : ℝ), 0 < T →
        (∀ d : Adversary H 1, expectedQuestions T A d ≤ q) →
        ∃ d : Adversary H 1, (∀ past x a, 1 / 2 ≤ (d.payoff past x a : ℝ)) ∧
          ∀ R, d.Allowed R ∧ (((1 - q / T) / 8 : ℝ) : EReal) ≤ expectedRegret T A d R :=
  ⟨VCThree.policies, ⟨_, false, [], rfl⟩,
    le_antisymm VCThree.vcDim_policies_le VCThree.three_le_vcDim_policies, VCThree.lower_bound⟩

/-- Finite VC dimension is not enough: some class of VC dimension 3 on the unit interval is not
possible, for `L = 1`. -/
theorem vc_three_not_possible :
    ∃ H : Set (unitInterval → Bool), H.Nonempty ∧ vcDim H = 3 ∧ ∀ R, ¬ Possible H 1 R := by
  obtain ⟨H, hH, hVC, h⟩ := vc_three_lower_bound
  refine ⟨H, hH, hVC, ?_⟩
  rintro R ⟨A, e, q, he, hq, hA⟩
  -- the bound on the questions has to hold for all adversaries, also those not allowed for `R`
  have hq' : ∀ (T : ℕ) (d : Adversary H 1), expectedQuestions T (A T) d ≤ q T := fun T d ↦ by
    rw [← expectedQuestions_onePayoffs T (A T) d zero_le_one]
    refine (hA T (d.onePayoffs zero_le_one) ?_).2
    cases R with
    | additive => trivial
    | multiplicative μ₀ => exact fun _ ↦ μ₀.2.2
  have h1 : Tendsto (fun T : ℕ ↦ (1 - q T / T) / 8) atTop (𝓝 (1 / 8)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq.tendsto_div_nhds_zero).div_const 8
  have h2 : (1 : ℝ) / 8 ≤ 0 := by
    refine le_of_tendsto_of_tendsto h1 he ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    obtain ⟨d, -, hd⟩ := h T (A T) (q T) hT (hq' T)
    exact EReal.coe_le_coe_iff.1 ((hd R).2.trans (hA T d (hd R).1).1)
  norm_num at h2

end AskingForHelp

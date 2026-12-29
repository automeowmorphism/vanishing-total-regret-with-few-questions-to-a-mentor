module

public import AskingForHelp.Table

/-!
# Tables for finitely many plays

For finitely many plays we build a table together with a forest of balanced trees whose leaves are
the plays, so that the table asks once for each level of the forest.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace AskingForHelp

variable {X Y : Type*} {H : Set (X → Y)}

namespace Tree

/-- The sum of `g` over the policies at the leaves. -/
def leafSum (g : (X → Y) → ℕ) (t : Tree H) : ℕ := (t.leaves.map fun u ↦ g u.1).sum

/-- The sum of the depths of the leaves. -/
def depthSum (t : Tree H) : ℕ := (t.leaves.map Prod.snd).sum

lemma leafSum_leaf (g : (X → Y) → ℕ) (f : H) : (leaf f).leafSum g = g f := by
  simp [leafSum, leaves]

lemma depthSum_leaf (f : H) : (leaf f).depthSum = 0 := by simp [depthSum, leaves]

lemma leafSum_node (g : (X → Y) → ℕ) (x : X) (k : ℕ) (l : Fin (k + 1) → Y)
    (c : Fin (k + 1) → Tree H) : (node x k l c).leafSum g = ∑ i, (c i).leafSum g := by
  simp [leafSum, leaves, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, -List.ofFn_succ]

lemma length_eq_leafSum (t : Tree H) : t.leaves.length = t.leafSum fun _ ↦ 1 := by
  simp [leafSum]

lemma depthSum_node (x : X) (k : ℕ) (l : Fin (k + 1) → Y) (c : Fin (k + 1) → Tree H) :
    (node x k l c).depthSum = ∑ i, ((c i).depthSum + (c i).leaves.length) := by
  simp [depthSum, leaves, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, List.sum_map_add, -List.ofFn_succ]

lemma length_pos (t : Tree H) : 0 < t.leaves.length := by
  induction t with
  | leaf f => simp [leaves]
  | node x k l c ih =>
    rw [length_eq_leafSum, leafSum_node]
    simp_rw [← length_eq_leafSum]
    exact Finset.sum_pos (fun i _ ↦ ih i) Finset.univ_nonempty

lemma forall_of_leafSum_eq_zero {p : (X → Y) → Prop} [DecidablePred p] {t : Tree H}
    (h : t.leafSum (fun f ↦ if p f then 0 else 1) = 0) : ∀ u ∈ t.leaves, p u.1 := by
  intro u hu
  have := List.sum_eq_zero_iff.1 h _ (List.mem_map_of_mem hu)
  by_contra hp
  simp [hp] at this

variable [MetricSpace X] {L r : ℝ}

/-- Joining a nonempty family of labelled trees at a new root. -/
lemma exists_node (x : X) (M : Multiset (Y × Tree H)) (hM : M ≠ 0) :
    ∃ t : Tree H, (∀ g, t.leafSum g = (M.map fun p ↦ p.2.leafSum g).sum) ∧
      t.depthSum = (M.map fun p ↦ p.2.depthSum).sum + t.leafSum (fun _ ↦ 1) ∧
      ((∀ p ∈ M, p.2.Balanced L r ∧ ∀ u ∈ p.2.leaves, u.1 x = p.1) →
        (∀ a, t.leafSum (fun _ ↦ 1) ≤ t.leafSum fun f ↦ ⌊cost L f x a / r⌋₊) →
        t.Balanced L r) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep M
  obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by rintro rfl; exact hM rfl)
  have key : ∀ φ : Y × Tree H → ℕ,
      ∑ i : Fin (l.length + 1), φ ((p :: l).get i) = ((p :: l).map φ).sum := fun φ ↦ by
    rw [← List.sum_ofFn]
    congr 1
    exact (List.map_ofFn (f := (p :: l).get) (g := φ)).symm.trans (by rw [List.ofFn_get])
  refine ⟨node x l.length (fun i ↦ ((p :: l).get i).1) (fun i ↦ ((p :: l).get i).2), ?_, ?_, ?_⟩
  · intro g
    rw [leafSum_node, key fun p ↦ p.2.leafSum g]
    rfl
  · rw [depthSum_node, Finset.sum_add_distrib, key fun p ↦ p.2.depthSum, leafSum_node]
    simp_rw [length_eq_leafSum]
    rfl
  · intro h1 h2
    have h1 := fun i : Fin (l.length + 1) ↦ h1 _ (List.get_mem (p :: l) i)
    refine ⟨fun i ↦ (h1 i).2, fun a ↦ ?_, fun i ↦ (h1 i).1⟩
    rw [length_eq_leafSum]
    exact h2 a

/-- A balanced tree has mean depth at most `D`. -/
lemma depthSum_le {t : Tree H} (ht : t.Balanced L r) (hD : D H L r ≠ ⊤) :
    (t.depthSum : ℝ) ≤ (D H L r).toReal * t.leaves.length := by
  have h : t.meanDepth ≤ D H L r := le_iSup₂_of_le t ht le_rfl
  have hl : (t.leaves.length : ℝ≥0∞) ≠ 0 := by exact_mod_cast t.length_pos.ne'
  unfold meanDepth at h
  rw [ENNReal.div_le_iff hl (ENNReal.natCast_ne_top _)] at h
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hD (ENNReal.natCast_ne_top _)) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this

end Tree

variable [MetricSpace X] {L r q : ℝ}

/-- One step: the plays in `I` all start at `x`, and the plays with label `y` there already have a
forest `F y`. -/
lemma exists_step [Fintype Y] (hr : 0 < r) {ι : Type*} (I : Finset ι) (f : ι → H)
    (x : X) (F : Y → Multiset (Tree H)) (hF : ∀ y, ∀ t ∈ F y, t.Balanced L r)
    (hg : ∀ y g, ((F y).map (Tree.leafSum g)).sum =
      open Classical in ∑ i ∈ I with (f i).1 x = y, g (f i)) :
    ∃ (o : Option Y) (G : Multiset (Tree H)), (∀ t ∈ G, t.Balanced L r) ∧
      (∀ g, (G.map (Tree.leafSum g)).sum = ∑ i ∈ I, g (f i)) ∧
      ∑ i ∈ I, payOne L q (f i) x o + q * ∑ y, (((F y).map Tree.depthSum).sum : ℕ) ≤
        2 * r * I.card + q * ((G.map Tree.depthSum).sum : ℕ) := by
  classical
  have hsum : ∀ g : (X → Y) → ℕ,
      ∑ y, ((F y).map (Tree.leafSum g)).sum = ∑ i ∈ I, g (f i) := fun g ↦ by
    simp_rw [hg]
    convert Finset.sum_fiberwise I (fun i ↦ (f i).1 x) fun i ↦ g (f i)
  by_cases hb : ∀ a, I.card ≤ ∑ i ∈ I, ⌊cost L (f i).1 x a / r⌋₊
  · rcases I.eq_empty_or_nonempty with rfl | hI
    · refine ⟨none, ∑ y, F y, ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨y, -, hy⟩ := Multiset.mem_sum.1 ht
        exact hF y t hy
      · intro g
        rw [← hsum g, ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom,
          map_sum]
      · rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
        simp
    · set M : Multiset (Y × Tree H) := ∑ y, (F y).map fun t ↦ (y, t) with hMdef
      have hMs : ∀ φ : Tree H → ℕ, (M.map fun p ↦ φ p.2).sum = ∑ y, ((F y).map φ).sum := by
        intro φ
        rw [hMdef, ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom,
          map_sum]
        simp
      have hM : M ≠ 0 := by
        intro h0
        have := hMs (Tree.leafSum fun _ ↦ 1)
        rw [hsum] at this
        simp [h0] at this
        exact hI.card_pos.ne this
      obtain ⟨t, h1, h2, h3⟩ := Tree.exists_node (L := L) (r := r) x M hM
      have h1' : ∀ g, t.leafSum g = ∑ i ∈ I, g (f i) := fun g ↦ by
        rw [h1, hMs (Tree.leafSum g), hsum]
      refine ⟨none, {t}, ?_, ?_, ?_⟩
      · intro s hs
        rw [Multiset.mem_singleton] at hs
        subst hs
        refine h3 ?_ fun a ↦ ?_
        · intro p hp
          obtain ⟨y, -, hy⟩ := Multiset.mem_sum.1 hp
          obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
          refine ⟨hF y t ht, Tree.forall_of_leafSum_eq_zero (p := fun f ↦ f x = y) ?_⟩
          have := hg y fun f ↦ if f x = y then 0 else 1
          rw [Finset.sum_eq_zero (fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2])] at this
          exact Multiset.sum_eq_zero_iff.1 this _ (Multiset.mem_map_of_mem _ ht)
        · rw [h1', h1']
          simpa using hb a
      · simpa using h1'
      · rw [Multiset.map_singleton, Multiset.sum_singleton, h2, hMs Tree.depthSum, h1']
        have : 0 ≤ 2 * r * (I.card : ℝ) := by positivity
        simp [payOne, mul_add]
        linarith
  · push Not at hb
    obtain ⟨a, ha⟩ := hb
    refine ⟨some a, ∑ y, F y, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨y, -, hy⟩ := Multiset.mem_sum.1 ht
      exact hF y t hy
    · intro g
      rw [← hsum g, ← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom,
        map_sum]
    · rw [← Multiset.coe_mapAddMonoidHom, map_sum, ← Multiset.coe_sumAddMonoidHom, map_sum]
      have h1 : ∑ i ∈ I, payOne L q (f i).1 x (some a) ≤ 2 * r * I.card := by
        calc ∑ i ∈ I, payOne L q (f i).1 x (some a)
            ≤ ∑ i ∈ I, r * ((⌊cost L (f i).1 x a / r⌋₊ : ℝ) + 1) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have := (Nat.lt_floor_add_one (cost L (f i).1 x a / r)).le
              rw [div_le_iff₀ hr] at this
              simpa [payOne, mul_comm] using this
          _ = r * ((∑ i ∈ I, ⌊cost L (f i).1 x a / r⌋₊ : ℕ) + I.card) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              simp
          _ ≤ r * (I.card + I.card) := by
              gcongr
          _ = _ := by ring
      have h2 : ((∑ y, ((F y).map Tree.depthSum).sum : ℕ) : ℝ) =
          ∑ y, (((F y).map Tree.depthSum).sum : ℝ) := by push_cast; rfl
      simp only [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom]
      push_cast
      linarith

/-- For finitely many plays of length at most `n` there are a table and a forest of balanced trees,
whose leaves are the plays, such that the table pays little apart from its questions, and asks at
most once for each level of the forest. -/
lemma exists_table_forest [Fintype Y] (hr : 0 < r) {ι : Type*} (f : ι → H) (n : ℕ)
    (I : Finset ι) (xs : ι → List X) (hn : ∀ i ∈ I, (xs i).length ≤ n) :
    ∃ (τ : Table X Y) (F : Multiset (Tree H)), (∀ t ∈ F, t.Balanced L r) ∧
      (∀ g, (F.map (Tree.leafSum g)).sum = ∑ i ∈ I, g (f i)) ∧
      ∑ i ∈ I, pay L q (f i).1 τ (xs i) ≤
        2 * r * n * I.card + q * ((F.map Tree.depthSum).sum : ℕ) := by
  classical
  induction n generalizing I xs with
  | zero =>
    refine ⟨fun _ _ ↦ none, I.val.map fun i ↦ .leaf (f i), ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      trivial
    · intro g
      simp [Multiset.map_map, Tree.leafSum_leaf]
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 (hn i hi))]; rfl]
      simp [Multiset.map_map, Tree.depthSum_leaf]
  | succ n ih =>
    -- the plays that start at `x`
    let J (x : X) : Finset ι := I.filter fun i ↦ (xs i).head? = some x
    have hJ : ∀ x i, i ∈ J x → xs i = x :: (xs i).tail := by
      intro x i hi
      have := (Finset.mem_filter.1 hi).2
      cases h : xs i <;> simp_all
    choose τ F hF hg hp using fun (x : X) (y : Y) ↦ ih ((J x).filter fun i ↦ (f i).1 x = y)
      (fun i ↦ (xs i).tail) (fun i hi ↦ by
        have := hn i (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
        simp only [List.length_tail]; omega)
    choose o G hG hGg hGp using fun x ↦ exists_step (L := L) (q := q) hr (J x) f x (F x) (hF x)
      (fun y g ↦ by convert hg x y g)
    -- the first points
    let P : Finset X := (I.image fun i ↦ (xs i).head?).eraseNone
    let I₀ : Finset ι := I.filter fun i ↦ (xs i).head? = none
    have split : ∀ {M : Type} [AddCommMonoid M] (φ : ι → M),
        ∑ i ∈ I, φ i = ∑ i ∈ I₀, φ i + ∑ x ∈ P, ∑ i ∈ J x, φ i := by
      intro M _ φ
      rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ (xs i).head? = none)]
      congr 1
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_biUnion, P, J, Finset.mem_eraseNone,
          Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h2
          exact ⟨x, ⟨i, h1, hx⟩, h1, hx⟩
        · rintro ⟨x, -, h1, h2⟩
          exact ⟨h1, by simp [h2]⟩
      · intro x _ x' _ hne
        refine Finset.disjoint_left.2 fun i hi hi' ↦ hne ?_
        have h1 := (Finset.mem_filter.1 hi).2
        have h2 := (Finset.mem_filter.1 hi').2
        exact Option.some_injective _ (h1.symm.trans h2)
    refine ⟨fun h x ↦ match h with
      | [] => o x
      | (x', y) :: h => τ x' y h x,
      I₀.val.map (fun i ↦ .leaf (f i)) + ∑ x ∈ P, G x, ?_, ?_, ?_⟩
    · intro t ht
      rcases Multiset.mem_add.1 ht with ht | ht
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
        trivial
      · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 ht
        exact hG x t hx
    · intro g
      rw [split, Multiset.map_add, Multiset.sum_add, ← Multiset.coe_mapAddMonoidHom, map_sum,
        ← Multiset.coe_sumAddMonoidHom, map_sum]
      simp only [Multiset.coe_mapAddMonoidHom, Multiset.coe_sumAddMonoidHom, hGg]
      simp [Multiset.map_map, Tree.leafSum_leaf]
    · have h0 : ∑ i ∈ I₀, pay L q (f i).1 (fun h x ↦ match h with
          | [] => o x
          | (x', y) :: h => τ x' y h x) (xs i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [List.head?_eq_none_iff.1 (Finset.mem_filter.1 hi).2]
        rfl
      have h1 : ∀ x, ∑ i ∈ J x, pay L q (f i).1 (fun h x ↦ match h with
          | [] => o x
          | (x', y) :: h => τ x' y h x) (xs i) ≤
          2 * r * (n + 1) * (J x).card + q * (((G x).map Tree.depthSum).sum : ℕ) := by
        intro x
        have hcard : ∑ y, ((J x).filter fun i ↦ (f i).1 x = y).card = (J x).card :=
          (Finset.card_eq_sum_card_fiberwise (f := fun i ↦ (f i).1 x)
            fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)).symm
        calc _ = ∑ i ∈ J x, (payOne L q (f i).1 x (o x) +
              pay L q (f i).1 (τ x ((f i).1 x)) (xs i).tail) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              conv_lhs => rw [hJ x i hi]
              rfl
          _ = ∑ i ∈ J x, payOne L q (f i).1 x (o x) +
              ∑ y, ∑ i ∈ J x with (f i).1 x = y, pay L q (f i).1 (τ x y) (xs i).tail := by
              rw [Finset.sum_add_distrib]
              congr 1
              rw [← Finset.sum_fiberwise (J x) fun i ↦ (f i).1 x]
              refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.1 hi).2]
          _ ≤ ∑ i ∈ J x, payOne L q (f i).1 x (o x) +
              ∑ y, (2 * r * n * ((J x).filter fun i ↦ (f i).1 x = y).card +
                q * (((F x y).map Tree.depthSum).sum : ℕ)) := by
              gcongr with y
              exact hp x y
          _ = (∑ i ∈ J x, payOne L q (f i).1 x (o x) +
              q * ∑ y, (((F x y).map Tree.depthSum).sum : ℕ)) + 2 * r * n * (J x).card := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum,
                hcard]
              push_cast
              ring
          _ ≤ _ := by linarith [hGp x]
      have hc : (I.card : ℝ) = I₀.card + ∑ x ∈ P, ((J x).card : ℝ) := by
        have := split (M := ℕ) fun _ ↦ 1
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
        exact_mod_cast this
      have hd : (((I₀.val.map (fun i ↦ (Tree.leaf (f i) : Tree H)) + ∑ x ∈ P, G x).map
          Tree.depthSum).sum : ℕ) = ∑ x ∈ P, ((G x).map Tree.depthSum).sum := by
        rw [Multiset.map_add, Multiset.sum_add, ← Multiset.coe_mapAddMonoidHom, map_sum,
          ← Multiset.coe_sumAddMonoidHom, map_sum]
        simp [Multiset.map_map, Tree.depthSum_leaf]
      rw [split, h0, zero_add, hd]
      calc _ ≤ ∑ x ∈ P, (2 * r * (n + 1) * (J x).card +
            q * (((G x).map Tree.depthSum).sum : ℕ)) := Finset.sum_le_sum fun x _ ↦ h1 x
        _ = 2 * r * (n + 1) * ∑ x ∈ P, ((J x).card : ℝ) +
            q * (∑ x ∈ P, ((G x).map Tree.depthSum).sum : ℕ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            push_cast; rfl
        _ ≤ _ := by
            rw [hc]
            push_cast
            have : 0 ≤ 2 * r * ((n : ℝ) + 1) * I₀.card := by positivity
            nlinarith

/-- For finitely many plays of length at most `n`, some table pays little on average. -/
lemma exists_table_average [Fintype Y] (hr : 0 < r) (hq : 0 ≤ q) (hD : D H L r ≠ ⊤) {ι : Type*}
    (f : ι → H) (n : ℕ) (I : Finset ι) (xs : ι → List X) (hn : ∀ i ∈ I, (xs i).length ≤ n) :
    ∃ τ : Table X Y, ∑ i ∈ I, pay L q (f i).1 τ (xs i) ≤
      (2 * r * n + q * (D H L r).toReal) * I.card := by
  obtain ⟨τ, F, hF, hg, hp⟩ := exists_table_forest (L := L) (q := q) hr f n I xs hn
  refine ⟨τ, hp.trans ?_⟩
  have h : ∀ F : Multiset (Tree H), (∀ t ∈ F, t.Balanced L r) →
      ((F.map Tree.depthSum).sum : ℝ) ≤
        (D H L r).toReal * ((F.map (Tree.leafSum fun _ ↦ 1)).sum : ℕ) := by
    intro F
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F ih =>
      intro h
      have h1 := Tree.depthSum_le (h t (Multiset.mem_cons_self t F)) hD
      have h2 := ih fun s hs ↦ h s (Multiset.mem_cons_of_mem hs)
      rw [Tree.length_eq_leafSum] at h1
      simp only [Multiset.map_cons, Multiset.sum_cons]
      push_cast at h1 h2 ⊢
      linarith
  have := h F hF
  rw [hg] at this
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  have := mul_le_mul_of_nonneg_left this hq
  linarith

end AskingForHelp

/-!
# Is summing D2cc conservative? Checking the theorems of the paper (in preparation) in Lean 4

(Lean 4.36.0, no Mathlib, core library only. Doses are natural numbers, e.g. in cGy.)
The proofs were written with the assistance of an AI model (Claude); every proof is machine-checked by Lean.

Direction convention: "conservative" means "sum of the per-fraction values ≥ the true cumulative value"
(the side that over-estimates the organ dose). "Under-estimate" means sum < true value.

Contents (numbers are those of the paper (in preparation))
- Lemmas 1 and 2 (counting)  lemma1a, lemma1b, lemma2a, lemma2b
- Lemma 3 (the sum of the top k is the largest)  lemma3
- Lemma 4 (a non-decreasing function commutes with kth at every valid rank j < length; ties may appear -> EQD2)  lemma4
- Theorem 1 (the sum can under-estimate the true value)  theorem1, theorem1_example1, theorem1_sameHot,
  theorem1_sameHot_under, sum_not_always_conservative, theorem1_general (for every k ≥ 2 and N ≥ k),
  theorem1_general_values (its values: sum 2 vs. true 3)
- Theorem 2 (k × D2cc(T) ≤ topSum k (T) ≤ Σₜ topSum k (dₜ) for any k, with no further hypotheses;
  this reads "the sum of M2cc is an upper bound" when topSum k = k × M2cc, see below; trivial for k = 0)  theorem2, theorem2_two
- Note 2.1 (the order of EQD2 conversion)  note2_1, theorem2_EQD2
- Theorem 3(i)(ii) (the worst case U for two fractions, and a rearrangement attaining it)  theorem3_i, theorem3_ii
- Theorem 3(iii) (the best case L for two fractions, and a rearrangement attaining it)  theorem3_iii_lower, theorem3_iii_attain
- Theorem 3(iv), Example 3 (upper bound for any number of fractions, of interest for three or more, and an example where it is not attained)  theorem3_iv, example3
- Corollaries 3.1 and 3.2  cor3_1, cor3_2
- Theorem 4 (if the dose ranking of the voxels is the same in every fraction, the sum is exact)  theorem4, theorem4_two
- Supplement: maximum dose and mean dose  dmax_subadditive, sum_total
- Conditions for the sum to be conservative or exact  safe_iff, exact_iff
- Theorem 5 (if the hot 2 cm³ is at the same location in every fraction, the sum does not exceed the true value)  theorem5
- Estimates with clinically reported values  clinical_two, clinical_two_gap, clinical_n
- Theorem 6 (volumes change between fractions)  theorem6, theorem6_compressed
- Splitting each voxel into r equal parts keeps the value at a rank (only for volumes that are a whole number of voxels; fractional volumes and TPS interpolation are not covered)  kth_refine
- Theorem 7 (the worst case for three or more fractions; (a) holds for any number of fractions)  theorem7a, theorem7b

Rank convention: in Lean the rank in descending order is counted from 0 (kth 0 is the hottest value).
D2cc k = kth (k-1). To avoid division, the theorems use topSum k (the sum of the k largest entries) instead of M2cc.
topSum k d equals k × M2cc only when k ≥ 1, d has at least k entries, and k voxels make up 2 cm³.
All names are in the namespace `D2cc` (e.g. `D2cc.theorem1`; to use them, `open D2cc`).
-/

namespace D2cc

/-! ## Definitions -/

/-- Insert x into a list sorted in descending order -/
def insertDesc (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

/-- Sort in descending order (the same information as the DVH) -/
def sortDesc : List Nat → List Nat
  | []      => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- D2cc: the k-th largest dose -/
def D2cc (k : Nat) (d : List Nat) : Nat :=
  (sortDesc d).getD (k - 1) 0

/-- Assumption A: the total is the voxel-wise sum (two fractions) -/
def total (d₁ d₂ : List Nat) : List Nat :=
  List.zipWith (· + ·) d₁ d₂

/-! ## Definitions newly used in Theorem 2 -/

/-- Sum of the k largest entries (all entries if the list is shorter than k).
    It equals k × M2cc when k ≥ 1, the list has at least k entries, and k voxels make up 2 cm³ -/
def topSum (k : Nat) (d : List Nat) : Nat :=
  ((sortDesc d).take k).sum

/-- Total of n fractions (assumption A). N is the number of voxels -/
def totalAll (N : Nat) : List (List Nat) → List Nat
  | []      => List.replicate N 0
  | d :: ds => total d (totalAll N ds)

/-! ## Auxiliary: computing "the maximum sum of up to k chosen entries" without sorting -/

/-- The maximum sum when up to k entries are chosen, with the entries kept in positional order -/
def best : Nat → List Nat → Nat
  | 0,     _       => 0
  | _ + 1, []      => 0
  | k + 1, x :: xs => max (x + best k xs) (best (k + 1) xs)

theorem best_nil (k : Nat) : best k [] = 0 := by
  cases k <;> rfl

/-- Adding one entry does not decrease the maximum -/
theorem best_le_cons (k x : Nat) (xs : List Nat) : best k xs ≤ best k (x :: xs) := by
  cases k with
  | zero => simp [best]
  | succ k => simp only [best]; omega

/-- If x is at least every entry of xs (y ≤ x), choosing one more entry gives at most the maximum plus x -/
theorem best_succ_le (k x : Nat) (xs : List Nat) (h : ∀ y ∈ xs, y ≤ x) :
    best (k + 1) xs ≤ x + best k xs := by
  induction xs with
  | nil => simp [best_nil]
  | cons y ys ih =>
    have hy : y ≤ x := h y (by simp)
    have hys : ∀ z ∈ ys, z ≤ x := fun z hz => h z (by simp [hz])
    have h1 := ih hys
    have h2 := best_le_cons k y ys
    simp only [best]
    omega

/-- A rearrangement does not change the maximum (the core of Lemma 3) -/
theorem best_perm {l₁ l₂ : List Nat} (p : l₁.Perm l₂) : ∀ k, best k l₁ = best k l₂ := by
  induction p with
  | nil => intro k; rfl
  | cons x _ ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => simp only [best, ih]
  | swap x y l =>
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => simp only [best]; omega
      | succ j => simp only [best]; omega
  | trans _ _ ih₁ ih₂ => intro k; rw [ih₁, ih₂]

/-- For a list sorted in descending order, the maximum is "the sum of the first k" -/
theorem best_sorted : ∀ (l : List Nat), l.Pairwise (· ≥ ·) → ∀ k, best k l = (l.take k).sum := by
  intro l
  induction l with
  | nil => intro _ k; simp [best_nil]
  | cons x xs ih =>
    intro h k
    rw [List.pairwise_cons] at h
    cases k with
    | zero => simp [best]
    | succ k =>
      have hle := best_succ_le k x xs (fun y hy => h.1 y hy)
      have e1 := ih h.2 k
      simp only [best, List.take_succ_cons, List.sum_cons]
      omega

/-! ## Properties of the sort sortDesc -/

theorem perm_insertDesc (x : Nat) : ∀ l : List Nat, (insertDesc x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertDesc
    split
    · exact List.Perm.refl _
    · exact ((perm_insertDesc x ys).cons y).trans (List.Perm.swap x y ys)

theorem perm_sortDesc : ∀ l : List Nat, (sortDesc l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (perm_insertDesc x _).trans ((perm_sortDesc xs).cons x)

theorem sorted_insertDesc (x : Nat) :
    ∀ l : List Nat, l.Pairwise (· ≥ ·) → (insertDesc x l).Pairwise (· ≥ ·)
  | [] => fun _ => by simp [insertDesc]
  | y :: ys => fun h => by
    have h' := List.pairwise_cons.mp h
    unfold insertDesc
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy
      · have := h'.1 z hz; omega
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, sorted_insertDesc x ys h'.2⟩
      intro z hz
      have hz' := (perm_insertDesc x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · omega
      · exact h'.1 z hz'

theorem sorted_sortDesc : ∀ l : List Nat, (sortDesc l).Pairwise (· ≥ ·)
  | [] => by simp [sortDesc]
  | x :: xs => sorted_insertDesc x _ (sorted_sortDesc xs)

/-- The sum of the top k equals the "maximum" computed without sorting -/
theorem topSum_eq_best (k : Nat) (d : List Nat) : topSum k d = best k d := by
  unfold topSum
  rw [← best_sorted _ (sorted_sortDesc d) k]
  exact best_perm (perm_sortDesc d) k

/-! ## The right inequality: an upper bound by the sum -/

/-- Two fractions: the maximum for the total is ≤ the sum of the per-fraction maxima -/
theorem best_total : ∀ (a b : List Nat) (k : Nat), best k (total a b) ≤ best k a + best k b
  | [], b, k => by simp [total, best_nil]
  | _ :: _, [], k => by simp [total, best_nil]
  | x :: xs, y :: ys, k => by
    have ih₁ := best_total xs ys
    cases k with
    | zero => simp [best]
    | succ k =>
      have h1 := ih₁ k
      have h2 := ih₁ (k + 1)
      have e : total (x :: xs) (y :: ys) = (x + y) :: total xs ys := rfl
      rw [e]
      simp only [best]
      omega

theorem best_replicate_zero : ∀ (N k : Nat), best k (List.replicate N 0) = 0
  | 0, k => by simp [best_nil]
  | N + 1, k => by
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.replicate_succ, best, best_replicate_zero N]
      omega

/-- Theorem 2 (right): the "sum of the top k" of the total of n fractions is ≤ the sum of the per-fraction "sums of the top k" -/
theorem theorem2_right (k N : Nat) :
    ∀ ds : List (List Nat), topSum k (totalAll N ds) ≤ (ds.map (topSum k)).sum
  | [] => by simp [totalAll, topSum_eq_best, best_replicate_zero]
  | d :: ds => by
    have ih := theorem2_right k N ds
    have h := best_total d (totalAll N ds) k
    simp only [totalAll, List.map_cons, List.sum_cons, topSum_eq_best] at *
    omega

/-! ## The left inequality: k × D2cc ≤ topSum k -/

theorem getD_le_of_forall (x : Nat) :
    ∀ (xs : List Nat) (j : Nat), (∀ y ∈ xs, y ≤ x) → xs.getD j 0 ≤ x
  | [], j, _ => by simp
  | y :: ys, 0, h => by simpa using h y (by simp)
  | y :: ys, j + 1, h => by
    simpa using getD_le_of_forall x ys j (fun z hz => h z (by simp [hz]))

/-- For a list sorted in descending order, the k-th entry × k ≤ the sum of the first k -/
theorem kth_le_take_sum :
    ∀ (l : List Nat), l.Pairwise (· ≥ ·) → ∀ k, k * l.getD (k - 1) 0 ≤ (l.take k).sum
  | [], _, k => by simp
  | x :: xs, h, 0 => by simp
  | x :: xs, h, 1 => by simp
  | x :: xs, h, j + 2 => by
    have h' := List.pairwise_cons.mp h
    have ih := kth_le_take_sum xs h'.2 (j + 1)
    have hle := getD_le_of_forall x xs j (fun y hy => h'.1 y hy)
    simp only [Nat.add_sub_cancel] at ih
    simp only [show j + 2 - 1 = j + 1 from rfl, List.getD_cons_succ,
      List.take_succ_cons, List.sum_cons]
    rw [Nat.succ_mul]
    omega

/-- Theorem 2 (left): k × D2cc ≤ topSum k, for every k and every list
    (this reads D2cc ≤ M2cc when k ≥ 1, the list has at least k entries, and k voxels make up 2 cm³) -/
theorem theorem2_left (k : Nat) (d : List Nat) : k * D2cc k d ≤ topSum k d :=
  kth_le_take_sum _ (sorted_sortDesc d) k

/-! ## Theorem 2 -/

/-- Theorem 2: for any number of fractions, however the hot spot shifts from fraction to fraction,
    k × D2cc(T) ≤ topSum k (T) ≤ Σ_t topSum k (d_t).
    When topSum k = k × M2cc (k ≥ 1, at least k entries, k voxels = 2 cm³) this reads D2cc(T) ≤ M2cc(T) ≤ Σ_t M2cc(d_t) -/
theorem theorem2 (k N : Nat) (ds : List (List Nat)) :
    k * D2cc k (totalAll N ds) ≤ topSum k (totalAll N ds) ∧
      topSum k (totalAll N ds) ≤ (ds.map (topSum k)).sum :=
  ⟨theorem2_left k _, theorem2_right k N ds⟩

/-- Theorem 2 for two fractions -/
theorem theorem2_two (k : Nat) (d₁ d₂ : List Nat) :
    k * D2cc k (total d₁ d₂) ≤ topSum k (total d₁ d₂) ∧
      topSum k (total d₁ d₂) ≤ topSum k d₁ + topSum k d₂ := by
  refine ⟨theorem2_left k _, ?_⟩
  rw [topSum_eq_best, topSum_eq_best, topSum_eq_best]
  exact best_total d₁ d₂ k


/-! ## Theorem 1: the sum can under-estimate the true value -/

/-- Theorem 1: Example 2 (N = 3, k = 2). Sum 3+3 = 6, true value 8 -/
theorem theorem1 :
    ∃ d₁ d₂ : List Nat, d₁.length = d₂.length ∧
      D2cc 2 (total d₁ d₂) > D2cc 2 d₁ + D2cc 2 d₂ := by
  refine ⟨[5, 3, 1], [3, 5, 1], rfl, ?_⟩
  show D2cc 2 [8, 8, 2] > 3 + 3
  show 8 > 6
  decide

/-- It also holds for Example 1 (N = 8, k = 4) -/
theorem theorem1_example1 :
    D2cc 4 (total [5,5,5,3,3,3,3,3] [3,3,3,5,5,5,3,3])
      > D2cc 4 [5,5,5,3,3,3,3,3] + D2cc 4 [3,3,3,5,5,5,3,3] := by
  decide

/-! ## Lemmas 1 and 2 (counting) -/

/-- The (j+1)-th largest value (j is counted from 0). D2cc k = kth (k-1) -/
def kth (j : Nat) (d : List Nat) : Nat := (sortDesc d).getD j 0

theorem D2cc_eq_kth (k : Nat) (d : List Nat) : D2cc k d = kth (k - 1) d := rfl

theorem countP_sortDesc (p : Nat → Bool) (d : List Nat) :
    (sortDesc d).countP p = d.countP p := (perm_sortDesc d).countP_eq p

theorem length_sortDesc (d : List Nat) : (sortDesc d).length = d.length :=
  (perm_sortDesc d).length_eq

theorem sorted_getD_le (m : Nat) : ∀ (l : List Nat), l.Pairwise (· ≥ ·) →
    ∀ j, l.countP (fun y => decide (m < y)) ≤ j → l.getD j 0 ≤ m
  | [], _, j, _ => by simp
  | x :: xs, h, j, hc => by
    have h' := List.pairwise_cons.mp h
    by_cases hx : m < x
    · cases j with
      | zero => simp [hx] at hc
      | succ j =>
        simp only [List.countP_cons, hx, decide_true, ite_true] at hc
        rw [List.getD_cons_succ]
        exact sorted_getD_le m xs h'.2 j (by omega)
    · apply getD_le_of_forall m (x :: xs) j
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · have := h'.1 y hy; omega

theorem sorted_le_getD (m : Nat) : ∀ (l : List Nat), l.Pairwise (· ≥ ·) →
    ∀ j, j < l.countP (fun y => decide (m ≤ y)) → m ≤ l.getD j 0
  | [], _, j, hc => by simp at hc
  | x :: xs, h, j, hc => by
    have h' := List.pairwise_cons.mp h
    by_cases hx : m ≤ x
    · cases j with
      | zero => simpa using hx
      | succ j =>
        simp only [List.countP_cons, hx, decide_true, ite_true] at hc
        rw [List.getD_cons_succ]
        exact sorted_le_getD m xs h'.2 j (by omega)
    · exfalso
      have h0 : xs.countP (fun y => decide (m ≤ y)) = 0 := by
        rw [List.countP_eq_zero]; intro a ha; have := h'.1 a ha; simp; omega
      simp [hx, h0] at hc

theorem sorted_countP_gt : ∀ (l : List Nat), l.Pairwise (· ≥ ·) →
    ∀ j, l.countP (fun y => decide (l.getD j 0 < y)) ≤ j
  | [], _, j => by simp
  | x :: xs, h, 0 => by
    have h' := List.pairwise_cons.mp h
    have h0 : xs.countP (fun y => decide (x < y)) = 0 := by
      rw [List.countP_eq_zero]; intro a ha; have := h'.1 a ha; simp; omega
    simp [h0]
  | x :: xs, h, j + 1 => by
    have h' := List.pairwise_cons.mp h
    have ih := sorted_countP_gt xs h'.2 j
    simp only [List.getD_cons_succ, List.countP_cons]
    split <;> omega

theorem sorted_countP_ge : ∀ (l : List Nat), l.Pairwise (· ≥ ·) →
    ∀ j, j < l.length → j < l.countP (fun y => decide (l.getD j 0 ≤ y))
  | [], _, j, hj => by simp at hj
  | x :: xs, _, 0, _ => by simp
  | x :: xs, h, j + 1, hj => by
    have h' := List.pairwise_cons.mp h
    have ih := sorted_countP_ge xs h'.2 j (by simp at hj; omega)
    have hle : xs.getD j 0 ≤ x := getD_le_of_forall x xs j (fun y hy => h'.1 y hy)
    simp only [List.getD_cons_succ, List.countP_cons]
    simp only [hle, decide_true, ite_true]
    omega

/-- Lemma 2(a): if at most j voxels are greater than m, the (j+1)-th value is ≤ m -/
theorem lemma2a (m j : Nat) (d : List Nat)
    (h : d.countP (fun y => decide (m < y)) ≤ j) : kth j d ≤ m :=
  sorted_getD_le m _ (sorted_sortDesc d) j (by rw [countP_sortDesc]; exact h)

/-- Lemma 2(b): if at least j+1 voxels are ≥ m, the (j+1)-th value is ≥ m -/
theorem lemma2b (m j : Nat) (d : List Nat)
    (h : j < d.countP (fun y => decide (m ≤ y))) : m ≤ kth j d :=
  sorted_le_getD m _ (sorted_sortDesc d) j (by rw [countP_sortDesc]; exact h)

/-- Lemma 1 (first part): at most j voxels are greater than the (j+1)-th value -/
theorem lemma1a (j : Nat) (d : List Nat) :
    d.countP (fun y => decide (kth j d < y)) ≤ j := by
  have := sorted_countP_gt _ (sorted_sortDesc d) j
  rw [countP_sortDesc] at this
  exact this

/-- Lemma 1 (second part): if j < length, at least j+1 voxels are ≥ the (j+1)-th value -/
theorem lemma1b (j : Nat) (d : List Nat) (hj : j < d.length) :
    j < d.countP (fun y => decide (kth j d ≤ y)) := by
  have := sorted_countP_ge _ (sorted_sortDesc d) j (by rw [length_sortDesc]; exact hj)
  rw [countP_sortDesc] at this
  exact this

/-- A rearrangement does not change the value at rank j -/
theorem kth_perm {d₁ d₂ : List Nat} (p : d₁.Perm d₂) (j : Nat) : kth j d₁ = kth j d₂ := by
  have h1 : kth j d₁ ≤ kth j d₂ := by
    apply lemma2a; rw [p.countP_eq]; exact lemma1a j d₂
  have h2 : kth j d₂ ≤ kth j d₁ := by
    apply lemma2a; rw [← p.countP_eq]; exact lemma1a j d₁
  omega

/-- For a list sorted in descending order, later entries are smaller or equal -/
theorem sorted_getD_antitone : ∀ (l : List Nat), l.Pairwise (· ≥ ·) →
    ∀ i j, i ≤ j → l.getD j 0 ≤ l.getD i 0
  | [], _, i, j, _ => by simp
  | x :: xs, h, 0, j, _ => by
    have h' := List.pairwise_cons.mp h
    simpa using getD_le_of_forall x (x :: xs) j (by
      intro y hy; simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact Nat.le_refl _
      · exact h'.1 y hy)
  | x :: xs, h, i + 1, j, hij => by
    have h' := List.pairwise_cons.mp h
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getD_cons_succ]
      exact sorted_getD_antitone xs h'.2 i j (by omega)

theorem kth_antitone (d : List Nat) {i j : Nat} (hij : i ≤ j) : kth j d ≤ kth i d :=
  sorted_getD_antitone _ (sorted_sortDesc d) i j hij

/-! ## Lemma 3 (the sum of the top k is the largest) -/

/-- Sum of the doses of the voxels marked by s (true = chosen) -/
def selSum : List Bool → List Nat → Nat
  | b :: bs, x :: xs => (if b then x else 0) + selSum bs xs
  | _, _ => 0

theorem selSum_le_best : ∀ (s : List Bool) (x : List Nat) (k : Nat),
    s.count true ≤ k → selSum s x ≤ best k x
  | [], x, k, _ => by simp [selSum]
  | _ :: _, [], k, _ => by simp [selSum]
  | b :: bs, y :: ys, k, h => by
    cases b with
    | true =>
      simp only [List.count_cons] at h
      cases k with
      | zero => simp at h
      | succ k =>
        have ih := selSum_le_best bs ys k (by simp at h; omega)
        simp only [selSum, ite_true, best]
        omega
    | false =>
      simp only [List.count_cons] at h
      have ih := selSum_le_best bs ys k (by simpa using h)
      have hm := best_le_cons k y ys
      simp only [selSum]
      simp
      omega

/-- Lemma 3: whichever k (or fewer) voxels are chosen, their sum is ≤ the sum of the top k -/
theorem lemma3 (k : Nat) (s : List Bool) (x : List Nat) (h : s.count true ≤ k) :
    selSum s x ≤ topSum k x := by
  rw [topSum_eq_best]; exact selSum_le_best s x k h

/-! ## Lemma 4: a non-decreasing f commutes with the order statistics: kth j (d.map f) = f (kth j d) for every j < length
(f may turn distinct values into ties, but never reverses the order) -> also applies directly to EQD2 -/

theorem lemma4 (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (j : Nat) (d : List Nat) (hj : j < d.length) : kth j (d.map f) = f (kth j d) := by
  have h1 : kth j (d.map f) ≤ f (kth j d) := by
    apply lemma2a
    rw [List.countP_map]
    refine Nat.le_trans (List.countP_mono_left ?_) (lemma1a j d)
    intro y _ hy
    simp only [Function.comp, decide_eq_true_eq] at hy ⊢
    exact Nat.lt_of_not_le (fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hy (hf _ _ hle)))
  have h2 : f (kth j d) ≤ kth j (d.map f) := by
    apply lemma2b
    rw [List.countP_map]
    refine Nat.lt_of_lt_of_le (lemma1b j d hj) (List.countP_mono_left ?_)
    intro y _ hy
    simp only [Function.comp, decide_eq_true_eq] at hy ⊢
    exact hf _ _ hy
  omega

/-! ## Basic properties of the total (voxel-wise sum) -/

theorem total_cons (x y : Nat) (xs ys : List Nat) :
    total (x :: xs) (y :: ys) = (x + y) :: total xs ys := rfl

theorem length_total : ∀ (a b : List Nat), a.length = b.length → (total a b).length = a.length
  | [], _, _ => by simp [total]
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    rw [total_cons]; simp only [List.length_cons]
    rw [length_total xs ys (by simpa using h)]

theorem length_totalAll (N : Nat) : ∀ ds : List (List Nat), (∀ d ∈ ds, d.length = N) →
    (totalAll N ds).length = N
  | [], _ => by simp [totalAll]
  | d :: ds, h => by
    have ih := length_totalAll N ds (fun e he => h e (by simp [he]))
    have hd := h d (by simp)
    simp only [totalAll]
    rw [length_total d _ (by rw [hd, ih]), hd]

theorem mem_total : ∀ (a b : List Nat) (z : Nat), z ∈ total a b → ∃ x ∈ a, ∃ y ∈ b, z = x + y
  | [], _, z, h => by simp [total] at h
  | _ :: _, [], z, h => by simp [total] at h
  | x :: xs, y :: ys, z, h => by
    rw [total_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, by simp, y, by simp, rfl⟩
    · obtain ⟨u, hu, v, hv, e⟩ := mem_total xs ys z h
      exact ⟨u, by simp [hu], v, by simp [hv], e⟩

theorem getD_total : ∀ (a b : List Nat), a.length = b.length →
    ∀ j, (total a b).getD j 0 = a.getD j 0 + b.getD j 0
  | [], [], _, j => by simp [total]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, _, 0 => by rw [total_cons]; simp
  | x :: xs, y :: ys, h, j + 1 => by
    rw [total_cons]; simp only [List.getD_cons_succ]
    exact getD_total xs ys (by simpa using h) j

theorem take_sum_total : ∀ (a b : List Nat), a.length = b.length →
    ∀ k, ((total a b).take k).sum = (a.take k).sum + (b.take k).sum
  | [], [], _, k => by simp [total]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, _, 0 => by simp
  | x :: xs, y :: ys, h, k + 1 => by
    rw [total_cons]
    simp only [List.take_succ_cons, List.sum_cons]
    rw [take_sum_total xs ys (by simpa using h) k]
    omega

/-! ## Theorem 4: if the dose ranking of the voxels is the same in every fraction, the sum is exact -/

/-- A list already in descending order is unchanged by sorting -/
theorem sortDesc_of_sorted : ∀ l : List Nat, l.Pairwise (· ≥ ·) → sortDesc l = l
  | [], _ => rfl
  | x :: xs, h => by
    have h' := List.pairwise_cons.mp h
    simp only [sortDesc, sortDesc_of_sorted xs h'.2]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hxy : x ≥ y := h'.1 y (by simp)
      simp [insertDesc, hxy]

theorem sorted_total : ∀ (a b : List Nat), a.Pairwise (· ≥ ·) → b.Pairwise (· ≥ ·) →
    (total a b).Pairwise (· ≥ ·)
  | [], _, _, _ => by simp [total]
  | _ :: _, [], _, _ => by simp [total]
  | x :: xs, y :: ys, ha, hb => by
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    rw [total_cons]
    refine List.pairwise_cons.mpr ⟨?_, sorted_total xs ys ha'.2 hb'.2⟩
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_total xs ys z hz
    have := ha'.1 u hu
    have := hb'.1 v hv
    omega

theorem sorted_replicate_zero : ∀ N : Nat, (List.replicate N 0).Pairwise (· ≥ ·)
  | 0 => by simp
  | N + 1 => by
    rw [List.replicate_succ]
    refine List.pairwise_cons.mpr ⟨?_, sorted_replicate_zero N⟩
    intro y hy
    simp [List.mem_replicate] at hy
    omega

theorem sorted_totalAll (N : Nat) : ∀ ds : List (List Nat), (∀ d ∈ ds, d.Pairwise (· ≥ ·)) →
    (totalAll N ds).Pairwise (· ≥ ·)
  | [], _ => sorted_replicate_zero N
  | d :: ds, h =>
    sorted_total d _ (h d (by simp)) (sorted_totalAll N ds (fun e he => h e (by simp [he])))

/-- Theorem 4 (two fractions): if both fractions are sorted in descending order under the same voxel numbering (equal lengths), the D2cc and the sum of the top k of the total equal the sums of the per-fraction values -/
theorem theorem4_two (k : Nat) (a b : List Nat) (hl : a.length = b.length)
    (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·)) :
    D2cc k (total a b) = D2cc k a + D2cc k b ∧
      topSum k (total a b) = topSum k a + topSum k b := by
  have hs := sorted_total a b ha hb
  constructor
  · unfold D2cc
    rw [sortDesc_of_sorted _ hs, sortDesc_of_sorted _ ha, sortDesc_of_sorted _ hb]
    exact getD_total a b hl (k - 1)
  · unfold topSum
    rw [sortDesc_of_sorted _ hs, sortDesc_of_sorted _ ha, sortDesc_of_sorted _ hb]
    exact take_sum_total a b hl k

/-- Theorem 4: if the dose ranking of the voxels is the same in every fraction (when the voxels are
    numbered in one common hottest-first order, every fraction is in descending order), then for any number of fractions
    D2cc(T) = Σ D2cc(d_t), M2cc(T) = Σ M2cc(d_t) (in the k-multiplied form) -/
theorem theorem4 (k N : Nat) : ∀ (ds : List (List Nat)),
    (∀ d ∈ ds, d.length = N) → (∀ d ∈ ds, d.Pairwise (· ≥ ·)) →
    D2cc k (totalAll N ds) = (ds.map (D2cc k)).sum ∧
      topSum k (totalAll N ds) = (ds.map (topSum k)).sum
  | [], _, _ => by
    constructor
    · simp only [totalAll, List.map_nil, List.sum_nil]
      unfold D2cc
      rw [sortDesc_of_sorted _ (sorted_replicate_zero N)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    · simp [totalAll, topSum_eq_best, best_replicate_zero]
  | d :: ds, hl, hs => by
    have ih := theorem4 k N ds (fun e he => hl e (by simp [he])) (fun e he => hs e (by simp [he]))
    have h2 := theorem4_two k d (totalAll N ds)
      (by rw [hl d (by simp), length_totalAll N ds (fun e he => hl e (by simp [he]))])
      (hs d (by simp)) (sorted_totalAll N ds (fun e he => hs e (by simp [he])))
    simp only [totalAll, List.map_cons, List.sum_cons]
    omega

/-! ## Theorem 3: worst and best cases that follow from the DVHs alone -/

/-- A voxel whose total is greater than A+B is greater than A in the first fraction or greater than B in the second -/
theorem countP_total_gt : ∀ (a b : List Nat) (A B : Nat),
    (total a b).countP (fun y => decide (A + B < y)) ≤
      a.countP (fun y => decide (A < y)) + b.countP (fun y => decide (B < y))
  | [], _, A, B => by simp [total]
  | _ :: _, [], A, B => by simp [total]
  | x :: xs, y :: ys, A, B => by
    have ih := countP_total_gt xs ys A B
    rw [total_cons]
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> split <;> omega

/-- For lists of equal length N: count(a ≥ A) + count(b ≥ B) ≤ N + count(a+b ≥ A+B)
    (a voxel that is ≥ in both fractions is also ≥ in the total) -/
theorem countP_total_ge : ∀ (a b : List Nat), a.length = b.length → ∀ (A B : Nat),
    a.countP (fun y => decide (A ≤ y)) + b.countP (fun y => decide (B ≤ y)) ≤
      a.length + (total a b).countP (fun y => decide (A + B ≤ y))
  | [], [], _, A, B => by simp [total]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, A, B => by
    have ih := countP_total_ge xs ys (by simpa using h) A B
    rw [total_cons]
    simp only [List.countP_cons, decide_eq_true_eq, List.length_cons]
    split <;> split <;> split <;> omega

/-- Theorem 3(i): whatever the voxel correspondence, D2cc_k(a+b) ≤ kth i a + kth j b
    for all 0-based ranks i, j with i + j + 1 = k (the paper's 1-based i + j = k + 1). No other hypotheses.
    The smallest such candidate is U -/
theorem theorem3_i (k : Nat) (a b : List Nat) (i j : Nat) (hij : i + j + 1 = k) :
    D2cc k (total a b) ≤ kth i a + kth j b := by
  rw [D2cc_eq_kth]
  apply lemma2a
  have h := countP_total_gt a b (kth i a) (kth j b)
  have h1 := lemma1a i a
  have h2 := lemma1a j b
  omega

/-- Theorem 3(iii), first part: if a and b both have length N and 1 ≤ k, then whatever the voxel correspondence,
    kth i a + kth j b ≤ D2cc_k(a+b) for all 0-based ranks i, j < N with i + j + 2 = k + N
    (the paper's 1-based i + j = k + N). These hypotheses force k ≤ N. The largest such candidate is L -/
theorem theorem3_iii_lower (k N : Nat) (a b : List Nat) (ha : a.length = N) (hb : b.length = N)
    (hk : 1 ≤ k) (i j : Nat) (hi : i < N) (hj : j < N) (hij : i + j + 2 = k + N) :
    kth i a + kth j b ≤ D2cc k (total a b) := by
  rw [D2cc_eq_kth]
  apply lemma2b
  have h := countP_total_ge a b (by rw [ha, hb]) (kth i a) (kth j b)
  have h1 := lemma1b i a (by omega)
  have h2 := lemma1b j b (by omega)
  omega

/-! ### Theorem 3(iv): upper bound for any number of fractions (of interest for three or more) -/

theorem countP_totalAll_bound (N : Nat) : ∀ (ds : List (List Nat)) (is : List Nat),
    is.length = ds.length →
    (totalAll N ds).countP
        (fun y => decide ((List.zipWith (fun i d => kth i d) is ds).sum < y)) ≤ is.sum
  | [], [], _ => by simp [totalAll, List.countP_replicate]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | d :: ds, i :: is, h => by
    have ih := countP_totalAll_bound N ds is (by simpa using h)
    have hc := countP_total_gt d (totalAll N ds) (kth i d)
      (List.zipWith (fun i d => kth i d) is ds).sum
    have h1 := lemma1a i d
    have e1 : (List.zipWith (fun i d => kth i d) (i :: is) (d :: ds)).sum =
        kth i d + (List.zipWith (fun i d => kth i d) is ds).sum := rfl
    have e2 : totalAll N (d :: ds) = total d (totalAll N ds) := rfl
    rw [e1, e2]
    refine Nat.le_trans hc ?_
    simp only [List.sum_cons]
    omega

/-- Theorem 3(iv): for n fractions, D2cc_k(T) ≤ Σ_t kth i_t d_t for all 0-based ranks with i_1+…+i_n + 1 = k
    (the paper's 1-based i_1+…+i_n = k+n−1), with one rank per fraction (is.length = ds.length).
    No other hypotheses -/
theorem theorem3_iv (k N : Nat) (ds : List (List Nat)) (is : List Nat)
    (hlen : is.length = ds.length) (hsum : is.sum + 1 = k) :
    D2cc k (totalAll N ds) ≤ (List.zipWith (fun i d => kth i d) is ds).sum := by
  rw [D2cc_eq_kth]
  apply lemma2a
  have := countP_totalAll_bound N ds is hlen
  omega

/-- Example 3: N = 2, k = 2, all three fractions are rearrangements of (1,0). The upper bound is 2, but the true worst case is 1 -/
def ex3Arrangements : List (List (List Nat)) :=
  [[1, 0], [0, 1]].flatMap fun d₁ => [[1, 0], [0, 1]].flatMap fun d₂ =>
    [[1, 0], [0, 1]].map fun d₃ => [d₁, d₂, d₃]

theorem example3 :
    -- upper bound of (iv): 2 for all three choices of the ranks i
    (∀ is ∈ [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
      (List.zipWith (fun i d => kth i d) is [[1, 0], [1, 0], [0, 1]]).sum = 2) ∧
    -- D2cc(T) ≤ 1 for every one of the 8 rearrangements
    (∀ ds ∈ ex3Arrangements, D2cc 2 (totalAll 2 ds) ≤ 1) ∧
    -- some rearrangement attains 1
    D2cc 2 (totalAll 2 [[1, 0], [1, 0], [0, 1]]) = 1 := by
  decide

/-! ### Theorem 3(ii), (iii): some rearrangements attain the upper bound U and the lower bound L exactly -/

theorem exists_argmin (f : Nat → Nat) : ∀ n, ∃ i, i ≤ n ∧ ∀ j, j ≤ n → f i ≤ f j
  | 0 => ⟨0, Nat.le_refl 0, fun j hj => by rw [Nat.le_zero.mp hj]; exact Nat.le_refl _⟩
  | n + 1 => by
    obtain ⟨i, hi, hmin⟩ := exists_argmin f n
    by_cases h : f (n + 1) < f i
    · refine ⟨n + 1, Nat.le_refl _, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · have := hmin j (by omega); omega
      · rw [show j = n + 1 by omega]; exact Nat.le_refl _
    · refine ⟨i, by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact hmin j (by omega)
      · rw [show j = n + 1 by omega]; omega

theorem exists_argmax (f : Nat → Nat) : ∀ n, ∃ i, i ≤ n ∧ ∀ j, j ≤ n → f j ≤ f i
  | 0 => ⟨0, Nat.le_refl 0, fun j hj => by rw [Nat.le_zero.mp hj]; exact Nat.le_refl _⟩
  | n + 1 => by
    obtain ⟨i, hi, hmax⟩ := exists_argmax f n
    by_cases h : f i < f (n + 1)
    · refine ⟨n + 1, Nat.le_refl _, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · have := hmax j (by omega); omega
      · rw [show j = n + 1 by omega]; exact Nat.le_refl _
    · refine ⟨i, by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact hmax j (by omega)
      · rw [show j = n + 1 by omega]; omega

/-- If each of the first k entries is ≥ m, at least k voxels are ≥ m -/
theorem countP_ge_of_prefix (m : Nat) : ∀ (l : List Nat) (k : Nat), k ≤ l.length →
    (∀ p, p < k → m ≤ l.getD p 0) → k ≤ l.countP (fun y => decide (m ≤ y))
  | [], k, hk, _ => by simp at hk; omega
  | x :: xs, 0, _, _ => by simp
  | x :: xs, k + 1, hk, h => by
    have hx : m ≤ x := by simpa using h 0 (by omega)
    have ih := countP_ge_of_prefix m xs k (by simp at hk; omega)
      (fun p hp => by simpa using h (p + 1) (by omega))
    simp only [List.countP_cons, hx, decide_true, ite_true]
    omega

/-- If every entry from position j onward is ≤ m, at most j voxels are greater than m -/
theorem countP_gt_of_suffix (m : Nat) : ∀ (l : List Nat) (j : Nat),
    (∀ p, j ≤ p → p < l.length → l.getD p 0 ≤ m) → l.countP (fun y => decide (m < y)) ≤ j
  | [], j, _ => by simp
  | x :: xs, 0, h => by
    have hx : x ≤ m := by simpa using h 0 (Nat.le_refl 0) (by simp)
    have ih := countP_gt_of_suffix m xs 0
      (fun p _ hp => by simpa using h (p + 1) (by omega) (by simp; omega))
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> omega
  | x :: xs, j + 1, h => by
    have ih := countP_gt_of_suffix m xs j
      (fun p hp hp' => by simpa using h (p + 1) (by omega) (by simp; omega))
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> omega

theorem kth_of_sorted (a : List Nat) (ha : a.Pairwise (· ≥ ·)) (i : Nat) :
    kth i a = a.getD i 0 := by
  unfold kth; rw [sortDesc_of_sorted a ha]

/-- Theorem 3(ii): some rearrangement attains U exactly.
    (Number the voxels in the hottest-first order of the first fraction, i.e. we may assume a is sorted in descending order.)
    Construction: place the top k of the second fraction in reverse order -/
theorem theorem3_ii (k N : Nat) (a b : List Nat) (ha : a.Pairwise (· ≥ ·))
    (hla : a.length = N) (hlb : b.length = N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ b', b'.Perm b ∧ ∃ i j, i + j + 1 = k ∧
      D2cc k (total a b') = kth i a + kth j b ∧
      ∀ i' j', i' + j' + 1 = k → kth i a + kth j b ≤ kth i' a + kth j' b := by
  let sb := sortDesc b
  have hsb : sb.length = N := by simp [sb, length_sortDesc, hlb]
  let b' := (sb.take k).reverse ++ sb.drop k
  have hperm : b'.Perm b :=
    (((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])).trans
      (perm_sortDesc b)
  have hlb' : b'.length = N := by rw [hperm.length_eq, hlb]
  -- entry p of b' (p < k) is the entry at rank (k-1-p) of the second fraction
  have hb'p : ∀ p, p < k → b'.getD p 0 = kth (k - 1 - p) b := by
    intro p hp
    have htk : (sb.take k).length = k := by simp; omega
    simp only [b', List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by omega),
      List.getElem?_take, htk]
    simp only [show k - 1 - p < k by omega, ite_true]
    unfold kth
    rw [List.getD_eq_getElem?_getD]
  obtain ⟨i, hi, hmin⟩ := exists_argmin (fun p => kth p a + kth (k - 1 - p) b) (k - 1)
  refine ⟨b', hperm, i, k - 1 - i, by omega, ?_, ?_⟩
  · have hup := theorem3_i k a b' i (k - 1 - i) (by omega)
    rw [kth_perm hperm] at hup
    have hlo : kth i a + kth (k - 1 - i) b ≤ D2cc k (total a b') := by
      rw [D2cc_eq_kth]
      apply lemma2b
      have hc := countP_ge_of_prefix (kth i a + kth (k - 1 - i) b) (total a b') k
        (by rw [length_total a b' (by rw [hla, hlb'])]; omega)
        (by
          intro p hp
          rw [getD_total a b' (by rw [hla, hlb']) p, hb'p p hp, ← kth_of_sorted a ha]
          exact hmin p (by omega))
      omega
    omega
  · intro i' j' hij'
    have := hmin i' (by omega)
    rw [show j' = k - 1 - i' by omega]
    exact this

/-- Theorem 3(iii), second part: some rearrangement attains L exactly.
    Construction: against the first fraction from 0-based position k − 1 onward, place the second fraction's sorted values
    from 0-based rank k − 1 onward in reverse order -/
theorem theorem3_iii_attain (k N : Nat) (a b : List Nat) (ha : a.Pairwise (· ≥ ·))
    (hla : a.length = N) (hlb : b.length = N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ b', b'.Perm b ∧ ∃ i j, i < N ∧ j < N ∧ i + j + 2 = k + N ∧
      D2cc k (total a b') = kth i a + kth j b ∧
      ∀ i' j', i' < N → j' < N → i' + j' + 2 = k + N →
        kth i' a + kth j' b ≤ kth i a + kth j b := by
  let sb := sortDesc b
  have hsb : sb.length = N := by simp [sb, length_sortDesc, hlb]
  let b' := sb.take (k - 1) ++ (sb.drop (k - 1)).reverse
  have hperm : b'.Perm b :=
    ((((List.reverse_perm _).append_left _)).trans (by rw [List.take_append_drop])).trans
      (perm_sortDesc b)
  have hlb' : b'.length = N := by rw [hperm.length_eq, hlb]
  -- entry p of b' (k-1 ≤ p < N) is the entry at rank (N+k-2-p) of the second fraction
  have hb'p : ∀ p, k - 1 ≤ p → p < N → b'.getD p 0 = kth (N + k - 2 - p) b := by
    intro p hp1 hp2
    have htk : (sb.take (k - 1)).length = k - 1 := by simp; omega
    have hdk : (sb.drop (k - 1)).length = N - (k - 1) := by simp; omega
    simp only [b', List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), htk,
      List.getElem?_reverse (by rw [hdk]; omega), hdk, List.getElem?_drop]
    unfold kth
    rw [List.getD_eq_getElem?_getD]
    congr 2
    all_goals omega
  obtain ⟨r, hr, hmax⟩ :=
    exists_argmax (fun r => kth (k - 1 + r) a + kth (N + k - 2 - (k - 1 + r)) b) (N - k)
  refine ⟨b', hperm, k - 1 + r, N + k - 2 - (k - 1 + r), by omega, by omega, by omega, ?_, ?_⟩
  · have hlo := theorem3_iii_lower k N a b' hla hlb' hk1 (k - 1 + r) (N + k - 2 - (k - 1 + r))
      (by omega) (by omega) (by omega)
    rw [kth_perm hperm] at hlo
    have hup : D2cc k (total a b') ≤ kth (k - 1 + r) a + kth (N + k - 2 - (k - 1 + r)) b := by
      rw [D2cc_eq_kth]
      apply lemma2a
      apply countP_gt_of_suffix
      intro p hp1 hp2
      rw [length_total a b' (by rw [hla, hlb']), hla] at hp2
      rw [getD_total a b' (by rw [hla, hlb']) p, hb'p p hp1 hp2, ← kth_of_sorted a ha]
      have := hmax (p - (k - 1)) (by omega)
      simp only [show k - 1 + (p - (k - 1)) = p by omega] at this
      exact this
    omega
  · intro i' j' hi' hj' hij'
    have := hmax (i' - (k - 1)) (by omega)
    simp only [show k - 1 + (i' - (k - 1)) = i' by omega,
      show N + k - 2 - i' = j' by omega] at this
    exact this

/-! ## Corollary 3.1: the clinical sum lies between the best case L and the worst case U

Lean states it per candidate, with no hypotheses: the clinical sum kth (k−1) a + kth (k−1) b is
≤ every upper candidate kth i a + kth j b with i + j + 1 = k, and
≥ every lower candidate with i, j < N and i + j + 2 = k + N (0-based ranks).
For 1 ≤ k ≤ N with a and b of length N this gives L ≤ clinical sum ≤ U.
For k > N there is no lower candidate (the second part is vacuous); for k = 0 there is no upper candidate. -/

theorem cor3_1 (k N : Nat) (a b : List Nat) :
    (∀ i j, i + j + 1 = k → kth (k - 1) a + kth (k - 1) b ≤ kth i a + kth j b) ∧
    (∀ i j, i < N → j < N → i + j + 2 = k + N →
      kth i a + kth j b ≤ kth (k - 1) a + kth (k - 1) b) := by
  constructor
  · intro i j hij
    have := kth_antitone a (i := i) (j := k - 1) (by omega)
    have := kth_antitone b (i := j) (j := k - 1) (by omega)
    omega
  · intro i j hi hj hij
    have := kth_antitone a (i := k - 1) (j := i) (by omega)
    have := kth_antitone b (i := k - 1) (j := j) (by omega)
    omega

/-! ## Corollary 3.2: when can "the sum is conservative" be concluded from the DVHs alone? -/

/-- Each of the top k is ≥ the k-th entry -/
theorem take_ge_kth : ∀ (l : List Nat) (k : Nat), l.Pairwise (· ≥ ·) →
    ∀ y ∈ l.take k, l.getD (k - 1) 0 ≤ y
  | [], k, _, y, hy => by simp at hy
  | x :: xs, 0, _, y, hy => by simp at hy
  | x :: xs, 1, h, y, hy => by simp at hy; subst hy; simp
  | x :: xs, k + 2, h, y, hy => by
    have h' := List.pairwise_cons.mp h
    simp only [List.take_succ_cons, List.mem_cons] at hy
    simp only [show k + 2 - 1 = k + 1 from rfl, List.getD_cons_succ]
    rcases hy with rfl | hy
    · exact getD_le_of_forall y xs k (fun z hz => h'.1 z hz)
    · have := take_ge_kth xs (k + 1) h'.2 y hy
      simpa using this

/-- Every entry after the top k is ≤ the k-th entry -/
theorem drop_le_kth : ∀ (l : List Nat) (k : Nat), 1 ≤ k → l.Pairwise (· ≥ ·) →
    ∀ y ∈ l.drop k, y ≤ l.getD (k - 1) 0
  | [], k, _, _, y, hy => by simp at hy
  | x :: xs, 0, hk, _, _, _ => by omega
  | x :: xs, 1, _, h, y, hy => by
    have h' := List.pairwise_cons.mp h
    simp at hy; simpa using h'.1 y hy
  | x :: xs, k + 2, _, h, y, hy => by
    have h' := List.pairwise_cons.mp h
    simp only [List.drop_succ_cons] at hy
    simp only [show k + 2 - 1 = k + 1 from rfl, List.getD_cons_succ]
    simpa using drop_le_kth xs (k + 1) (by omega) h'.2 y hy

theorem countP_le_split (v : Nat) : ∀ l : List Nat,
    l.countP (fun y => decide (v ≤ y)) =
      l.countP (fun y => decide (v < y)) + l.countP (fun y => decide (y = v))
  | [] => by simp
  | x :: xs => by
    have ih := countP_le_split v xs
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> split <;> omega

/-- For 1 ≤ k ≤ length: p = the number of entries among the top k that are equal to D2cc
    equals k − (the number of voxels hotter than D2cc) -/
theorem p_eq (k : Nat) (a : List Nat) (hk1 : 1 ≤ k) (hka : k ≤ a.length) :
    ((sortDesc a).take k).countP (fun y => decide (y = kth (k - 1) a)) +
      a.countP (fun y => decide (kth (k - 1) a < y)) = k := by
  let l := sortDesc a
  have hl : l.Pairwise (· ≥ ·) := sorted_sortDesc a
  let v := kth (k - 1) a
  have hv : l.getD (k - 1) 0 = v := rfl
  -- each of the top k is ≥ v -> among the top k, the number of entries ≥ v is k
  have hall : (l.take k).countP (fun y => decide (v ≤ y)) = k := by
    rw [List.countP_eq_length.mpr]
    · simp [l, length_sortDesc]; omega
    · intro y hy; have := take_ge_kth l k hl y hy; rw [hv] at this; simpa using this
  -- no later entry is greater than v
  have hdrop : (l.drop k).countP (fun y => decide (v < y)) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy; have := drop_le_kth l k hk1 hl y hy; rw [hv] at this; simp; omega
  have hsplit := countP_le_split v (l.take k)
  have hwhole : a.countP (fun y => decide (v < y)) =
      (l.take k).countP (fun y => decide (v < y)) := by
    rw [← countP_sortDesc, ← List.take_append_drop k (sortDesc a), List.countP_append]
    show (l.take k).countP _ + (l.drop k).countP _ = _
    rw [hdrop]; simp
  show (l.take k).countP (fun y => decide (y = v)) + a.countP (fun y => decide (v < y)) = k
  omega

/-- The entry at rank i (i ≤ k-1) equals D2cc ⟺ at most i voxels are hotter than D2cc -/
theorem kth_eq_iff (k : Nat) (a : List Nat) (i : Nat) (hi : i ≤ k - 1) :
    kth i a = kth (k - 1) a ↔ a.countP (fun y => decide (kth (k - 1) a < y)) ≤ i := by
  constructor
  · intro h; rw [← h]; exact lemma1a i a
  · intro h
    have h1 := lemma2a (kth (k - 1) a) i a h
    have h2 := kth_antitone a hi
    omega

/-- Corollary 3.2 (1 ≤ k ≤ both lengths): U = the clinical sum D2cc(a) + D2cc(b) (a_[k−1] + b_[k−1] in 0-based ranks)
    ⟺ p + q ≥ k + 1, where p (q) is the number of entries among the top k of a (b) that are equal to that fraction's D2cc -/
theorem cor3_2 (k : Nat) (a b : List Nat) (hk1 : 1 ≤ k) (hka : k ≤ a.length) (hkb : k ≤ b.length) :
    (∃ i j, i + j + 1 = k ∧ kth i a + kth j b = kth (k - 1) a + kth (k - 1) b) ↔
      k + 1 ≤ ((sortDesc a).take k).countP (fun y => decide (y = kth (k - 1) a)) +
              ((sortDesc b).take k).countP (fun y => decide (y = kth (k - 1) b)) := by
  have hpa := p_eq k a hk1 hka
  have hqb := p_eq k b hk1 hkb
  constructor
  · rintro ⟨i, j, hij, heq⟩
    have ha1 := kth_antitone a (i := i) (j := k - 1) (by omega)
    have hb1 := kth_antitone b (i := j) (j := k - 1) (by omega)
    have hai := (kth_eq_iff k a i (by omega)).mp (by omega)
    have hbj := (kth_eq_iff k b j (by omega)).mp (by omega)
    omega
  · intro h
    let ca := a.countP (fun y => decide (kth (k - 1) a < y))
    refine ⟨ca, k - 1 - ca, by omega, ?_⟩
    have hai := (kth_eq_iff k a ca (by omega)).mpr (Nat.le_refl _)
    have hbj := (kth_eq_iff k b (k - 1 - ca) (by omega)).mpr (by omega)
    omega

/-! ## Note 2.1: the order of EQD2 conversion (α/β = 3)

EQD2 is f(d) = d(d+3)/5 for a fraction dose d in whole Gy (α/β = 3 Gy). To avoid fractions, we compare using 5 times it, g(d) = d(d+3)
(multiplying by 5 does not change the order). Example 2 (N = 3, k = 2). -/

def g (d : Nat) : Nat := d * (d + 3)

theorem g_mono (a b : Nat) (h : a ≤ b) : g a ≤ g b := Nat.mul_le_mul h (by omega)

theorem note2_1 :
    -- wrong order (M2cc of the physical dose, converted to EQD2 at the end, then summed): 56 is below the true 58
    g (topSum 2 [5, 3, 1] / 2) + g (topSum 2 [3, 5, 1] / 2) = 56 ∧
    D2cc 2 (total ([5, 3, 1].map g) ([3, 5, 1].map g)) = 58 ∧
    -- correct order (voxel-wise EQD2 first, then M2cc): 58, an upper bound
    topSum 2 ([5, 3, 1].map g) / 2 + topSum 2 ([3, 5, 1].map g) / 2 = 58 ∧
    -- convexity: mean of the EQD2 values (29) ≥ EQD2 of the mean (28)
    g 4 ≤ (g 5 + g 3) / 2 := by
  decide

/-- Two fractions, in the correct order (voxel-wise EQD2 first, then M2cc): for any pair of dose distributions,
    k × D2cc of the EQD2 sum ≤ the sum of the two topSums of EQD2 (g is 5 × EQD2; for n fractions apply theorem2) -/
theorem theorem2_EQD2 (k : Nat) (d₁ d₂ : List Nat) :
    k * D2cc k (total (d₁.map g) (d₂.map g)) ≤ topSum k (d₁.map g) + topSum k (d₂.map g) := by
  have := theorem2_two k (d₁.map g) (d₂.map g)
  omega


/-! # Supplementary results -/

/-! ## Supplement: for the maximum dose (k = 1) the sum is always conservative; for the mean dose the sum is exact -/

/-- The sum of the maximum doses (the single hottest voxel) is ≥ the true maximum dose -/
theorem dmax_subadditive (a b : List Nat) : D2cc 1 (total a b) ≤ D2cc 1 a + D2cc 1 b :=
  theorem3_i 1 a b 0 0 rfl

/-- The total dose (= mean × number of voxels) is exactly additive -/
theorem sum_total : ∀ (a b : List Nat), a.length = b.length → (total a b).sum = a.sum + b.sum
  | [], [], _ => by simp [total]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    rw [total_cons]
    simp only [List.sum_cons]
    rw [sum_total xs ys (by simpa using h)]
    omega

/-! ## Conditions for the sum to be conservative or exact -/

/-- The sum m is conservative (D2cc(T) ≤ m) ⟺ at most k−1 voxels are hotter than m -/
theorem safe_iff (k m : Nat) (T : List Nat) :
    D2cc k T ≤ m ↔ T.countP (fun y => decide (m < y)) ≤ k - 1 := by
  rw [D2cc_eq_kth]
  constructor
  · intro h
    refine Nat.le_trans (List.countP_mono_left ?_) (lemma1a (k - 1) T)
    intro y _ hy
    simp only [decide_eq_true_eq] at hy ⊢
    omega
  · exact lemma2a m (k - 1) T

/-- For 1 ≤ k ≤ length of T: the sum m is exact (D2cc(T) = m) ⟺ at most k−1 voxels are hotter than m and at least k voxels are ≥ m -/
theorem exact_iff (k m : Nat) (T : List Nat) (hk : 1 ≤ k) (hkN : k ≤ T.length) :
    D2cc k T = m ↔
      T.countP (fun y => decide (m < y)) ≤ k - 1 ∧ k - 1 < T.countP (fun y => decide (m ≤ y)) := by
  rw [D2cc_eq_kth]
  constructor
  · intro h
    subst h
    exact ⟨lemma1a (k - 1) T, lemma1b (k - 1) T (by omega)⟩
  · rintro ⟨h1, h2⟩
    have := lemma2a m (k - 1) T h1
    have := lemma2b m (k - 1) T h2
    omega

/-! ### Theorem 5: if the hot 2 cm³ is at the same location in every fraction, the sum does not exceed the true value (it is never an over-estimate; equality is possible) -/

/-- Recount the number by voxel index -/
theorem countP_eq_range (p : Nat → Bool) : ∀ l : List Nat,
    l.countP p = (List.range l.length).countP (fun i => p (l.getD i 0))
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons,
      List.countP_map, countP_eq_range p xs]
    simp only [List.getD_cons_zero]
    first
      | rfl
      | (congr 1)
      | simp [Function.comp]

/-- If every element satisfying p also satisfies q, and at least one element satisfying q does not satisfy p,
    the count for p is smaller than the count for q -/
theorem countP_lt_of_witness {p q : Nat → Bool} : ∀ l : List Nat,
    (∀ x ∈ l, p x = true → q x = true) → (∃ x ∈ l, q x = true ∧ p x = false) →
    l.countP p < l.countP q
  | [], _, ⟨x, hx, _⟩ => by simp at hx
  | y :: ys, hpq, ⟨x, hx, hqx, hpx⟩ => by
    have hpq' : ∀ z ∈ ys, p z = true → q z = true := fun z hz => hpq z (by simp [hz])
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have := List.countP_mono_left (l := ys) hpq'
      simp [hqx, hpx]
      omega
    · have ih := countP_lt_of_witness ys hpq' ⟨x, hx', hqx, hpx⟩
      have hy := hpq y (by simp)
      cases hp : p y <;> cases hq : q y <;> simp_all <;> omega

/-- "The location S of the hot 2 cm³ is the same in every fraction": inside S every fraction is ≥ its D2cc, outside S every fraction is ≤ its D2cc -/
def SameHot (k N : Nat) (S : Nat → Bool) (ds : List (List Nat)) : Prop :=
  (List.range N).countP S = k ∧
  ∀ d ∈ ds, d.length = N ∧ ∀ i, i < N →
    (S i = true → D2cc k d ≤ d.getD i 0) ∧ (S i = false → d.getD i 0 ≤ D2cc k d)

/-- The dose of voxel i of the total -/
theorem getD_totalAll (N : Nat) : ∀ (ds : List (List Nat)), (∀ d ∈ ds, d.length = N) →
    ∀ i, (totalAll N ds).getD i 0 = (ds.map (fun d => d.getD i 0)).sum
  | [], _, i => by
    simp [totalAll, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  | d :: ds, h, i => by
    have hl := length_totalAll N ds (fun e he => h e (by simp [he]))
    simp only [totalAll, List.map_cons, List.sum_cons]
    rw [getD_total d _ (by rw [h d (by simp), hl]) i,
      getD_totalAll N ds (fun e he => h e (by simp [he])) i]

theorem sum_le_sum_of_le {f g : List Nat → Nat} : ∀ (ds : List (List Nat)),
    (∀ d ∈ ds, f d ≤ g d) → (ds.map f).sum ≤ (ds.map g).sum
  | [], _ => by simp
  | d :: ds, h => by
    have := h d (by simp)
    have := sum_le_sum_of_le ds (fun e he => h e (by simp [he]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem eq_of_sum_eq {f g : List Nat → Nat} : ∀ (ds : List (List Nat)),
    (∀ d ∈ ds, f d ≤ g d) → (ds.map g).sum = (ds.map f).sum → ∀ d ∈ ds, g d = f d
  | [], _, _, d, hd => by simp at hd
  | e :: es, h, hs, d, hd => by
    have h1 := h e (by simp)
    have h2 := sum_le_sum_of_le es (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons] at hs
    rcases List.mem_cons.mp hd with rfl | hd'
    · omega
    · exact eq_of_sum_eq es (fun x hx => h x (by simp [hx])) (by omega) d hd'

/-- Theorem 5: if the hot 2 cm³ is at the same location in every fraction,
    (a) the sum Σ D2cc(dₜ) does not exceed the true D2cc(T) (it is never an over-estimate; equality is possible)
    (b) exact equality ⟺ S contains a voxel that "in every fraction takes that fraction's D2cc value" -/
theorem theorem5 (k N : Nat) (S : Nat → Bool) (ds : List (List Nat)) (hk : 1 ≤ k)
    (h : SameHot k N S ds) :
    (ds.map (D2cc k)).sum ≤ D2cc k (totalAll N ds) ∧
    (D2cc k (totalAll N ds) = (ds.map (D2cc k)).sum ↔
      ∃ i, i < N ∧ S i = true ∧ ∀ d ∈ ds, d.getD i 0 = D2cc k d) := by
  obtain ⟨hS, hd⟩ := h
  have hlen : ∀ d ∈ ds, d.length = N := fun d hd' => (hd d hd').1
  have hT : (totalAll N ds).length = N := length_totalAll N ds hlen
  let m := (ds.map (D2cc k)).sum
  have hTi : ∀ i, (totalAll N ds).getD i 0 = (ds.map (fun d => d.getD i 0)).sum :=
    getD_totalAll N ds hlen
  -- inside S the total is also ≥ m; outside S the total is also ≤ m
  have hin : ∀ i, i < N → S i = true → m ≤ (totalAll N ds).getD i 0 := by
    intro i hi hs
    rw [hTi]
    exact sum_le_sum_of_le ds (fun d hd' => ((hd d hd').2 i hi).1 hs)
  have hout : ∀ i, i < N → S i = false → (totalAll N ds).getD i 0 ≤ m := by
    intro i hi hs
    rw [hTi]
    exact sum_le_sum_of_le ds (fun d hd' => ((hd d hd').2 i hi).2 hs)
  -- (a)
  have hge : m ≤ D2cc k (totalAll N ds) := by
    rw [D2cc_eq_kth]
    apply lemma2b
    rw [countP_eq_range, hT]
    have : (List.range N).countP S ≤
        (List.range N).countP (fun i => decide (m ≤ (totalAll N ds).getD i 0)) := by
      apply List.countP_mono_left
      intro i hi hs
      simp only [decide_eq_true_eq]
      exact hin i (List.mem_range.mp hi) hs
    omega
  refine ⟨hge, ?_⟩
  constructor
  · -- if exact, S contains a voxel whose total is exactly m
    intro heq
    apply Classical.byContradiction
    intro hne
    have hall : ∀ i, i < N → S i = true → m < (totalAll N ds).getD i 0 := by
      intro i hi hs
      have h1 := hin i hi hs
      rcases Nat.lt_or_eq_of_le h1 with hlt | heq'
      · exact hlt
      · exfalso; apply hne
        refine ⟨i, hi, hs, ?_⟩
        have := eq_of_sum_eq (f := D2cc k) (g := fun d => d.getD i 0) ds
          (fun d hd' => ((hd d hd').2 i hi).1 hs) (by rw [← hTi]; exact heq'.symm)
        exact this
    have : m + 1 ≤ D2cc k (totalAll N ds) := by
      rw [D2cc_eq_kth]
      apply lemma2b
      rw [countP_eq_range, hT]
      have : (List.range N).countP S ≤
          (List.range N).countP (fun i => decide (m + 1 ≤ (totalAll N ds).getD i 0)) := by
        apply List.countP_mono_left
        intro i hi hs
        simp only [decide_eq_true_eq]
        exact hall i (List.mem_range.mp hi) hs
      omega
    omega
  · -- if such a voxel exists, at most k−1 voxels are hotter than m
    rintro ⟨i₀, hi₀, hs₀, hv⟩
    have hTi₀ : (totalAll N ds).getD i₀ 0 = m := by
      rw [hTi]
      have : ds.map (fun d => d.getD i₀ 0) = ds.map (D2cc k) := List.map_congr_left hv
      rw [this]
    have hle : D2cc k (totalAll N ds) ≤ m := by
      rw [D2cc_eq_kth]
      apply lemma2a
      rw [countP_eq_range, hT]
      have := countP_lt_of_witness (p := fun i => decide (m < (totalAll N ds).getD i 0)) (q := S)
        (List.range N)
        (by
          intro i hi hp
          simp only [decide_eq_true_eq] at hp
          cases hs : S i
          · have := hout i (List.mem_range.mp hi) hs; omega
          · rfl)
        ⟨i₀, List.mem_range.mpr hi₀, hs₀, by rw [hTi₀]; simp⟩
      omega
    omega

/-! ## With clinically reported values: "even if it under-estimates, by at most how many Gy" -/

/-- Two fractions: true D2cc ≤ D1cc(1st) + D1cc(2nd) (2 cm³ is 2m voxels, 1 cm³ is m voxels) -/
theorem clinical_two (m : Nat) (a b : List Nat) (hm : 1 ≤ m) :
    D2cc (2 * m) (total a b) ≤ D2cc m a + D2cc m b := by
  have h := theorem3_i (2 * m) a b (m - 1) m (by omega)
  have h2 := kth_antitone b (i := m - 1) (j := m) (by omega)
  rw [D2cc_eq_kth m a, D2cc_eq_kth m b]
  omega

/-- Two fractions: the amount by which the sum under-estimates is ≤ the sum of the per-fraction (D1cc − D2cc) -/
theorem clinical_two_gap (m : Nat) (a b : List Nat) (hm : 1 ≤ m) :
    D2cc (2 * m) (total a b) - (D2cc (2 * m) a + D2cc (2 * m) b) ≤
      (D2cc m a - D2cc (2 * m) a) + (D2cc m b - D2cc (2 * m) b) := by
  have h := clinical_two m a b hm
  have ha := kth_antitone a (i := m - 1) (j := 2 * m - 1) (by omega)
  have hb := kth_antitone b (i := m - 1) (j := 2 * m - 1) (by omega)
  rw [D2cc_eq_kth m a, D2cc_eq_kth m b, D2cc_eq_kth (2 * m) a, D2cc_eq_kth (2 * m) b] at *
  omega

/-- n fractions: if the per-fraction volumes vₜ (voxel counts) add up to at most k + n − 1,
    then true D2cc ≤ Σ D_{vₜ}(dₜ). Assumes 1 ≤ k, at least one fraction, one volume vₜ ≥ 1 per fraction.
    Example: when k is divisible by 4, 4 fractions with D0.5cc each (1/4 of 2 cm³) -/
theorem clinical_n (k N : Nat) (hk : 1 ≤ k) : ∀ (ds : List (List Nat)) (vs : List Nat),
    vs.length = ds.length → ds ≠ [] → (∀ v ∈ vs, 1 ≤ v) →
    vs.sum ≤ k + ds.length - 1 →
    D2cc k (totalAll N ds) ≤ (List.zipWith (fun v d => D2cc v d) vs ds).sum := by
  intro ds vs hlen hne hv hsum
  -- take the 0-based ranks iₜ = vₜ − 1 and increase only the first one so that they add up to exactly k − 1
  obtain ⟨d₀, ds', rfl⟩ : ∃ d₀ ds', ds = d₀ :: ds' := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons d₀ ds' => exact ⟨d₀, ds', rfl⟩
  obtain ⟨v₀, vs', rfl⟩ : ∃ v₀ vs', vs = v₀ :: vs' := by
    cases vs with
    | nil => simp at hlen
    | cons v₀ vs' => exact ⟨v₀, vs', rfl⟩
  simp only [List.length_cons, List.sum_cons] at hlen hsum
  have hv₀ : 1 ≤ v₀ := hv v₀ (by simp)
  have hvs : ∀ v ∈ vs', 1 ≤ v := fun v h => hv v (by simp [h])
  -- the sum of (v − 1) over vs'
  have hsub : ∀ (us : List Nat), (∀ v ∈ us, 1 ≤ v) → (us.map (· - 1)).sum + us.length = us.sum := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      intro h
      have := ih (fun v hv' => h v (by simp [hv']))
      have := h u (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hs' := hsub vs' hvs
  let i₀ := k - 1 - (vs'.map (· - 1)).sum
  let is := i₀ :: vs'.map (· - 1)
  have hislen : is.length = (d₀ :: ds').length := by simp [is]; omega
  have hissum : is.sum + 1 = k := by
    simp only [is, List.sum_cons]
    omega
  have hb := theorem3_iv k N (d₀ :: ds') is hislen hissum
  refine Nat.le_trans hb ?_
  -- a larger rank gives a smaller or equal value
  simp only [is, List.zipWith_cons_cons, List.sum_cons]
  have h0 : kth i₀ d₀ ≤ D2cc v₀ d₀ := by
    rw [D2cc_eq_kth]; exact kth_antitone d₀ (by omega)
  have hrest : ∀ (us : List Nat) (es : List (List Nat)),
      (List.zipWith (fun i d => kth i d) (us.map (· - 1)) es).sum ≤
        (List.zipWith (fun v d => D2cc v d) us es).sum := by
    intro us
    induction us with
    | nil => intro es; simp
    | cons u us ih =>
      intro es
      cases es with
      | nil => simp
      | cons e es =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        have := ih es
        have : kth (u - 1) e = D2cc u e := rfl
        omega
  have := hrest vs' ds'
  omega

/-! ## Tissue-piece volumes that change between fractions (Theorem 6) / splitting voxels into r equal parts -/

/-- Repeat each entry (tissue piece) of the dose d as many times as its volume v (the number of small unit volumes) -/
def expand : List Nat → List Nat → List Nat
  | x :: xs, n :: ns => List.replicate n x ++ expand xs ns
  | _, _ => []

/-- Prepending any entries does not decrease the maximum sum of the top k -/
theorem best_le_append_left (k : Nat) : ∀ (l' l : List Nat), best k l ≤ best k (l' ++ l)
  | [], _ => Nat.le_refl _
  | x :: xs, l => Nat.le_trans (best_le_append_left k xs l) (best_le_cons k x (xs ++ l))

theorem expand_perm : ∀ (d v w : List Nat), v.length = d.length → w.length = d.length →
    (∀ i, v.getD i 0 ≤ w.getD i 0) →
    (expand d w).Perm (expand d (List.zipWith (· - ·) w v) ++ expand d v)
  | [], v, w, _, _, _ => by cases v <;> cases w <;> simp [expand]
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | x :: xs, m :: ms, n :: ns, h1, h2, h => by
    have hmn : m ≤ n := by simpa using h 0
    have ih := expand_perm xs ms ns (by simpa using h1) (by simpa using h2)
      (fun i => by simpa using h (i + 1))
    simp only [expand, List.zipWith_cons_cons]
    have hrep : List.replicate n x = List.replicate (n - m) x ++ List.replicate m x := by
      rw [List.replicate_append_replicate, Nat.sub_add_cancel hmn]
    rw [hrep]
    refine List.Perm.trans (List.Perm.append_left _ ih) ?_
    simp only [List.append_assoc]
    apply List.Perm.append_left
    simp only [← List.append_assoc]
    apply List.Perm.append_right
    exact List.perm_append_comm

/-- When the volumes grow (v ≤ w), the sum of the top K does not decrease -/
theorem topSum_expand_mono (K : Nat) (d v w : List Nat) (hv : v.length = d.length)
    (hw : w.length = d.length) (h : ∀ i, v.getD i 0 ≤ w.getD i 0) :
    topSum K (expand d v) ≤ topSum K (expand d w) := by
  rw [topSum_eq_best, topSum_eq_best, best_perm (expand_perm d v w hv hw h) K]
  exact best_le_append_left K _ _

theorem expand_total : ∀ (a b v : List Nat), a.length = b.length → a.length = v.length →
    expand (total a b) v = total (expand a v) (expand b v)
  | [], [], [], _, _ => by simp [expand, total]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, n :: ns, h1, h2 => by
    rw [total_cons]
    simp only [expand]
    rw [expand_total xs ys ns (by simpa using h1) (by simpa using h2)]
    show List.replicate n (x + y) ++ total (expand xs ns) (expand ys ns) =
      List.zipWith (· + ·) (List.replicate n x ++ expand xs ns) (List.replicate n y ++ expand ys ns)
    rw [List.zipWith_append (by simp)]
    congr 1
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ]

theorem expand_replicate_zero : ∀ (v : List Nat),
    expand (List.replicate v.length 0) v = List.replicate v.sum 0
  | [] => rfl
  | n :: ns => by
    simp only [List.length_cons, List.replicate_succ, expand, List.sum_cons]
    rw [expand_replicate_zero ns, List.replicate_append_replicate]

theorem expand_totalAll (v : List Nat) : ∀ (ds : List (List Nat)), (∀ d ∈ ds, d.length = v.length) →
    expand (totalAll v.length ds) v = totalAll v.sum (ds.map (fun d => expand d v))
  | [], _ => by simp [totalAll, expand_replicate_zero]
  | d :: ds, h => by
    have hl := length_totalAll v.length ds (fun e he => h e (by simp [he]))
    simp only [totalAll, List.map_cons]
    rw [expand_total d _ v (by rw [h d (by simp), hl]) (h d (by simp)),
      expand_totalAll v ds (fun e he => h e (by simp [he]))]

/-- Theorem 6: if, for every tissue piece, the per-fraction volume vₜ is ≥ the reference volume v₀ (not crushed),
    the sum of the M2cc values (sums of the top K unit volumes) computed with each fraction's volumes remains an upper bound of the true value with the reference volumes -/
theorem theorem6 (K : Nat) (v₀ : List Nat) (ds : List (List Nat)) (vs : List (List Nat))
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs.length = ds.length)
    (hvl : ∀ v ∈ vs, v.length = v₀.length)
    (hgrow : ∀ v ∈ vs, ∀ i, v₀.getD i 0 ≤ v.getD i 0) :
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds vs).sum := by
  rw [expand_totalAll v₀ ds hlen]
  refine Nat.le_trans (theorem2_right K v₀.sum _) ?_
  -- each fraction: reference volume ≤ that fraction's volume
  induction ds generalizing vs with
  | nil => simp
  | cons d ds ih =>
    cases vs with
    | nil => simp at hvs
    | cons v vs =>
      simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
      have hd := hlen d (by simp)
      have h1 := topSum_expand_mono K d v₀ v hd.symm (by rw [hvl v (by simp), hd])
        (hgrow v (by simp))
      have h2 := ih vs (fun e he => hlen e (by simp [he])) (by simpa using hvs)
        (fun w hw => hvl w (by simp [hw])) (fun w hw => hgrow w (by simp [hw]))
      omega

/-- An example where crushing breaks it: with the same dose, if the volume of the hot spot is halved, M appears halved -/
theorem theorem6_compressed :
    topSum 2 (expand [10, 0] [2, 2]) = 20 ∧ topSum 2 (expand [10, 0] [1, 3]) = 10 := by
  decide

/-- Splitting each voxel into r equal parts multiplies the number satisfying the condition p by exactly r -/
theorem countP_expand_uniform (p : Nat → Bool) (r : Nat) : ∀ d : List Nat,
    (expand d (List.replicate d.length r)).countP p = r * d.countP p
  | [] => by simp [expand]
  | x :: xs => by
    simp only [List.length_cons, List.replicate_succ, expand, List.countP_append,
      List.countP_replicate, List.countP_cons, countP_expand_uniform p r xs]
    split <;> simp [Nat.mul_add] <;> omega

/-- Splitting each voxel into r equal parts does not change the D value: kth (r·k − 1) = kth (k − 1) (r ≥ 1, 1 ≤ k ≤ length).
    This only preserves the rank for the same volume when it is already a whole number (k) of voxels;
    fractional volumes (when 2 cm³ is not a whole multiple of the voxel volume) and TPS interpolation are not proved -/
theorem kth_refine (r k : Nat) (d : List Nat) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkN : k ≤ d.length) :
    kth (r * k - 1) (expand d (List.replicate d.length r)) = kth (k - 1) d := by
  have h1 : kth (r * k - 1) (expand d (List.replicate d.length r)) ≤ kth (k - 1) d := by
    apply lemma2a
    rw [countP_expand_uniform]
    have := lemma1a (k - 1) d
    have : r * d.countP (fun y => decide (kth (k - 1) d < y)) ≤ r * (k - 1) :=
      Nat.mul_le_mul_left r this
    have : r * (k - 1) + r = r * k := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have h2 : kth (k - 1) d ≤ kth (r * k - 1) (expand d (List.replicate d.length r)) := by
    apply lemma2b
    rw [countP_expand_uniform]
    have := lemma1b (k - 1) d (by omega)
    have : r * k ≤ r * d.countP (fun y => decide (kth (k - 1) d ≤ y)) :=
      Nat.mul_le_mul_left r (by omega)
    have : 1 ≤ r * k := Nat.mul_le_mul hr hk
    omega
  omega

/-! ## Checking with examples -/

-- Example 1 (N = 8, k = 4 -> 2 cm³; 1 cm³ is 2 voxels): true 8 ≤ D1cc+D1cc = 5+5 = 10
example : D2cc 4 (total [5,5,5,3,3,3,3,3] [3,3,3,5,5,5,3,3]) ≤
    D2cc 2 [5,5,5,3,3,3,3,3] + D2cc 2 [3,3,3,5,5,5,3,3] := by decide


/-! # The part of Theorem 7 (the worst case for three or more fractions) that is shown in Lean

- (b) Three fractions (W fixed, the voxels within X and Y rearranged), all three of the same length N ≥ 1, k = N,
  and the total dose of the three fractions = N·B: "some rearrangement gives D_N ≥ B" ⟺ "one single choice of
  rearrangements X', Y' makes EVERY voxel total W_i + X'_i + Y'_i equal to B" (numerical 3-dimensional matching).
  The proof uses the total-sum condition (without it, "every total ≥ B" need not mean "every total = B")
- (a) Any number of fractions (not restricted to three or more), every fraction of length N, 1 ≤ k ≤ N:
  "some rearrangement of the voxels within each fraction gives D_k ≥ w" ⟺ "each fraction's top k values can be
  placed into k slots (one value per slot, in some order) so that EVERY slot sum is ≥ w"
NP-completeness itself (Garey–Johnson SP16) is cited. -/

/-! ## Small tools -/

theorem perm_sum {l₁ l₂ : List Nat} (p : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

theorem getD_mem : ∀ (l : List Nat) (i : Nat), i < l.length → l.getD i 0 ∈ l
  | [], i, h => by simp at h
  | x :: xs, 0, _ => by simp
  | x :: xs, i + 1, h => by
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem x (getD_mem xs i (by simp at h; omega))

theorem getD_append_left : ∀ (l r : List Nat) (j : Nat), j < l.length → (l ++ r).getD j 0 = l.getD j 0
  | [], r, j, h => by simp at h
  | x :: xs, r, 0, _ => by simp
  | x :: xs, r, j + 1, h => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_append_left xs r j (by simp at h; omega)

theorem getD_map (g : Nat → Nat) : ∀ (l : List Nat) (j : Nat), j < l.length →
    (l.map g).getD j 0 = g (l.getD j 0)
  | [], j, h => by simp at h
  | x :: xs, 0, _ => by simp
  | x :: xs, j + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map g xs j (by simp at h; omega)

/-- Reading out the doses at indices 0..N−1 gives back the original list -/
theorem map_getD_range : ∀ l : List Nat, (List.range l.length).map (fun i => l.getD i 0) = l
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.getD_cons_zero]
    congr 1
    conv => rhs; rw [← map_getD_range xs]
    apply List.map_congr_left
    intro i _
    simp [Function.comp]

/-! ## (b) Three fractions, k = N: the same as numerical 3-dimensional matching -/

/-- When k = N, D_N (the N-th value = the lowest value) ≥ B ⟺ every voxel is ≥ B -/
theorem kth_last_ge_iff (T : List Nat) (B : Nat) (hq : 1 ≤ T.length) :
    B ≤ kth (T.length - 1) T ↔ ∀ y ∈ T, B ≤ y := by
  constructor
  · intro h y hy
    have h1 := lemma1b (T.length - 1) T (by omega)
    have h2 : T.countP (fun y => decide (kth (T.length - 1) T ≤ y)) = T.length := by
      have := List.countP_le_length (p := fun y => decide (kth (T.length - 1) T ≤ y)) (l := T)
      omega
    have := (List.countP_eq_length.mp h2) y hy
    simp only [decide_eq_true_eq] at this
    omega
  · intro h
    apply lemma2b
    rw [List.countP_eq_length.mpr (fun y hy => by simpa using h y hy)]
    omega

theorem length_mul_le_sum (B : Nat) : ∀ T : List Nat, (∀ y ∈ T, B ≤ y) → T.length * B ≤ T.sum
  | [], _ => by simp
  | x :: xs, h => by
    have := length_mul_le_sum B xs (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

theorem all_eq_of_ge (B : Nat) : ∀ T : List Nat, (∀ y ∈ T, B ≤ y) → T.sum = T.length * B →
    ∀ y ∈ T, y = B
  | [], _, _, y, hy => by simp at hy
  | x :: xs, h, hs, y, hy => by
    have hxs := length_mul_le_sum B xs (fun z hz => h z (by simp [hz]))
    have hx := h x (by simp)
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul] at hs
    rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · exact all_eq_of_ge B xs (fun z hz => h z (by simp [hz])) (by omega) y hy'

/-- (b): three fractions (W fixed; X, Y rearranged), all of length q ≥ 1, k = q, total sum = q·B:
    "some rearrangement gives D_q ≥ B" ⟺ "one rearrangement (X', Y') makes every voxel total exactly B".
    The right-hand side is "numerical 3-dimensional matching" (NP-complete in the strong sense; Garey–Johnson SP16). -/
theorem theorem7b (W X Y : List Nat) (B : Nat) (hX : X.length = W.length) (hY : Y.length = W.length)
    (hq : 1 ≤ W.length) (hsum : W.sum + X.sum + Y.sum = W.length * B) :
    (∃ X' Y', X'.Perm X ∧ Y'.Perm Y ∧ B ≤ D2cc W.length (total W (total X' Y'))) ↔
      (∃ X' Y', X'.Perm X ∧ Y'.Perm Y ∧ ∀ y ∈ total W (total X' Y'), y = B) := by
  have key : ∀ X' Y', X'.Perm X → Y'.Perm Y →
      (B ≤ D2cc W.length (total W (total X' Y')) ↔ ∀ y ∈ total W (total X' Y'), y = B) := by
    intro X' Y' pX pY
    have hX' : X'.length = W.length := by rw [pX.length_eq, hX]
    have hY' : Y'.length = W.length := by rw [pY.length_eq, hY]
    have hXY : (total X' Y').length = W.length := by rw [length_total X' Y' (by omega), hX']
    have hT : (total W (total X' Y')).length = W.length := length_total W _ (by omega)
    have hTs : (total W (total X' Y')).sum = W.length * B := by
      rw [sum_total W _ (by omega), sum_total X' Y' (by omega), perm_sum pX, perm_sum pY]
      omega
    rw [D2cc_eq_kth, ← hT]
    rw [kth_last_ge_iff _ B (by omega)]
    constructor
    · intro h
      exact all_eq_of_ge B _ h (by rw [hTs, hT])
    · intro h y hy
      rw [h y hy]
      exact Nat.le_refl _
  constructor
  · rintro ⟨X', Y', pX, pY, h⟩
    exact ⟨X', Y', pX, pY, (key X' Y' pX pY).mp h⟩
  · rintro ⟨X', Y', pX, pY, h⟩
    exact ⟨X', Y', pX, pY, (key X' Y' pX pY).mpr h⟩

/-! ## (a) Worst case = maximum over assignments of the top k values -/

/-- Relate two lists of lists pair by pair by the relation R -/
def AllPairs (R : List Nat → List Nat → Prop) : List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ AllPairs R as bs
  | _, _ => False

/-- Assignment: an ordering P of each fraction's top k values -/
def IsAssign (k : Nat) (Ps ds : List (List Nat)) : Prop :=
  AllPairs (fun P d => P.Perm ((sortDesc d).take k)) Ps ds

theorem length_top (k : Nat) (d : List Nat) (hk : k ≤ d.length) : ((sortDesc d).take k).length = k := by
  simp [length_sortDesc]; omega

/-- One direction of (a): an assignment can be realized directly as a rearrangement (the top k first, the rest after them) -/
theorem theorem7a_realize (k N : Nat) (hk1 : 1 ≤ k) (hkN : k ≤ N) (w : Nat) :
    ∀ (Ps ds : List (List Nat)), (∀ d ∈ ds, d.length = N) → IsAssign k Ps ds →
    (∀ j, j < k → w ≤ (Ps.map (fun P => P.getD j 0)).sum) →
    ∃ ds' : List (List Nat), AllPairs (fun a b => a.Perm b) ds' ds ∧ (∀ d ∈ ds', d.length = N) ∧
      w ≤ D2cc k (totalAll N ds') := by
  -- first build P ++ (rest) for each fraction and show that the totals of the first k entries are the sums of the P's
  have build : ∀ (Ps ds : List (List Nat)), (∀ d ∈ ds, d.length = N) → IsAssign k Ps ds →
      ∃ ds' : List (List Nat), AllPairs (fun a b => a.Perm b) ds' ds ∧ (∀ d ∈ ds', d.length = N) ∧
        ∀ j, j < k → (totalAll N ds').getD j 0 = (Ps.map (fun P => P.getD j 0)).sum := by
    intro Ps
    induction Ps with
    | nil =>
      intro ds _ h
      cases ds with
      | nil =>
        refine ⟨[], trivial, by simp, ?_⟩
        intro j hj
        simp [totalAll, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      | cons _ _ => exact absurd h (by simp [IsAssign, AllPairs])
    | cons P Ps ih =>
      intro ds hl h
      cases ds with
      | nil => exact absurd h (by simp [IsAssign, AllPairs])
      | cons d ds =>
        obtain ⟨hP, hrest⟩ := h
        obtain ⟨ds', hp', hl', hj'⟩ := ih ds (fun e he => hl e (by simp [he])) hrest
        have hd := hl d (by simp)
        let d' := P ++ (sortDesc d).drop k
        have hPlen : P.length = k := by rw [hP.length_eq, length_top k d (by omega)]
        have pd : d'.Perm d :=
          ((hP.append_right _).trans (by rw [List.take_append_drop])).trans (perm_sortDesc d)
        have hd' : d'.length = N := by rw [pd.length_eq, hd]
        refine ⟨d' :: ds', ⟨pd, hp'⟩, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hd'
          · exact hl' e he'
        · intro j hj
          have hlT := length_totalAll N ds' hl'
          simp only [totalAll, List.map_cons, List.sum_cons]
          rw [getD_total d' _ (by rw [hd', hlT]) j, hj' j hj]
          show (P ++ (sortDesc d).drop k).getD j 0 + _ = _
          rw [getD_append_left P _ j (by omega)]
  intro Ps ds hl h hw
  obtain ⟨ds', hp, hl', hj⟩ := build Ps ds hl h
  refine ⟨ds', hp, hl', ?_⟩
  rw [D2cc_eq_kth]
  apply lemma2b
  have := countP_ge_of_prefix w (totalAll N ds') k (by rw [length_totalAll N ds' hl']; exact hkN)
    (fun p hp => by rw [hj p hp]; exact hw p hp)
  omega

/-- Removing one copy of the value at position ρ from a list sorted in descending order leaves the entries before ρ unchanged and shifts the later entries forward by one -/
theorem sorted_erase_getD : ∀ (s : List Nat), s.Pairwise (· ≥ ·) → ∀ ρ, ρ < s.length →
    ∀ j, (s.erase (s.getD ρ 0)).getD j 0 = if j < ρ then s.getD j 0 else s.getD (j + 1) 0
  | [], _, ρ, h, _ => by simp at h
  | y :: ys, hs, ρ, hρ, j => by
    have hs' := List.pairwise_cons.mp hs
    by_cases hy : y = (y :: ys).getD ρ 0
    · -- the head is removed
      rw [← hy, List.erase_cons_head]
      split
      · rename_i hj
        -- j < ρ: positions 0..ρ all hold the same value y
        have a1 := sorted_getD_antitone (y :: ys) hs 0 (j + 1) (by omega)
        have a2 := sorted_getD_antitone (y :: ys) hs (j + 1) ρ (by omega)
        have a3 := sorted_getD_antitone (y :: ys) hs 0 j (by omega)
        have a4 := sorted_getD_antitone (y :: ys) hs j ρ (by omega)
        simp only [List.getD_cons_zero, List.getD_cons_succ] at a1 a2 a3 a4 ⊢
        omega
      · simp
    · -- the head stays (ρ ≥ 1)
      have hρ1 : ρ ≠ 0 := by intro h0; subst h0; simp at hy
      obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
      simp only [List.getD_cons_succ] at hy ⊢
      rw [List.erase_cons]
      have hne : (y == ys.getD ρ' 0) = false := by simpa using hy
      rw [hne]
      simp only [Bool.false_eq_true, ite_false]
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [sorted_erase_getD ys hs'.2 ρ' (by simp at hρ; omega) j]
        by_cases hj : j < ρ' <;> simp [hj] <;> omega

/-- Restated with kth: the value at rank j after removing the value at rank ρ -/
theorem kth_erase (l : List Nat) (ρ : Nat) (hρ : ρ < l.length) (j : Nat) :
    kth j (l.erase (kth ρ l)) = if j < ρ then kth j l else kth (j + 1) l := by
  have p : ((sortDesc l).erase (kth ρ l)).Perm (l.erase (kth ρ l)) :=
    (perm_sortDesc l).erase _
  rw [← kth_perm p]
  have hs : ((sortDesc l).erase ((sortDesc l).getD ρ 0)).Pairwise (· ≥ ·) :=
    (sorted_sortDesc l).sublist List.erase_sublist
  show (sortDesc ((sortDesc l).erase ((sortDesc l).getD ρ 0))).getD j 0 =
    if j < ρ then (sortDesc l).getD j 0 else (sortDesc l).getD (j + 1) 0
  rw [sortDesc_of_sorted _ hs]
  exact sorted_erase_getD (sortDesc l) (sorted_sortDesc l) ρ (by rw [length_sortDesc]; exact hρ) j

theorem kth_mem (l : List Nat) (j : Nat) (hj : j < l.length) : kth j l ∈ l :=
  (perm_sortDesc l).mem_iff.mp (getD_mem _ j (by rw [length_sortDesc]; exact hj))

/-- If V is ≥ U when compared rank by rank in descending order, V can be rearranged so that it is ≥ U position by position -/
theorem pair_exists : ∀ (U V : List Nat), U.length = V.length → (∀ j, kth j U ≤ kth j V) →
    ∃ P : List Nat, P.Perm V ∧ ∀ j, U.getD j 0 ≤ P.getD j 0
  | [], V, h, _ => by
    cases V with
    | nil => exact ⟨[], List.Perm.refl _, fun j => by simp⟩
    | cons _ _ => simp at h
  | u :: U', V, hlen, hdom => by
    let U := u :: U'
    let ρ := U.countP (fun y => decide (u < y))
    -- u is at rank ρ of U in descending order
    have hρU : kth ρ U = u := by
      have h1 : kth ρ U ≤ u := lemma2a u ρ U (Nat.le_refl _)
      have h2 : u ≤ kth ρ U := by
        apply lemma2b
        have := countP_le_split u U
        have : 1 ≤ U.countP (fun y => decide (y = u)) := by
          simp [U]
        omega
      omega
    have hρlen : ρ < V.length := by
      have : ρ < U.length := by
        have := List.countP_le_length (p := fun y => decide (u < y)) (l := U')
        simp [ρ, U]
        omega
      rw [← hlen]; exact this
    let v := kth ρ V
    have huv : u ≤ v := by rw [← hρU]; exact hdom ρ
    have hv : v ∈ V := kth_mem V ρ hρlen
    let V' := V.erase v
    have pV : V.Perm (v :: V') := List.perm_cons_erase hv
    have hU' : U' = U.erase (kth ρ U) := by rw [hρU]; simp [U]
    have hdom' : ∀ j, kth j U' ≤ kth j V' := by
      intro j
      rw [hU', kth_erase U ρ (by rw [hlen]; exact hρlen) j,
        show V' = V.erase (kth ρ V) from rfl, kth_erase V ρ hρlen j]
      split
      · exact hdom j
      · exact hdom (j + 1)
    have hlen' : U'.length = V'.length := by
      have := pV.length_eq
      simp at this hlen
      omega
    obtain ⟨P', pP', hP'⟩ := pair_exists U' V' hlen' hdom'
    refine ⟨v :: P', ((pP'.cons v).trans pV.symm), ?_⟩
    intro j
    cases j with
    | zero => simpa using huv
    | succ j => simpa using hP' j

/-- The list of values of a subset of the voxels is ≤ the original list when compared rank by rank in descending order -/
theorem kth_sublist_le {U d : List Nat} (h : U.Sublist d) (j : Nat) : kth j U ≤ kth j d := by
  apply lemma2a
  exact Nat.le_trans (h.countP_le) (lemma1a j d)

theorem kth_top (k : Nat) (d : List Nat) (j : Nat) (hj : j < k) :
    kth j ((sortDesc d).take k) = kth j d := by
  have hs : ((sortDesc d).take k).Pairwise (· ≥ ·) :=
    (sorted_sortDesc d).sublist (List.take_sublist k _)
  unfold kth
  rw [sortDesc_of_sorted _ hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take]
  simp [hj]

/-- The other direction of (a): for any rearrangement, if D_k of the total is ≥ w,
    there is an assignment of the top k values in which the total of every slot is ≥ w -/
theorem theorem7a_assign (k N : Nat) (hk1 : 1 ≤ k) (hkN : k ≤ N) (w : Nat)
    (ds : List (List Nat)) (hl : ∀ d ∈ ds, d.length = N) (hw : w ≤ D2cc k (totalAll N ds)) :
    ∃ Ps, IsAssign k Ps ds ∧ ∀ j, j < k → w ≤ (Ps.map (fun P => P.getD j 0)).sum := by
  let T := totalAll N ds
  have hT : T.length = N := length_totalAll N ds hl
  -- among the indices of the voxels whose total is ≥ w, let H be the first k
  let F := (List.range N).filter (fun i => decide (w ≤ T.getD i 0))
  let H := F.take k
  have hw' : w ≤ kth (k - 1) T := by rw [D2cc_eq_kth] at hw; exact hw
  have hF : k ≤ F.length := by
    have h1 := lemma1b (k - 1) T (by omega)
    have h2 : T.countP (fun y => decide (kth (k - 1) T ≤ y)) ≤ T.countP (fun y => decide (w ≤ y)) := by
      apply List.countP_mono_left
      intro y _ hy
      simp only [decide_eq_true_eq] at hy ⊢
      omega
    have h3 : T.countP (fun y => decide (w ≤ y)) = F.length := by
      rw [countP_eq_range, hT, List.countP_eq_length_filter]
    omega
  have hH : H.length = k := by simp [H]; omega
  have hHsub : H.Sublist (List.range N) := (List.take_sublist k F).trans List.filter_sublist
  have hHw : ∀ j, j < k → w ≤ T.getD (H.getD j 0) 0 := by
    intro j hj
    have hmem : H.getD j 0 ∈ F := (List.take_sublist k F).subset (getD_mem H j (by omega))
    simpa [F] using (List.mem_filter.mp hmem).2
  -- each fraction: the values U on H are bounded from above, position by position, by the top k
  have each : ∀ d : List Nat, d.length = N → ∃ P : List Nat, P.Perm ((sortDesc d).take k) ∧
      ∀ j, j < k → d.getD (H.getD j 0) 0 ≤ P.getD j 0 := by
    intro d hd
    let U := H.map (fun i => d.getD i 0)
    have hUsub : U.Sublist d := by
      have := hHsub.map (fun i => d.getD i 0)
      rw [← hd, map_getD_range d] at this
      exact this
    have hUlen : U.length = ((sortDesc d).take k).length := by
      rw [List.length_map, hH, length_top k d (by omega)]
    have hdom : ∀ j, kth j U ≤ kth j ((sortDesc d).take k) := by
      intro j
      by_cases hj : j < k
      · rw [kth_top k d j hj]; exact kth_sublist_le hUsub j
      · have : kth j U = 0 := by
          unfold kth
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_sortDesc]; simp [U]; omega)]
          rfl
        omega
    obtain ⟨P, pP, hP⟩ := pair_exists U _ hUlen hdom
    refine ⟨P, pP, fun j hj => ?_⟩
    have := hP j
    rw [getD_map _ H j (by omega)] at this
    exact this
  -- combine all fractions
  have collect : ∀ (es : List (List Nat)), (∀ d ∈ es, d.length = N) →
      ∃ Ps, IsAssign k Ps es ∧ ∀ j, j < k →
        (es.map (fun d => d.getD (H.getD j 0) 0)).sum ≤ (Ps.map (fun P => P.getD j 0)).sum := by
    intro es
    induction es with
    | nil => intro _; exact ⟨[], trivial, fun j _ => by simp⟩
    | cons d es ih =>
      intro hl'
      obtain ⟨Ps, hPs, hsum⟩ := ih (fun e he => hl' e (by simp [he]))
      obtain ⟨P, pP, hP⟩ := each d (hl' d (by simp))
      refine ⟨P :: Ps, ⟨pP, hPs⟩, fun j hj => ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have := hP j hj
      have := hsum j hj
      omega
  obtain ⟨Ps, hPs, hsum⟩ := collect ds hl
  refine ⟨Ps, hPs, fun j hj => ?_⟩
  have h1 := hHw j hj
  have h2 := hsum j hj
  rw [show T = totalAll N ds from rfl, getD_totalAll N ds hl] at h1
  omega

/-- Theorem 7(a) (every fraction of length N, 1 ≤ k ≤ N): worst case (the maximum of D_k over all rearrangements) ≥ w
    ⟺ there is an assignment of the top k values in which the total of every slot j < k is ≥ w -/
theorem theorem7a (k N : Nat) (hk1 : 1 ≤ k) (hkN : k ≤ N) (w : Nat)
    (ds : List (List Nat)) (hl : ∀ d ∈ ds, d.length = N) :
    (∃ ds', AllPairs (fun a b => a.Perm b) ds' ds ∧ (∀ d ∈ ds', d.length = N) ∧
        w ≤ D2cc k (totalAll N ds')) ↔
      (∃ Ps, IsAssign k Ps ds ∧ ∀ j, j < k → w ≤ (Ps.map (fun P => P.getD j 0)).sum) := by
  constructor
  · rintro ⟨ds', hp, hl', hw⟩
    obtain ⟨Ps, hPs, hsum⟩ := theorem7a_assign k N hk1 hkN w ds' hl' hw
    -- ds' and ds are rearrangements of each other fraction by fraction, so their top k are also the same
    have conv : ∀ (Ps es' es : List (List Nat)), AllPairs (fun a b => a.Perm b) es' es →
        IsAssign k Ps es' → IsAssign k Ps es := by
      intro Ps
      induction Ps with
      | nil =>
        intro es' es h1 h2
        cases es' <;> cases es <;> simp_all [IsAssign, AllPairs]
      | cons P Ps ih =>
        intro es' es h1 h2
        cases es' with
        | nil => simp [IsAssign, AllPairs] at h2
        | cons e' es' =>
          cases es with
          | nil => simp [AllPairs] at h1
          | cons e es =>
            obtain ⟨pe, h1'⟩ := h1
            obtain ⟨pP, h2'⟩ := h2
            refine ⟨?_, ih es' es h1' h2'⟩
            have : (sortDesc e').take k = (sortDesc e).take k := by
              have hs1 := sorted_sortDesc e'
              have hs2 := sorted_sortDesc e
              -- lists that are rearrangements of each other are equal once sorted in descending order
              apply List.ext_getElem?
              intro j
              have hk := kth_perm pe j
              unfold kth at hk
              simp only [List.getElem?_take]
              split
              · have l1 := length_sortDesc e'
                have l2 := length_sortDesc e
                have le := pe.length_eq
                by_cases hj : j < (sortDesc e').length
                · rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at hk
                  simpa using hk
                · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
              · rfl
            show P.Perm ((sortDesc e).take k)
            rw [← this]; exact pP
    exact ⟨Ps, conv Ps ds' ds hp hPs, hsum⟩
  · rintro ⟨Ps, hPs, hsum⟩
    exact theorem7a_realize k N hk1 hkN w Ps ds hl hPs hsum

/-! ## Supplement to Theorem 1: the counterexample satisfies "the hot 2 cm³ is at the same location in every fraction", and "the true D2cc is always ≤ the sum" does not hold -/

/-- Example 2 ([5,3,1] and [3,5,1]) satisfies SameHot with voxels 0 and 1 as the hot 2 cm³ -/
theorem theorem1_sameHot : SameHot 2 3 (fun i => decide (i < 2)) [[5, 3, 1], [3, 5, 1]] := by
  refine ⟨by decide, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> intro i hi <;>
    (have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
     rcases h3 with rfl | rfl | rfl <;> decide)

/-- In Example 2 the hot 2 cm³ is at the same location in every fraction, yet the sum (6) is below the true value (8) -/
theorem theorem1_sameHot_under :
    D2cc 2 (totalAll 3 [[5, 3, 1], [3, 5, 1]]) > ([[5, 3, 1], [3, 5, 1]].map (D2cc 2)).sum := by
  decide

/-- "The sum is always ≥ the true value (conservative)" does not hold -/
theorem sum_not_always_conservative :
    ¬ ∀ d₁ d₂ : List Nat, d₁.length = d₂.length →
        D2cc 2 (total d₁ d₂) ≤ D2cc 2 d₁ + D2cc 2 d₂ := by
  intro h
  have h1 := h [5, 3, 1] [3, 5, 1] rfl
  exact absurd h1 (by decide)

/-! ## General form of Theorem 1: for every k ≥ 2 and N ≥ k, the sum can under-estimate although the hot 2 cm³ is at the same location in every fraction

First fraction d₁ = (2, …, 2, 1, 0, …, 0) (k−1 twos, one 1, N−k zeros),
second fraction d₂ = (1, 2, …, 2, 0, …, 0) (one 1, k−1 twos, N−k zeros).
Both have D2cc = 1 (sum 2); the total (3, 4, …, 4, 3, 0, …, 0) has D2cc = 3.
The hot k voxels (indices 0 to k−1) are the same in both fractions (SameHot). -/

/-- Dose of the first fraction in the general form of Theorem 1: (2, …, 2, 1, 0, …, 0) -/
def thm1Dose1 (k N : Nat) : List Nat := List.replicate (k - 1) 2 ++ [1] ++ List.replicate (N - k) 0

/-- Dose of the second fraction in the general form of Theorem 1: (1, 2, …, 2, 0, …, 0) -/
def thm1Dose2 (k N : Nat) : List Nat := [1] ++ List.replicate (k - 1) 2 ++ List.replicate (N - k) 0

theorem zipWith_add_replicate (a b : Nat) : ∀ n,
    List.zipWith (· + ·) (List.replicate n a) (List.replicate n b) = List.replicate n (a + b)
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, zipWith_add_replicate a b n]

theorem thm1Dose1_eq (m n : Nat) :
    thm1Dose1 (m + 2) (m + 2 + n) = 2 :: (List.replicate m 2 ++ 1 :: List.replicate n 0) := by
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 + n - (m + 2) = n := by omega
  simp [thm1Dose1, e1, e2, List.replicate_succ]

theorem thm1Dose2_eq (m n : Nat) :
    thm1Dose2 (m + 2) (m + 2 + n) = 1 :: (List.replicate m 2 ++ 2 :: List.replicate n 0) := by
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 + n - (m + 2) = n := by omega
  simp [thm1Dose2, e1, e2, List.replicate_succ']

theorem total_thm1Dose (m n : Nat) :
    total (thm1Dose1 (m + 2) (m + 2 + n)) (thm1Dose2 (m + 2) (m + 2 + n)) =
      3 :: (List.replicate m 4 ++ 3 :: List.replicate n 0) := by
  rw [thm1Dose1_eq, thm1Dose2_eq]
  simp only [total, List.zipWith_cons_cons]
  rw [List.zipWith_append (by simp), zipWith_add_replicate, List.zipWith_cons_cons,
    zipWith_add_replicate]

theorem getD_replicate_zero (n j : Nat) : (List.replicate n 0).getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem getD_shape_tail (b c n : Nat) : ∀ (m i : Nat),
    (List.replicate m b ++ c :: List.replicate n 0).getD i 0 =
      if i < m then b else if i = m then c else 0
  | 0, 0 => by simp
  | 0, i + 1 => by
    simp only [List.replicate_zero, List.nil_append, List.getD_cons_succ, getD_replicate_zero]
    simp
  | m + 1, 0 => by simp [List.replicate_succ]
  | m + 1, i + 1 => by
    simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ]
    rw [getD_shape_tail b c n m i]
    by_cases h1 : i < m
    · simp [h1, show i + 1 < m + 1 by omega]
    · by_cases h2 : i = m
      · subst h2; simp
      · simp [h1, h2, show ¬ i + 1 < m + 1 by omega]

/-- Voxel i of (a, b, …, b, c, 0, …, 0) -/
theorem getD_shape (a b c m n i : Nat) :
    (a :: (List.replicate m b ++ c :: List.replicate n 0)).getD i 0 =
      if i = 0 then a else if i ≤ m then b else if i = m + 1 then c else 0 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [List.getD_cons_succ, getD_shape_tail]
    by_cases h1 : i < m
    · simp [h1, show i + 1 ≤ m by omega]
    · by_cases h2 : i = m
      · subst h2
        simp [show ¬ (i + 1 ≤ i) by omega]
      · simp [h1, h2, show ¬ i + 1 ≤ m by omega]

theorem D2cc_thm1Dose1 (m n : Nat) :
    D2cc (m + 2) (2 :: (List.replicate m 2 ++ 1 :: List.replicate n 0)) = 1 := by
  rw [D2cc_eq_kth]
  apply Nat.le_antisymm
  · apply lemma2a
    simp [List.countP_append, List.countP_replicate]
  · apply lemma2b
    simp [List.countP_append, List.countP_replicate]

theorem D2cc_thm1Dose2 (m n : Nat) :
    D2cc (m + 2) (1 :: (List.replicate m 2 ++ 2 :: List.replicate n 0)) = 1 := by
  rw [D2cc_eq_kth]
  apply Nat.le_antisymm
  · apply lemma2a
    simp [List.countP_append, List.countP_replicate]
  · apply lemma2b
    simp [List.countP_append, List.countP_replicate]

theorem D2cc_thm1Total (m n : Nat) :
    D2cc (m + 2) (3 :: (List.replicate m 4 ++ 3 :: List.replicate n 0)) = 3 := by
  rw [D2cc_eq_kth]
  apply Nat.le_antisymm
  · apply lemma2a
    simp [List.countP_append, List.countP_replicate]
  · apply lemma2b
    simp [List.countP_append, List.countP_replicate]

/-- Among the indices 0 to N−1, exactly min N k are less than k -/
theorem countP_range_lt (k : Nat) : ∀ N, (List.range N).countP (fun i => decide (i < k)) = min N k
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_lt k N]
    simp only [List.countP_cons, List.countP_nil]
    by_cases h : N < k <;> simp [h] <;> omega

/-- Adding a list of zeros changes nothing -/
theorem total_replicate_zero : ∀ d : List Nat, total d (List.replicate d.length 0) = d
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, List.replicate_succ, total_cons, total_replicate_zero xs, Nat.add_zero]

theorem length_thm1Dose1 (k N : Nat) (hk : 1 ≤ k) (hkN : k ≤ N) : (thm1Dose1 k N).length = N := by
  simp [thm1Dose1]; omega

theorem length_thm1Dose2 (k N : Nat) (hk : 1 ≤ k) (hkN : k ≤ N) : (thm1Dose2 k N).length = N := by
  simp [thm1Dose2]; omega

/-- General form of Theorem 1 (with values): if k ≥ 2 and N ≥ k, the d₁ and d₂ above satisfy SameHot,
    D2cc(d₁) = D2cc(d₂) = 1 (sum 2), and the true D2cc(d₁ + d₂) = 3 -/
theorem theorem1_general_values (k N : Nat) (hk : 2 ≤ k) (hkN : k ≤ N) :
    SameHot k N (fun i => decide (i < k)) [thm1Dose1 k N, thm1Dose2 k N] ∧
    D2cc k (thm1Dose1 k N) = 1 ∧ D2cc k (thm1Dose2 k N) = 1 ∧
    D2cc k (total (thm1Dose1 k N) (thm1Dose2 k N)) = 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = m + 2 + n := ⟨N - (m + 2), by omega⟩
  have l1 := length_thm1Dose1 (m + 2) (m + 2 + n) (by omega) (by omega)
  have l2 := length_thm1Dose2 (m + 2) (m + 2 + n) (by omega) (by omega)
  rw [thm1Dose1_eq] at l1 ⊢
  rw [thm1Dose2_eq] at l2 ⊢
  refine ⟨⟨by rw [countP_range_lt]; omega, ?_⟩, D2cc_thm1Dose1 m n, D2cc_thm1Dose2 m n, ?_⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨l1, fun i _ => ?_⟩
      rw [getD_shape, D2cc_thm1Dose1]
      refine ⟨fun hS => ?_, fun hS => ?_⟩ <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hS <;>
        (repeat' split) <;> omega
    · refine ⟨l2, fun i _ => ?_⟩
      rw [getD_shape, D2cc_thm1Dose2]
      refine ⟨fun hS => ?_, fun hS => ?_⟩ <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hS <;>
        (repeat' split) <;> omega
  · rw [← thm1Dose1_eq, ← thm1Dose2_eq, total_thm1Dose, D2cc_thm1Total]

/-- General form of Theorem 1: if k ≥ 2 and N ≥ k (however small 2 cm³ is compared with the organ),
    there are doses for two fractions in which the hot 2 cm³ (voxels 0 to k−1) is at the same location in both, yet the sum of the D2cc values is below the true value.
    (The second form uses the same notation as Theorem 5: the total is taken with totalAll and the per-fraction D2cc values are summed) -/
theorem theorem1_general (k N : Nat) (hk : 2 ≤ k) (hkN : k ≤ N) :
    ∃ d₁ d₂ : List Nat, d₁.length = N ∧ d₂.length = N ∧
      SameHot k N (fun i => decide (i < k)) [d₁, d₂] ∧
      D2cc k d₁ + D2cc k d₂ < D2cc k (total d₁ d₂) ∧
      ([d₁, d₂].map (D2cc k)).sum < D2cc k (totalAll N [d₁, d₂]) := by
  obtain ⟨hS, h1, h2, hT⟩ := theorem1_general_values k N hk hkN
  have l1 := length_thm1Dose1 k N (by omega) hkN
  have l2 := length_thm1Dose2 k N (by omega) hkN
  have hall : totalAll N [thm1Dose1 k N, thm1Dose2 k N] = total (thm1Dose1 k N) (thm1Dose2 k N) := by
    have e := total_replicate_zero (thm1Dose2 k N)
    rw [l2] at e
    simp only [totalAll, e]
  refine ⟨thm1Dose1 k N, thm1Dose2 k N, l1, l2, hS, ?_, ?_⟩
  · rw [h1, h2, hT]; decide
  · rw [hall, hT]; simp [h1, h2]

end D2cc

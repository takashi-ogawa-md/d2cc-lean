import D2cc.Theorems1to7

/-!
# Checking that the hypotheses can really be satisfied (non-vacuity witnesses): Theorems 1-7

Examples that satisfy the project's own conditions (`SameHot`, `AllPairs`, `IsAssign`) with meaningful values,
and examples that satisfy all hypotheses of the main theorems with concrete values and actually apply those theorems.
If no values satisfying the hypotheses can be constructed, the theorem is suspected of being "vacuous" (its hypotheses are contradictory and it says nothing).

Choice of values: k ≥ 2, number of voxels N ≥ 3 usually (only wit_allPairs and the Theorem 6 and Theorem 7(b) examples use lists of length 2), number of fractions ≥ 2, doses not all equal (no all-zero lists, no empty lists).
The values in the theorem statements are written so that `decide` can compute them directly.
-/

namespace D2cc.Witnesses

/-! ## 1. Examples satisfying the project's own conditions -/

/-- SameHot: in all 3 fractions, voxels 0 and 1 are the hottest 2 voxels (k = 2, N = 3). The doses differ from fraction to fraction -/
theorem wit_sameHot :
    SameHot 2 3 (fun i => decide (i < 2)) [[6, 4, 1], [5, 7, 2], [3, 3, 0]] := by
  refine ⟨by decide, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> intro i hi <;>
    (have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
     rcases h3 with rfl | rfl | rfl <;> decide)

/-- AllPairs: both pairs are rearrangements of each other (lengths 3 and 2, all entries distinct) -/
theorem wit_allPairs :
    AllPairs (fun a b => a.Perm b) [[1, 2, 3], [4, 5]] [[3, 2, 1], [5, 4]] := by
  simp only [AllPairs]
  exact ⟨by decide, by decide, trivial⟩

/-- IsAssign: 2 fractions; the top 2 values of each fraction placed in swapped order (k = 2, N = 3) -/
theorem wit_isAssign : IsAssign 2 [[3, 5], [4, 6]] [[5, 1, 3], [2, 6, 4]] := by
  simp only [IsAssign, AllPairs]
  exact ⟨by decide, by decide, trivial⟩

/-! ## 2. Examples that satisfy all hypotheses of a theorem and apply it -/

/-- Theorem 2: 2 fractions (the doses of Example 2), k = 2, N = 3 -/
theorem use_theorem2 :
    2 * D2cc 2 (totalAll 3 [[5, 3, 1], [3, 5, 1]]) ≤ topSum 2 (totalAll 3 [[5, 3, 1], [3, 5, 1]]) ∧
      topSum 2 (totalAll 3 [[5, 3, 1], [3, 5, 1]]) ≤ ([[5, 3, 1], [3, 5, 1]].map (topSum 2)).sum :=
  theorem2 2 3 [[5, 3, 1], [3, 5, 1]]

/-- Theorem 3(i): k = 2, i = 0, j = 1 -/
theorem use_theorem3_i :
    D2cc 2 (total [5, 3, 1] [3, 5, 1]) ≤ kth 0 [5, 3, 1] + kth 1 [3, 5, 1] :=
  theorem3_i 2 [5, 3, 1] [3, 5, 1] 0 1 (by decide)

/-- Theorem 3(ii): k = 2, N = 3, a in descending order -/
theorem use_theorem3_ii :
    ∃ b', b'.Perm [4, 2, 6] ∧ ∃ i j, i + j + 1 = 2 ∧
      D2cc 2 (total [5, 3, 1] b') = kth i [5, 3, 1] + kth j [4, 2, 6] ∧
      ∀ i' j', i' + j' + 1 = 2 → kth i [5, 3, 1] + kth j [4, 2, 6] ≤ kth i' [5, 3, 1] + kth j' [4, 2, 6] :=
  theorem3_ii 2 3 [5, 3, 1] [4, 2, 6] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Theorem 3(iii), first part: k = 2, N = 3, i = 1, j = 2 (i + j + 2 = k + N) -/
theorem use_theorem3_iii_lower :
    kth 1 [5, 3, 1] + kth 2 [4, 2, 6] ≤ D2cc 2 (total [5, 3, 1] [4, 2, 6]) :=
  theorem3_iii_lower 2 3 [5, 3, 1] [4, 2, 6] (by decide) (by decide) (by decide) 1 2
    (by decide) (by decide) (by decide)

/-- Theorem 3(iii), second part: k = 2, N = 3 -/
theorem use_theorem3_iii_attain :
    ∃ b', b'.Perm [4, 2, 6] ∧ ∃ i j, i < 3 ∧ j < 3 ∧ i + j + 2 = 2 + 3 ∧
      D2cc 2 (total [5, 3, 1] b') = kth i [5, 3, 1] + kth j [4, 2, 6] ∧
      ∀ i' j', i' < 3 → j' < 3 → i' + j' + 2 = 2 + 3 →
        kth i' [5, 3, 1] + kth j' [4, 2, 6] ≤ kth i [5, 3, 1] + kth j [4, 2, 6] :=
  theorem3_iii_attain 2 3 [5, 3, 1] [4, 2, 6] (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Theorem 3(iv): 3 fractions, k = 3, N = 3, ranks (1, 1, 0) (sum + 1 = k) -/
theorem use_theorem3_iv :
    D2cc 3 (totalAll 3 [[5, 3, 1], [3, 5, 1], [2, 4, 6]]) ≤
      (List.zipWith (fun i d => kth i d) [1, 1, 0] [[5, 3, 1], [3, 5, 1], [2, 4, 6]]).sum :=
  theorem3_iv 3 3 [[5, 3, 1], [3, 5, 1], [2, 4, 6]] [1, 1, 0] (by decide) (by decide)

/-- Clinical form (2 fractions): m = 2 (D1cc is rank 2; D2cc of the total is rank 4) -/
theorem use_clinical_two :
    D2cc (2 * 2) (total [9, 7, 5, 3, 1] [2, 8, 6, 4, 0]) ≤ D2cc 2 [9, 7, 5, 3, 1] + D2cc 2 [2, 8, 6, 4, 0] :=
  clinical_two 2 [9, 7, 5, 3, 1] [2, 8, 6, 4, 0] (by decide)

/-- Clinical form (n fractions): k = 4, N = 5, 2 fractions, volumes (2, 3) (sum 5 ≤ k + n − 1 = 5) -/
theorem use_clinical_n :
    D2cc 4 (totalAll 5 [[9, 7, 5, 3, 1], [2, 8, 6, 4, 0]]) ≤
      (List.zipWith (fun v d => D2cc v d) [2, 3] [[9, 7, 5, 3, 1], [2, 8, 6, 4, 0]]).sum :=
  clinical_n 4 5 (by decide) [[9, 7, 5, 3, 1], [2, 8, 6, 4, 0]] [2, 3] (by decide) (by decide)
    (by decide) (by decide)

/-- Theorem 4: the dose ranking of the voxels is the same in all 3 fractions (each in descending order), k = 2, N = 3 -/
theorem use_theorem4 :
    D2cc 2 (totalAll 3 [[5, 3, 1], [4, 4, 2], [7, 1, 0]]) =
        ([[5, 3, 1], [4, 4, 2], [7, 1, 0]].map (D2cc 2)).sum ∧
      topSum 2 (totalAll 3 [[5, 3, 1], [4, 4, 2], [7, 1, 0]]) =
        ([[5, 3, 1], [4, 4, 2], [7, 1, 0]].map (topSum 2)).sum :=
  theorem4 2 3 [[5, 3, 1], [4, 4, 2], [7, 1, 0]] (by decide) (by decide)

/-- Theorem 5: applied directly to the SameHot example (3 fractions, k = 2, N = 3) -/
theorem use_theorem5 :
    ([[6, 4, 1], [5, 7, 2], [3, 3, 0]].map (D2cc 2)).sum ≤
        D2cc 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) ∧
      (D2cc 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) =
          ([[6, 4, 1], [5, 7, 2], [3, 3, 0]].map (D2cc 2)).sum ↔
        ∃ i, i < 3 ∧ (fun i => decide (i < 2)) i = true ∧
          ∀ d ∈ [[6, 4, 1], [5, 7, 2], [3, 3, 0]], d.getD i 0 = D2cc 2 d) :=
  theorem5 2 3 (fun i => decide (i < 2)) [[6, 4, 1], [5, 7, 2], [3, 3, 0]] (by decide) wit_sameHot

/-- Theorem 6: reference volumes (2, 2); in both fractions no tissue piece shrinks below its reference volume ((2, 3), (3, 2)), K = 3 -/
theorem use_theorem6 :
    topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      (List.zipWith (fun d v => topSum 3 (expand d v)) [[10, 0], [8, 2]] [[2, 3], [3, 2]]).sum :=
  theorem6 3 [2, 2] [[10, 0], [8, 2]] [[2, 3], [3, 2]] (by decide) (by decide) (by decide)
    (by
      intro v hv i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rcases i with _ | _ | i <;> simp)

/-- Theorem 7(a): k = 2, N = 3, w = 8, 2 fractions (the doses of Example 2) -/
theorem use_theorem7a :
    (∃ ds', AllPairs (fun a b => a.Perm b) ds' [[5, 3, 1], [3, 5, 1]] ∧ (∀ d ∈ ds', d.length = 3) ∧
        8 ≤ D2cc 2 (totalAll 3 ds')) ↔
      (∃ Ps, IsAssign 2 Ps [[5, 3, 1], [3, 5, 1]] ∧
        ∀ j, j < 2 → 8 ≤ (Ps.map (fun P => P.getD j 0)).sum) :=
  theorem7a 2 3 (by decide) (by decide) 8 [[5, 3, 1], [3, 5, 1]] (by decide)

/-- Theorem 7(b): N = 2, 3 fractions W = (3, 1), X = (1, 2), Y = (2, 1); total 10 = 2 × 5, so B = 5 -/
theorem use_theorem7b :
    (∃ X' Y', X'.Perm [1, 2] ∧ Y'.Perm [2, 1] ∧ 5 ≤ D2cc [3, 1].length (total [3, 1] (total X' Y'))) ↔
      (∃ X' Y', X'.Perm [1, 2] ∧ Y'.Perm [2, 1] ∧ ∀ y ∈ total [3, 1] (total X' Y'), y = 5) :=
  theorem7b [3, 1] [1, 2] [2, 1] 5 (by decide) (by decide) (by decide) (by decide)

/-- Also check that both sides of Theorem 7 actually hold (are not vacuous): an assignment with w = 8 exists -/
theorem use_theorem7a_rhs :
    ∃ Ps, IsAssign 2 Ps [[5, 3, 1], [3, 5, 1]] ∧
      ∀ j, j < 2 → 8 ≤ (Ps.map (fun P => P.getD j 0)).sum := by
  refine ⟨[[5, 3], [3, 5]], ?_, ?_⟩
  · simp only [IsAssign, AllPairs]; exact ⟨by decide, by decide, trivial⟩
  · decide

/-- The right-hand side of Theorem 7(b) also holds: with X' = (1, 2), Y' = (1, 2) the totals are (5, 5) -/
theorem use_theorem7b_rhs :
    ∃ X' Y', X'.Perm [1, 2] ∧ Y'.Perm [2, 1] ∧ ∀ y ∈ total [3, 1] (total X' Y'), y = 5 :=
  ⟨[1, 2], [1, 2], by decide, by decide, by decide⟩

/-! ## 3. Further examples -/

/-- Corollary 3.2 (the side where it holds): k = 2, a = (5, 5, 1), b = (4, 4, 6).
    The numbers of entries among the top 2 equal to the D2cc are p = 2, q = 1, so p + q ≥ k + 1, hence U = a_[k−1] + b_[k−1] (0-based ranks) -/
theorem use_cor3_2 :
    ∃ i j, i + j + 1 = 2 ∧
      kth i [5, 5, 1] + kth j [4, 4, 6] = kth (2 - 1) [5, 5, 1] + kth (2 - 1) [4, 4, 6] :=
  (cor3_2 2 [5, 5, 1] [4, 4, 6] (by decide) (by decide) (by decide)).2 (by decide)

/-- Corollary 3.2 (the side where it fails): for a = (5, 3, 1), b = (4, 2, 6), p = q = 1, so p + q < k + 1,
    and for no i + j + 1 = k is a_[i] + b_[j] equal to a_[k−1] + b_[k−1] (0-based ranks).
    In this example U = 9 (5 + 4 = 3 + 6) and a_[k−1] + b_[k−1] = 3 + 4 = 7, so U is larger -/
theorem use_cor3_2_not :
    ¬ ∃ i j, i + j + 1 = 2 ∧
      kth i [5, 3, 1] + kth j [4, 2, 6] = kth (2 - 1) [5, 3, 1] + kth (2 - 1) [4, 2, 6] :=
  fun h => absurd ((cor3_2 2 [5, 3, 1] [4, 2, 6] (by decide) (by decide) (by decide)).1 h) (by decide)

/-- Condition under which the sum is exact (exact_iff): the total (8, 8, 2) of Example 2 with m = 8.
    0 voxels are hotter than 8 (≤ k − 1) and 2 voxels are ≥ 8 (> k − 1), so D2cc = 8 -/
theorem use_exact_iff : D2cc 2 (total [5, 3, 1] [3, 5, 1]) = 8 :=
  (exact_iff 2 8 (total [5, 3, 1] [3, 5, 1]) (by decide) (by decide)).2 (by decide)

/-- kth_refine: splitting each voxel into r = 3 equal parts leaves D for k = 2 unchanged (6th unit = 2nd voxel) -/
theorem use_kth_refine :
    kth (3 * 2 - 1) (expand [5, 3, 1] (List.replicate [5, 3, 1].length 3)) = kth (2 - 1) [5, 3, 1] :=
  kth_refine 3 2 [5, 3, 1] (by decide) (by decide) (by decide)

/-- clinical_two_gap: m = 2 (1 cm³ = 2 voxels, 2 cm³ = 4 voxels), same doses as the clinical-form example -/
theorem use_clinical_two_gap :
    D2cc (2 * 2) (total [9, 7, 5, 3, 1] [2, 8, 6, 4, 0]) -
        (D2cc (2 * 2) [9, 7, 5, 3, 1] + D2cc (2 * 2) [2, 8, 6, 4, 0]) ≤
      (D2cc 2 [9, 7, 5, 3, 1] - D2cc (2 * 2) [9, 7, 5, 3, 1]) +
        (D2cc 2 [2, 8, 6, 4, 0] - D2cc (2 * 2) [2, 8, 6, 4, 0]) :=
  clinical_two_gap 2 [9, 7, 5, 3, 1] [2, 8, 6, 4, 0] (by decide)

/-- In the example above, the sum under-estimates by 2 (not 0), and the bound is (7 − 3) + (6 − 2) = 8 -/
theorem clinical_two_gap_positive :
    D2cc 4 (total [9, 7, 5, 3, 1] [2, 8, 6, 4, 0]) -
        (D2cc 4 [9, 7, 5, 3, 1] + D2cc 4 [2, 8, 6, 4, 0]) = 2 ∧
      (D2cc 2 [9, 7, 5, 3, 1] - D2cc 4 [9, 7, 5, 3, 1]) +
        (D2cc 2 [2, 8, 6, 4, 0] - D2cc 4 [2, 8, 6, 4, 0]) = 8 := by
  decide

/-- Theorem 7(b) (a genuine N = 3 instance of numerical 3-dimensional matching): W = (4, 2, 3), X = (1, 2, 3), Y = (3, 1, 2),
    total sum 21 = 3 × 7, so B = 7. With X' = (1, 2, 3), Y' = (2, 3, 1) every triple sums to 7, so
    Theorem 7(b) gives "there is a rearrangement with D_3 ≥ 7" -/
theorem use_theorem7b_N3 :
    ∃ X' Y', X'.Perm [1, 2, 3] ∧ Y'.Perm [3, 1, 2] ∧
      7 ≤ D2cc [4, 2, 3].length (total [4, 2, 3] (total X' Y')) :=
  (theorem7b [4, 2, 3] [1, 2, 3] [3, 1, 2] 7 (by decide) (by decide) (by decide) (by decide)).2
    ⟨[1, 2, 3], [2, 3, 1], by decide, by decide, by decide⟩

/-- An example in which both sides of Theorem 7(b) fail (checks that the equivalence is not only exercised with both sides true):
    W = (2, 2), X = (0, 4), Y = (0, 2), total sum 10 = 2 × 5, so B = 5.
    Each triple sum is 2 + {0, 4} + {0, 2} ∈ {2, 4, 6, 8}, so none of them can be made 5 -/
theorem theorem7b_rhs_false :
    ¬ ∃ X' Y', X'.Perm [0, 4] ∧ Y'.Perm [0, 2] ∧ ∀ y ∈ total [2, 2] (total X' Y'), y = 5 := by
  rintro ⟨X', Y', hx, hy, h⟩
  match X', Y', hx.length_eq, hy.length_eq with
  | [a, _], [c, _], _, _ =>
    have ha : a ∈ [0, 4] := hx.subset (by simp)
    have hc : c ∈ [0, 2] := hy.subset (by simp)
    have h1 := h (2 + (a + c)) (by simp [total])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hc
    omega

/-- In the example above, Theorem 7(b) gives "there is also no rearrangement with D_2 ≥ 5" -/
theorem use_theorem7b_false :
    ¬ ∃ X' Y', X'.Perm [0, 4] ∧ Y'.Perm [0, 2] ∧
      5 ≤ D2cc [2, 2].length (total [2, 2] (total X' Y')) :=
  fun h => theorem7b_rhs_false
    ((theorem7b [2, 2] [0, 4] [0, 2] 5 (by decide) (by decide) (by decide) (by decide)).1 h)

/-- SameHot (used for the equality side of Theorem 5): 2 fractions, voxels 0 and 1 are the hottest 2 voxels,
    and voxel 1 has the D2cc value (= 3) in both fractions -/
theorem wit_sameHot_eq : SameHot 2 3 (fun i => decide (i < 2)) [[5, 3, 1], [4, 3, 0]] := by
  refine ⟨by decide, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> intro i hi <;>
    (have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
     rcases h3 with rfl | rfl | rfl <;> decide)

/-- Theorem 5 (equality side): in the example above the sum 3 + 3 = 6 equals the true D2cc exactly (2nd value of the total (9, 6, 1) = 6).
    Derived from the right-hand side of Theorem 5(b) (voxel 1) -/
theorem use_theorem5_eq :
    D2cc 2 (totalAll 3 [[5, 3, 1], [4, 3, 0]]) = ([[5, 3, 1], [4, 3, 0]].map (D2cc 2)).sum :=
  ((theorem5 2 3 _ _ (by decide) wit_sameHot_eq).2).2 ⟨1, by decide, by decide, by decide⟩

/-- General form of Theorem 1: k = 3, N = 10 (2 cm³ is 3 voxels, the organ is 10 voxels) -/
theorem use_theorem1_general :
    ∃ d₁ d₂ : List Nat, d₁.length = 10 ∧ d₂.length = 10 ∧
      SameHot 3 10 (fun i => decide (i < 3)) [d₁, d₂] ∧
      D2cc 3 d₁ + D2cc 3 d₂ < D2cc 3 (total d₁ d₂) ∧
      ([d₁, d₂].map (D2cc 3)).sum < D2cc 3 (totalAll 10 [d₁, d₂]) :=
  theorem1_general 3 10 (by decide) (by decide)

/-- Compute and check the doses of the general form of Theorem 1 for several k and N (sum 2, true value 3) -/
theorem thm1Dose_check :
    thm1Dose1 3 5 = [2, 2, 1, 0, 0] ∧ thm1Dose2 3 5 = [1, 2, 2, 0, 0] ∧
    ∀ k ∈ [2, 3, 4, 5, 6], ∀ N ∈ [k, k + 5, k + 30],
      D2cc k (total (thm1Dose1 k N) (thm1Dose2 k N)) = 3 ∧
        D2cc k (thm1Dose1 k N) + D2cc k (thm1Dose2 k N) = 2 := by
  decide

/-! ## Axioms used -/
#print axioms wit_sameHot
#print axioms wit_allPairs
#print axioms wit_isAssign
#print axioms use_theorem2
#print axioms use_theorem3_i
#print axioms use_theorem3_ii
#print axioms use_theorem3_iii_lower
#print axioms use_theorem3_iii_attain
#print axioms use_theorem3_iv
#print axioms use_clinical_two
#print axioms use_clinical_n
#print axioms use_theorem4
#print axioms use_theorem5
#print axioms use_theorem6
#print axioms use_theorem7a
#print axioms use_theorem7b
#print axioms use_theorem7a_rhs
#print axioms use_theorem7b_rhs
#print axioms use_cor3_2
#print axioms use_cor3_2_not
#print axioms use_exact_iff
#print axioms use_kth_refine
#print axioms use_clinical_two_gap
#print axioms clinical_two_gap_positive
#print axioms use_theorem7b_N3
#print axioms theorem7b_rhs_false
#print axioms use_theorem7b_false
#print axioms wit_sameHot_eq
#print axioms use_theorem5_eq
#print axioms use_theorem1_general
#print axioms thm1Dose_check

end D2cc.Witnesses

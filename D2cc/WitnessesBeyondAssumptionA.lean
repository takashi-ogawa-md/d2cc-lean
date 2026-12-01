import D2cc.BeyondAssumptionA
import D2cc.WitnessesTheorems1to7

/-!
# Checking that the hypotheses can really be satisfied (non-vacuity witnesses): results without assumption A, B1, B2, C

Examples that satisfy the project's own conditions (`PermEach`, `Close`, `CloseAll`, `MarginOK`) with meaningful values,
and examples that satisfy all hypotheses of the main theorems with concrete values and actually apply those theorems.
If no values satisfying the hypotheses can be constructed, the theorem is suspected of being "vacuous" (its hypotheses are contradictory and it says nothing).

Choice of values: k ≥ 2, number of voxels ≥ 2, number of fractions ≥ 2, error ε ≥ 1, volume margin δ ≥ 1, upper bound M ≥ 1.
Examples that include a fraction with nonzero crushing (`crushed`) are also given (B1, general form of A3, B2).
The `SameHot` witness reuses `wit_sameHot` from `WitnessesTheorems1to7` as is.
-/

namespace D2cc.Witnesses

/-! ## 1. Examples satisfying the project's own conditions -/

/-- PermEach: in all 3 fractions, a rearrangement that really moves entries (not the identity) -/
theorem wit_permEach :
    PermEach [[1, 5, 3], [5, 1, 3], [6, 2, 4]] [[5, 3, 1], [3, 5, 1], [2, 4, 6]] := by
  simp only [PermEach]
  exact ⟨by decide, by decide, by decide, trivial⟩

/-- Close: ε = 2; every voxel differs, and at some voxels the difference is exactly 2 -/
theorem wit_close : Close 2 [10, 6, 3] [11, 4, 5] := by
  simp only [Close]
  decide

/-- CloseAll: ε = 1; in all 3 fractions the calculated dose differs from the true dose by at most 1 at every voxel (exactly 1 at most voxels) -/
theorem wit_closeAll :
    CloseAll 1 [[6, 4, 1], [5, 7, 2], [3, 3, 0]] [[7, 3, 1], [5, 8, 1], [4, 2, 1]] := by
  simp only [CloseAll, Close]
  decide

/-- CloseAll (ε = 2): used for the version of Theorem 1 with errors -/
theorem wit_closeAll2 :
    CloseAll 2 [[51, 29, 11], [31, 48, 12]] [[50, 30, 10], [30, 50, 10]] := by
  simp only [CloseAll, Close]
  decide

/-- CloseAll (ε = 1): used for the theorems with changing volumes (2 tissue pieces) -/
theorem wit_closeAll_vol : CloseAll 1 [[10, 0], [8, 2]] [[11, 1], [7, 3]] := by
  simp only [CloseAll, Close]
  decide

/-- MarginOK: δ = 2, reference volumes (2, 2), DIR estimates (4, 5), (5, 4), true volumes (3, 4), (4, 5).
    In fraction 1 DIR over-estimates both tissue pieces by 1; in fraction 2 it over-estimates piece 0 by 1 and under-estimates piece 1 by 1
    (every over-estimate is within δ = 2; the volumes seen by DIR exceed the reference volumes by at least δ).
    A larger example than marginOK_example (length 1, 1 fraction) -/
theorem wit_marginOK : MarginOK 2 [2, 2] [[3, 4], [4, 5]] [[4, 5], [5, 4]] := by
  simp only [MarginOK]
  refine ⟨fun i hi => ?_, fun i hi => ?_, trivial⟩ <;>
    (have h2 : i = 0 ∨ i = 1 := by simp at hi; omega
     rcases h2 with rfl | rfl <;> decide)

/-! ## 2. Examples that satisfy all hypotheses of a theorem and apply it -/

/-- Corollary A1 (2 fractions): a' and b' are genuine rearrangements of a and b, k = 2, N = 3 -/
theorem use_corA1_two :
    (∀ i j, i + j + 1 = 2 → D2cc 2 (total [1, 5, 3] [5, 1, 3]) ≤ kth i [5, 3, 1] + kth j [3, 5, 1]) ∧
    (∀ i j, i < 3 → j < 3 → i + j + 2 = 2 + 3 →
      kth i [5, 3, 1] + kth j [3, 5, 1] ≤ D2cc 2 (total [1, 5, 3] [5, 1, 3])) :=
  corA1_two 2 3 [5, 3, 1] [3, 5, 1] [1, 5, 3] [5, 1, 3] (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Theorem 3(v): 3 fractions, k = 2, N = 3, ranks (2, 2, 1) (3·3 + 2 ≤ 5 + 3 + 3) -/
theorem use_theorem3_v :
    (List.zipWith (fun i d => kth i d) [2, 2, 1] [[5, 3, 1], [3, 5, 1], [2, 4, 6]]).sum ≤
      D2cc 2 (totalAll 3 [[5, 3, 1], [3, 5, 1], [2, 4, 6]]) :=
  theorem3_v 2 3 [[5, 3, 1], [3, 5, 1], [2, 4, 6]] [2, 2, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Corollary A1 (n fractions): 3 fractions, the PermEach example, k = 2, N = 3 -/
theorem use_corA1_n :
    (∀ is : List Nat, is.length = 3 → is.sum + 1 = 2 →
      D2cc 2 (totalAll 3 [[1, 5, 3], [5, 1, 3], [6, 2, 4]]) ≤
        (List.zipWith (fun i d => kth i d) is [[5, 3, 1], [3, 5, 1], [2, 4, 6]]).sum) ∧
    (∀ is : List Nat, is.length = 3 → (∀ i ∈ is, i < 3) →
      3 * 3 + 2 ≤ is.sum + is.length + 3 →
      (List.zipWith (fun i d => kth i d) is [[5, 3, 1], [3, 5, 1], [2, 4, 6]]).sum ≤
        D2cc 2 (totalAll 3 [[1, 5, 3], [5, 1, 3], [6, 2, 4]])) :=
  corA1_n 2 3 [[5, 3, 1], [3, 5, 1], [2, 4, 6]] [[1, 5, 3], [5, 1, 3], [6, 2, 4]] wit_permEach
    (by decide) (by decide)

/-- Corollary A1 (M2cc): 3 fractions, the PermEach example, k = 2, N = 3 -/
theorem use_corA1_M2cc :
    2 * D2cc 2 (totalAll 3 [[1, 5, 3], [5, 1, 3], [6, 2, 4]]) ≤
      ([[5, 3, 1], [3, 5, 1], [2, 4, 6]].map (topSum 2)).sum :=
  corA1_M2cc 2 3 [[5, 3, 1], [3, 5, 1], [2, 4, 6]] [[1, 5, 3], [5, 1, 3], [6, 2, 4]] wit_permEach

/-- Theorem A2: ε = 1, 3 fractions, k = 2, N = 3 -/
theorem use_thmA2_total :
    (D2cc 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) ≤
        D2cc 2 (totalAll 3 [[7, 3, 1], [5, 8, 1], [4, 2, 1]]) + 3 * 1 ∧
      D2cc 2 (totalAll 3 [[7, 3, 1], [5, 8, 1], [4, 2, 1]]) ≤
        D2cc 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) + 3 * 1) ∧
    (topSum 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) ≤
        topSum 2 (totalAll 3 [[7, 3, 1], [5, 8, 1], [4, 2, 1]]) + 2 * (3 * 1) ∧
      topSum 2 (totalAll 3 [[7, 3, 1], [5, 8, 1], [4, 2, 1]]) ≤
        topSum 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) + 2 * (3 * 1)) :=
  thmA2_total 1 2 3 _ _ wit_closeAll

/-- Corollary A2-1': ε = 2; the under-estimate seen in the calculated doses (80 − 60 = 20) is larger than 2nε = 8 -/
theorem use_corA2_thm1_robust :
    ([[51, 29, 11], [31, 48, 12]].map (D2cc 2)).sum < D2cc 2 (totalAll 3 [[51, 29, 11], [31, 48, 12]]) :=
  corA2_thm1_robust 2 2 3 _ _ wit_closeAll2 (by decide)

/-- Corollary A2-2: ε = 1, 3 fractions, k = 2, N = 3 -/
theorem use_corA2_thm2 :
    2 * D2cc 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) ≤
        topSum 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) ∧
      topSum 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) ≤
        ([[7, 3, 1], [5, 8, 1], [4, 2, 1]].map (topSum 2)).sum + 2 * (3 * 1) :=
  corA2_thm2 1 2 3 _ _ wit_closeAll

/-- Corollary A2-3: ε = 1; the true doses satisfy SameHot, and the calculated doses differ from them by at most 1 at every voxel -/
theorem use_corA2_thm5 :
    ([[7, 3, 1], [5, 8, 1], [4, 2, 1]].map (D2cc 2)).sum ≤
        D2cc 2 (totalAll 3 [[6, 4, 1], [5, 7, 2], [3, 3, 0]]) + 3 * 1 ∧
      ([[7, 3, 1], [5, 8, 1], [4, 2, 1]].map (D2cc 2)).sum ≤
        D2cc 2 (totalAll 3 [[7, 3, 1], [5, 8, 1], [4, 2, 1]]) + 2 * (3 * 1) :=
  corA2_thm5 1 2 3 (fun i => decide (i < 2)) _ _ (by decide) wit_sameHot wit_closeAll

/-- Theorem A3 (growth only): ε = 1, K = 3, reference (2, 2), volumes (2, 3), (3, 2) -/
theorem use_thmA3_grow :
    3 * D2cc 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
        topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ∧
      topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
        (List.zipWith (fun d v => topSum 3 (expand d v)) [[11, 1], [7, 3]] [[2, 3], [3, 2]]).sum +
          3 * (2 * 1) :=
  thmA3_grow 1 3 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[2, 3], [3, 2]] (by decide) (by decide)
    (by decide)
    (by
      intro v hv i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rcases i with _ | _ | i <;> simp)
    wit_closeAll_vol

/-- Theorem A3 (general form): ε = 1, K = 3, M = 10; in fraction 1, tissue piece 0 is crushed (volumes (1, 3)) -/
theorem use_thmA3_general :
    3 * D2cc 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
        topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ∧
      topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
        (List.zipWith (fun d v => topSum 3 (expand d v)) [[11, 1], [7, 3]] [[1, 3], [3, 2]]).sum +
          ([[1, 3], [3, 2]].map (crushed [2, 2])).sum * 10 + 3 * (2 * 1) :=
  thmA3_general 1 3 10 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[1, 3], [3, 2]] (by decide)
    (by decide) (by decide) wit_closeAll_vol (by decide)

/-- The crushed volume is not 0 (a check that the example above does not fall back to "no crushing") -/
theorem crushed_positive_example : ([[1, 3], [3, 2]].map (crushed [2, 2])).sum = 1 := by decide

/-- Theorem B1: K = 3, crushed volume 1, ranks (1, 0) (1 + 1 + 1 ≤ 3) -/
theorem use_thmB1 :
    D2cc 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      kthSum [1, 0] [[10, 0], [8, 2]] [[1, 3], [3, 2]] :=
  thmB1 3 [2, 2] [[10, 0], [8, 2]] [[1, 3], [3, 2]] [1, 0] (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Theorem B1 (with errors): ε = 1, K = 3, crushed volume 1 -/
theorem use_thmB1_close :
    D2cc 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      kthSum [1, 0] [[11, 1], [7, 3]] [[1, 3], [3, 2]] + 2 * 1 :=
  thmB1_close 1 3 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[1, 3], [3, 2]] [1, 0] (by decide)
    (by decide) (by decide) (by decide) wit_closeAll_vol (by decide)

/-- Theorem B2(a): ε = 1, K = 3, M = 10, DIR volumes (1, 3), (3, 2) -/
theorem use_thmB2_consistent :
    topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      (List.zipWith (fun d v => topSum 3 (expand d v)) [[11, 1], [7, 3]] [[1, 3], [3, 2]]).sum +
        ([[1, 3], [3, 2]].map (crushed [2, 2])).sum * 10 + 3 * (2 * 1) :=
  thmB2_consistent 1 3 10 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[1, 3], [3, 2]] (by decide)
    (by decide) (by decide) wit_closeAll_vol (by decide)

/-- Theorem B2(b): true volumes (1, 3), (3, 2), DIR estimates (2, 2), (3, 3) (over-estimate 1 + 1) -/
theorem use_thmB2_mixed :
    topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      (List.zipWith (fun d v => topSum 3 (expand d v)) [[11, 1], [7, 3]] [[1, 3], [3, 2]]).sum +
        (([[2, 2], [3, 3]].map (crushed [2, 2])).sum +
          (List.zipWith crushed [[2, 2], [3, 3]] [[1, 3], [3, 2]]).sum) * 10 + 3 * (2 * 1) :=
  thmB2_mixed 1 3 10 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[1, 3], [3, 2]] [[2, 2], [3, 3]]
    (by decide) (by decide) (by decide) (by decide) (by decide) wit_closeAll_vol (by decide)

/-- The over-estimate is not 0 (a check of the example above) -/
theorem overestimate_positive_example :
    (List.zipWith crushed [[2, 2], [3, 3]] [[1, 3], [3, 2]]).sum = 2 := by decide

/-- Theorem B2(d): δ = 2, ε = 1, K = 2, the MarginOK example, ranks (1, 0) (sum + 1 = K) -/
theorem use_thmB2_margin :
    topSum 2 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
        (List.zipWith (fun d v => topSum 2 (expand d v)) [[11, 1], [7, 3]] [[3, 4], [4, 5]]).sum +
          2 * (2 * 1) ∧
      D2cc 2 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
        kthSum [1, 0] [[11, 1], [7, 3]] [[3, 4], [4, 5]] + 2 * 1 :=
  thmB2_margin 2 1 2 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[3, 4], [4, 5]] [[4, 5], [5, 4]]
    [1, 0] (by decide) (by decide) (by decide) wit_closeAll_vol wit_marginOK (by decide) (by decide)

/-- Theorem C (a theorem without hypotheses): with ranks (2, 2, 1), the lower bound of Theorem 3(v) < the true minimum -/
theorem use_thmC :
    (List.zipWith (fun i d => kth i d) [2, 2, 1] D3).sum <
      D2cc 2 (totalAll 3 [[1, 1, 0], [1, 0, 1], [0, 1, 1]]) :=
  thmC.1 [2, 2, 1] (by decide) (by decide) (by decide)

/-- Second part of Theorem C: for one rearrangement of D3 (not the identity), D2cc is also at least 2 -/
theorem use_thmC_min :
    2 ≤ D2cc 2 (totalAll 3 [[0, 1, 1], [1, 1, 0], [1, 0, 1]]) :=
  thmC.2.1 [[0, 1, 1], [1, 1, 0], [1, 0, 1]]
    (by simp only [PermEach, D3]; exact ⟨by decide, by decide, by decide, trivial⟩)

/-! ## 3. Further examples -/

/-- Corollary A1' (corA1_gap): k = 2, N = 3. DIR correspondence b₁ = (1, 3, 5), true correspondence b₂ = (3, 5, 1)
    (both rearrangements of b = (3, 5, 1)), U candidate (i, j) = (0, 1), L candidate (i', j') = (1, 2) -/
theorem use_corA1_gap :
    D2cc 2 (total [5, 3, 1] [1, 3, 5]) + (kth 1 [5, 3, 1] + kth 2 [3, 5, 1]) ≤
      D2cc 2 (total [5, 3, 1] [3, 5, 1]) + (kth 0 [5, 3, 1] + kth 1 [3, 5, 1]) :=
  corA1_gap 2 3 [5, 3, 1] [3, 5, 1] [1, 3, 5] [3, 5, 1] (by decide) (by decide) (by decide)
    (by decide) (by decide) 0 1 (by decide) 1 2 (by decide) (by decide) (by decide)

/-- Corollary A1'' (corA1_sharp): k = 2, N = 3, a = (5, 3, 1) (descending order), b = (4, 2, 6) -/
theorem use_corA1_sharp :
    (∃ b', b'.Perm [4, 2, 6] ∧ ∃ i j, i + j + 1 = 2 ∧
      D2cc 2 (total [5, 3, 1] b') = kth i [5, 3, 1] + kth j [4, 2, 6] ∧
      ∀ i' j', i' + j' + 1 = 2 → kth i [5, 3, 1] + kth j [4, 2, 6] ≤ kth i' [5, 3, 1] + kth j' [4, 2, 6]) ∧
    (∃ b', b'.Perm [4, 2, 6] ∧ ∃ i j, i < 3 ∧ j < 3 ∧ i + j + 2 = 2 + 3 ∧
      D2cc 2 (total [5, 3, 1] b') = kth i [5, 3, 1] + kth j [4, 2, 6] ∧
      ∀ i' j', i' < 3 → j' < 3 → i' + j' + 2 = 2 + 3 →
        kth i' [5, 3, 1] + kth j' [4, 2, 6] ≤ kth i [5, 3, 1] + kth j [4, 2, 6]) :=
  corA1_sharp 2 3 [5, 3, 1] [4, 2, 6] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Values of U and L in the example above: U = min(5 + 4, 3 + 6) = 9, L = max(3 + 2, 1 + 4) = 5.
    A rearrangement attaining U, (5, 3, 1) + (4, 6, 2) = (9, 9, 3), and one attaining L, (5, 3, 1) + (6, 2, 4) = (11, 5, 5) -/
theorem corA1_sharp_values :
    kth 0 [5, 3, 1] + kth 1 [4, 2, 6] = 9 ∧ kth 1 [5, 3, 1] + kth 0 [4, 2, 6] = 9 ∧
    kth 1 [5, 3, 1] + kth 2 [4, 2, 6] = 5 ∧ kth 2 [5, 3, 1] + kth 1 [4, 2, 6] = 5 ∧
    D2cc 2 (total [5, 3, 1] [4, 6, 2]) = 9 ∧ D2cc 2 (total [5, 3, 1] [6, 2, 4]) = 5 := by
  decide

/-- corA1_gap_sharp: in the same example, there are correspondences for which the DIR discrepancy is exactly U − L -/
theorem use_corA1_gap_sharp :
    ∃ b₁ b₂ i j i' j', b₁.Perm [4, 2, 6] ∧ b₂.Perm [4, 2, 6] ∧ i + j + 1 = 2 ∧
      i' < 3 ∧ j' < 3 ∧ i' + j' + 2 = 2 + 3 ∧
      (∀ i₀ j₀, i₀ + j₀ + 1 = 2 →
        kth i [5, 3, 1] + kth j [4, 2, 6] ≤ kth i₀ [5, 3, 1] + kth j₀ [4, 2, 6]) ∧
      (∀ i₀ j₀, i₀ < 3 → j₀ < 3 → i₀ + j₀ + 2 = 2 + 3 →
        kth i₀ [5, 3, 1] + kth j₀ [4, 2, 6] ≤ kth i' [5, 3, 1] + kth j' [4, 2, 6]) ∧
      D2cc 2 (total [5, 3, 1] b₁) + (kth i' [5, 3, 1] + kth j' [4, 2, 6]) =
        D2cc 2 (total [5, 3, 1] b₂) + (kth i [5, 3, 1] + kth j [4, 2, 6]) :=
  corA1_gap_sharp 2 3 [5, 3, 1] [4, 2, 6] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Corollary A2-4 (corA2_thm3): ε = 1, k = 2, N = 3. The calculated doses a' = (6, 2, 1), b' = (4, 4, 0) differ
    by at most 1 at every corresponding voxel from the true a = (5, 3, 1), b = (3, 5, 1). DIR correspondence b'' = (1, 3, 5) -/
theorem use_corA2_thm3 :
    (∀ i j, i + j + 1 = 2 →
      D2cc 2 (total [5, 3, 1] [1, 3, 5]) ≤ kth i [6, 2, 1] + kth j [4, 4, 0] + 2 * 1) ∧
    (∀ i j, i < 3 → j < 3 → i + j + 2 = 2 + 3 →
      kth i [6, 2, 1] + kth j [4, 4, 0] ≤ D2cc 2 (total [5, 3, 1] [1, 3, 5]) + 2 * 1) :=
  corA2_thm3 1 2 3 [5, 3, 1] [3, 5, 1] [6, 2, 1] [4, 4, 0] [1, 3, 5] (by decide)
    (by simp only [Close]; decide) (by simp only [Close]; decide) (by decide) (by decide) (by decide)

/-- Volumes (2, 3), (3, 2) in which no tissue piece is smaller than its reference volume (2, 2) -/
theorem wit_grow_23_32 :
    ∀ v ∈ ([[2, 3], [3, 2]] : List (List Nat)), ∀ i, ([2, 2] : List Nat).getD i 0 ≤ v.getD i 0 := by
  intro v hv i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> rcases i with _ | _ | i <;> simp

/-- Theorem B1(a) (thmB1_grow): K = 3, reference (2, 2), volumes grow in both fractions (2, 3), (3, 2), ranks (1, 1) (sum + 1 = K) -/
theorem use_thmB1_grow :
    D2cc 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      kthSum [1, 1] [[10, 0], [8, 2]] [[2, 3], [3, 2]] :=
  thmB1_grow 3 [2, 2] [[10, 0], [8, 2]] [[2, 3], [3, 2]] [1, 1] (by decide) (by decide) (by decide)
    (by decide) wit_grow_23_32 (by decide)

/-- Theorem B2(c) (thmB2_grow): ε = 1, K = 3, M = 10. DIR saw "no crushing", (2, 3), (3, 2), but
    the true fraction 1 is (1, 3) (the hot tissue piece was crushed). The over-estimate is 1 -/
theorem use_thmB2_grow :
    topSum 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      (List.zipWith (fun d v => topSum 3 (expand d v)) [[11, 1], [7, 3]] [[1, 3], [3, 2]]).sum +
        (List.zipWith crushed [[2, 3], [3, 2]] [[1, 3], [3, 2]]).sum * 10 + 3 * (2 * 1) :=
  thmB2_grow 1 3 10 [2, 2] [[10, 0], [8, 2]] [[11, 1], [7, 3]] [[1, 3], [3, 2]] [[2, 3], [3, 2]]
    (by decide) (by decide) (by decide) (by decide) (by decide) wit_closeAll_vol (by decide)
    wit_grow_23_32

/-- Check of the example above: the true crushed volume is 1, and the DIR over-estimate is also 1 (neither is 0) -/
theorem thmB2_grow_positive :
    ([[1, 3], [3, 2]].map (crushed [2, 2])).sum = 1 ∧
      (List.zipWith crushed [[2, 3], [3, 2]] [[1, 3], [3, 2]]).sum = 1 := by
  decide

/-- Theorem B2(e) (thmB2_D2cc): K = 3, true volumes (1, 2), (3, 2), DIR estimates (1, 3), (3, 2).
    DIR crushed volume 1, over-estimate 1, ranks (0, 0) (0 + 1 + 1 + 1 ≤ 3) -/
theorem use_thmB2_D2cc :
    D2cc 3 (expand (totalAll [2, 2].length [[10, 0], [8, 2]]) [2, 2]) ≤
      kthSum [0, 0] [[10, 0], [8, 2]] [[1, 2], [3, 2]] :=
  thmB2_D2cc 3 [2, 2] [[10, 0], [8, 2]] [[1, 2], [3, 2]] [[1, 3], [3, 2]] [0, 0]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Check of the example above: DIR crushed volume 1, over-estimate 1 -/
theorem thmB2_D2cc_positive :
    ([[1, 3], [3, 2]].map (crushed [2, 2])).sum = 1 ∧
      (List.zipWith crushed [[1, 3], [3, 2]] [[1, 2], [3, 2]]).sum = 1 := by
  decide

/-- Theorem C' (thmC_scale): c = 7. The lower bound is at most 7 for every choice of ranks, while D2cc ≥ 14 for every rearrangement -/
theorem use_thmC_scale :
    (∀ is : List Nat, is.length = 3 → (∀ i ∈ is, i < 3) →
      (D3.map (·.map (7 * ·))).length * 3 + 2 ≤ is.sum + is.length + 3 →
      (List.zipWith (fun i d => kth i d) is (D3.map (·.map (7 * ·)))).sum ≤ 7) ∧
    (∀ ds', PermEach ds' (D3.map (·.map (7 * ·))) → 2 * 7 ≤ D2cc 2 (totalAll 3 ds')) :=
  thmC_scale 7 (by decide)

/-! ## Axioms used -/
#print axioms wit_permEach
#print axioms wit_close
#print axioms wit_closeAll
#print axioms wit_closeAll2
#print axioms wit_closeAll_vol
#print axioms wit_marginOK
#print axioms use_corA1_two
#print axioms use_theorem3_v
#print axioms use_corA1_n
#print axioms use_corA1_M2cc
#print axioms use_thmA2_total
#print axioms use_corA2_thm1_robust
#print axioms use_corA2_thm2
#print axioms use_corA2_thm5
#print axioms use_thmA3_grow
#print axioms use_thmA3_general
#print axioms crushed_positive_example
#print axioms use_thmB1
#print axioms use_thmB1_close
#print axioms use_thmB2_consistent
#print axioms use_thmB2_mixed
#print axioms overestimate_positive_example
#print axioms use_thmB2_margin
#print axioms use_thmC
#print axioms use_thmC_min
#print axioms use_corA1_gap
#print axioms use_corA1_sharp
#print axioms corA1_sharp_values
#print axioms use_corA1_gap_sharp
#print axioms use_corA2_thm3
#print axioms wit_grow_23_32
#print axioms use_thmB1_grow
#print axioms use_thmB2_grow
#print axioms thmB2_grow_positive
#print axioms use_thmB2_D2cc
#print axioms thmB2_D2cc_positive
#print axioms use_thmC_scale

end D2cc.Witnesses

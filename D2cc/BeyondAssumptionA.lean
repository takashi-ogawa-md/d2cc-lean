import D2cc.Theorems1to7

/-!
# Summing D2cc: removing assumption A (correct voxel correspondence), checked in Lean 4

(Lean 4.36.0, no Mathlib, Lean core library only. Doses are natural numbers, e.g. in cGy.)
The proofs were written with the assistance of an AI model (Claude), and all of them are machine-checked by Lean.

The definitions and Theorems 1-7 are imported from `D2cc.Theorems1to7`. This file contains only the new parts beyond them:
- 1. Even if the DIR correspondence is wrong, as long as it is one-to-one the D2cc of the sum stays ≤ U and (for 1 ≤ k ≤ N) ≥ L (corA1_two, corA1_gap, corA1_sharp, corA1_gap_sharp,
     theorem3_v, corA1_n, corA1_M2cc)
- 2. Dose error ε (kth_close, D2cc_close, topSum_close, thmA2_total, corA2_thm1_gap, corA2_thm1_robust,
     corA2_thm2, corA2_thm5, corA2_thm3, exA2_tight)
- 3. Volume change and dose error occurring together (thmA3_grow, thmA3_general, exA3_break, exA3_tight)
- B1. Upper bound on D2cc itself when volumes change (thmB1, thmB1_grow, thmB1_close, exB1_better, exB1_crushed)
- B2. Volume-estimation error (thmB2_consistent, thmB2_mixed, thmB2_grow, thmB2_margin, thmB2_D2cc,
      crushed_le_delta, exB2_tight)
- C.  Is the lower bound for three or more fractions (Theorem 3(v)) attained exactly? → an example where it is not (thmC, thmC_scale)

All names are in the namespace `D2cc` (use `open D2cc`).
-/

namespace D2cc

/-! ════════════════════════════════════════════════════════════════════
# Removing assumption A (no DIR error)
════════════════════════════════════════════════════════════════════ -/

/-! ## 1. However wrong the DIR correspondence is, as long as it is one-to-one the D2cc of the sum stays ≤ U and (for 1 ≤ k ≤ N) ≥ L

When DIR is wrong, the dose b of the second fraction is superimposed on the first fraction through
"a correspondence to other voxels". For a one-to-one correspondence this is the same as superimposing
a rearrangement b' of b (total a b').
U and L of Theorem 3 are determined by the DVHs (= the kth values) alone, and kth does not change under rearrangement (kth_perm).
Hence Theorem 3 is already in a form that holds "for any one-to-one correspondence". The following states this as corollaries. -/

/-- Corollary A1 (two fractions): however the first and second fractions are rearranged and superimposed
    (whatever one-to-one correspondence DIR assigns, a' and b' being rearrangements of a and b), with
    1 ≤ k and 0-based ranks:
    - D2cc of the sum ≤ kth i a + kth j b for every pair with i + j + 1 = k (hence ≤ U, the smallest of these);
    - D2cc of the sum ≥ kth i a + kth j b for every pair with i, j < N and i + j + 2 = k + N
      (hence ≥ L, the largest of these).
    Both are stated per candidate pair, and the candidates depend on the DVHs of a and b alone.
    A lower candidate exists only when k ≤ N; for k > N the second part is vacuous (no L is given). -/
theorem corA1_two (k N : Nat) (a b a' b' : List Nat) (hpa : a'.Perm a) (hpb : b'.Perm b)
    (ha : a.length = N) (hb : b.length = N) (hk : 1 ≤ k) :
    (∀ i j, i + j + 1 = k → D2cc k (total a' b') ≤ kth i a + kth j b) ∧
    (∀ i j, i < N → j < N → i + j + 2 = k + N →
      kth i a + kth j b ≤ D2cc k (total a' b')) := by
  constructor
  · intro i j hij
    rw [← kth_perm hpa i, ← kth_perm hpb j]
    exact theorem3_i k a' b' i j hij
  · intro i j hi hj hij
    rw [← kth_perm hpa i, ← kth_perm hpb j]
    exact theorem3_iii_lower k N a' b' (by rw [hpa.length_eq, ha]) (by rw [hpb.length_eq, hb])
      hk i j hi hj hij

/-- Corollary A1' (two fractions, size of the DIR error): if both the correspondence b₁ assigned by DIR
    and the true correspondence b₂ are rearrangements of b, the discrepancy in the D2cc of the sum is ≤ U − L.
    (Stated as "D(b₁) + (lower candidate) ≤ D(b₂) + (upper candidate)" for any upper candidate (i, j) and any
    lower candidate (i', j'), to avoid subtraction; taking U and L gives the bound above.) -/
theorem corA1_gap (k N : Nat) (a b b₁ b₂ : List Nat) (h1 : b₁.Perm b) (h2 : b₂.Perm b)
    (ha : a.length = N) (hb : b.length = N) (hk : 1 ≤ k)
    (i j : Nat) (hij : i + j + 1 = k)
    (i' j' : Nat) (hi' : i' < N) (hj' : j' < N) (hij' : i' + j' + 2 = k + N) :
    D2cc k (total a b₁) + (kth i' a + kth j' b) ≤ D2cc k (total a b₂) + (kth i a + kth j b) := by
  have hu := (corA1_two k N a b a b₁ (List.Perm.refl a) h1 ha hb hk).1 i j hij
  have hl := (corA1_two k N a b a b₂ (List.Perm.refl a) h2 ha hb hk).2 i' j' hi' hj' hij'
  omega

/-- Corollary A1'' (U and L are attained exactly): if 1 ≤ k ≤ N and the voxels of the first fraction are numbered from the
    hottest (a in descending order), there is a superposition b' that equals U exactly (the smallest of the
    candidates kth i a + kth j b with i + j + 1 = k), and a superposition b'' that equals L exactly (the largest
    of the candidates with i + j + 2 = k + N) (the same form as Theorem 3(ii) and (iii)). In the Lean statement
    both are written b', each inside its own ∃.
    Hence, from the DVHs alone, no better guarantee than "≤ U − L" (corA1_gap) can be given for the discrepancy
    caused by a DIR error (corA1_gap_sharp). U and L are the mathematical worst and best cases when the voxels
    are rearranged freely; they are not values to be expected clinically. -/
theorem corA1_sharp (k N : Nat) (a b : List Nat) (ha : a.Pairwise (· ≥ ·))
    (hla : a.length = N) (hlb : b.length = N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∃ b', b'.Perm b ∧ ∃ i j, i + j + 1 = k ∧ D2cc k (total a b') = kth i a + kth j b ∧
      ∀ i' j', i' + j' + 1 = k → kth i a + kth j b ≤ kth i' a + kth j' b) ∧
    (∃ b', b'.Perm b ∧ ∃ i j, i < N ∧ j < N ∧ i + j + 2 = k + N ∧
      D2cc k (total a b') = kth i a + kth j b ∧
      ∀ i' j', i' < N → j' < N → i' + j' + 2 = k + N →
        kth i' a + kth j' b ≤ kth i a + kth j b) :=
  ⟨theorem3_ii k N a b ha hla hlb hk1 hkN, theorem3_iii_attain k N a b ha hla hlb hk1 hkN⟩

/-- The inequality in corA1_gap can hold with equality: when the DIR correspondence b₁ attains U and the
    true correspondence b₂ attains L, D(b₁) + L = D(b₂) + U (i.e. the discrepancy is exactly U − L) -/
theorem corA1_gap_sharp (k N : Nat) (a b : List Nat) (ha : a.Pairwise (· ≥ ·))
    (hla : a.length = N) (hlb : b.length = N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∃ b₁ b₂ i j i' j', b₁.Perm b ∧ b₂.Perm b ∧ i + j + 1 = k ∧
      i' < N ∧ j' < N ∧ i' + j' + 2 = k + N ∧
      (∀ i₀ j₀, i₀ + j₀ + 1 = k → kth i a + kth j b ≤ kth i₀ a + kth j₀ b) ∧
      (∀ i₀ j₀, i₀ < N → j₀ < N → i₀ + j₀ + 2 = k + N → kth i₀ a + kth j₀ b ≤ kth i' a + kth j' b) ∧
      D2cc k (total a b₁) + (kth i' a + kth j' b) = D2cc k (total a b₂) + (kth i a + kth j b) := by
  obtain ⟨⟨b₁, h1, i, j, hij, e1, hmin⟩, ⟨b₂, h2, i', j', hi', hj', hij', e2, hmax⟩⟩ :=
    corA1_sharp k N a b ha hla hlb hk1 hkN
  refine ⟨b₁, b₂, i, j, i', j', h1, h2, hij, hi', hj', hij', hmin, hmax, ?_⟩
  rw [e1, e2]
  omega

/-! ### n fractions -/

/-- Each fraction is a rearrangement (in each of the n fractions, DIR may assign any one-to-one correspondence) -/
def PermEach : List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | d' :: ds', d :: ds => d'.Perm d ∧ PermEach ds' ds
  | _, _ => False

theorem PermEach_length : ∀ (ds' ds : List (List Nat)), PermEach ds' ds → ds'.length = ds.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [PermEach] at h
  | _ :: _, [], h => by simp [PermEach] at h
  | _ :: ds', _ :: ds, h => by simp [PermEach_length ds' ds h.2]

theorem PermEach_lengths : ∀ (ds' ds : List (List Nat)) (N : Nat), PermEach ds' ds →
    (∀ d ∈ ds, d.length = N) → ∀ d ∈ ds', d.length = N
  | [], [], _, _, _, e, he => by simp at he
  | [], _ :: _, _, h, _, _, _ => by simp [PermEach] at h
  | _ :: _, [], _, h, _, _, _ => by simp [PermEach] at h
  | d' :: ds', d :: ds, N, h, hl, e, he => by
    rcases List.mem_cons.mp he with rfl | he'
    · rw [h.1.length_eq]; exact hl d (by simp)
    · exact PermEach_lengths ds' ds N h.2 (fun x hx => hl x (by simp [hx])) e he'

theorem zipWith_kth_perm : ∀ (is : List Nat) (ds' ds : List (List Nat)), PermEach ds' ds →
    (List.zipWith (fun i d => kth i d) is ds').sum = (List.zipWith (fun i d => kth i d) is ds).sum
  | [], _, _, _ => by simp
  | _ :: _, [], [], _ => by simp
  | _ :: _, [], _ :: _, h => by simp [PermEach] at h
  | _ :: _, _ :: _, [], h => by simp [PermEach] at h
  | i :: is, d' :: ds', d :: ds, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    rw [kth_perm h.1 i, zipWith_kth_perm is ds' ds h.2]

/-- For n fractions of length N: Σₜ count(dₜ ≥ Aₜ) + N ≤ n·N + count(T ≥ Σₜ Aₜ), where T is the total
    (the n-fraction form of countP_total_ge) -/
theorem countP_totalAll_ge (N : Nat) : ∀ (ds : List (List Nat)) (As : List Nat),
    (∀ d ∈ ds, d.length = N) → As.length = ds.length →
    (List.zipWith (fun A d => d.countP (fun y => decide (A ≤ y))) As ds).sum + N ≤
      ds.length * N + (totalAll N ds).countP (fun y => decide (As.sum ≤ y))
  | [], [], _, _ => by simp [totalAll, List.countP_replicate]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | d :: ds, A :: As, hl, h => by
    have ih := countP_totalAll_ge N ds As (fun e he => hl e (by simp [he])) (by simpa using h)
    have hd := hl d (by simp)
    have hT := length_totalAll N ds (fun e he => hl e (by simp [he]))
    have hc := countP_total_ge d (totalAll N ds) (by rw [hd, hT]) A As.sum
    rw [hd] at hc
    have e1 : totalAll N (d :: ds) = total d (totalAll N ds) := rfl
    have e2 : (A :: As).sum = A + As.sum := List.sum_cons
    have e3 : (List.zipWith (fun A d => d.countP (fun y => decide (A ≤ y))) (A :: As) (d :: ds)).sum =
        d.countP (fun y => decide (A ≤ y)) +
          (List.zipWith (fun A d => d.countP (fun y => decide (A ≤ y))) As ds).sum := by
      simp only [List.zipWith_cons_cons, List.sum_cons]
    have e4 : (d :: ds).length * N = ds.length * N + N := by
      simp only [List.length_cons, Nat.succ_mul]
    rw [e1, e2, e3, e4]
    omega

theorem sum_countP_kth_ge (N : Nat) : ∀ (is : List Nat) (ds : List (List Nat)),
    is.length = ds.length → (∀ d ∈ ds, d.length = N) → (∀ i ∈ is, i < N) →
    is.sum + is.length ≤
      (List.zipWith (fun A d => d.countP (fun y => decide (A ≤ y)))
        (List.zipWith (fun i d => kth i d) is ds) ds).sum
  | [], [], _, _, _ => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | i :: is, d :: ds, h, hl, hi => by
    have ih := sum_countP_kth_ge N is ds (by simpa using h) (fun e he => hl e (by simp [he]))
      (fun e he => hi e (by simp [he]))
    have h1 := lemma1b i d (by rw [hl d (by simp)]; exact hi i (by simp))
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
    omega

/-- Theorem 3(v) (newly added: lower bound for n fractions): suppose every fraction has N voxels, 1 ≤ k,
    there is one rank per fraction, each 0-based rank iₜ is < N, and is.sum + n + N ≥ nN + k
    (equivalently, the 1-based ranks iₜ + 1 add up to at least (n−1)N + k). Then
    Σₜ kth iₜ dₜ ≤ D2cc k (totalAll N ds), the D2cc of the voxel-wise sum T.
    The left-hand side depends on the DVHs alone, so with rearranged fractions this gives the lower bound for any
    one-to-one correspondence (corA1_n).
    For two fractions the condition is the inequality i + j + 2 ≥ k + N; Theorem 3(iii) uses the equality
    i + j + 2 = k + N, which is a special case. -/
theorem theorem3_v (k N : Nat) (ds : List (List Nat)) (is : List Nat)
    (hl : ∀ d ∈ ds, d.length = N) (hlen : is.length = ds.length)
    (hi : ∀ i ∈ is, i < N) (hk : 1 ≤ k)
    (hsum : ds.length * N + k ≤ is.sum + is.length + N) :
    (List.zipWith (fun i d => kth i d) is ds).sum ≤ D2cc k (totalAll N ds) := by
  rw [D2cc_eq_kth]
  apply lemma2b
  have hAs : (List.zipWith (fun i d => kth i d) is ds).length = ds.length := by
    simp [hlen]
  have h1 := countP_totalAll_ge N ds (List.zipWith (fun i d => kth i d) is ds) hl hAs
  have h2 := sum_countP_kth_ge N is ds hlen hl hi
  omega

/-- Corollary A1 (n fractions): however each fraction is rearranged and superimposed (whatever one-to-one
    correspondence DIR assigns in each of the n fractions), the D2cc of the sum is ≤ every upper candidate of
    Theorem 3(iv) (ranks with is.sum + 1 = k) and ≥ every lower candidate of Theorem 3(v) (ranks < N with
    nN + k ≤ is.sum + n + N); the candidates are determined by the original DVHs alone.
    Lower candidates exist only when k ≤ N. -/
theorem corA1_n (k N : Nat) (ds ds' : List (List Nat)) (hp : PermEach ds' ds)
    (hl : ∀ d ∈ ds, d.length = N) (hk : 1 ≤ k) :
    (∀ is : List Nat, is.length = ds.length → is.sum + 1 = k →
      D2cc k (totalAll N ds') ≤ (List.zipWith (fun i d => kth i d) is ds).sum) ∧
    (∀ is : List Nat, is.length = ds.length → (∀ i ∈ is, i < N) →
      ds.length * N + k ≤ is.sum + is.length + N →
      (List.zipWith (fun i d => kth i d) is ds).sum ≤ D2cc k (totalAll N ds')) := by
  have hlen := PermEach_length ds' ds hp
  have hl' := PermEach_lengths ds' ds N hp hl
  constructor
  · intro is h1 h2
    rw [← zipWith_kth_perm is ds' ds hp]
    exact theorem3_iv k N ds' is (by rw [h1, hlen]) h2
  · intro is h1 h2 h3
    rw [← zipWith_kth_perm is ds' ds hp]
    exact theorem3_v k N ds' is hl' (by rw [h1, hlen]) h2 hk (by rw [hlen]; exact h3)

/-- Rearranging the voxels of a fraction does not change its M2cc (topSum) -/
theorem topSum_perm {d d' : List Nat} (p : d'.Perm d) (k : Nat) : topSum k d' = topSum k d := by
  rw [topSum_eq_best, topSum_eq_best, best_perm p k]

theorem sum_topSum_perm (k : Nat) : ∀ (ds' ds : List (List Nat)), PermEach ds' ds →
    (ds'.map (topSum k)).sum = (ds.map (topSum k)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [PermEach] at h
  | _ :: _, [], h => by simp [PermEach] at h
  | d' :: ds', d :: ds, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [topSum_perm h.1 k, sum_topSum_perm k ds' ds h.2]

/-- Corollary A1 (Theorem 2 as well): the upper bound given by the sum of M2cc holds whatever one-to-one
    correspondence DIR assigns (rearranging does not change the M2cc of each fraction) -/
theorem corA1_M2cc (k N : Nat) (ds ds' : List (List Nat)) (hp : PermEach ds' ds) :
    k * D2cc k (totalAll N ds') ≤ (ds.map (topSum k)).sum := by
  have h := theorem2 k N ds'
  rw [sum_topSum_perm k ds' ds hp] at h
  omega

/-! ## 2. Dose error ε

The true dose d and the dose d' obtained by calculation and registration differ by at most ε in every voxel:
d ≤ d' + ε and d' ≤ d + ε (doses are natural numbers, so "|d − d'| ≤ ε" is written in this form). -/

/-- The dose deviation is within ε (and the number of voxels is the same) -/
def Close (ε : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => (x ≤ y + ε ∧ y ≤ x + ε) ∧ Close ε xs ys
  | _, _ => False

/-- Close is equivalent to "the lengths are equal, and in every voxel i, d_i ≤ d'_i + ε and d'_i ≤ d_i + ε" -/
theorem close_iff (ε : Nat) : ∀ (d d' : List Nat), Close ε d d' ↔
    d.length = d'.length ∧ ∀ i, i < d.length →
      d.getD i 0 ≤ d'.getD i 0 + ε ∧ d'.getD i 0 ≤ d.getD i 0 + ε
  | [], [] => by simp [Close]
  | [], _ :: _ => by simp [Close]
  | _ :: _, [] => by simp [Close]
  | x :: xs, y :: ys => by
    simp only [Close, close_iff ε xs ys, List.length_cons]
    constructor
    · rintro ⟨hxy, hl, h⟩
      refine ⟨by omega, fun i hi => ?_⟩
      cases i with
      | zero => simpa using hxy
      | succ i => simpa using h i (by omega)
    · rintro ⟨hl, h⟩
      exact ⟨by simpa using h 0 (by omega), by omega,
        fun i hi => by simpa using h (i + 1) (by omega)⟩

theorem close_refl (ε : Nat) : ∀ d : List Nat, Close ε d d
  | [] => trivial
  | _ :: xs => ⟨⟨by omega, by omega⟩, close_refl ε xs⟩

theorem close_symm (ε : Nat) : ∀ (d d' : List Nat), Close ε d d' → Close ε d' d
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [Close] at h
  | _ :: _, [], h => by simp [Close] at h
  | _ :: xs, _ :: ys, h => ⟨⟨h.1.2, h.1.1⟩, close_symm ε xs ys h.2⟩

theorem close_length : ∀ (ε : Nat) (d d' : List Nat), Close ε d d' → d.length = d'.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp [Close] at h
  | _, _ :: _, [], h => by simp [Close] at h
  | ε, _ :: xs, _ :: ys, h => by simp [close_length ε xs ys h.2]

/-- A voxel whose true dose is greater than m+ε has a calculated dose greater than m -/
theorem countP_shift (ε m : Nat) : ∀ (d d' : List Nat), Close ε d d' →
    d.countP (fun y => decide (m + ε < y)) ≤ d'.countP (fun y => decide (m < y))
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [Close] at h
  | _ :: _, [], h => by simp [Close] at h
  | x :: xs, y :: ys, h => by
    have ih := countP_shift ε m xs ys h.2
    have h1 := h.1.1
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> omega

/-- Theorem A2(a): if the doses deviate by at most ε, the value at every rank (in descending order) deviates by at most ε -/
theorem kth_close (ε : Nat) (d d' : List Nat) (h : Close ε d d') (j : Nat) :
    kth j d ≤ kth j d' + ε ∧ kth j d' ≤ kth j d + ε := by
  constructor
  · apply lemma2a
    exact Nat.le_trans (countP_shift ε (kth j d') d d' h) (lemma1a j d')
  · apply lemma2a
    exact Nat.le_trans (countP_shift ε (kth j d) d' d (close_symm ε d d' h)) (lemma1a j d)

/-- Theorem A2(a): the deviation of D2cc is ≤ ε -/
theorem D2cc_close (ε k : Nat) (d d' : List Nat) (h : Close ε d d') :
    D2cc k d ≤ D2cc k d' + ε ∧ D2cc k d' ≤ D2cc k d + ε :=
  kth_close ε d d' h (k - 1)

theorem best_close (ε : Nat) : ∀ (d d' : List Nat) (k : Nat), Close ε d d' →
    best k d ≤ best k d' + k * ε
  | [], [], k, _ => by simp [best_nil]
  | [], _ :: _, _, h => by simp [Close] at h
  | _ :: _, [], _, h => by simp [Close] at h
  | x :: xs, y :: ys, 0, _ => by simp [best]
  | x :: xs, y :: ys, k + 1, h => by
    have ih1 := best_close ε xs ys k h.2
    have ih2 := best_close ε xs ys (k + 1) h.2
    have h1 := h.1.1
    simp only [best, Nat.succ_mul] at *
    omega

/-- Theorem A2(b): the deviation of M2cc (in the form sum of the top k = k × M2cc) is ≤ k·ε (≤ ε for M2cc itself) -/
theorem topSum_close (ε k : Nat) (d d' : List Nat) (h : Close ε d d') :
    topSum k d ≤ topSum k d' + k * ε ∧ topSum k d' ≤ topSum k d + k * ε := by
  rw [topSum_eq_best, topSum_eq_best]
  exact ⟨best_close ε d d' k h, best_close ε d' d k (close_symm ε d d' h)⟩

/-- Total of two fractions: the deviations add up -/
theorem close_total (ε δ : Nat) : ∀ (a a' b b' : List Nat), Close ε a a' → Close δ b b' →
    Close (ε + δ) (total a b) (total a' b')
  | [], [], _, _, _, _ => by simp [total, Close]
  | [], _ :: _, _, _, h, _ => by simp [Close] at h
  | _ :: _, [], _, _, h, _ => by simp [Close] at h
  | _ :: _, _ :: _, [], [], _, _ => by simp [total, Close]
  | _ :: _, _ :: _, [], _ :: _, _, h => by simp [Close] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [Close] at h
  | x :: xs, y :: ys, u :: us, v :: vs, h1, h2 => by
    rw [total_cons, total_cons]
    have a1 := h1.1.1
    have a2 := h1.1.2
    have b1 := h2.1.1
    have b2 := h2.1.2
    exact ⟨⟨by omega, by omega⟩, close_total ε δ xs ys us vs h1.2 h2.2⟩

/-- In each of the n fractions, the dose deviation is within ε -/
def CloseAll (ε : Nat) : List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | d :: ds, d' :: ds' => Close ε d d' ∧ CloseAll ε ds ds'
  | _, _ => False

theorem closeAll_length (ε : Nat) : ∀ (ds ds' : List (List Nat)), CloseAll ε ds ds' →
    ds.length = ds'.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [CloseAll] at h
  | _ :: _, [], h => by simp [CloseAll] at h
  | _ :: ds, _ :: ds', h => by simp [closeAll_length ε ds ds' h.2]

theorem closeAll_symm (ε : Nat) : ∀ (ds ds' : List (List Nat)), CloseAll ε ds ds' →
    CloseAll ε ds' ds
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [CloseAll] at h
  | _ :: _, [], h => by simp [CloseAll] at h
  | d :: ds, d' :: ds', h => ⟨close_symm ε d d' h.1, closeAll_symm ε ds ds' h.2⟩

/-- Theorem A2(c): for the total of n fractions, the deviation is within n·ε -/
theorem close_totalAll (ε N : Nat) : ∀ (ds ds' : List (List Nat)), CloseAll ε ds ds' →
    Close (ds.length * ε) (totalAll N ds) (totalAll N ds')
  | [], [], _ => by simp only [totalAll, List.length_nil, Nat.zero_mul]; exact close_refl 0 _
  | [], _ :: _, h => by simp [CloseAll] at h
  | _ :: _, [], h => by simp [CloseAll] at h
  | d :: ds, d' :: ds', h => by
    have := close_total ε (ds.length * ε) d d' _ _ h.1 (close_totalAll ε N ds ds' h.2)
    have e : (d :: ds).length * ε = ε + ds.length * ε := by
      simp only [List.length_cons, Nat.succ_mul]; omega
    rw [e]
    exact this

/-- Theorem A2(c): the deviation of D2cc and M2cc of the total of n fractions is ≤ n·ε (k·n·ε for M2cc in the k-multiplied form) -/
theorem thmA2_total (ε k N : Nat) (ds ds' : List (List Nat)) (h : CloseAll ε ds ds') :
    (D2cc k (totalAll N ds) ≤ D2cc k (totalAll N ds') + ds.length * ε ∧
      D2cc k (totalAll N ds') ≤ D2cc k (totalAll N ds) + ds.length * ε) ∧
    (topSum k (totalAll N ds) ≤ topSum k (totalAll N ds') + k * (ds.length * ε) ∧
      topSum k (totalAll N ds') ≤ topSum k (totalAll N ds) + k * (ds.length * ε)) :=
  ⟨D2cc_close _ k _ _ (close_totalAll ε N ds ds' h),
    topSum_close _ k _ _ (close_totalAll ε N ds ds' h)⟩

/-- One-sided bound for the sum of per-fraction values: if f d ≤ f d' + c whenever d and d' are within ε,
    then Σ f(dₜ) ≤ Σ f(d'ₜ) + n·c (for example f = D2cc k with c = ε gives Σ D2cc(dₜ) ≤ Σ D2cc(d'ₜ) + n·ε) -/
theorem sum_map_close (ε c : Nat) (f : List Nat → Nat)
    (hf : ∀ d d', Close ε d d' → f d ≤ f d' + c) :
    ∀ (ds ds' : List (List Nat)), CloseAll ε ds ds' →
      (ds.map f).sum ≤ (ds'.map f).sum + ds.length * c
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [CloseAll] at h
  | _ :: _, [], h => by simp [CloseAll] at h
  | d :: ds, d' :: ds', h => by
    have h1 := hf d d' h.1
    have ih := sum_map_close ε c f hf ds ds' h.2
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_D2cc_close (ε k : Nat) (ds ds' : List (List Nat)) (h : CloseAll ε ds ds') :
    (ds.map (D2cc k)).sum ≤ (ds'.map (D2cc k)).sum + ds.length * ε ∧
    (ds'.map (D2cc k)).sum ≤ (ds.map (D2cc k)).sum + ds.length * ε := by
  constructor
  · exact sum_map_close ε ε (D2cc k) (fun d d' hc => (D2cc_close ε k d d' hc).1) ds ds' h
  · have := sum_map_close ε ε (D2cc k) (fun d d' hc => (D2cc_close ε k d d' hc).1) ds' ds
      (closeAll_symm ε ds ds' h)
    rw [closeAll_length ε ds ds' h]; exact this

/-! ### Theorems 1, 2 and 5 with an error term nε
Notation: ds = true per-fraction doses, ds' = per-fraction doses obtained by calculation (both superimposed with the same correspondence).
T = totalAll N ds (true sum), T' = totalAll N ds' (calculated sum). n = ds.length. -/

/-- Corollary A2-1 (restatement of Theorem 1): the "amount by which the sum falls short" seen in the calculation
    differs from the true shortfall by at most 2nε.
    (Written without subtraction.) -/
theorem corA2_thm1_gap (ε k N : Nat) (ds ds' : List (List Nat)) (h : CloseAll ε ds ds') :
    D2cc k (totalAll N ds') + (ds.map (D2cc k)).sum ≤
        D2cc k (totalAll N ds) + (ds'.map (D2cc k)).sum + 2 * (ds.length * ε) ∧
    D2cc k (totalAll N ds) + (ds'.map (D2cc k)).sum ≤
        D2cc k (totalAll N ds') + (ds.map (D2cc k)).sum + 2 * (ds.length * ε) := by
  have h1 := (thmA2_total ε k N ds ds' h).1
  have h2 := sum_D2cc_close ε k ds ds' h
  omega

/-- Corollary A2-1' (Theorem 1 is robust to errors): if the "shortfall" seen in the calculation is greater
    than 2nε, the sum also falls short for the true doses -/
theorem corA2_thm1_robust (ε k N : Nat) (ds ds' : List (List Nat)) (h : CloseAll ε ds ds')
    (hgap : (ds'.map (D2cc k)).sum + 2 * (ds.length * ε) < D2cc k (totalAll N ds')) :
    (ds.map (D2cc k)).sum < D2cc k (totalAll N ds) := by
  have := (corA2_thm1_gap ε k N ds ds' h).1
  omega

/-- Corollary A2-2 (restatement of Theorem 2): the D2cc and M2cc of the true sum are ≤ the sum of the
    calculated per-fraction M2cc + nε
    (k-multiplied form: k·D2cc(T) ≤ k·M2cc(T) ≤ Σ k·M2cc(d'ₜ) + k·n·ε) -/
theorem corA2_thm2 (ε k N : Nat) (ds ds' : List (List Nat)) (h : CloseAll ε ds ds') :
    k * D2cc k (totalAll N ds) ≤ topSum k (totalAll N ds) ∧
    topSum k (totalAll N ds) ≤ (ds'.map (topSum k)).sum + k * (ds.length * ε) := by
  refine ⟨theorem2_left k _, ?_⟩
  have h1 := theorem2_right k N ds
  have h2 := sum_map_close ε (k * ε) (topSum k)
    (fun d d' hc => (topSum_close ε k d d' hc).1) ds ds' h
  have e : ds.length * (k * ε) = k * (ds.length * ε) := by
    rw [← Nat.mul_assoc, Nat.mul_comm ds.length k, Nat.mul_assoc]
  omega

/-- Corollary A2-3 (restatement of Theorem 5): if, for the true doses, "the hottest 2 cm³ is at the same location
    in every fraction", the sum of the calculated per-fraction D2cc does not exceed the D2cc of the true sum + nε.
    Compared with the calculated sum T', the margin is + 2nε. -/
theorem corA2_thm5 (ε k N : Nat) (S : Nat → Bool) (ds ds' : List (List Nat)) (hk : 1 ≤ k)
    (hS : SameHot k N S ds) (h : CloseAll ε ds ds') :
    (ds'.map (D2cc k)).sum ≤ D2cc k (totalAll N ds) + ds.length * ε ∧
    (ds'.map (D2cc k)).sum ≤ D2cc k (totalAll N ds') + 2 * (ds.length * ε) := by
  have h5 := (theorem5 k N S ds hk hS).1
  have h1 := (sum_D2cc_close ε k ds ds' h).2
  have h2 := (thmA2_total ε k N ds ds' h).1.1
  omega

/-- Corollary A2-4 (1 and 2 combined: U and L of Theorem 3 with an error): if the calculated doses a', b'
    differ from the true doses a, b by at most ε at each corresponding voxel (Close ε a a', Close ε b b'),
    then the value at each rank differs by at most ε (kth_close), and for any rearrangement b'' of b
    (whatever one-to-one correspondence DIR assigns), with 1 ≤ k and 0-based ranks:
    - D2cc(total a b'') ≤ kth i a' + kth j b' + 2ε for every pair with i + j + 1 = k;
    - kth i a' + kth j b' ≤ D2cc(total a b'') + 2ε for every pair with i, j < N and i + j + 2 = k + N.
    So the true D2cc is ≤ U' + 2ε, and, when 1 ≤ k ≤ N and the lists have length N (so that lower candidates
    exist), ≥ L' − 2ε, where U', L' are built from the calculated rank values. -/
theorem corA2_thm3 (ε k N : Nat) (a b a' b' b'' : List Nat) (hp : b''.Perm b)
    (ha : Close ε a a') (hb : Close ε b b') (hla : a.length = N) (hlb : b.length = N) (hk : 1 ≤ k) :
    (∀ i j, i + j + 1 = k → D2cc k (total a b'') ≤ kth i a' + kth j b' + 2 * ε) ∧
    (∀ i j, i < N → j < N → i + j + 2 = k + N →
      kth i a' + kth j b' ≤ D2cc k (total a b'') + 2 * ε) := by
  have hA := corA1_two k N a b a b'' (List.Perm.refl a) hp hla hlb hk
  constructor
  · intro i j hij
    have := hA.1 i j hij
    have := (kth_close ε a a' ha i).1
    have := (kth_close ε b b' hb j).1
    omega
  · intro i j hi hj hij
    have := hA.2 i j hi hj hij
    have := (kth_close ε a a' ha i).2
    have := (kth_close ε b b' hb j).2
    omega

/-- Adding ε to every voxel gives a dose list within ε of the original (Close ε (d.map (· + ε)) d).
    Together with kth_shift this is used to see that the error term nε can hold with equality (exA2_tight). -/
theorem close_shift (ε : Nat) : ∀ d : List Nat, Close ε (d.map (· + ε)) d
  | [] => trivial
  | x :: xs => ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, close_shift ε xs⟩

/-- If every voxel is higher by ε, the value at each rank j with j < d.length is higher by exactly ε -/
theorem kth_shift (ε j : Nat) (d : List Nat) (hj : j < d.length) :
    kth j (d.map (· + ε)) = kth j d + ε :=
  lemma4 (· + ε) (fun a b h => by omega) j d hj

/-- Example: in both fractions the true dose is 1 higher than the calculated dose (ε = 1). The D2cc of the sum deviates by exactly nε = 2 -/
theorem exA2_tight :
    CloseAll 1 [[6, 1], [6, 1]] [[5, 0], [5, 0]] ∧
    D2cc 1 (totalAll 2 [[6, 1], [6, 1]]) = D2cc 1 (totalAll 2 [[5, 0], [5, 0]]) + 2 * 1 := by
  refine ⟨by simp [CloseAll, Close], by decide⟩

/-! ## 3. Volume change and dose error occurring together (Theorem 6 + ε) -/

theorem close_replicate (ε x y : Nat) (h : x ≤ y + ε ∧ y ≤ x + ε) :
    ∀ n, Close ε (List.replicate n x) (List.replicate n y)
  | 0 => trivial
  | n + 1 => by
    simp only [List.replicate_succ]
    exact ⟨h, close_replicate ε x y h n⟩

theorem close_append (ε : Nat) : ∀ (l₁ l₁' l₂ l₂' : List Nat), Close ε l₁ l₁' → Close ε l₂ l₂' →
    Close ε (l₁ ++ l₂) (l₁' ++ l₂')
  | [], [], _, _, _, h => by simpa using h
  | [], _ :: _, _, _, h, _ => by simp [Close] at h
  | _ :: _, [], _, _, h, _ => by simp [Close] at h
  | _ :: xs, _ :: ys, l₂, l₂', h1, h2 => ⟨h1.1, close_append ε xs ys l₂ l₂' h1.2 h2⟩

/-- Expanding by volume keeps the deviation at ε -/
theorem close_expand (ε : Nat) : ∀ (d d' v : List Nat), Close ε d d' →
    Close ε (expand d v) (expand d' v)
  | [], [], v, _ => by cases v <;> simp [expand, Close]
  | [], _ :: _, _, h => by simp [Close] at h
  | _ :: _, [], _, h => by simp [Close] at h
  | _ :: _, _ :: _, [], _ => by simp [expand, Close]
  | x :: xs, y :: ys, n :: ns, h => by
    simp only [expand]
    exact close_append ε _ _ _ _ (close_replicate ε x y h.1 n) (close_expand ε xs ys ns h.2)

/-- One-sided bound for the sum of per-fraction top-K sums (each computed with that fraction's volumes; read as
    K × M2cc only when K ≥ 1, K equal unit volumes are exactly 2 cm³ and each expanded list has at least K units;
    otherwise it is only an inequality between topSum K values):
    Σₜ topSum K (expand dₜ vₜ) ≤ Σₜ topSum K (expand d'ₜ vₜ) + K·n·ε (only this direction is stated) -/
theorem sum_zip_close (ε K : Nat) : ∀ (ds ds' vs : List (List Nat)), CloseAll ε ds ds' →
    (List.zipWith (fun d v => topSum K (expand d v)) ds vs).sum ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum + K * (ds.length * ε)
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp [CloseAll] at h
  | _ :: _, [], _, h => by simp [CloseAll] at h
  | _ :: _, _ :: _, [], _ => by simp
  | d :: ds, d' :: ds', v :: vs, h => by
    have h1 := (topSum_close ε K _ _ (close_expand ε d d' v h.1)).1
    have ih := sum_zip_close ε K ds ds' vs h.2
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add]
    omega

/-- Theorem A3(a) (Theorem 6 + error): if in every fraction every tissue piece is at least its reference volume
    (vₜ,ᵢ ≥ v₀,ᵢ; every piece, not only the hot part), then the sum of the M2cc of the calculated per-fraction
    doses d'ₜ (within ε of the true doses) + nε is an upper bound on the true M2cc (and hence D2cc) with the
    reference volumes (K·n·ε in the k-multiplied form) -/
theorem thmA3_grow (ε K : Nat) (v₀ : List Nat) (ds ds' vs : List (List Nat))
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs.length = ds.length)
    (hvl : ∀ v ∈ vs, v.length = v₀.length)
    (hgrow : ∀ v ∈ vs, ∀ i, v₀.getD i 0 ≤ v.getD i 0) (hc : CloseAll ε ds ds') :
    K * D2cc K (expand (totalAll v₀.length ds) v₀) ≤
        topSum K (expand (totalAll v₀.length ds) v₀) ∧
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum + K * (ds.length * ε) := by
  refine ⟨theorem2_left K _, ?_⟩
  have h6 := theorem6 K v₀ ds vs hlen hvs hvl hgrow
  have h2 := sum_zip_close ε K ds ds' vs hc
  omega

/-! ### When some fraction is crushed: how far the bound can break -/

theorem best_mono_k : ∀ (l : List Nat) (k : Nat), best k l ≤ best (k + 1) l
  | [], k => by simp [best_nil]
  | x :: xs, 0 => by simp only [best]; omega
  | x :: xs, k + 1 => by
    have h1 := best_mono_k xs k
    have h2 := best_mono_k xs (k + 1)
    simp only [best]
    omega

/-- The "sum of the top k" of the concatenation of two lists is ≤ the sum of the top-k sums of the two lists -/
theorem best_append : ∀ (l₁ l₂ : List Nat) (k : Nat), best k (l₁ ++ l₂) ≤ best k l₁ + best k l₂
  | [], l₂, k => by simp [best_nil]
  | x :: xs, l₂, 0 => by simp [best]
  | x :: xs, l₂, k + 1 => by
    have h1 := best_append xs l₂ k
    have h2 := best_append xs l₂ (k + 1)
    have h3 := best_mono_k l₂ k
    simp only [List.cons_append, best]
    omega

/-- If every value is ≤ M, the sum of the top k ≤ number of entries × M -/
theorem best_le_length_mul (M : Nat) : ∀ (l : List Nat) (k : Nat), (∀ x ∈ l, x ≤ M) →
    best k l ≤ l.length * M
  | [], k, _ => by simp [best_nil]
  | x :: xs, 0, _ => by simp [best]
  | x :: xs, k + 1, h => by
    have hx := h x (by simp)
    have h1 := best_le_length_mul M xs k (fun y hy => h y (by simp [hy]))
    have h2 := best_le_length_mul M xs (k + 1) (fun y hy => h y (by simp [hy]))
    simp only [best, List.length_cons, Nat.succ_mul]
    omega

theorem length_expand_le : ∀ (d w : List Nat), (expand d w).length ≤ w.sum
  | [], w => by cases w <;> simp [expand]
  | _ :: _, [] => by simp [expand]
  | x :: xs, n :: ns => by
    have := length_expand_le xs ns
    simp only [expand, List.length_append, List.length_replicate, List.sum_cons]
    omega

theorem mem_expand : ∀ (d w : List Nat) (y : Nat), y ∈ expand d w → y ∈ d
  | [], w, y, h => by cases w <;> simp [expand] at h
  | _ :: _, [], y, h => by simp [expand] at h
  | x :: xs, n :: ns, y, h => by
    simp only [expand, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨_, rfl⟩ | h
    · simp
    · exact List.mem_cons_of_mem x (mem_expand xs ns y h)

theorem getD_zipWith (f : Nat → Nat → Nat) (hf : f 0 0 = 0) : ∀ (l₁ l₂ : List Nat),
    l₁.length = l₂.length → ∀ i, (List.zipWith f l₁ l₂).getD i 0 = f (l₁.getD i 0) (l₂.getD i 0)
  | [], [], _, i => by simp [hf]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, _, 0 => by simp
  | x :: xs, y :: ys, h, i + 1 => by
    simp only [List.zipWith_cons_cons, List.getD_cons_succ]
    exact getD_zipWith f hf xs ys (by simpa using h) i

theorem zipWith_sub_min : ∀ (l₁ l₂ : List Nat),
    List.zipWith (· - ·) l₁ (List.zipWith min l₁ l₂) = List.zipWith (· - ·) l₁ l₂
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, List.cons.injEq]
    refine ⟨?_, zipWith_sub_min xs ys⟩
    simp only [Nat.min_def]
    split <;> omega

/-- One fraction: with c the total crushed volume (= Σ (v₀ − v)₊ unit volumes) and M an upper bound on the dose,
    sum of the top K with the reference volumes ≤ sum of the top K with that fraction's volumes + c·M -/
theorem topSum_compress (K M : Nat) (d v₀ v : List Nat) (h0 : v₀.length = d.length)
    (h1 : v.length = d.length) (hM : ∀ x ∈ d, x ≤ M) :
    topSum K (expand d v₀) ≤
      topSum K (expand d v) + (List.zipWith (· - ·) v₀ v).sum * M := by
  let u := List.zipWith min v₀ v
  have hu : u.length = d.length := by simp [u, h0, h1]
  have hgu : ∀ i, u.getD i 0 ≤ v₀.getD i 0 := by
    intro i; simp only [u]; rw [getD_zipWith min (by rfl) v₀ v (by rw [h0, h1]) i]
    exact Nat.min_le_left _ _
  have hgv : ∀ i, u.getD i 0 ≤ v.getD i 0 := by
    intro i; simp only [u]; rw [getD_zipWith min (by rfl) v₀ v (by rw [h0, h1]) i]
    exact Nat.min_le_right _ _
  have hp := expand_perm d u v₀ hu h0 hgu
  rw [show List.zipWith (· - ·) v₀ u = List.zipWith (· - ·) v₀ v from zipWith_sub_min v₀ v] at hp
  have e1 : topSum K (expand d v₀) =
      best K (expand d (List.zipWith (· - ·) v₀ v) ++ expand d u) := by
    rw [topSum_eq_best, best_perm hp K]
  have h2 := best_append (expand d (List.zipWith (· - ·) v₀ v)) (expand d u) K
  have h3 := best_le_length_mul M (expand d (List.zipWith (· - ·) v₀ v)) K
    (fun y hy => hM y (mem_expand _ _ y hy))
  have h4 := length_expand_le d (List.zipWith (· - ·) v₀ v)
  have h5 : (expand d (List.zipWith (· - ·) v₀ v)).length * M ≤
      (List.zipWith (· - ·) v₀ v).sum * M := Nat.mul_le_mul_right M h4
  have h6 := topSum_expand_mono K d u v hu h1 hgv
  rw [topSum_eq_best K (expand d u), topSum_eq_best K (expand d v)] at h6
  rw [e1, topSum_eq_best K (expand d v)]
  omega

/-- Crushed volume (number of unit volumes): Σ_e (v₀(e) − vₜ(e))₊ -/
def crushed (v₀ v : List Nat) : Nat := (List.zipWith (· - ·) v₀ v).sum

theorem sum_compress_close (ε K M : Nat) (v₀ : List Nat) : ∀ (ds ds' vs : List (List Nat)),
    vs.length = ds.length → CloseAll ε ds ds' →
    (∀ d ∈ ds, d.length = v₀.length) → (∀ v ∈ vs, v.length = v₀.length) →
    (∀ d ∈ ds, ∀ x ∈ d, x ≤ M) →
    (ds.map (fun d => topSum K (expand d v₀))).sum ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum +
        (vs.map (crushed v₀)).sum * M + K * (ds.length * ε)
  | [], [], [], _, _, _, _, _ => by simp
  | [], _, _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, _, [], h, _, _, _, _ => by simp at h
  | [], _ :: _, [], _, h, _, _, _ => by simp [CloseAll] at h
  | _ :: _, [], _ :: _, _, h, _, _, _ => by simp [CloseAll] at h
  | d :: ds, d' :: ds', v :: vs, hvs, hc, hl, hvl, hM => by
    have hd := hl d (by simp)
    have hv := hvl v (by simp)
    have h1 := topSum_compress K M d v₀ v hd.symm (by rw [hv, hd]) (hM d (by simp))
    have h2 := (topSum_close ε K _ _ (close_expand ε d d' v hc.1)).1
    have ih := sum_compress_close ε K M v₀ ds ds' vs (by simpa using hvs) hc.2
      (fun e he => hl e (by simp [he])) (fun w hw => hvl w (by simp [hw]))
      (fun e he => hM e (by simp [he]))
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, Nat.mul_add, Nat.add_mul]
    unfold crushed at *
    omega

/-- Theorem A3(b) (an upper bound that holds even when some fraction is crushed and there is a dose error):
    if the true dose is ≤ M everywhere, the true sum of the top K with the reference volumes (= K × M2cc) is
      ≤ Σₜ (sum of the top K of the calculated dose with that fraction's volumes) + (total crushed volume) × M + K·n·ε.
    If nothing is crushed (Theorem A3(a)), the middle term is 0. -/
theorem thmA3_general (ε K M : Nat) (v₀ : List Nat) (ds ds' vs : List (List Nat))
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs.length = ds.length)
    (hvl : ∀ v ∈ vs, v.length = v₀.length) (hc : CloseAll ε ds ds')
    (hM : ∀ d ∈ ds, ∀ x ∈ d, x ≤ M) :
    K * D2cc K (expand (totalAll v₀.length ds) v₀) ≤
        topSum K (expand (totalAll v₀.length ds) v₀) ∧
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum +
        (vs.map (crushed v₀)).sum * M + K * (ds.length * ε) := by
  refine ⟨theorem2_left K _, ?_⟩
  rw [expand_totalAll v₀ ds hlen]
  refine Nat.le_trans (theorem2_right K v₀.sum _) ?_
  rw [List.map_map]
  exact sum_compress_close ε K M v₀ ds ds' vs hvs hc hlen hvl hM

/-! ### Examples: the bound breaks, and the bound is attained exactly -/

/-- Example A3-1: with crushing, the bound breaks even after adding the error term for ε
    (dose (10, 0), reference volumes (2, 2), volumes in that fraction (1, 3). A single fraction, ε = 1, K = 2:
     true sum of the top 2 units 20 > value with that fraction's volumes 10 + K·n·ε (= 2)) -/
theorem exA3_break :
    topSum 2 (expand [10, 0] [2, 2]) = 20 ∧
    topSum 2 (expand [10, 0] [1, 3]) + 2 * (1 * 1) < 20 := by
  decide

/-- Example A3-2: the term "crushed volume × M" of Theorem A3(b) is attained exactly
    (same example, crushed volume c = 1, M = 10: 20 = 10 + 1 × 10) -/
theorem exA3_tight :
    crushed [2, 2] [1, 3] = 1 ∧
    topSum 2 (expand [10, 0] [2, 2]) = topSum 2 (expand [10, 0] [1, 3]) + crushed [2, 2] [1, 3] * 10 := by
  decide


/-! ════════════════════════════════════════════════════════════════════
# B1, B2, C: D2cc when volumes change, volume-estimation error, lower bound for three or more fractions
════════════════════════════════════════════════════════════════════ -/

/-! ## B1. Upper bound on D2cc itself when volumes change

Extends Theorem 3(iv) (D2cc(T) ≤ Σ dₜ,[iₜ], Σ iₜ = k−1) to volumes that change from fraction to fraction.
Notation as in Theorem 6: tissue piece e, reference volume v₀(e), volume in that fraction vₜ(e) (number of unit volumes).
On the right-hand side, kth iₜ (expand dₜ vₜ) is "the dose of the (iₜ+1)-th unit from the top in that fraction's DVH". -/

/-- "Number of unit volumes with dose greater than A" after expanding by volume:
    count with the reference volumes ≤ count with that fraction's volumes + crushed volume -/
theorem countP_expand_crushed (A : Nat) : ∀ (d v₀ v : List Nat),
    v₀.length = d.length → v.length = d.length →
    (expand d v₀).countP (fun y => decide (A < y)) ≤
      (expand d v).countP (fun y => decide (A < y)) + crushed v₀ v
  | [], [], [], _, _ => by simp [expand, crushed]
  | [], _ :: _, _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | x :: xs, m :: ms, n :: ns, h0, h1 => by
    have ih := countP_expand_crushed A xs ms ns (by simpa using h0) (by simpa using h1)
    simp only [expand, List.countP_append, List.countP_replicate, crushed,
      List.zipWith_cons_cons, List.sum_cons] at *
    split <;> omega

/-- Σₜ kth iₜ (expand dₜ vₜ): the sum over fractions of the value of the (iₜ+1)-th unit from the top of each
    fraction's DVH (with that fraction's volumes) -/
def kthSum : List Nat → List (List Nat) → List (List Nat) → Nat
  | i :: is, d :: ds, v :: vs => kth i (expand d v) + kthSum is ds vs
  | _, _, _ => 0

theorem countP_base_bound (v₀ : List Nat) : ∀ (ds vs : List (List Nat)) (is : List Nat),
    (∀ d ∈ ds, d.length = v₀.length) → (∀ v ∈ vs, v.length = v₀.length) →
    vs.length = ds.length → is.length = ds.length →
    (totalAll v₀.sum (ds.map (fun d => expand d v₀))).countP
        (fun y => decide (kthSum is ds vs < y)) ≤ is.sum + (vs.map (crushed v₀)).sum
  | [], [], [], _, _, _, _ => by simp [totalAll, List.countP_replicate, kthSum]
  | [], _ :: _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | [], [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | d :: ds, v :: vs, i :: is, hl, hvl, hvs, his => by
    have hd := hl d (by simp)
    have hv := hvl v (by simp)
    have ih := countP_base_bound v₀ ds vs is (fun e he => hl e (by simp [he]))
      (fun w hw => hvl w (by simp [hw])) (by simpa using hvs) (by simpa using his)
    have hc := countP_total_gt (expand d v₀) (totalAll v₀.sum (ds.map (fun d => expand d v₀)))
      (kth i (expand d v)) (kthSum is ds vs)
    have h1 := countP_expand_crushed (kth i (expand d v)) d v₀ v hd.symm (by rw [hv, hd])
    have h2 := lemma1a i (expand d v)
    have e1 : kthSum (i :: is) (d :: ds) (v :: vs) = kth i (expand d v) + kthSum is ds vs := rfl
    have e2 : totalAll v₀.sum ((d :: ds).map (fun d => expand d v₀)) =
        total (expand d v₀) (totalAll v₀.sum (ds.map (fun d => expand d v₀))) := rfl
    rw [e1, e2]
    simp only [List.sum_cons, List.map_cons]
    omega

/-- Theorem B1 (upper bound on D2cc itself when volumes change):
    if the 0-based ranks i₁,…,iₙ and the total crushed volume c (= Σₜ Σₑ (v₀(e) − vₜ(e))₊)
    satisfy i₁ + … + iₙ + c + 1 ≤ K, then
      true D2cc with the reference volumes ≤ Σₜ (value of the (iₜ+1)-th unit from the top of the DVH with that fraction's volumes).
    The condition is an inequality. With c = 0 it reads i₁ + … + iₙ + 1 ≤ K; Theorem 3(iv) (no volumes) uses
    the equality Σ iₜ + 1 = k. With crushing, the allowed rank sum is reduced by c (ranks move towards the hot side). -/
theorem thmB1 (K : Nat) (v₀ : List Nat) (ds vs : List (List Nat)) (is : List Nat)
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvl : ∀ v ∈ vs, v.length = v₀.length)
    (hvs : vs.length = ds.length) (his : is.length = ds.length)
    (hsum : is.sum + (vs.map (crushed v₀)).sum + 1 ≤ K) :
    D2cc K (expand (totalAll v₀.length ds) v₀) ≤ kthSum is ds vs := by
  rw [expand_totalAll v₀ ds hlen, D2cc_eq_kth]
  apply lemma2a
  have := countP_base_bound v₀ ds vs is hlen hvl hvs his
  omega

/-- If nothing is crushed (v ≥ v₀ everywhere), the crushed volume is 0 -/
theorem crushed_eq_zero : ∀ (v₀ v : List Nat), (∀ i, v₀.getD i 0 ≤ v.getD i 0) → crushed v₀ v = 0
  | [], _, _ => by simp [crushed]
  | _ :: _, [], _ => by simp [crushed]
  | m :: ms, n :: ns, h => by
    have h0 : m ≤ n := by simpa using h 0
    have ih := crushed_eq_zero ms ns (fun i => by simpa using h (i + 1))
    simp only [crushed, List.zipWith_cons_cons, List.sum_cons] at *
    omega

theorem sum_crushed_eq_zero (v₀ : List Nat) : ∀ (vs : List (List Nat)),
    (∀ v ∈ vs, ∀ i, v₀.getD i 0 ≤ v.getD i 0) → (vs.map (crushed v₀)).sum = 0
  | [], _ => rfl
  | v :: vs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [crushed_eq_zero v₀ v (h v (by simp)), sum_crushed_eq_zero v₀ vs (fun w hw => h w (by simp [hw]))]

/-- Theorem B1(a) (no crushing): if no tissue piece is smaller than its reference volume in any fraction
    (vₜ(e) ≥ v₀(e)) and i₁ + … + iₙ + 1 = K, then
    true D2cc with the reference volumes ≤ Σₜ (value of the (iₜ+1)-th unit from the top of the DVH with that fraction's volumes).
    The rank condition is the equality of Theorem 3(iv), but each fraction's DVH is taken with its own volumes.
    It is proved from Theorem B1 with c = 0, not by applying Theorem 3(iv) to the expanded lists
    (which can have different lengths). -/
theorem thmB1_grow (K : Nat) (v₀ : List Nat) (ds vs : List (List Nat)) (is : List Nat)
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvl : ∀ v ∈ vs, v.length = v₀.length)
    (hvs : vs.length = ds.length) (his : is.length = ds.length)
    (hgrow : ∀ v ∈ vs, ∀ i, v₀.getD i 0 ≤ v.getD i 0) (hsum : is.sum + 1 = K) :
    D2cc K (expand (totalAll v₀.length ds) v₀) ≤ kthSum is ds vs := by
  apply thmB1 K v₀ ds vs is hlen hvl hvs his
  rw [sum_crushed_eq_zero v₀ vs hgrow]
  omega

/-- With a dose error ε (one-sided bound): kthSum is ds vs ≤ kthSum is ds' vs + n·ε, because each fraction's term
    kth iₜ (expand dₜ vₜ) is at most the corresponding calculated term + ε -/
theorem kthSum_close (ε : Nat) : ∀ (is : List Nat) (ds ds' vs : List (List Nat)),
    CloseAll ε ds ds' → kthSum is ds vs ≤ kthSum is ds' vs + ds.length * ε
  | [], _, _, _, _ => by simp [kthSum]
  | _ :: _, [], _, _, _ => by simp [kthSum]
  | _ :: _, _ :: _, [], _, h => by simp [CloseAll] at h
  | _ :: _, _ :: _, _ :: _, [], _ => by simp [kthSum]
  | i :: is, d :: ds, d' :: ds', v :: vs, h => by
    have h1 := (kth_close ε _ _ (close_expand ε d d' v h.1) i).1
    have ih := kthSum_close ε is ds ds' vs h.2
    simp only [kthSum, List.length_cons, Nat.succ_mul]
    omega

/-- Theorem B1(b) (with crushing and a dose error ε): if i₁ + … + iₙ + c + 1 ≤ K, then
    true D2cc with the reference volumes ≤ Σₜ (value of the (iₜ+1)-th unit from the top of the DVH of the calculated dose
    with that fraction's volumes) + nε -/
theorem thmB1_close (ε K : Nat) (v₀ : List Nat) (ds ds' vs : List (List Nat)) (is : List Nat)
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvl : ∀ v ∈ vs, v.length = v₀.length)
    (hvs : vs.length = ds.length) (his : is.length = ds.length) (hc : CloseAll ε ds ds')
    (hsum : is.sum + (vs.map (crushed v₀)).sum + 1 ≤ K) :
    D2cc K (expand (totalAll v₀.length ds) v₀) ≤ kthSum is ds' vs + ds.length * ε := by
  have h1 := thmB1 K v₀ ds vs is hlen hvl hvs his hsum
  have h2 := kthSum_close ε is ds ds' vs hc
  omega

/-! ### Examples -/

/-- Example B1-1 (bounding D2cc directly can be much better than going through M2cc):
    4 tissue pieces, dose (10, 1, 1, 1) in both fractions; only in the first fraction the second piece swells (volumes (1, 2, 1, 1)). K = 3.
    True D2cc = 2. The bound of Theorem B1 (i = (1, 1)) is also 2, attained exactly.
    The sum of M2cc (Theorem 6) is 24 in the 3-multiplied form, i.e. 8. -/
theorem exB1_better :
    D2cc 3 (expand (totalAll 4 [[10, 1, 1, 1], [10, 1, 1, 1]]) [1, 1, 1, 1]) = 2 ∧
    kthSum [1, 1] [[10, 1, 1, 1], [10, 1, 1, 1]] [[1, 2, 1, 1], [1, 1, 1, 1]] = 2 ∧
    ([[1, 2, 1, 1], [1, 1, 1, 1]].map (crushed [1, 1, 1, 1])).sum = 0 ∧
    (List.zipWith (fun d v => topSum 3 (expand d v))
      [[10, 1, 1, 1], [10, 1, 1, 1]] [[1, 2, 1, 1], [1, 1, 1, 1]]).sum = 3 * 8 := by
  decide

/-- Example B1-2 (with crushing, the bound breaks unless the ranks are shifted, and is attained exactly when they are shifted):
    dose (10, 0), reference volumes (2, 2), volumes in that fraction (1, 3). One fraction, K = 2. Crushed volume c = 1.
    True D2cc = 10. Ignoring c and taking i = 1, the bound is 0 and breaks. Shifting by c and taking i = 0, it is 10, exactly. -/
theorem exB1_crushed :
    D2cc 2 (expand (totalAll 2 [[10, 0]]) [2, 2]) = 10 ∧
    ([[1, 3]].map (crushed [2, 2])).sum = 1 ∧
    kthSum [1] [[10, 0]] [[1, 3]] = 0 ∧
    kthSum [0] [[10, 0]] [[1, 3]] = 10 := by
  decide

/-! ## B2. Volume-estimation error (DIR misjudges the per-fraction volumes vₜ)

True volumes vₜ, volumes estimated by DIR v'ₜ.
- The per-fraction M2cc and DVH are computed on that fraction's images, so they use the true vₜ (no DIR needed).
- The crushed volume c needs the correspondence of tissue pieces, so it is computed from the DIR estimate v'ₜ.
The size of the error is measured by "the amount by which DIR over-estimates the volume",
over(v'ₜ, vₜ) = Σₑ (v'ₜ(e) − vₜ(e))₊ = crushed v'ₜ vₜ. -/

theorem crushed_triangle : ∀ (a b c : List Nat), a.length = b.length → b.length = c.length →
    crushed a c ≤ crushed a b + crushed b c
  | [], [], [], _, _ => by simp [crushed]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    have ih := crushed_triangle xs ys zs (by simpa using h1) (by simpa using h2)
    simp only [crushed, List.zipWith_cons_cons, List.sum_cons] at *
    omega

/-- n fractions: true crushing ≤ crushing seen by DIR + amount by which DIR over-estimates the volume -/
theorem sum_crushed_triangle (v₀ : List Nat) : ∀ (vs vs' : List (List Nat)),
    vs.length = vs'.length → (∀ v ∈ vs, v.length = v₀.length) → (∀ v ∈ vs', v.length = v₀.length) →
    (vs.map (crushed v₀)).sum ≤ (vs'.map (crushed v₀)).sum + (List.zipWith crushed vs' vs).sum
  | [], [], _, _, _ => by simp
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | v :: vs, v' :: vs', h, hl, hl' => by
    have hv := hl v (by simp)
    have hv' := hl' v' (by simp)
    have t := crushed_triangle v₀ v' v (by rw [hv']) (by rw [hv', hv])
    have ih := sum_crushed_triangle v₀ vs vs' (by simpa using h)
      (fun w hw => hl w (by simp [hw])) (fun w hw => hl' w (by simp [hw]))
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    omega

/-- If each tissue piece of v' exceeds the corresponding piece of v by at most δ (one-sided: v'ᵢ ≤ vᵢ + δ),
    the over-estimated amount crushed v' v = Σ (v'ᵢ − vᵢ)₊ is ≤ (number of pieces) × δ -/
theorem crushed_le_delta (δ : Nat) : ∀ (v' v : List Nat),
    (∀ i, v'.getD i 0 ≤ v.getD i 0 + δ) → crushed v' v ≤ v'.length * δ
  | [], _, _ => by simp [crushed]
  | _ :: _, [], _ => by simp [crushed]
  | m :: ms, n :: ns, h => by
    have h0 : m ≤ n + δ := by simpa using h 0
    have ih := crushed_le_delta δ ms ns (fun i => by simpa using h (i + 1))
    simp only [crushed, List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

/-- Theorem B2(a) (if the same volumes are used throughout, a volume error does not stop it from being an upper bound):
    the topSum part of Theorem A3(b) holds whatever the volumes vs' on the right-hand side are
    (the true per-fraction volumes do not appear in the statement):
      topSum K of the true total with the reference volumes v₀ ≤ Σₜ topSum K (expand d'ₜ v'ₜ) + (Σₜ crushed v₀ v'ₜ) × M + K·n·ε
    (each topSum K reads as K × M2cc only when K ≥ 1, K equal unit volumes are exactly 2 cm³ and the expanded list
    has at least K units; otherwise it is only an inequality between topSum K values),
    where the crushing correction is measured against the reference volumes v₀.
    Hence, if both "the per-fraction M2cc" and "the crushed volume" are computed with the DIR estimate v'ₜ,
    the result remains an upper bound however wrong v'ₜ is. However, the value of the bound itself depends on v'ₜ,
    and with a poor v'ₜ it can become loose. (The D2cc part of A3(b), K·D2cc ≤ topSum, is not restated here.)
    Hypotheses: every true dose list in ds and every estimated volume list in vs' has length v₀.length,
    vs' has one entry per fraction, CloseAll ε ds ds', and every true dose is ≤ M. -/
theorem thmB2_consistent (ε K M : Nat) (v₀ : List Nat) (ds ds' vs' : List (List Nat))
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs'.length = ds.length)
    (hvl : ∀ v ∈ vs', v.length = v₀.length) (hc : CloseAll ε ds ds')
    (hM : ∀ d ∈ ds, ∀ x ∈ d, x ≤ M) :
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs').sum +
        (vs'.map (crushed v₀)).sum * M + K * (ds.length * ε) :=
  (thmA3_general ε K M v₀ ds ds' vs' hlen hvs hvl hc hM).2

/-- Theorem B2(b) (mixed computation: per-fraction M2cc from that fraction's images = true vₜ, crushing from the DIR v'ₜ):
    the true crushed volume (unknown) is bounded above by the crushing seen by DIR plus the amount by which DIR
    over-estimates the volume (sum_crushed_triangle), so this sum is used in place of the true crushed volume:
      topSum K of the true total ≤ Σₜ (sum of the top K units of that fraction) + (crushing seen by DIR + over-estimated amount) × M + K·n·ε
    (read as K × M2cc only when K ≥ 1, K equal unit volumes are exactly 2 cm³ and each expanded list has at least
    K units; otherwise it is only an inequality between topSum K values) -/
theorem thmB2_mixed (ε K M : Nat) (v₀ : List Nat) (ds ds' vs vs' : List (List Nat))
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs.length = ds.length)
    (hvs' : vs'.length = ds.length)
    (hvl : ∀ v ∈ vs, v.length = v₀.length) (hvl' : ∀ v ∈ vs', v.length = v₀.length)
    (hc : CloseAll ε ds ds') (hM : ∀ d ∈ ds, ∀ x ∈ d, x ≤ M) :
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum +
        ((vs'.map (crushed v₀)).sum + (List.zipWith crushed vs' vs).sum) * M +
        K * (ds.length * ε) := by
  have h1 := (thmA3_general ε K M v₀ ds ds' vs hlen hvs hvl hc hM).2
  have h2 := sum_crushed_triangle v₀ vs vs' (by rw [hvs, hvs']) hvl hvl'
  have h3 := Nat.mul_le_mul_right M h2
  omega

/-- Theorem B2(c) (form of Theorem 6): even if DIR sees "no fraction is crushed" (v'ₜ ≥ v₀),
    the tissue is not necessarily uncrushed in reality. The bound in that case is
      Σₜ (sum of the top K units of that fraction) + (over-estimated amount) × M + K·n·ε -/
theorem thmB2_grow (ε K M : Nat) (v₀ : List Nat) (ds ds' vs vs' : List (List Nat))
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs.length = ds.length)
    (hvs' : vs'.length = ds.length)
    (hvl : ∀ v ∈ vs, v.length = v₀.length) (hvl' : ∀ v ∈ vs', v.length = v₀.length)
    (hc : CloseAll ε ds ds') (hM : ∀ d ∈ ds, ∀ x ∈ d, x ≤ M)
    (hgrow' : ∀ v ∈ vs', ∀ i, v₀.getD i 0 ≤ v.getD i 0) :
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum +
        (List.zipWith crushed vs' vs).sum * M + K * (ds.length * ε) := by
  have h := thmB2_mixed ε K M v₀ ds ds' vs vs' hlen hvs hvs' hvl hvl' hc hM
  rw [sum_crushed_eq_zero v₀ vs' hgrow', Nat.zero_add] at h
  exact h

/-- The DIR estimate "over-estimates by at most δ", and, as seen by DIR, the tissue pieces have swollen with a margin of at least δ -/
def MarginOK (δ : Nat) (v₀ : List Nat) : List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | v :: vs, v' :: vs' =>
      (∀ i, i < v₀.length → v₀.getD i 0 + δ ≤ v'.getD i 0 ∧ v'.getD i 0 ≤ v.getD i 0 + δ) ∧
        MarginOK δ v₀ vs vs'
  | _, _ => False

theorem marginOK_grow (δ : Nat) (v₀ : List Nat) : ∀ (vs vs' : List (List Nat)),
    MarginOK δ v₀ vs vs' → ∀ v ∈ vs, ∀ i, v₀.getD i 0 ≤ v.getD i 0
  | [], [], _, v, hv, _ => by simp at hv
  | [], _ :: _, h, _, _, _ => by simp [MarginOK] at h
  | _ :: _, [], h, _, _, _ => by simp [MarginOK] at h
  | w :: vs, w' :: vs', h, v, hv, i => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · by_cases hi : i < v₀.length
      · have := h.1 i hi; omega
      · have h0 : v₀.getD i 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : v₀.length ≤ i)]
        omega
    · exact marginOK_grow δ v₀ vs vs' h.2 v hv' i

/-- MarginOK can be satisfied with δ > 0 (a check that it is not a vacuous condition): reference 1, DIR 2, true 3, δ = 1 -/
theorem marginOK_example : MarginOK 1 [1] [[3]] [[2]] := by
  refine ⟨fun i hi => ?_, trivial⟩
  have h0 : i = 0 := by simp at hi; omega
  subst h0
  decide

/-- Theorem B2(d) (with a margin, Theorem 6 and A3(a) apply as they are): if the DIR volume error (on the
    over-estimation side) is within δ and the volume seen by DIR is larger than the reference by at least δ, then
    nothing is crushed in reality either, so the sum of the per-fraction M2cc + nε remains an upper bound, and D2cc
    is also bounded in the form of Theorem B1(b) (thmB1_close, with ε) with c = 0 and ranks i₁ + … + iₙ + 1 = K.
    Note: the right-hand sides of the conclusion are computed with the true per-fraction volumes vs; the DIR
    estimate vs' appears only in the hypothesis (MarginOK).
    The condition v' ≤ v + δ in MarginOK is one-sided (under-estimation is allowed) -/
theorem thmB2_margin (δ ε K : Nat) (v₀ : List Nat) (ds ds' vs vs' : List (List Nat)) (is : List Nat)
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvs : vs.length = ds.length)
    (hvl : ∀ v ∈ vs, v.length = v₀.length) (hc : CloseAll ε ds ds')
    (hm : MarginOK δ v₀ vs vs') (his : is.length = ds.length) (hsum : is.sum + 1 = K) :
    topSum K (expand (totalAll v₀.length ds) v₀) ≤
      (List.zipWith (fun d v => topSum K (expand d v)) ds' vs).sum + K * (ds.length * ε) ∧
    D2cc K (expand (totalAll v₀.length ds) v₀) ≤ kthSum is ds' vs + ds.length * ε := by
  have hg := marginOK_grow δ v₀ vs vs' hm
  refine ⟨(thmA3_grow ε K v₀ ds ds' vs hlen hvs hvl hg hc).2, ?_⟩
  apply thmB1_close ε K v₀ ds ds' vs is hlen hvl hvs his hc
  rw [sum_crushed_eq_zero v₀ vs hg]
  omega

/-- Theorem B2(e) (the same for the D2cc bound B1): it holds if the rank condition is taken with the crushing seen by DIR + the over-estimated amount -/
theorem thmB2_D2cc (K : Nat) (v₀ : List Nat) (ds vs vs' : List (List Nat)) (is : List Nat)
    (hlen : ∀ d ∈ ds, d.length = v₀.length) (hvl : ∀ v ∈ vs, v.length = v₀.length)
    (hvl' : ∀ v ∈ vs', v.length = v₀.length)
    (hvs : vs.length = ds.length) (hvs' : vs'.length = ds.length) (his : is.length = ds.length)
    (hsum : is.sum + (vs'.map (crushed v₀)).sum + (List.zipWith crushed vs' vs).sum + 1 ≤ K) :
    D2cc K (expand (totalAll v₀.length ds) v₀) ≤ kthSum is ds vs := by
  apply thmB1 K v₀ ds vs is hlen hvl hvs his
  have := sum_crushed_triangle v₀ vs vs' (by rw [hvs, hvs']) hvl hvl'
  omega

/-- Example B2 (the term "volume misjudgement × M" is attained exactly): dose (10, 0), reference volumes (2, 2),
    true volumes in that fraction (1, 3) (the hot tissue piece is crushed to half), DIR estimate (2, 2) (seen as not crushed).
    Crushing seen by DIR 0, over-estimated amount 1, M = 10.
    True sum of the top 2 units 20 > 10 without the error term. With it, 10 + 1 × 10 = 20, exactly.
    For D2cc as well, leaving out the over-estimated amount and taking i = 1 gives 0, which breaks; including it and taking i = 0 gives 10, exactly. -/
theorem exB2_tight :
    ([[2, 2]].map (crushed [2, 2])).sum = 0 ∧
    (List.zipWith crushed [[2, 2]] [[1, 3]]).sum = 1 ∧
    topSum 2 (expand (totalAll 2 [[10, 0]]) [2, 2]) = 20 ∧
    (List.zipWith (fun d v => topSum 2 (expand d v)) [[10, 0]] [[1, 3]]).sum = 10 ∧
    D2cc 2 (expand (totalAll 2 [[10, 0]]) [2, 2]) = 10 ∧
    kthSum [1] [[10, 0]] [[1, 3]] = 0 ∧ kthSum [0] [[10, 0]] [[1, 3]] = 10 := by
  decide

/-! ## C. Is the lower bound for three or more fractions (Theorem 3(v)) attained exactly? → not always

For two fractions it is attained (Theorem 3(iii): theorem3_iii_attain). For three fractions there is an example where it is not:
N = 3 voxels, k = 2, DVH (1, 1, 0) in all three fractions.
- Lower bound of Theorem 3(v): Σ ≤ 1 for every choice of ranks satisfying the condition (0-based, sum of the i ≥ 5).
- True best case (whatever one-to-one correspondence DIR assigns): D2cc ≥ 2. The total 6 is split among 3 voxels,
  so if the second largest voxel is ≤ 1, the total would be at most 3 + 1 + 1 = 5.
- The shifted superposition (1,1,0)+(1,0,1)+(0,1,1) = (2,2,2) attains 2 exactly. -/

def P3 : List (List Nat) := [[1, 1, 0], [1, 0, 1], [0, 1, 1]]

/-- (1, 1, 0) has only 3 rearrangements -/
theorem perm_110 (l : List Nat) (h : l.Perm [1, 1, 0]) : l ∈ P3 := by
  have hl : l.length = 3 := h.length_eq
  have hs : l.sum = 2 := h.sum_nat
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · have hx : x = 1 ∨ x = 0 := by
      have := h.mem_iff.mp (by simp : x ∈ [x, y, z]); simp at this; omega
    have hy : y = 1 ∨ y = 0 := by
      have := h.mem_iff.mp (by simp : y ∈ [x, y, z]); simp at this; omega
    have hz : z = 1 ∨ z = 0 := by
      have := h.mem_iff.mp (by simp : z ∈ [x, y, z]); simp at this; omega
    simp only [List.sum_cons, List.sum_nil] at hs
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | decide | omega
  · simp at hl

def D3 : List (List Nat) := [[1, 1, 0], [1, 1, 0], [1, 1, 0]]

/-- The lower bound of Theorem 3(v) is ≤ 1 for every choice of ranks satisfying the condition -/
theorem exC_lower_bound : ∀ is : List Nat, is.length = 3 → (∀ i ∈ is, i < 3) →
    D3.length * 3 + 2 ≤ is.sum + is.length + 3 →
    (List.zipWith (fun i d => kth i d) is D3).sum ≤ 1 := by
  intro is hl hi hs
  rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, is⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · have key : ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 →
        D3.length * 3 + 2 ≤ [a, b, c].sum + [a, b, c].length + 3 →
        (List.zipWith (fun i d => kth i d) [a, b, c] D3).sum ≤ 1 := by decide
    exact key a (hi a (by simp)) b (hi b (by simp)) c (hi c (by simp)) hs
  · simp at hl

/-- The lower bound 1 is actually obtained with ranks satisfying the condition (a check that Theorem 3(v) applies to this example) -/
theorem exC_lower_value :
    D2cc 2 (totalAll 3 D3) ≥ (List.zipWith (fun i d => kth i d) [1, 2, 2] D3).sum ∧
    (List.zipWith (fun i d => kth i d) [1, 2, 2] D3).sum = 1 :=
  ⟨theorem3_v 2 3 D3 [1, 2, 2] (by decide) rfl (by decide) (by omega) (by decide), by decide⟩

/-- The true best case is 2: whatever one-to-one correspondence DIR assigns (however each fraction is rearranged and superimposed), D2cc ≥ 2 -/
theorem exC_true_min : ∀ ds', PermEach ds' D3 → 2 ≤ D2cc 2 (totalAll 3 ds') := by
  intro ds' h
  rcases ds' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, rest⟩⟩⟩⟩
  · simp [PermEach, D3] at h
  · simp [PermEach, D3] at h
  · simp [PermEach, D3] at h
  · simp only [PermEach, D3, and_true] at h
    have key : ∀ a ∈ P3, ∀ b ∈ P3, ∀ c ∈ P3, 2 ≤ D2cc 2 (totalAll 3 [a, b, c]) := by decide
    exact key a (perm_110 a h.1) b (perm_110 b h.2.1) c (perm_110 c h.2.2)
  · simp [PermEach, D3] at h

/-- Theorem C (already for three fractions, the lower bound of Theorem 3(v) is not always attained exactly):
    in the example above, the lower bound is ≤ 1 for every choice of ranks, yet D2cc is ≥ 2 however the fractions are superimposed. 2 is attained exactly. -/
theorem thmC :
    (∀ is : List Nat, is.length = 3 → (∀ i ∈ is, i < 3) →
      D3.length * 3 + 2 ≤ is.sum + is.length + 3 →
      (List.zipWith (fun i d => kth i d) is D3).sum < D2cc 2 (totalAll 3 [[1, 1, 0], [1, 0, 1], [0, 1, 1]])) ∧
    (∀ ds', PermEach ds' D3 → 2 ≤ D2cc 2 (totalAll 3 ds')) ∧
    PermEach [[1, 1, 0], [1, 0, 1], [0, 1, 1]] D3 ∧
    D2cc 2 (totalAll 3 [[1, 1, 0], [1, 0, 1], [0, 1, 1]]) = 2 := by
  refine ⟨fun is hl hi hs => ?_, exC_true_min,
    by simp only [PermEach, D3]; exact ⟨by decide, by decide, by decide, trivial⟩, by decide⟩
  have h1 := exC_lower_bound is hl hi hs
  have h2 : D2cc 2 (totalAll 3 [[1, 1, 0], [1, 0, 1], [0, 1, 1]]) = 2 := by decide
  omega

/-! ### The gap can be arbitrarily large (the same happens when the doses are multiplied by c) -/

theorem total_map_mul (c : Nat) : ∀ (a b : List Nat),
    total (a.map (c * ·)) (b.map (c * ·)) = (total a b).map (c * ·)
  | [], _ => by simp [total]
  | _ :: _, [] => by simp [total]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, total_cons, Nat.mul_add, total_map_mul c xs ys]

theorem totalAll_map_mul (c N : Nat) : ∀ ds : List (List Nat),
    totalAll N (ds.map (·.map (c * ·))) = (totalAll N ds).map (c * ·)
  | [] => by simp [totalAll, List.map_replicate]
  | d :: ds => by
    simp only [List.map_cons, totalAll]
    rw [totalAll_map_mul c N ds, total_map_mul]

theorem kth_mul (c j : Nat) (d : List Nat) (hj : j < d.length) :
    kth j (d.map (c * ·)) = c * kth j d :=
  lemma4 (c * ·) (fun _ _ h => Nat.mul_le_mul_left c h) j d hj

/-- A rearrangement of (c, c, 0) is a rearrangement of (1, 1, 0) multiplied by c -/
theorem perm_cc0 (c : Nat) (hc : 1 ≤ c) (l : List Nat) (h : l.Perm [c, c, 0]) :
    ∃ l₀ ∈ P3, l = l₀.map (c * ·) := by
  have hl : l.length = 3 := h.length_eq
  have hs : l.sum = 2 * c := by rw [h.sum_nat]; simp; omega
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l⟩⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  · have hx : x = c ∨ x = 0 := by
      have := h.mem_iff.mp (by simp : x ∈ [x, y, z]); simp at this; omega
    have hy : y = c ∨ y = 0 := by
      have := h.mem_iff.mp (by simp : y ∈ [x, y, z]); simp at this; omega
    have hz : z = c ∨ z = 0 := by
      have := h.mem_iff.mp (by simp : z ∈ [x, y, z]); simp at this; omega
    simp only [List.sum_cons, List.sum_nil] at hs
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first
        | omega
        | (refine ⟨[1, 1, 0], by decide, ?_⟩; simp; done)
        | (refine ⟨[1, 0, 1], by decide, ?_⟩; simp; done)
        | (refine ⟨[0, 1, 1], by decide, ?_⟩; simp; done)
  · simp at hl

/-- Theorem C' (the gap is arbitrarily large): when the DVH is (c, c, 0) (c ≥ 1) in all three fractions,
    the lower bound of Theorem 3(v) is ≤ c for every choice of ranks, yet D2cc is ≥ 2c however the fractions are superimposed.
    Hence the gap from the lower bound is at least c (it is not a rounding error). -/
theorem thmC_scale (c : Nat) (hc : 1 ≤ c) :
    (∀ is : List Nat, is.length = 3 → (∀ i ∈ is, i < 3) →
      (D3.map (·.map (c * ·))).length * 3 + 2 ≤ is.sum + is.length + 3 →
      (List.zipWith (fun i d => kth i d) is (D3.map (·.map (c * ·)))).sum ≤ c) ∧
    (∀ ds', PermEach ds' (D3.map (·.map (c * ·))) → 2 * c ≤ D2cc 2 (totalAll 3 ds')) := by
  constructor
  · intro is hl hi hs
    rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨f, is⟩⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · have ha := hi a (by simp)
      have hb := hi b (by simp)
      have he := hi e (by simp)
      have h1 := exC_lower_bound [a, b, e] rfl hi (by simpa [D3] using hs)
      have e1 : (List.zipWith (fun i d => kth i d) [a, b, e] D3).sum =
          kth a [1, 1, 0] + (kth b [1, 1, 0] + (kth e [1, 1, 0] + 0)) := rfl
      have e2 : (List.zipWith (fun i d => kth i d) [a, b, e] (D3.map (·.map (c * ·)))).sum =
          kth a ([1, 1, 0].map (c * ·)) + (kth b ([1, 1, 0].map (c * ·)) +
            (kth e ([1, 1, 0].map (c * ·)) + 0)) := rfl
      rw [e1] at h1
      rw [e2, kth_mul c a _ (by simp; omega), kth_mul c b _ (by simp; omega),
        kth_mul c e _ (by simp; omega)]
      have h2 := Nat.mul_le_mul_left c h1
      simp only [Nat.mul_add, Nat.mul_zero, Nat.mul_one] at h2
      omega
    · simp at hl
  · intro ds' h
    rcases ds' with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩
    · simp [PermEach, D3] at h
    · simp [PermEach, D3] at h
    · simp [PermEach, D3] at h
    · simp only [PermEach, D3, List.map_cons, List.map_nil, Nat.mul_one, Nat.mul_zero,
        and_true] at h
      obtain ⟨a₀, ha₀, rfl⟩ := perm_cc0 c hc a h.1
      obtain ⟨b₀, hb₀, rfl⟩ := perm_cc0 c hc b h.2.1
      obtain ⟨e₀, he₀, rfl⟩ := perm_cc0 c hc e h.2.2
      have key : ∀ a ∈ P3, ∀ b ∈ P3, ∀ c ∈ P3, 2 ≤ D2cc 2 (totalAll 3 [a, b, c]) := by decide
      have hk := key a₀ ha₀ b₀ hb₀ e₀ he₀
      have hlen : (totalAll 3 [a₀, b₀, e₀]).length = 3 := by
        apply length_totalAll
        intro d hd
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [P3] at * <;> rcases ‹_ ∨ _› with rfl | rfl | rfl <;> rfl
      have e1 : [a₀.map (c * ·), b₀.map (c * ·), e₀.map (c * ·)] =
          [a₀, b₀, e₀].map (·.map (c * ·)) := rfl
      rw [e1, totalAll_map_mul, D2cc_eq_kth, kth_mul c _ _ (by rw [hlen]; omega)]
      rw [D2cc_eq_kth] at hk
      rw [Nat.mul_comm 2 c]
      exact Nat.mul_le_mul_left c hk
    · simp [PermEach, D3] at h

end D2cc

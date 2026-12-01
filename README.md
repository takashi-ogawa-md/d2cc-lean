# d2cc-lean

**Is summing per-fraction D2cc conservative? Machine-checked proofs in Lean 4.**

DOI: [10.5281/zenodo.24688210](https://doi.org/10.5281/zenodo.24688210)

In image-guided brachytherapy for cervical cancer, the cumulative organ-at-risk dose is usually
estimated by adding the D2cc of each fraction (after EQD2 conversion), assuming that the hottest
2 cm³ lies at the same location in every fraction (GEC-ESTRO recommendations II).
This repository contains Lean 4 proofs of the following statements, in a voxel model
(the organ is split into N equal voxels; D2cc is the k-th largest voxel dose, where k voxels = 2 cm³).

Direction convention used throughout: **conservative** means
*sum of the per-fraction values ≥ the true cumulative value*, i.e. the organ dose is over-estimated.
"Under-estimate" means the sum is smaller than the true value.

| Result | Lean name(s) | Statement (informal) |
|---|---|---|
| Theorem 1 | `theorem1`, `theorem1_example1`, `theorem1_sameHot`, `theorem1_sameHot_under`, `sum_not_always_conservative`, `theorem1_general`, `theorem1_general_values` | The sum of per-fraction D2cc can be lower than the D2cc of the summed dose. The witness satisfies `SameHot` (the hottest 2 cm³ is the same set of voxels in both fractions), and "the sum is always ≥ the truth" is refuted. `theorem1_general`: for every k ≥ 2 and N ≥ k (however small 2 cm³ is compared with the organ) there are two fractions satisfying `SameHot` whose D2cc sum is below the true D2cc. `theorem1_general_values` states the values: each per-fraction D2cc is 1 (sum 2) and the true D2cc is 3. |
| Theorem 2 | `theorem2`, `theorem2_two` | For any list of fractions, k × D2cc(T) ≤ `topSum k` T ≤ Σₜ `topSum k` dₜ, stated with `topSum k` (sum of the top k entries, no division). It reads as k × M2cc only when k ≥ 1, every list has at least k entries and k voxels = 2 cm³; then the M2cc sum is an upper bound of the true M2cc and of the true D2cc. For k = 0 it says nothing about D2cc (see the conventions below). |
| EQD2 (Note 2.1) | `lemma4`, `note2_1`, `theorem2_EQD2` | `theorem2_EQD2` is a two-fraction statement: k × D2cc of `total (d₁.map g) (d₂.map g)` ≤ `topSum k (d₁.map g)` + `topSum k (d₂.map g)`, i.e. (for k ≥ 1) a bound on the D2cc of the EQD2 sum of two fractions. For n fractions, convert every fraction voxel-wise first (`ds.map (·.map g)`) and then apply `theorem2`. `note2_1` is one concrete example in which the reverse order (M2cc of the physical dose, then EQD2) falls below the true value, so the bound is not guaranteed in that order; it does not mean that the reverse order fails in every case. |
| Theorem 3, two fractions | `theorem3_i`, `theorem3_iii_lower`, `theorem3_ii`, `theorem3_iii_attain`, `cor3_1`, `cor3_2` | Bounds from the two per-fraction DVHs only (0-based ranks `kth`). `theorem3_i`: D2cc(a+b) ≤ a_[i] + b_[j] for every i + j + 1 = k; U is the smallest such candidate. `theorem3_iii_lower` (both lists of length N, 1 ≤ k): D2cc(a+b) ≥ a_[i] + b_[j] for every i, j < N with i + j + 2 = k + N; L is the largest such candidate. For k > N there is no such pair, so there is no lower candidate. Attainment: `theorem3_ii` (U) and `theorem3_iii_attain` (L) assume that the first fraction is sorted in descending order (voxels renumbered), both lists have length N and 1 ≤ k ≤ N, and give a rearrangement of the second fraction for which D2cc is exactly U, resp. L. `cor3_1` (per candidate): the clinical sum D2cc(a) + D2cc(b) (= a_[k−1] + b_[k−1] in 0-based ranks) is ≤ every upper candidate and ≥ every lower candidate; hence L ≤ clinical sum ≤ U when both lists have length N and 1 ≤ k ≤ N (for k > N there is no lower candidate). `cor3_2` (1 ≤ k ≤ both lengths): U equals the clinical sum iff p + q ≥ k + 1, where p (resp. q) is the number of entries among the top k of a (resp. b) that are equal to its D2cc. |
| Theorem 3, n fractions | `theorem3_iv`, `theorem3_v`, `example3`, `thmC`, `thmC_scale` | `theorem3_iv` (upper bound): D2cc(T) ≤ Σₜ dₜ,[iₜ] for any 0-based ranks with one rank per fraction and Σ iₜ + 1 = k. `theorem3_v` (lower bound, in `BeyondAssumptionA.lean`): Σₜ dₜ,[iₜ] ≤ D2cc(T) when there is one rank per fraction (`is.length` = n), every fraction has length N, every iₜ < N, 1 ≤ k and n·N + k ≤ Σ iₜ + n + N. Both bounds hold for every n; what is lost for three or more fractions is attainment in general (`example3` for the upper bound; `thmC`, `thmC_scale` for the lower bound). |
| Clinical corollaries | `clinical_two`, `clinical_two_gap`, `clinical_n` | Statements about discrete ranks. `clinical_two` (1 ≤ m): D2cc at rank 2m of a + b ≤ D at rank m of a + D at rank m of b, i.e. D2cc ≤ D1cc(1st) + D1cc(2nd) when 1 cm³ is exactly m voxels; a physical reading needs at least 2m voxels in each fraction. `clinical_two_gap`: the left side uses natural-number subtraction, so it is the positive part of the shortfall, max(0, true − sum) ≤ (D1cc − D2cc)(1st) + (D1cc − D2cc)(2nd). `clinical_n` (1 ≤ k): for a non-empty list of n fractions and a list `vs` of voxel counts, one per fraction, each vₜ ≥ 1, with `vs.sum ≤ k + n − 1`: true D2cc ≤ Σₜ D at rank vₜ of dₜ. Choosing volumes that add up to 2 cm³ (Σ vₜ = k) is one sufficient choice, not the full range of the theorem. |
| Theorem 4 | `theorem4`, `theorem4_two` | If one common ordering of the voxels (a renumbering) puts every fraction in descending order, i.e. the dose ranking of voxels is the same in every fraction, the sum is exact. The Lean hypothesis is stated after that renumbering: every list is sorted in descending order and all have the same length. Sorting each fraction independently is not allowed. |
| Theorem 5 | `theorem5` | Under `SameHot` (the same set of k voxels is a hottest-2-cm³ set in every fraction) and 1 ≤ k, the D2cc sum never exceeds the truth; equality holds iff one voxel of the set has, in every fraction, exactly that fraction's D2cc. An empty list of fractions is allowed (degenerate case, both sides 0). |
| Theorem 6 | `theorem6`, `theorem6_compressed` | Tissue pieces with reference volumes v₀ (whole numbers of small units) and per-fraction volumes vₜ. If no piece in any fraction is below its reference volume (all pieces, not only the hot ones), then `topSum K` of the true cumulative dose counted with the reference volumes v₀ ≤ Σₜ `topSum K` computed with each fraction's own volumes. This is a statement about K × M2cc only when K > 0, K units equal 2 cm³ and the expanded dose lists (reference volumes and every fraction) have at least K units. `theorem6_compressed`: compression can break it. |
| Voxel refinement | `kth_refine` | `kth (r*k - 1)` of the list in which every voxel is split into r equal parts equals `kth (k - 1)` of the original list (r ≥ 1, 1 ≤ k ≤ number of voxels). This is rank preservation for a volume that is already a whole number of voxels; fractional volumes and TPS interpolation are not covered. |
| Theorem 7 | `theorem7a`, `theorem7b` | `theorem7a` (any number of fractions, every fraction of length N, 1 ≤ k ≤ N, any w): some rearrangement of the voxels within each fraction gives D_k(T) ≥ w iff there is an assignment of each fraction's top k values to k slots (`IsAssign`) in which every slot sum is ≥ w. It does not assume n ≥ 3 and gives no algorithm. `theorem7b`: three fractions W, X, Y with `X.length = W.length`, `Y.length = W.length`, `1 ≤ W.length`, k = N = `W.length` and `W.sum + X.sum + Y.sum = W.length * B` (W fixed, the voxels of X and Y rearranged): some rearrangement gives D_N(T) ≥ B iff some rearrangement makes every voxel total exactly B (numerical 3-dimensional matching). Without the total-sum hypothesis the two sides are not equivalent. Strong NP-hardness of the general decision problem follows from the strong NP-completeness of numerical 3-dimensional matching (Garey & Johnson, SP16); this is cited and not formalized. |
| Without assumption A | `corA1_*`, `corA2_*`, `thmA2_total`, `thmA3_*` | Three specific relaxations only: a wrong but one-to-one voxel correspondence (a permutation), a per-voxel dose error ε (dose, not distance), and volume change of matched tissue pieces. Not general deformable registration or resampling. `corA1_sharp` / `corA1_gap_sharp` (first fraction sorted, both of length N, 1 ≤ k ≤ N): U and L are attained, so the bound U − L on the error caused by a wrong correspondence cannot be improved from DVHs alone when all rearrangements are allowed. `thmA2_total`: if `CloseAll ε ds ds'`, the D2cc of the total changes by at most nε (`topSum` by k·n·ε). |
| B1, B2, C | `thmB1*`, `thmB2*`, `thmC*` | Volume change (B1: D2cc bound when ranks with Σ iₜ + c + 1 ≤ K can be chosen, c = total crushed volume), volume-estimation error (B2, see the notes below), and the lower bound for three or more fractions (C). |

The table is a guide; the Lean statements are the authoritative versions.

## Conventions for out-of-range inputs

The definitions are total functions on lists of natural numbers, so out-of-range inputs get default
values. The theorems are true for these values, but a physical reading needs a common voxel
correspondence, every fraction of length N, and 1 ≤ k ≤ N.

- `D2cc k d = (sortDesc d).getD (k - 1) 0`. For k = 0 this is the maximum dose (because 0 − 1 = 0
  in `Nat`), and 0 for an empty list. For k > `d.length` it is 0.
- `kth j d` is 0-based (`kth 0` is the hottest value); `D2cc k = kth (k - 1)`.
- `topSum k d` is the sum of `take k` of the sorted list (k × M2cc, no division). For k = 0 it is 0;
  for k > `d.length` it is the sum of all entries, which is then not "k × mean dose of 2 cm³".
- `total d₁ d₂ = List.zipWith (· + ·) d₁ d₂` truncates to the shorter list.
- `totalAll N [] = List.replicate N 0`; for a non-empty list of fractions, the length of `totalAll N ds`
  is the minimum of N and the lengths of all fractions.
- `theorem2`, `theorem3_i`, `theorem3_iv` and `thmA2_total` do not require equal lengths or 1 ≤ k ≤ N;
  read them with the conventions above. In particular, for k = 0, `k * D2cc k … ≤ topSum k …`
  in `theorem2` is 0 ≤ 0 and gives no upper bound on D2cc.
- `CloseAll ε ds ds'` requires the same number of fractions in `ds` and `ds'`, makes the lengths of
  each compared pair (dₜ, d′ₜ) equal and bounds the voxel-wise difference; it does not make all
  fractions of length N.
- Rank and volume lists: `kth` and the index lists `is` are 0-based; `D2cc k` uses a rank k counted
  from 1. In `clinical_n`, `vs` are positive voxel counts (each ≥ 1) used as ranks. In `theorem6`,
  B1 and B2, `vs`, `vs'` and `v₀` are volume data of tissue pieces (natural numbers, 0 allowed),
  not ranks.
- `PermEach ds' ds` and `AllPairs (fun a b => a.Perm b) ds' ds` express the same relation (each
  fraction of `ds'` is a rearrangement of the corresponding fraction of `ds`, and the lists have the
  same number of fractions); both are kept because different theorems were written with them.

## Build

Requires [elan](https://github.com/leanprover/elan). No Mathlib; the Lean core library only.

```
lake build
```

Lean version: 4.36.0 (`lean-toolchain`). The build finishes without errors or warnings.
The library (definitions and theorems) is in the namespace `D2cc` (use `open D2cc`); the
non-vacuity witnesses are in `D2cc.Witnesses`. `import D2cc` imports everything.

`D2cc/Axioms.lean` runs `#print axioms` exactly once on every theorem of the two main files
(220 theorems: 134 in `Theorems1to7.lean` and 86 in `BeyondAssumptionA.lean`, helper lemmas included).
Each uses at most `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no `native_decide`,
no extra axioms). The same file also walks through the Lean environment and makes the build fail
if any theorem of the two files uses another axiom, or if the number of theorems is not 220.

Scope of the automatic audit: it covers the theorems declared in the two main modules
(`D2cc.Theorems1to7` and `D2cc.BeyondAssumptionA`), excluding internal names and the equation
lemmas that Lean generates for definitions (`best.eq_1`, `best.eq_def`, ...). The witness files are
not part of the automatic check; they print their own `#print axioms` output during the build
(68 lines, each with at most the same three axioms).

Files:

- `D2cc/Theorems1to7.lean` — definitions, Lemmas 1–4, Theorems 1–7.
- `D2cc/BeyondAssumptionA.lean` — imports `Theorems1to7.lean` and adds the results without
  assumption A (exact voxel correspondence), and B1, B2, C.
- `D2cc/Axioms.lean` — the axiom audit described above.
- `D2cc/Witnesses*.lean` — non-vacuity checks (68 in total: 31 in `WitnessesTheorems1to7.lean`,
  37 in `WitnessesBeyondAssumptionA.lean`): every custom hypothesis (`SameHot`, `IsAssign`, `PermEach`,
  `Close`, `CloseAll`, `MarginOK`, ...) is satisfied by a concrete example with nonzero parameters
  (ε, δ, k and compressed volumes ≥ 1), and the main theorems are applied to concrete data with all
  hypotheses discharged. These include the equality case of Theorem 5 and a genuine
  N = 3 instance of numerical 3-dimensional matching for `theorem7b`. They are checks on concrete
  examples only; they do not show that the hypotheses are satisfiable over the whole input domain.
- `D2cc.lean` — root module that imports all of the above.

Doses are natural numbers (for example, in cGy);
M2cc is written as the sum of the top k voxel doses (k × mean) to avoid division.

## Scope and limitations of the definitions

- `D2cc k d` is the k-th largest entry (ties counted with multiplicity) of a list of voxel doses,
  where all voxels have the same volume and k voxels = 2 cm³. It is not the number a treatment
  planning system reports: a TPS reads D2cc from an interpolated cumulative DVH, and its value
  can differ from the voxel definition because of grid, contour-edge and binning effects.
- Doses are natural numbers in an arbitrary unit (e.g. cGy); real-valued doses are not formalized.
  The general theorems state M2cc as `topSum k d` (k × M2cc, no division); only the numeric EQD2
  example `note2_1` uses exact natural-number division. Out-of-range inputs follow the conventions
  above, so read each theorem together with its hypotheses.
- "True cumulative dose" means the voxel-wise sum under a one-to-one correspondence of equal-volume
  voxels (assumption A). `BeyondAssumptionA.lean` relaxes this only in three specific ways:
  a wrong but one-to-one correspondence (a permutation), a per-voxel dose error ε (a bound on dose,
  not on registration distance in mm), and piecewise-constant tissue pieces whose volumes change.
- `SameHot` is one formalization of "the hottest 2 cm³ is at the same location in every fraction":
  the same set of k voxels is a hottest-2-cm³ set in each fraction (inside it every dose ≥ that
  fraction's D2cc, outside ≤); the order inside it is free, ties at the boundary are allowed, and
  uniqueness or connectedness of the set is not required.
  Theorem 5 says the D2cc sum never exceeds the truth under this reading (equality is possible).
  `theorem1_sameHot` and `theorem1_general` check that the Theorem 1 witnesses satisfy `SameHot`.
- Theorem 3: the two-fraction bounds U and L are attained (`theorem3_ii`, `theorem3_iii_attain`) under
  the hypotheses in the table. D1cc + D1cc (`clinical_two`) is an upper bound but is not attained in
  general (e.g. [5, 1] twice, k = 2: bound 10, worst case 6). For three or more fractions the bounds
  `theorem3_iv` and `theorem3_v` still hold, but attainment is lost in general; see `example3` and `thmC`.
- U and L are the mathematical worst and best cases when the voxels of one fraction may be
  rearranged arbitrarily against the other; they are not values to be expected clinically.
- Theorem 6 counts the true cumulative dose with the reference volumes v₀. B1's crushing correction
  applies only when ranks with `is.sum + c + 1 ≤ K` can be chosen.
- EQD2: only `lemma4` (monotone maps commute with order statistics), `note2_1` and `theorem2_EQD2`
  are formalized. In `note2_1` and `theorem2_EQD2`, `g d = d (d + 3)` is 5 × EQD2 of a single
  fraction of d Gy for α/β = 3, with d a whole number of Gy (multiplying by 5 avoids fractions).
  Applying the other theorems to EQD2 means applying them to voxel-wise EQD2 doses.
- `thmB2_margin` is not a bound computed from the estimated volumes alone. Its right-hand sides use
  the true per-fraction volumes `vs` (`topSum K (expand d' v)` summed over `ds'` and `vs`, plus K·n·ε,
  and `kthSum is ds' vs + n·ε`); the volumes `vs'` estimated by registration appear only in the hypothesis
  `MarginOK δ v₀ vs vs'`. Other hypotheses: every true fraction and every list in `vs` has length
  `v₀.length`, `vs` has one list per fraction, `CloseAll ε ds ds'`, `is.length = n` and `is.sum + 1 = K`. The D2cc part has the ε form of `thmB1_close`, not that of `thmB1`.
  `MarginOK` requires, for every fraction and every piece i < `v₀.length`, v₀ᵢ + δ ≤ v′ᵢ and
  v′ᵢ ≤ vᵢ + δ; the second condition is one-sided (under-estimation of the true volume is allowed),
  and the lengths of the inner lists of `vs'` are not checked. δ does not appear in the conclusion.
- `thmB2_consistent`: the right-hand side is computed from the estimated volumes v′ only (per-fraction
  `topSum` with v′ plus the crushed volume of v′ times M plus K·n·ε); the crushed volume is measured
  against the reference volumes v₀ (Σₜ crushed v₀ v′ₜ). It restates only the `topSum` side of
  Theorem A3(b). It holds for every v′ with the right lengths (one list per fraction, each of length
  `v₀.length`), provided every true dose list also has length `v₀.length`, `CloseAll ε ds ds'` and
  every true voxel dose is ≤ M. The numerical value of the bound depends on v′; with a poor v′ it can
  become loose.
- Theorem 7: only the two equivalences are formalized. NP-completeness of numerical 3-dimensional
  matching is cited, and complexity theory is not formalized.
- The proofs say nothing about how often or how much under-estimation happens in patients.
  The simulation below is a model, not patient data.

## Simulation (`simulation/`)

A simple model (no patient data): Ir-192 point sources (TG-43, radial dose function from the
CLRP TG-43 database v2, Nucletron microSelectron-v2 HDR; Safigholi H, et al. Med Phys 2023),
a tandem-and-ovoid arrangement, and a rectal wall tube moved randomly in each of 4 fractions. The near-source distance is
clipped at 0.2 cm (r_eff = max(r, 0.2 cm) in both the inverse-square term and g_P).

### Radial dose function data (not included)

The radial dose function values are third-party data. We could not confirm the terms for
redistributing them, so they are not included in this repository. Create the file yourself before
running the scripts:

1. Open the page of the Nucletron microSelectron-v2 HDR source in the CLRP TG-43 database v2
   (Carleton Laboratory for Radiotherapy Physics, Carleton University):
   https://physics.carleton.ca/clrp/egs_brachy/seed_database/Ir192_HDR/microSelectron_v2
2. From its radial dose function table, take r (cm), g_L(r) and g_P(r) for every tabulated radius
   from r = 0.2 cm to r = 20 cm.
3. Save them as `simulation/gr_microSelectron_v2.csv`: a header line `r_cm,gL,gP`, then one line per
   radius in increasing order of r, as plain decimal numbers. The scripts use only the `gP` column;
   between radii they interpolate linearly, and outside 0.2–20 cm they use the end values.

`simulation/gr_microSelectron_v2.csv` is listed in `.gitignore`. Please cite the original source
(Safigholi et al., below) when using these data.

### Running

```
pip install -r simulation/requirements.txt
mkdir -p out/base && cp simulation/gr_microSelectron_v2.csv out/base/
python3 simulation/simulate.py out/base      # about 20 s, seed fixed
python3 simulation/plot.py out/base
```

The scripts read `gr_microSelectron_v2.csv` from the output folder given as the first argument
(here `out/base`), so copy it there first.
`simulate_fine.py` / `plot_fold.py` (displacement 0–±20 mm) and `simulate_ext.py` (larger displacements)
are run the same way. Requires Python 3, NumPy and Matplotlib (tested with Python 3.14, NumPy 2.5.5,
Matplotlib 3.11.2).

Each `simulate*.py` script writes `results_summary.json` (settings and summary per displacement level)
and `results_per_run.csv` (true D2cc(T) and sum of D2cc for each run, as EQD2 and as physical dose; columns ending in `_EQD2` and `_Gy`, in Gy EQD2 and Gy) into the
folder given. The CSV contains only the runs with displacement; the no-displacement case is in the JSON only.
In the JSON, `under_max_pct` is the shortfall in % of the run with the largest shortfall in dose
(Gy for `phys`, Gy EQD2 for `eqd2`; likewise for `under_max_Gy`), and
`under_pct_max` is the largest shortfall in % over all runs (the two can come from different runs).
The displacement level a (± mm; the x-axis of `fig_displacement_and_underestimate.png`, whose "Highest" label marks
the maximum over the levels tested) is a sampling range, not a measured displacement: in each fraction the
left-right and superior-inferior shifts are drawn uniformly from ±a mm, the anterior-posterior shift from
±a/2 mm, and the rotation from a level-specific range (±3a degrees in `simulate_fine.py`). The three scripts use the same file names, so give each its own folder (for example
`out/base`, `out/fine`, `out/ext`). `plot.py` reads the output of `simulate.py` and writes
`fig_sum_minus_true.png`; `plot_fold.py` reads the output of `simulate_fine.py` and writes
`fig_displacement_and_underestimate.png`.

## References

- Pötter R, et al. Recommendations from gynaecological (GYN) GEC ESTRO working group (II): concepts
  and terms in 3D image-based treatment planning in cervix cancer brachytherapy. Radiother Oncol
  2006;78:67–77.
- Garey MR, Johnson DS. Computers and Intractability: A Guide to the Theory of NP-Completeness.
  Freeman; 1979 (problem SP16, numerical 3-dimensional matching).
- Safigholi H, et al. Update of the CLRP Monte Carlo TG-43 parameter database for high-energy
  brachytherapy sources. Med Phys 2023.

## Acknowledgement

Proofs and documentation were developed with the assistance of an AI model (Claude); every proof is machine-checked by Lean.

## Citation

Ogawa T. d2cc-lean: Machine-checked proofs on summing per-fraction D2cc in brachytherapy
(version 1.0.0). Zenodo; 2026. https://doi.org/10.5281/zenodo.24688210

See also `CITATION.cff`.

## License

MIT; see `LICENSE`. The radial dose function data are not part of this repository and are not covered
by this license (see Simulation).

import Lean
import D2cc.Theorems1to7
import D2cc.BeyondAssumptionA

/-!
# Axiom audit

Every theorem of `D2cc/Theorems1to7.lean` (134) and `D2cc/BeyondAssumptionA.lean` (86) is listed
exactly once below (220 theorems in total). Each may depend only on `propext`, `Classical.choice`
and `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`, no extra axioms).

The check at the end of this file goes through the environment instead of this list: it collects
every theorem declared in the two modules (skipping equation lemmas that Lean generates for
definitions) and makes the build fail if any of them uses another axiom.
-/

open D2cc

/-! ## D2cc/Theorems1to7.lean -/
#print axioms best_nil
#print axioms best_le_cons
#print axioms best_succ_le
#print axioms best_perm
#print axioms best_sorted
#print axioms perm_insertDesc
#print axioms perm_sortDesc
#print axioms sorted_insertDesc
#print axioms sorted_sortDesc
#print axioms topSum_eq_best
#print axioms best_total
#print axioms best_replicate_zero
#print axioms theorem2_right
#print axioms getD_le_of_forall
#print axioms kth_le_take_sum
#print axioms theorem2_left
#print axioms theorem2
#print axioms theorem2_two
#print axioms theorem1
#print axioms theorem1_example1
#print axioms D2cc_eq_kth
#print axioms countP_sortDesc
#print axioms length_sortDesc
#print axioms sorted_getD_le
#print axioms sorted_le_getD
#print axioms sorted_countP_gt
#print axioms sorted_countP_ge
#print axioms lemma2a
#print axioms lemma2b
#print axioms lemma1a
#print axioms lemma1b
#print axioms kth_perm
#print axioms sorted_getD_antitone
#print axioms kth_antitone
#print axioms selSum_le_best
#print axioms lemma3
#print axioms lemma4
#print axioms total_cons
#print axioms length_total
#print axioms length_totalAll
#print axioms mem_total
#print axioms getD_total
#print axioms take_sum_total
#print axioms sortDesc_of_sorted
#print axioms sorted_total
#print axioms sorted_replicate_zero
#print axioms sorted_totalAll
#print axioms theorem4_two
#print axioms theorem4
#print axioms countP_total_gt
#print axioms countP_total_ge
#print axioms theorem3_i
#print axioms theorem3_iii_lower
#print axioms countP_totalAll_bound
#print axioms theorem3_iv
#print axioms example3
#print axioms exists_argmin
#print axioms exists_argmax
#print axioms countP_ge_of_prefix
#print axioms countP_gt_of_suffix
#print axioms kth_of_sorted
#print axioms theorem3_ii
#print axioms theorem3_iii_attain
#print axioms cor3_1
#print axioms take_ge_kth
#print axioms drop_le_kth
#print axioms countP_le_split
#print axioms p_eq
#print axioms kth_eq_iff
#print axioms cor3_2
#print axioms g_mono
#print axioms note2_1
#print axioms theorem2_EQD2
#print axioms dmax_subadditive
#print axioms sum_total
#print axioms safe_iff
#print axioms exact_iff
#print axioms countP_eq_range
#print axioms countP_lt_of_witness
#print axioms getD_totalAll
#print axioms sum_le_sum_of_le
#print axioms eq_of_sum_eq
#print axioms theorem5
#print axioms clinical_two
#print axioms clinical_two_gap
#print axioms clinical_n
#print axioms best_le_append_left
#print axioms expand_perm
#print axioms topSum_expand_mono
#print axioms expand_total
#print axioms expand_replicate_zero
#print axioms expand_totalAll
#print axioms theorem6
#print axioms theorem6_compressed
#print axioms countP_expand_uniform
#print axioms kth_refine
#print axioms perm_sum
#print axioms getD_mem
#print axioms getD_append_left
#print axioms getD_map
#print axioms map_getD_range
#print axioms kth_last_ge_iff
#print axioms length_mul_le_sum
#print axioms all_eq_of_ge
#print axioms theorem7b
#print axioms length_top
#print axioms theorem7a_realize
#print axioms sorted_erase_getD
#print axioms kth_erase
#print axioms kth_mem
#print axioms pair_exists
#print axioms kth_sublist_le
#print axioms kth_top
#print axioms theorem7a_assign
#print axioms theorem7a
#print axioms theorem1_sameHot
#print axioms theorem1_sameHot_under
#print axioms sum_not_always_conservative
#print axioms zipWith_add_replicate
#print axioms thm1Dose1_eq
#print axioms thm1Dose2_eq
#print axioms total_thm1Dose
#print axioms getD_replicate_zero
#print axioms getD_shape_tail
#print axioms getD_shape
#print axioms D2cc_thm1Dose1
#print axioms D2cc_thm1Dose2
#print axioms D2cc_thm1Total
#print axioms countP_range_lt
#print axioms total_replicate_zero
#print axioms length_thm1Dose1
#print axioms length_thm1Dose2
#print axioms theorem1_general_values
#print axioms theorem1_general

/-! ## D2cc/BeyondAssumptionA.lean -/
#print axioms corA1_two
#print axioms corA1_gap
#print axioms corA1_sharp
#print axioms corA1_gap_sharp
#print axioms PermEach_length
#print axioms PermEach_lengths
#print axioms zipWith_kth_perm
#print axioms countP_totalAll_ge
#print axioms sum_countP_kth_ge
#print axioms theorem3_v
#print axioms corA1_n
#print axioms topSum_perm
#print axioms sum_topSum_perm
#print axioms corA1_M2cc
#print axioms close_iff
#print axioms close_refl
#print axioms close_symm
#print axioms close_length
#print axioms countP_shift
#print axioms kth_close
#print axioms D2cc_close
#print axioms best_close
#print axioms topSum_close
#print axioms close_total
#print axioms closeAll_length
#print axioms closeAll_symm
#print axioms close_totalAll
#print axioms thmA2_total
#print axioms sum_map_close
#print axioms sum_D2cc_close
#print axioms corA2_thm1_gap
#print axioms corA2_thm1_robust
#print axioms corA2_thm2
#print axioms corA2_thm5
#print axioms corA2_thm3
#print axioms close_shift
#print axioms kth_shift
#print axioms exA2_tight
#print axioms close_replicate
#print axioms close_append
#print axioms close_expand
#print axioms sum_zip_close
#print axioms thmA3_grow
#print axioms best_mono_k
#print axioms best_append
#print axioms best_le_length_mul
#print axioms length_expand_le
#print axioms mem_expand
#print axioms getD_zipWith
#print axioms zipWith_sub_min
#print axioms topSum_compress
#print axioms sum_compress_close
#print axioms thmA3_general
#print axioms exA3_break
#print axioms exA3_tight
#print axioms countP_expand_crushed
#print axioms countP_base_bound
#print axioms thmB1
#print axioms crushed_eq_zero
#print axioms sum_crushed_eq_zero
#print axioms thmB1_grow
#print axioms kthSum_close
#print axioms thmB1_close
#print axioms exB1_better
#print axioms exB1_crushed
#print axioms crushed_triangle
#print axioms sum_crushed_triangle
#print axioms crushed_le_delta
#print axioms thmB2_consistent
#print axioms thmB2_mixed
#print axioms thmB2_grow
#print axioms marginOK_grow
#print axioms marginOK_example
#print axioms thmB2_margin
#print axioms thmB2_D2cc
#print axioms exB2_tight
#print axioms perm_110
#print axioms exC_lower_bound
#print axioms exC_lower_value
#print axioms exC_true_min
#print axioms thmC
#print axioms total_map_mul
#print axioms totalAll_map_mul
#print axioms kth_mul
#print axioms perm_cc0
#print axioms thmC_scale

/-! ## Machine check over the whole environment -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mods : List Name := [`D2cc.Theorems1to7, `D2cc.BeyondAssumptionA]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (name, info) in env.constants.map₁.toList do
    if name.isInternal then continue
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    if !(mods.contains mod) then continue
    -- equation lemmas generated for definitions (`best.eq_1`, `best.eq_def`, ...) are skipped
    let isEqn : Bool := match name with
      | .str p s => s.startsWith "eq_" && (env.find? p).any (fun c => c matches .defnInfo _)
      | _ => false
    if isEqn then continue
    match info with
    | .thmInfo _ =>
      n := n + 1
      let axs ← liftCoreM (collectAxioms name)
      if axs.any (fun ax => !(allowed.contains ax)) then bad := bad.push (name, axs)
    | _ => pure ()
  if !bad.isEmpty then
    throwError m!"theorems with other axioms: {bad}"
  if n != 220 then
    throwError m!"expected 220 theorems, found {n}"
  logInfo m!"{n} theorems checked: each uses at most propext, Classical.choice, Quot.sound"

/-
  BridgeCore/Report.lean
  Single verification and axiom-audit entrypoint (CC-13).
  Imports all 10 BridgeCore modules and prints axioms for every main theorem across T1-T4, Frontier & UniversalBounds.
-/
import BridgeCore.Budget
import BridgeCore.Evidence
import BridgeCore.Obligation
import BridgeCore.EscrowMenu
import BridgeCore.T1EvidenceBounds
import BridgeCore.T2CapitalBounds
import BridgeCore.T3CoordinationBounds
import BridgeCore.T4MatchingConstruction
import BridgeCore.Frontier
import BridgeCore.UniversalBounds

namespace BridgeCore.Report

-- Verify all 37 major theorems/witnesses typecheck and audit their axioms (standard Lean axioms only)
#print axioms BridgeCore.QuantityObligation.safeForSupport_iff
#print axioms BridgeCore.ExclusiveObligation.single_holder_exclusive
#print axioms BridgeCore.bothRedemptionOrdersSafe_iff
#print axioms BridgeCore.T1.exact_safe_release_iff
#print axioms BridgeCore.T1.release_above_bound_has_overrefund_witness
#print axioms BridgeCore.T1.discrete_rounding_gap_strict
#print axioms BridgeCore.T1.no_safe_and_live_local_rule
#print axioms BridgeCore.T1.t1_1_local_timeout_insufficient
#print axioms BridgeCore.T1.t1_2_cross_channel_unordered_insufficient
#print axioms BridgeCore.T1.t1_3_cert_expiry_not_obligation_finality
#print axioms BridgeCore.T1.t1_4_governance_rejection_not_irreversible
#print axioms BridgeCore.T1.t1_5_cutoff_bit_necessary_and_sufficient
#print axioms BridgeCore.T2.silentMiddlePool_accountingSynced
#print axioms BridgeCore.T2.capital_lower_bound_ge_m
#print axioms BridgeCore.T2.kProt_lt_m_violates_solvency
#print axioms BridgeCore.T2.no_early_lp_reclaim_before_replacement
#print axioms BridgeCore.T2.safe_lp_reclaim_after_replacement
#print axioms BridgeCore.T2.non_burn_obstruction_without_replacement
#print axioms BridgeCore.T2.revisited_domain_alias_obstruction
#print axioms BridgeCore.T3.source_oneshot_guard_necessary
#print axioms BridgeCore.T3.shared_oneshot_guard_sound
#print axioms BridgeCore.T3.shared_late_reachable
#print axioms BridgeCore.T3.shared_std_reachable
#print axioms BridgeCore.T3.downstream_forward_extinguishment_necessary
#print axioms BridgeCore.T4.t4_all_suffix_safety
#print axioms BridgeCore.T4.silent_middle_early_exec
#print axioms BridgeCore.T4.post_lp_withdrawal_late_refund_exec
#print axioms BridgeCore.T4.standard_first_exec
#print axioms BridgeCore.T4.standard_first_blocks_late
#print axioms BridgeCore.T4.normal_success_menu_exec
#print axioms BridgeCore.Frontier.frontier_separation
#print axioms BridgeCore.Universal.universal_evidence_indistinguishability_impossibility
#print axioms BridgeCore.Universal.universal_capital_lower_bound
#print axioms BridgeCore.Universal.universal_no_early_reclaim_at_tight_capital
#print axioms BridgeCore.Universal.universal_dual_entry_mutex_necessary
#print axioms BridgeCore.Universal.proofContract_rejects_unanchored_or_reversible
#print axioms BridgeCore.Universal.eosBridge_attains_universal_lower_bound

end BridgeCore.Report

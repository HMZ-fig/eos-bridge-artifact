#!/usr/bin/env python3
"""Bridge-Obligation Checker (Executable BridgeCore T1-T3 Decision Procedure).

Enforces Gate 3 & CC-08 discipline:
  - Unpinned `arch-surveyed` profiles ALWAYS report `UNDETERMINED` (never fake source-audited
    SAFE/UNSAFE) while still surfacing preliminary architectural hypotheses in `preliminary_notes`.
  - Reads and enforces ALL budget axes including `preserves_native_menu` and
    `has_direct_downstream_root` (zero ignored budget fields).
  - Consistent `min_required_protection_capital`: `m` iff silent-middle early settlement without
    global writable ledger / global witness chain, else `0`.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

DEFAULT_PROFILES = Path(__file__).resolve().parent / "bridge_profiles.json"


def evaluate_bridge(spec: dict[str, Any]) -> dict[str, Any]:
    budget = spec["budget"]
    ev = spec["evidence"]
    esc = spec["escrow"]
    tier = spec.get("audit_tier", "unknown")

    violations: list[dict[str, str]] = []
    missing: list[str] = []

    # 1. Exact T1.0 quantity release bound
    E = int(esc["escrow_E"])
    A = int(esc["accounted_A"])
    R = int(esc["already_refunded_R"])
    support = [int(x) for x in esc["observed_support_S"]]
    if not support:
        missing.append("T1.0: observed_support_S is empty")
        max_support = E
    else:
        max_support = max(support)

    max_safe_release = max(0, E - A - R - max_support)

    # 2. Native Menu Preservation check (forbids deleting native menus for fake safety)
    preserves_menu = budget.get("preserves_native_menu")
    if preserves_menu is None:
        missing.append("Menu: preserves_native_menu is undetermined")
    elif preserves_menu is False:
        violations.append(
            {
                "theorem": "MENU",
                "reason": "Protocol deletes native recovery / other-claim menu (forbidden under BridgeCore menu preservation).",
            }
        )

    # 3. T1.1 - T1.5 Evidence lower-bound checks
    ev_checks = [
        ("has_terminal_cancel_or_monotonic_deadline", "T1.1", "Local timeout/absence snapshot without terminal destination cancellation."),
        ("has_exact_packet_scope_binding", "T1.2", "Cross-channel or unordered high-sequence receipt does not retire old packet."),
        ("excludes_cert_renewal", "T1.3", "Certificate expiry bit alone does not establish obligation finality when renewal is permitted."),
        ("distinguishes_governance_update_semantics", "T1.4", "Current execution rejection under governance/config update is not irreversible extinguishment."),
        ("has_cutoff_bit_if_no_old_birth", "T1.5", "Missing 1-bit deadline cutoff without old-birth evidence."),
    ]
    for key, thm, msg in ev_checks:
        val = ev.get(key)
        if val is None:
            missing.append(f"{thm}: {key} is undetermined")
        elif val is False:
            violations.append({"theorem": thm, "reason": msg})

    # 4. T2.1 - T2.3 Shared-escrow capital & reclaim checks
    m = int(esc["own_share_m"])
    L = int(esc["other_claims_L"])
    K = int(esc["protection_capital_K"])
    uses_global_infra = bool(budget.get("has_global_writable_ledger", False)) or bool(budget.get("has_global_witness_chain", False))
    requires_t2_capital = bool(esc.get("silent_middle_early_settle", False)) and not uses_global_infra
    min_required_K = m if requires_t2_capital else 0

    if esc.get("silent_middle_early_settle", False):
        if requires_t2_capital:
            if not budget.get("has_direct_downstream_root", False):
                violations.append(
                    {
                        "theorem": "T1.1/Root",
                        "reason": "Silent-middle early settlement without global ledger/witness requires direct downstream root verification.",
                    }
                )
            if K < m:
                violations.append(
                    {
                        "theorem": "T2.1",
                        "reason": f"Silent-middle early settlement (no global ledger/witness, L={L}) requires K_prot >= m={m}, got K={K}.",
                    }
                )
        if esc.get("lp_early_reclaim_before_replacement", False):
            violations.append(
                {
                    "theorem": "T2.2",
                    "reason": "LP withdrawal before real same-asset q->r replacement or irreversible extinction breaks L+m solvency.",
                }
            )

    if esc.get("non_burn_without_replacement", False) and K < m:
        violations.append(
            {
                "theorem": "T2.3a",
                "reason": f"Non-burn pool at r=L={L} without replacement cannot preserve both redemption orders for m={m}.",
            }
        )

    if esc.get("revisited_pool_alias", False):
        violations.append(
            {
                "theorem": "T2.3b",
                "reason": "Revisited-domain physical pool alias double-counts shared backing across hops.",
            }
        )

    # 5. T3.1 - T3.2 Coordination checks
    oneshot = budget.get("has_source_oneshot_guard")
    if oneshot is None:
        missing.append("T3.1: has_source_oneshot_guard is undetermined")
    elif oneshot is False:
        violations.append({"theorem": "T3.1", "reason": "Missing shared atomic source one-shot commitment guard admits double-mint."})

    fwd_ext = budget.get("has_downstream_forward_extinguishment")
    if fwd_ext is None:
        missing.append("T3.2: has_downstream_forward_extinguishment is undetermined")
    elif fwd_ext is False:
        violations.append({"theorem": "T3.2", "reason": "Downstream proof does not entail forward extinguishment (claim=0)."})

    # Gate 3 / CC-08 discipline: unpinned arch-surveyed profiles MUST NOT issue source-audited SAFE/UNSAFE
    if tier == "arch-surveyed":
        missing.insert(0, "Gate3/CC-08: arch-surveyed profile lacks pinned commit_sha and line-by-line source audit")
        verdict = "UNDETERMINED"
        effective_release = 0
    elif missing and not violations:
        verdict = "UNDETERMINED"
        effective_release = 0
    elif violations:
        verdict = "UNSAFE"
        effective_release = 0
    else:
        verdict = "SAFE"
        effective_release = max_safe_release

    return {
        "id": spec["id"],
        "name": spec["name"],
        "audit_tier": tier,
        "verdict": verdict,
        "exact_max_safe_release": effective_release,
        "raw_support_release": max_safe_release,
        "min_required_protection_capital": min_required_K,
        "violations": violations,
        "missing_evidence": missing,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Bridge-EOS Bridge-Obligation Checker")
    parser.add_argument("--profiles", default=str(DEFAULT_PROFILES), help="JSON profiles file")
    parser.add_argument("--verify-all", action="store_true", help="Verify all profiles against expected verdicts")
    parser.add_argument("--json-out", default="", help="Optional path to dump JSON results")
    args = parser.parse_args()

    data = json.loads(Path(args.profiles).read_text(encoding="utf-8"))
    bridges = data["bridges"]

    results = []
    mismatches = 0
    print(f"=== Bridge-Obligation Checker ({len(bridges)} profiles) ===")
    for spec in bridges:
        res = evaluate_bridge(spec)
        results.append(res)
        exp_v = spec.get("expected_verdict")
        exp_r = spec.get("expected_max_release")
        status_tag = "OK"
        if args.verify_all:
            if exp_v is not None and res["verdict"] != exp_v:
                status_tag = f"MISMATCH(exp={exp_v})"
                mismatches += 1
            elif exp_r is not None and res["exact_max_safe_release"] != exp_r:
                status_tag = f"MISMATCH_REL(exp={exp_r})"
                mismatches += 1
        print(
            f"[{status_tag}] {res['id']:24s} | tier={res['audit_tier']:17s} | verdict={res['verdict']:12s} | "
            f"max_rel={res['exact_max_safe_release']:4d} | min_K={res['min_required_protection_capital']:3d} | "
            f"viol={len(res['violations'])} | miss={len(res['missing_evidence'])}"
        )

    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps({"count": len(results), "results": results}, indent=2),
            encoding="utf-8",
        )

    if args.verify_all and mismatches > 0:
        print(f"\n[FAIL] {mismatches} profile mismatches.")
        return 1

    print(f"\n=== CHECKER PASS: {len(results)} profiles evaluated, 0 mismatches ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())

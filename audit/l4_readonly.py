"""Read-only adapter over frozen bridge profiles and reviewed native runs.

No RPC, subprocess, transaction signer, source mutation, or adversarial fixture.
An output artifact is the only permitted write. Historical support is not live
deployment admission and a missing condition is never counted as a true negative.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
PROFILE_PATH = HERE / "bridge_profiles.json"
CHECKER_PATH = HERE / "bridge_checker.py"
REQUEST_SCHEMA = "crypto-craft/l4-readonly-requests/v1"
RESULT_SCHEMA = "crypto-craft/l4-readonly-results/v1"
INTERNAL_OLD_PROFILE = "ibc-pfm-bridge-eos-t4"
NATIVE_RUNS = {
    ("original-voucher-batch", 256): "audit/admission-inputs/wide256",
    ("original-voucher-batch", 1000): "audit/admission-inputs/wide1000",
    ("same-recipient-grouping", 256): "audit/admission-inputs/grouping256x16",
}
MODE_DIRECTORY = {"sourceRoot": "target-root", "rawDirect": "target-direct", "Groth": "target-groth16", "cachedFallback": "target-direct-cached-fallback"}


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8-sig"))


def project_path(relative: str) -> Path:
    p = (PROJECT / relative).resolve()
    p.relative_to(PROJECT)
    return p


def result(identity: str, decision: str, scope: str, conditions: list[str], **details: Any) -> dict:
    return {"id": identity, "decision": decision, "scope": scope, "conditions": conditions, **details}


def load_legacy_checker():
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("frozen_bridge_checker", CHECKER_PATH)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module.evaluate_bridge


def evaluate_frozen(request: dict, profiles: dict, legacy) -> dict:
    identity = request.get("id", "unknown")
    if identity not in profiles:
        return result(identity, "needs_conditions", "unregistered", ["Name one of the 12 frozen external bridge profiles or integrated-q."])
    profile = profiles[identity]
    anchor = profile["source_anchor"]
    common = {"profile_name": profile["name"], "evidence_tier": profile["audit_tier"], "source_anchor": anchor,
              "evidence": ["bridge-framework/cards/B-03-mainstream-bridge-audit.md", "bridge-framework/checker/bridge_profiles.json"]}
    unknown = set(request) - {"id", "environment", "service", "requirements"}
    if unknown:
        return result(identity, "needs_conditions", "frozen-profile", ["Unsupported request fields: " + ", ".join(sorted(unknown))], **common)
    if request.get("environment") != "frozen-profile" or request.get("service") != "frozen-obligation-review":
        return result(identity, "needs_conditions", "not-live-deployment-admission", [
            "Supply the named installed deployment, current authority/configuration, authenticated facts, and physical capital under the requested service.",
            "The frozen source/model slice does not grant production execution authority."
        ], **common)
    requirements = request.get("requirements", {})
    if not isinstance(requirements, dict):
        return result(identity, "needs_conditions", "frozen-profile", ["requirements must be an object."], **common)
    if set(requirements) - {"budget", "escrow", "evidence"}:
        return result(identity, "needs_conditions", "frozen-profile", ["Provide an independently checked observer for additional capabilities."], **common)
    for axis, values in requirements.items():
        if not isinstance(values, dict):
            return result(identity, "needs_conditions", "frozen-profile", [f"{axis} must be a typed object."], **common)
        for key, value in values.items():
            actual = profile[axis].get(key)
            if key not in profile[axis] or type(value) is not type(actual) or value != actual:
                return result(identity, "needs_conditions", "different-budget-or-evidence", [
                    f"The request changes or does not authenticate {axis}.{key}; the frozen profile cannot certify that change."
                ], **common)
    original = legacy(profile)
    decision = {"SAFE": "support", "UNSAFE": "reject", "UNDETERMINED": "needs_conditions"}[original["verdict"]]
    conditions = original["missing_evidence"] + [x["theorem"] + ": " + x["reason"] for x in original["violations"]]
    return result(identity, decision, "fixed-profile-predicate-only", conditions,
                  legacy_predicate=original, next_action=("Keep the requested native menu; supply missing authenticated conditions before extra release."
                  if decision != "support" else "The frozen predicate is satisfied; no live transaction is authorized."), **common)


def evaluate_integrated(request: dict) -> dict:
    identity = "integrated-q"
    base = {"evidence_tier": "reviewed-local-native", "evidence": ["bridge-framework/cards/B-164-integrated-dynamic-batch-lp-system.md"]}
    allowed = {"id", "environment", "service", "N", "mode", "source_height", "source_app_hash", "vault", "token", "requirements"}
    if set(request) - allowed:
        return result(identity, "needs_conditions", "unregistered-requirements", ["Unsupported fields must have an independently checked observer."], **base)
    if request.get("environment") != "recorded-local-native":
        return result(identity, "needs_conditions", "not-live-deployment-admission", [
            "Name the installed current authority, fresh trusted state and spendable capital; historical local receipts do not authorize a new deployment."
        ], **base)
    width = request.get("N")
    if type(width) is not int:
        return result(identity, "needs_conditions", "unregistered-width", ["N must be an integer for an existing native run."], **base)
    relative = NATIVE_RUNS.get((request.get("service"), width))
    mode = request.get("mode")
    if relative is None or mode not in MODE_DIRECTORY:
        return result(identity, "needs_conditions", "unregistered-service", ["Only recorded N256/N1000 batch and N256→K16 same-recipient grouping modes are registered; N64 has a different-height recovery boundary."], **base)
    root = project_path(relative)
    ready = read_json(root / "source/source-ready.json")
    target = read_json(root / "source" / MODE_DIRECTORY[mode] / "target-result.json")
    capital = read_json(root / "source/lp-silent-capital.json")
    header = ready["sourceHeader"]
    observed = {"source_height": int(header["height"]), "source_app_hash": header["appHash"], "vault": target["vault"], "token": target["token"]}
    for key, value in observed.items():
        requested = request.get(key)
        if requested is None:
            return result(identity, "needs_conditions", "name-exact-recorded-input", [f"Name the recorded {key}; the CLI does not choose an authority on the caller's behalf."], **base)
        equal = requested == value if key == "source_height" else str(requested).lower() == str(value).lower()
        if not equal:
            return result(identity, "needs_conditions", "different-recorded-input", [f"Requested {key} differs from this actual run; supply original evidence for that input."], observed=observed, **base)
    requirements = request.get("requirements", {})
    if not isinstance(requirements, dict):
        return result(identity, "needs_conditions", "typed-requirements", ["requirements must be an object."], **base)
    known = {"lp_per_original": capital["mPerOrder"], "total_original_lp": capital["extraLpProtectionUcoin"],
             "global_witness_chain": False, "global_writable_ledger": False, "unchanged_stock_source": False,
             "new_cryptographic_primitive": False, "bidirectional_netting": False, "production_mpc": False}
    for key, requested in requirements.items():
        if key not in known or type(requested) is not type(known[key]) or requested != known[key]:
            return result(identity, "needs_conditions", "unsupported-capability", [f"{key} does not match the recorded budget/capability; provide a separately checked original witness."], observed=observed, recorded_capabilities=known, **base)
    complete = target.get("status") == "all-original-orders-paid" and target.get("completeTargetService") is True
    if request["service"] == "same-recipient-grouping":
        # The grouping executor uses its own completion label; no field-name guess
        # upgrades an incomplete result. Its explicit service flag remains needed.
        complete = target.get("completeTargetService") is True and int(target.get("paidOriginalCount", -1)) == width
    bounds = ["Frozen local execution only; different original p/recipients per arm and sequential non-cold state.",
              "Source BFT/ICS23 authentication is still complete in the Groth arm; natural authenticated K summaries are available to all arms.",
              "No tenfold advantage, production throughput, all-bridge security coverage or new primitive is granted."]
    if not complete:
        bounds.append("This exact recorded mode did not complete the service; a legal cached fallback is a distinct path. Failure cause is not inferred from cap/gas alone.")
    return result(identity, "support" if complete else "reject", "exact-recorded-native-service", bounds,
                  observed=observed, recorded_capabilities=known, target_status=target.get("status"),
                  paid_original_count=target.get("paidOriginalCount"), successful_transactions=target.get("successfulTransactions"),
                  failed_transactions=target.get("failedTransactions"), target_receipt_gas=target.get("targetGasUsed"),
                  evidence=base["evidence"] + [relative + "/source/source-ready.json", relative + "/source/" + MODE_DIRECTORY[mode] + "/target-result.json", relative + "/source/lp-silent-capital.json"],
                  evidence_tier=base["evidence_tier"])


def evaluate_requests(document: dict) -> dict:
    if document.get("schema") != REQUEST_SCHEMA or not isinstance(document.get("requests"), list):
        raise ValueError("Expected typed requests document: " + REQUEST_SCHEMA)
    if set(document) - {"schema", "requests"}:
        raise ValueError("Unknown top-level fields")
    profiles = {p["id"]: p for p in read_json(PROFILE_PATH)["bridges"] if p["id"] != INTERNAL_OLD_PROFILE}
    legacy = load_legacy_checker()
    answers = []
    for request in document["requests"]:
        if not isinstance(request, dict) or not isinstance(request.get("id"), str):
            raise ValueError("Every request needs a string id")
        try:
            answer = evaluate_integrated(request) if request["id"] == "integrated-q" else evaluate_frozen(request, profiles, legacy)
        except (OSError, KeyError, ValueError, TypeError) as exc:
            answer = result(request["id"], "needs_conditions", "unavailable-original-evidence", [str(exc)])
        answers.append(answer)
    catalog = read_json(HERE / "guard-evidence.json")
    return {"schema": RESULT_SCHEMA, "read_only": True, "network_calls": 0, "new_chain_runs": 0,
            "profile_count": len(answers), "decisions": {k: sum(x["decision"] == k for x in answers) for k in ("support", "reject", "needs_conditions")},
            "results": answers, "guard_evidence": catalog,
            "coverage_boundary": "Six requested classes are an evidence catalog with explicit host/model distinctions, not six current-host attack/refusal reproductions.",
            "truth_boundary": "No overall accuracy or production-safety percentage is computed from source/profile labels."}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "requests.json")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    document = evaluate_requests(read_json(args.input))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x", encoding="utf-8") as handle:
        json.dump(document, handle, ensure_ascii=False, indent=2)
        handle.write("\n")
    print(json.dumps({"schema": RESULT_SCHEMA, "count": document["profile_count"], "decisions": document["decisions"], "output": str(args.output)}, ensure_ascii=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

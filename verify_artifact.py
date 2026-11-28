#!/usr/bin/env python3
"""Verify the archived BCRA evidence with the Python standard library."""

import csv
import hashlib
import importlib.util
import json
import re
import sys
from collections import Counter, defaultdict
from datetime import datetime
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
AUDIT = ROOT / "audit"
RECEIPTS = ROOT / "implementation" / "receipts"
MANUSCRIPT = ROOT / "manuscript-reference.md"


def deny_external_execution(event, _arguments):
    if event.startswith("socket.") or event in {"subprocess.Popen", "os.system"}:
        raise RuntimeError(f"the offline verification disallows {event}")


sys.addaudithook(deny_external_execution)
sys.dont_write_bytecode = True


def verify_manifest():
    manifest = ROOT / "MANIFEST.sha256"
    entries = dict(line.split("  ", 1)[::-1] for line in read(manifest).splitlines())
    present = {path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*") if path.is_file()}
    # A separate optional Lean build can add its local cache and Lake manifest.
    present = {name for name in present if not name.startswith("lean/.lake/")
               and not name.startswith(".git/")
               and name != "lean/lake-manifest.json"}
    if present != set(entries) | {manifest.name}:
        raise ValueError("manifest and extracted files differ")
    for name, expected in entries.items():
        path = ROOT / name
        if path.is_symlink() or path.resolve() != path:
            raise ValueError(f"{name} is not an ordinary archive file")
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"SHA-256 mismatch for {name}")
    print(f"PASS 1 — Manifest: {len(entries)} files match their SHA-256 digests.")

NUMERICAL_SURFACE = "0a7995b5f126c3829f1224aa0acfdb1db302df60afaecd8d23b571acc9ae6f1f"

def read(path):
    return path.read_text(encoding="utf-8-sig")

def read_json(path):
    return json.loads(read(path))

def read_csv(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream))

def cells(line):
    return [cell.strip() for cell in line.strip().strip("|").split("|")]

number = r"(?<![\w.])(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?(?!\w|\.\d)"

def numbers(text):
    return [Decimal(value.replace(",", "")) for value in re.findall(number, text)]

def rows(document, header, count):
    lines = document.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("| " + header + " |"))
    return [cells(line) for line in lines[start + 2:start + 2 + count]]

def require_prose(document, prefix, *expected):
    line = next(line for line in document.splitlines() if line.startswith(prefix))
    candidates = numbers(line.split(" [", 1)[0])
    for value in expected:
        assert Decimal(str(value)) in candidates, (prefix, value, candidates)

def verify_numbers(document):
    phases = {(r["experiment"], r["mode"], r["role"]): r
              for r in read_csv(RECEIPTS / "target-phases.csv")}
    normal, recovery = "normal_service", "service_recovery"
    totals = {}
    wide = rows(document, "Orders $N$", 10)
    for row in wide:
        n = int(row[0].replace(",", ""))
        label = row[1]
        mode = "groth16" if label == "Groth16" else "direct" if label.startswith("Raw") else "root"
        role = recovery if label.startswith("Same-batch") else normal
        src = phases[f"wide{n}", mode, role]
        expected = [int(src[k]) for k in ("targetCommitGas", "targetClaimGas", "targetEvmReceiptGas")]
        assert [int(c.replace(",", "")) for c in row[2:]] == expected, ("wide gas", row, expected)
        assert expected[0] + expected[1] == expected[2]
        if src["allOriginalOrdersPaid"] == "True":
            assert int(src["historicalFastOriginals"]) + int(src["remainingOriginals"]) == n
            assert int(src["actualSuccessfulPhaseTransactionsIncludingCommit"]) == n
        totals[n, mode, role] = expected[2]
    assert len(totals) == 10
    for n in (64, 256, 1000):
        assert totals[n, "root", normal] < totals[n, "groth16", normal]
        for mode in ("root", "groth16"):
            record = phases[f"wide{n}", mode, normal]
            ratio = Decimal(record["targetClaimGas"]) * 100 / Decimal(record["targetEvmReceiptGas"])
            require_prose(document, "Figure 2 separates", f"{ratio:.4f}")
            if n == 1000:
                assert f"{ratio:.1f}" == "99.9"

    grouped = rows(document, "Arm", 4)
    group_total = {}
    for row, (mode, role) in zip(grouped, (("root", normal), ("groth16", normal),
                                         ("direct", normal), ("root", recovery))):
        src = phases["grouping256x16", mode, role]
        commit = int(src["targetCommitGas"])
        total = int(src["targetEvmReceiptGas"])
        assert numbers(" ".join(row[1:])) == [commit, total - commit, total]
        group_total[mode, role] = total
        if src["allOriginalOrdersPaid"] == "True":
            assert (int(src["n"]), int(src["publicK"])) == (256, 16)
            assert int(src["historicalFastOriginals"]) + int(src["newOriginalVoucherPaid"]) == 256
            assert int(src["actualPaymentSegmentCount"]) + 1 == 7
            assert int(src["actualSuccessfulPhaseTransactionsIncludingCommit"]) == 7
    wide_fail = phases["wide1000", "direct", normal]
    group_fail = phases["grouping256x16", "direct", normal]
    assert "out of gas" not in wide_fail["failureCauseFromNative"].lower()
    assert "out of gas" in group_fail["failureCauseFromNative"].lower()
    assert json.loads(wide_fail["observedFailedTransactionCaps"]) == ["30000000"]
    assert json.loads(group_fail["observedFailedTransactionCaps"]) == ["30000000"]
    require_prose(document, "**Table 4.**", group_total["direct", normal] + group_total["root", recovery])
    require_prose(document, "The original grouping failure", group_total["groth16", normal] - group_total["root", normal])

    proof_time = {(r["experiment"], r["kind"]): r for r in read_csv(RECEIPTS / "preparation-proof.csv")}
    ids = ("wide64", "wide256", "wide1000", "grouping256x16")
    widths = ([64], [256], [1000], [256, 16])
    for row, kind, width in zip(rows(document, "Workload", 4), ids, widths):
        src = proof_time[kind, "prove"]
        assert numbers(row[0]) == width
        assert Decimal(row[1]) == round(Decimal(src["wallSeconds"]), 3)
        assert numbers(row[2]) == [Decimal(src["peakRssMiB"]) * 1024]
    require_prose(document, "Table 3 measures",
                  round(Decimal(proof_time["wide1000", "resource_admission_wait"]["wallSeconds"]), 3),
                  round(Decimal(proof_time["wide1000", "proof_process_total"]["wallSeconds"]), 3))

    replay = read_json(RECEIPTS / "native-cold-summary.json")
    assert replay["newNativeWorlds"] == replay["newProofsCreated"] == 4
    for row, source, width in zip(rows(document, "Replay workload", 4), replay["runs"], widths):
        assert numbers(row[0]) == width
        assert source["actualValidatorCounts"] == [4, 4, 5]
        a, b = (int(source["arms"][arm]["receiptGas"]) for arm in ("root", "groth16"))
        assert numbers(" ".join(row[1:])) == [a, b]
        assert a < b
    assert [r["id"] for r in replay["runs"]] == list(ids)
    assert not replay["runs"][2]["arms"]["direct"]["complete"]
    require_prose(document, "**Table 2.**", 30000000,
                  replay["runs"][2]["arms"]["direct"]["receiptGas"],
                  totals[1000, "direct", normal] + totals[1000, "root", recovery])
    host = read_json(RECEIPTS / "cold-host-exit.json")
    started, finished = (datetime.fromisoformat(host[key][:26]) for key in ("startedUtc", "finishedUtc"))
    minutes = round((finished - started).total_seconds() / 60)
    require_prose(document, "At 1,000 orders, individual", 1000, "99.9", 12)
    require_prose(document, "Once a source ledger", 1000, "99.9")
    require_prose(document, "The later cold replay", minutes, 13)
    for tag, expected in (("wide1000", 31982), ("grouping256x16", 7682)):
        assert sum(int(r["physicalTransactions"]) for r in read_csv(RECEIPTS / "domain-resources.csv")
                   if r["experiment"] == tag) == expected
    originals = (
        ("wide1000", 31982, 3018),
        ("grouping256x16", 7682, 58),
    )
    for path, sdk, eth in originals:
        ledger = read_json(RECEIPTS / path / "system-resources.json")
        assert len(ledger["sdkTransactions"]) == sdk
        assert len(ledger["ethereumReceiptComponents"]) == eth
    require_prose(document, "The integrated lifecycle", 31982, 3018, 7682, 58)

    costs = read_json(RECEIPTS / "stock-single-costs.json")
    domain_totals = {(r["domain"], r["phase"]): r for r in costs["domainTotals"]}
    transactions = costs["transactions"]
    assert len({(r["chain"], r["txHash"]) for r in transactions}) == len(transactions) == 93
    assert Counter(r["phase"] for r in transactions) == {"service": 12, "setup": 81}
    source_fields = ("sdkTransactions", "sdkGasUsed", "signedTxBytes")
    col_total = {"service": [0, 0], "setup": [0, 0]}
    for row, domain in zip(rows(document, "Domain", 6)[:5], "ABCDT"):
        assert row[0] == f"$L_{domain}$"
        expected = []
        for phase in ("service", "setup"):
            total = domain_totals[domain, phase]
            receipts = [x for x in transactions if x["domain"] == domain and x["phase"] == phase]
            metrics = [len(receipts), sum(int(x["sdkGasUsed"]) for x in receipts),
                       sum(x["signedTxBytes"] for x in receipts)]
            assert [int(total[k]) for k in source_fields] == metrics
            expected.extend(metrics)
            col_total[phase][0] += metrics[0]
            col_total[phase][1] += metrics[2]
        assert numbers(" ".join(row[1:])) == expected, ("stock domain", domain, row, expected)
    assert numbers(" ".join(rows(document, "Domain", 6)[-1][1:])) == col_total["service"] + col_total["setup"]
    stock_result = read_json(RECEIPTS / "stock-service-result.json")
    require_prose(document, "Under the measured fee", Decimal(stock_result["timing"]["serviceNanos"]) / 10**9)
    assert int(stock_result["targetServiceFee"]["debited"]["amount"]) == 2 * 10**18
    assert int(domain_totals["T", "setup"]["confirmedDebitedFeeCoins"]["atest"]) == 9 * 10**18
    assert [stock_result["sourceBalances"][k]["amount"]
            for k in ("before", "inFlight", "afterRefund", "afterDelivery")] == ["1", "0", "1", "0"]
    assert stock_result["targetPaid"] == "1"

    reconciliation = read(RECEIPTS / "ordinary-cost-extract.txt").splitlines()
    for line, manuscript_row in zip(reconciliation[21:27], rows(document, "Shared step", 6)):
        original = cells(line)
        assert numbers(original[2]) == numbers(manuscript_row[1])
        assert numbers(original[4]) == numbers(manuscript_row[2])
    error = rows(document, "Shared step", 6)[3]
    d_protected, d_stock = numbers(error[1]), numbers(error[2])
    require_prose(document, "Table 6 compares", d_stock[1] - d_protected[1], d_stock[2] - d_protected[2])
    allotments = {domain: [Decimal(0), Decimal(0)] for domain in "ABCDT"}
    for line, domain in zip(reconciliation[78:82], "ATAT"):
        original = cells(line)
        divisor, gas, size = (numbers(original[i])[0] for i in (1, 2, 3))
        assert divisor in (8, 64)
        allotments[domain][0] += gas / divisor
        allotments[domain][1] += size / divisor
    allocated = []
    for line, draft_row, domain in zip(reconciliation[85:90],
                                       rows(document.replace("| Domain | Protected", "| Allocation | Protected"),
                                            "Allocation", 5), "ABCDT"):
        original_row = cells(line)
        assert draft_row[0] == f"$L_{domain}$" and original_row[0] == domain
        direct = numbers(original_row[1])
        with_shares = [x + y for x, y in zip(direct, allotments[domain])]
        stock_row = domain_totals[domain, "service"]
        measured_stock = [int(stock_row[k]) for k in ("sdkGasUsed", "signedTxBytes")]
        assert [numbers(cell) for cell in draft_row[1:]] == [direct, with_shares, measured_stock]
        allocated.append((with_shares, measured_stock))
    a, t = allocated[0], allocated[-1]
    assert [a[0][0] - a[1][0], t[0][0] - t[1][0], t[1][1] - t[0][1]] == [
        Decimal("1182295.0625"), Decimal("152652.75"), Decimal("922.5625")]
    require_prose(document, "The allocation yields", round(a[0][0] - a[1][0]),
                  round(t[0][0] - t[1][0]), round(t[1][1] - t[0][1]))
    assert Decimal(2 * 10**18) / 8 == Decimal("2.5e17")

    require_prose(document, "**Normal-path cost", *numbers(reconciliation[28].split("B166")[0])[-2:], 14, 64)
    required_stock_prose = []
    for index in (36, 37):
        line = cells(reconciliation[index])
        required_stock_prose.extend(numbers(line[1])[-2:])
        required_stock_prose.extend(numbers(line[2])[-2:])
    # The receipts below have distinct role, domain and outer-envelope identities.
    assert required_stock_prose == [132113, 2136, 130148, 1962, 708847, 10066, 185621, 1204]
    require_prose(document, "The stock business interval includes", *required_stock_prose,
                  359328, 652, 383888, 6159)
    assert "(/8)" in document and "(/64)" in document
    assert "12+81=93" in document

    compiled = read_json(LEAN / "compile.json")
    axioms = [line for line in read(LEAN / "axioms.log").splitlines() if line.strip()]
    assert (compiled["initial_olean_count"], compiled["module_count"],
            compiled["audited_theorems"], len(axioms)) == (0, 11, 37, 37)
    assert "4.36.0-rc2" in str(compiled["compiler"])
    assert all(item["exit_code"] == 0 for item in compiled["modules"])
    assert all("sorryAx" not in line for line in axioms)
    used = {a.strip() for line in axioms for group in re.findall(r"\[([^\]]+)\]", line)
            for a in group.split(",")}
    assert used == set(compiled["allowed_axioms"])
    require_prose(document, "The formal build", compiled["module_count"], len(axioms))

    source_profiles = read_json(AUDIT / "bridge_profiles.json")["bridges"]
    source_verdicts = {r["id"]: r for r in read_json(AUDIT / "checker-results.json")["results"]}
    assert len(source_profiles) == len(source_verdicts) == 13
    for row in source_profiles:
        verdict = source_verdicts[row["id"]]
        assert row["expected_verdict"] == verdict["verdict"]
        if "expected_max_release" in row:
            assert row["expected_max_release"] == verdict["exact_max_safe_release"]
    bridge_rows = rows(document, "Bridge or protocol slice", 12)
    assert len({row[0] for row in bridge_rows}) == len(source_profiles) - 1 == 12
    assert "zero mismatches" in document
    require_prose(document, "The fixture checker matched", len(source_verdicts), len(bridge_rows))
    l4 = read_json(AUDIT / "l4-results.json")
    decisions = Counter(row["decision"] for row in l4["results"])
    assert decisions == {"support": 5, "reject": 6, "needs_conditions": 2}
    require_prose(document, "The admission checker evaluates", l4["profile_count"], 12, *decisions.values())
    require_prose(document, "From a trusted checkpoint", 4, 5)
    review = read_json(RECEIPTS / "evidence-review.json")
    assert len(review["checks"]) == 13 and review["verificationStatus"] == "passed-bounded"
    assert review["independentProofVerificationCount"] == 4 and review["newNativeRunsByReviewer"] == 0
    guards = read_json(RECEIPTS / "current-guard-acceptance.json")
    assert Counter(row["stage"] for row in guards["cases"]) == {"on-chain": 5, "typed-preflight": 1}
    assert all(row["businessStateEqual"] for row in guards["cases"])
    assert "five on-chain calls were refused and one call failed typed validation" in document

    cctp = read_json(AUDIT / "cctp-holdout.json")
    across = read_json(AUDIT / "across-holdout.json")
    stargate = read_json(AUDIT / "stargate-holdout.json")
    require_prose(document, "For CCTP Standard", int(cctp["original"]["originalBurn"]["amount"]))
    require_prose(document, "The Across holdout establishes",
                  int(across["actual_origin_usdc_atomic"]), stargate["range"]["blocks_inclusive"])
    assert stargate["range"]["last"] - stargate["range"]["first"] + 1 == 96
    assert stargate["credit_event_count"] == 0 and "zero matching " in document
    fee_source = next(line for line in read(RECEIPTS / "fee-floor-extract.txt").splitlines()
                      if "4,883 gas" in line)
    assert sum((82146, 14000, 18991, 4740)) == 119877
    assert 119877 - 114994 == 4883 and all(f"{value:,}" in fee_source for value in (114994, 4883))
    require_prose(document, "For the measured ordinary direct-signer", 119877, 114994, 4883)
    numerical_surface = "\n".join(" ".join(re.findall(r"[0-9]+", line)) for line in document.splitlines()
                                  if re.search(r"[0-9]", line))
    assert hashlib.sha256(numerical_surface.encode()).hexdigest() == NUMERICAL_SURFACE, (
        "numeric fingerprint changed after the line-by-line source review"
    )

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ValueError(f"cannot load the bundled {name}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def verify_native_ledgers():
    for workload in ("wide1000", "grouping256x16"):
        ledger = read_json(RECEIPTS / workload / "system-resources.json")
        sdk = ledger["sdkTransactions"]
        evm = ledger["ethereumReceiptComponents"]
        assert len({(row["chain"], row["hash"]) for row in sdk}) == len(sdk), workload
        assert len({row["ethereumHash"] for row in evm}) == len(evm), workload
        counters = defaultdict(lambda: [0, 0, 0, 0, 0])
        for row in sdk:
            bucket = counters[row["chain"], row["role"], row["group"]]
            bucket[0] += 1
            bucket[1] += int(row["sdkGasUsed"])
            bucket[2] += int(row["sdkGasWanted"])
            bucket[3] += int(row["physicalSignedBytes"])
            bucket[4] += row["code"] != 0
        for row in ledger["domainTotals"]:
            key = row["domain"], row["role"], row["group"]
            expected = [int(row[field]) for field in ("physicalTransactions", "sdkGasUsed",
                                                     "sdkGasWanted", "physicalSignedBytes", "sdkFailures")]
            assert counters.pop(key) == expected, (workload, key)
        assert not counters, workload
        for row in evm:
            assert int(row["gasUsed"]) * int(row["effectiveGasPrice"]) == int(row["receiptExecutionFee"]), workload


def verify_formal_sources():
    formal = read_json(LEAN / "compile.json")
    audited = {module["module"] for module in formal["modules"]}
    sources = {p.relative_to(LEAN).with_suffix("").as_posix().replace("/", ".")
               for p in (LEAN / "BridgeCore").glob("*.lean")}
    assert formal["status"] == "PASS" and audited == sources
    assert "--trust=0" in formal["flags"] and "-DwarningAsError=true" in formal["flags"]
    assert (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0-rc2"
    report = read(LEAN / "BridgeCore" / "Report.lean")
    declarations = set(re.findall(r"^#print axioms (\S+)", report, re.M))
    logged = set(re.findall(r"^'([^']+)' ", read(LEAN / "axioms.log"), re.M))
    assert len(declarations) == 37 and declarations == logged
    schedule = read(LEAN / "FixedAckVerificationSchedule.lean")
    assert all(re.search(r"^theorem " + name + r"\b", schedule, re.M)
               for name in ("every_cover_has_required_calls", "batch_lower_bound", "bound_is_attained"))


def verify_audits():
    checker = load_module("bridge_checker", AUDIT / "bridge_checker.py")
    profiles = read_json(AUDIT / "bridge_profiles.json")["bridges"]
    source = {row["id"]: row for row in read_json(AUDIT / "checker-results.json")["results"]}
    for profile in profiles:
        result = checker.evaluate_bridge(profile)
        observed = source[profile["id"]]
        for field in ("verdict", "exact_max_safe_release", "missing_evidence", "violations"):
            assert result.get(field) == observed.get(field), (profile["id"], field)
    l4 = load_module("l4_readonly", AUDIT / "l4_readonly.py")
    recorded = read_json(AUDIT / "l4-results.json")
    rerun = l4.evaluate_requests(read_json(AUDIT / "requests.json"))
    assert rerun["read_only"] and rerun["network_calls"] == rerun["new_chain_runs"] == 0
    assert [(row["id"], row["decision"]) for row in rerun["results"]] == [
        (row["id"], row["decision"]) for row in recorded["results"]
    ]
    assert rerun["decisions"] == recorded["decisions"]


def main():
    if not __debug__:
        raise SystemExit("FAIL — Run with Python assertions enabled.")
    try:
        verify_manifest()
        verify_numbers(read(MANUSCRIPT))
        verify_native_ledgers()
        print("PASS 2 — Receipt totals, groups, proof timings, cold runs, and exact stock allocation fractions.")
        verify_formal_sources()
        print("PASS 3 — The 11-module cold build, 37 axiom entries, and separate ACK schedule source.")
        verify_audits()
        print("PASS 4 — Source checker, read-only admission, and archived public-history holdouts.")
        print("4/4 standalone artifact checks passed.")
    except (AssertionError, KeyError, OSError, StopIteration, ValueError) as error:
        print(f"FAIL — {type(error).__name__}: {error}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

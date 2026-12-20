#!/usr/bin/env python3
"""In-memory regression tests for record partitioning, alias merging, and environment provenance.

Verifies:
- C15: All 8 unpartitioned/partitioned x reuse/fresh x route-order paths preserve 4/4 legacy
  derived snapshots, quarantine unknown future schema records, and retain historical conflicts
  as `__conflict_1`.
- C16: Reused timings (`reuse_timings=True`) preserve their archived measurement environment;
  fresh timings (`reuse_timings=False`) probe the current host environment instead of inheriting
  old metadata; unprobed host fields become `"unknown"` rather than a hardcoded CPU model.
- C17: Same-version (`section6_v2`) tier aliases (`evk_and_eval` alongside `current_evk_and_eval`)
  and disjoint crossover subkeys (`crossover.a16` alongside `current_crossover_preview.a15`)
  merge losslessly without dropping keys.
Does not modify any files on disk.
"""

from __future__ import annotations

import json
import sys
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace

SCRIPT_DIR = Path(__file__).resolve().parent
PAPER_DIR = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from bench_records import (
    assemble_bench_output,
    partition_derived_records,
    probe_host_environment,
)


def main() -> None:
    raw_text = (PAPER_DIR / "results_clean_bench.json").read_text(encoding="utf-8")
    data = json.loads(raw_text)
    hist_key = "legacy_historical_pre_even_dstar_derived"
    cur_key = "current_section6_table3_derived"
    unk_key = "unclassified_derived_records"
    tiers = ("tier_128_classical", "tier_128_pq")

    archive = data[hist_key]
    old = deepcopy(data)
    del old[hist_key], old[cur_key]
    for tk in tiers:
        old[tk]["evk_and_eval"] = deepcopy(archive[f"{tk}_evk_and_eval"])
    old["crossover"] = deepcopy(archive["crossover"])

    def stub_v2(a: int) -> dict:
        return {"schema_version": "section6_v2", "a": a, "D_star_2blk_acyc": 48}

    def run_sim(obj: dict, *, reuse_timings: bool, host_env: dict | None = None) -> dict:
        existing = partition_derived_records(json.loads(json.dumps(obj)))
        rows = []
        for idx, tk in enumerate(tiers):
            row = deepcopy(existing.get(tk, {})) if reuse_timings else {"sample": "new measurements"}
            row["current_evk_and_eval"] = stub_v2(11 + idx)
            rows.append(row)
        out = assemble_bench_output(
            existing,
            tier_cl128=rows[0],
            tier_pq128=rows[1],
            proto_n4=deepcopy(existing.get("prototype_n4", {})) if reuse_timings else {"sample": "new proto"},
            crossover_preview={f"a{a}": stub_v2(a) for a in (15, 16, 17)},
            reuse_timings=reuse_timings,
            host_env=host_env,
        )
        return json.loads(json.dumps(out))

    # 1. C15 8-way migration matrix
    for label, obj in [("unpartitioned", old), ("partitioned", data)]:
        for reuse in (True, False):
            for sync_first in (False, True):
                src = partition_derived_records(deepcopy(obj)) if sync_first else obj
                res = partition_derived_records(partition_derived_records(run_sim(src, reuse_timings=reuse)))
                assert all(res[hist_key][k] == v for k, v in archive.items() if k != "deprecated_note")
                assert [res[k]["current_evk_and_eval"]["D_star_2blk_acyc"] for k in tiers] == [48, 48]
    print("PASS C15: 8/8 migration paths preserve 4/4 historical snapshots and stabilize in two passes.")

    # 2. C15 future-schema quarantine and historical conflict preservation
    for deg in (24, 48):
        test = deepcopy(old)
        test[tiers[0]]["evk_and_eval"].update(schema_version="future", D_star_2blk=deg)
        test["crossover"]["other"] = {"schema_version": "future", "D_star_2blk": deg}
        for reuse in (True, False):
            res = partition_derived_records(run_sim(test, reuse_timings=reuse))
            assert res[unk_key][f"{tiers[0]}_evk_and_eval"] == test[tiers[0]]["evk_and_eval"]
            assert res[unk_key]["crossover"]["other"] == test["crossover"]["other"]

    test = deepcopy(data)
    test[tiers[0]]["evk_and_eval"] = dict(archive[f"{tiers[0]}_evk_and_eval"], variant="alternate")
    test["crossover"] = {"a14": dict(archive["crossover"]["a14"], variant="alternate")}
    res = partition_derived_records(run_sim(test, reuse_timings=False))
    assert res[hist_key][f"{tiers[0]}_evk_and_eval__conflict_1"]["variant"] == "alternate"
    assert res[hist_key]["crossover"]["a14__conflict_1"]["variant"] == "alternate"
    print("PASS C15: unknown future schemas quarantined and historical conflicts retained as __conflict_1.")

    # 3. C17 same-version v2 alias and subkey merge
    v2 = {"schema_version": "section6_v2", "a": 11, "D_star_2blk_acyc": 48}
    test = deepcopy(data)
    test[tiers[0]]["current_evk_and_eval"] = dict(v2, source="new")
    test[tiers[0]]["evk_and_eval"] = dict(v2, source="alias")
    test["current_crossover_preview"] = {"a15": dict(v2, a=15)}
    test["crossover"] = {"a16": dict(v2, a=16), "a15": dict(v2, a=15, note="alt15")}
    res = partition_derived_records(test)
    assert res[tiers[0]]["current_evk_and_eval"]["source"] == "new"
    assert res[tiers[0]]["current_evk_and_eval__conflict_1"]["source"] == "alias"
    assert res["current_crossover_preview"]["a15"]["a"] == 15
    assert res["current_crossover_preview"]["a16"]["a"] == 16
    assert res["current_crossover_preview"]["a15__conflict_1"]["note"] == "alt15"
    print("PASS C17: same-version v2 tier aliases and disjoint/conflicting crossover subkeys merge losslessly.")

    # 4. C16 three-way environment provenance test (Machine A reuse, Machine B fresh, no-prior unknown probe)
    mach_a = deepcopy(data)
    mach_a["environment"] = {
        "cpu": "MACHINE_A_CPU",
        "ram_gib": 64.0,
        "os": "MachineA OS 1.0",
        "python": "3.11.0",
        "numpy": "2.0.0",
        "threads": 1,
    }
    res_reuse = run_sim(mach_a, reuse_timings=True)
    assert res_reuse["environment"]["cpu"] == "MACHINE_A_CPU"
    assert res_reuse["environment"]["os"] == "MachineA OS 1.0"
    assert res_reuse[tiers[0]]["client_timings"] == mach_a[tiers[0]]["client_timings"]

    mach_b_env = probe_host_environment(
        ram_gib_fn=lambda: 128.0,
        platform_mod=SimpleNamespace(
            system=lambda: "Linux",
            release=lambda: "6.8",
            python_version=lambda: "3.12.9",
            processor=lambda: "MACHINE_B_CPU",
        ),
        numpy_version="2.4.0",
    )
    res_fresh = run_sim(mach_a, reuse_timings=False, host_env=mach_b_env)
    assert res_fresh[tiers[0]]["sample"] == "new measurements"
    assert res_fresh["environment"] == {
        "cpu": "MACHINE_B_CPU",
        "ram_gib": 128.0,
        "os": "Linux 6.8",
        "python": "3.12.9",
        "numpy": "2.4.0",
        "threads": 1,
    }

    synth_unprobed = probe_host_environment(
        ram_gib_fn=lambda: None,
        platform_mod=SimpleNamespace(
            system=lambda: "TEST",
            release=lambda: "NEW",
            python_version=lambda: "NEW",
        ),
        numpy_version="NEW",
    )
    res_empty = run_sim({}, reuse_timings=False, host_env=synth_unprobed)
    assert res_empty["environment"] == {
        "cpu": "unknown",
        "ram_gib": "unknown",
        "os": "TEST NEW",
        "python": "NEW",
        "numpy": "NEW",
        "threads": 1,
    }
    assert "Ryzen" not in json.dumps(res_empty["environment"])
    assert (PAPER_DIR / "results_clean_bench.json").read_text(encoding="utf-8") == raw_text
    print("PASS C16: reused timings keep Machine A env, fresh runs record Machine B env, missing probes mark 'unknown'.")


if __name__ == "__main__":
    main()

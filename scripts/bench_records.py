#!/usr/bin/env python3
"""Shared record-migration and environment-provenance helpers for RM-LevelHE scripts.

Ensures:
1. Lossless migration of unpartitioned legacy (`D_star_2blk == 24`), current (`section6_v2`),
   and unknown derived records with subkey-level merging and `__conflict_k` preservation.
2. Strict coupling between measured timings and their host environment:
   - `--refresh-analytics` (`reuse_timings=True`) preserves the archived measurement environment
     associated with the reused timings (marking missing fields `"unknown"`).
   - Fresh benchmark runs (`reuse_timings=False`) probe the current host directly and record
     `"unknown"` for any unprobed field, never inheriting stale host metadata or defaulting to
     a hardcoded CPU model.
"""

from __future__ import annotations

import ctypes
import os
import platform
import sys
from pathlib import Path


def get_ram_gib(os_mod=os) -> float | None:
    """Probe physical RAM in GiB using standard-library OS APIs, or return None if unavailable."""
    try:
        if getattr(os_mod, "name", "") == "nt":
            class MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong),
                    ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong),
                    ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong),
                    ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong),
                    ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("sullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]

            stat = MEMORYSTATUSEX()
            stat.dwLength = ctypes.sizeof(MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat)):
                gib = stat.ullTotalPhys / (1024.0 ** 3)
                return gib if gib > 0 else None
            return None

        if hasattr(os_mod, "sysconf"):
            names = getattr(os_mod, "sysconf_names", {})
            if "SC_PHYS_PAGES" in names and "SC_PAGE_SIZE" in names:
                pages = os_mod.sysconf("SC_PHYS_PAGES")
                page_sz = os_mod.sysconf("SC_PAGE_SIZE")
                if isinstance(pages, int) and isinstance(page_sz, int) and pages > 0 and page_sz > 0:
                    return (pages * page_sz) / (1024.0 ** 3)

        meminfo = Path("/proc/meminfo")
        if meminfo.is_file():
            for line in meminfo.read_text(encoding="utf-8", errors="ignore").splitlines():
                if line.startswith("MemTotal:"):
                    parts = line.split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        kib = int(parts[1])
                        if kib > 0:
                            return kib / (1024.0 ** 2)
    except Exception:
        return None
    return None


def probe_cpu_model(platform_mod=platform, os_mod=os) -> str:
    """Probe CPU model string without hardcoding any fallback machine name."""
    if platform_mod is not platform:
        proc_fn = getattr(platform_mod, "processor", None)
        if callable(proc_fn):
            val = str(proc_fn() or "").strip()
            return val if val else "unknown"
        return "unknown"

    try:
        if getattr(os_mod, "name", "") == "nt":
            try:
                import winreg

                with winreg.OpenKey(
                    winreg.HKEY_LOCAL_MACHINE,
                    r"HARDWARE\DESCRIPTION\System\CentralProcessor\0",
                ) as key:
                    val, _ = winreg.QueryValueEx(key, "ProcessorNameString")
                    if isinstance(val, str) and val.strip():
                        return val.strip()
            except Exception:
                pass
        else:
            cpuinfo = Path("/proc/cpuinfo")
            if cpuinfo.is_file():
                for line in cpuinfo.read_text(encoding="utf-8", errors="ignore").splitlines():
                    if ":" in line and line.split(":", 1)[0].strip().lower() == "model name":
                        val = line.split(":", 1)[1].strip()
                        if val:
                            return val
        proc_fn = getattr(platform_mod, "processor", None)
        if callable(proc_fn):
            val = str(proc_fn() or "").strip()
            if val:
                return val
    except Exception:
        pass
    return "unknown"


def probe_os_name(platform_mod=platform) -> str:
    """Probe operating system name and release, returning 'unknown' if unavailable."""
    try:
        sys_fn = getattr(platform_mod, "system", None)
        rel_fn = getattr(platform_mod, "release", None)
        sys_name = str(sys_fn() or "").strip() if callable(sys_fn) else ""
        rel = str(rel_fn() or "").strip() if callable(rel_fn) else ""
        if (
            platform_mod is platform
            and sys_name == "Windows"
            and rel == "10"
            and hasattr(sys, "getwindowsversion")
        ):
            try:
                if sys.getwindowsversion().build >= 22000:
                    rel = "11"
            except Exception:
                pass
        combined = f"{sys_name} {rel}".strip()
        return combined if combined else "unknown"
    except Exception:
        return "unknown"


def normalize_environment_record(env_obj: object) -> dict[str, object]:
    """Ensure all standard environment fields exist, marking missing fields 'unknown'."""
    src = env_obj if isinstance(env_obj, dict) else {}
    cpu_raw = src.get("cpu")
    cpu = str(cpu_raw).strip() if isinstance(cpu_raw, str) and cpu_raw.strip() else "unknown"

    ram_raw = src.get("ram_gib")
    if isinstance(ram_raw, (int, float)) and not isinstance(ram_raw, bool) and float(ram_raw) > 0:
        ram_gib: float | str = round(float(ram_raw), 1)
    else:
        ram_gib = "unknown"

    os_raw = src.get("os")
    os_name = str(os_raw).strip() if isinstance(os_raw, str) and os_raw.strip() else "unknown"

    py_raw = src.get("python")
    py_ver = str(py_raw).strip() if isinstance(py_raw, str) and py_raw.strip() else "unknown"

    np_raw = src.get("numpy")
    np_ver = str(np_raw).strip() if isinstance(np_raw, str) and np_raw.strip() else "unknown"

    thr_raw = src.get("threads")
    threads: int | str
    if isinstance(thr_raw, int) and not isinstance(thr_raw, bool) and thr_raw > 0:
        threads = thr_raw
    else:
        threads = "unknown"

    out = {
        "cpu": cpu,
        "ram_gib": ram_gib,
        "os": os_name,
        "python": py_ver,
        "numpy": np_ver,
        "threads": threads,
    }
    for extra_k, extra_v in src.items():
        if extra_k not in out:
            out[extra_k] = extra_v
    return out


def probe_host_environment(
    *,
    ram_gib_fn=get_ram_gib,
    platform_mod=platform,
    numpy_version: str | None = None,
    cpu_probe_fn=None,
    threads: int = 1,
) -> dict[str, object]:
    """Probe current host hardware/software metadata for a fresh timing run."""
    cpu = (
        str(cpu_probe_fn() or "").strip()
        if callable(cpu_probe_fn)
        else probe_cpu_model(platform_mod=platform_mod)
    ) or "unknown"

    try:
        ram_val = ram_gib_fn() if callable(ram_gib_fn) else None
    except Exception:
        ram_val = None
    ram_gib: float | str
    if isinstance(ram_val, (int, float)) and not isinstance(ram_val, bool) and float(ram_val) > 0:
        ram_gib = round(float(ram_val), 1)
    else:
        ram_gib = "unknown"

    py_fn = getattr(platform_mod, "python_version", None)
    try:
        py_ver = str(py_fn() or "").strip() if callable(py_fn) else ""
    except Exception:
        py_ver = ""

    return normalize_environment_record(
        {
            "cpu": cpu,
            "ram_gib": ram_gib,
            "os": probe_os_name(platform_mod=platform_mod),
            "python": py_ver or "unknown",
            "numpy": (numpy_version or "").strip() or "unknown",
            "threads": threads,
        }
    )


def partition_derived_records(cb: dict) -> dict:
    """Classify and losslessly merge unpartitioned derived fields in-place."""
    def _is_legacy_v1_record(rec: object) -> bool:
        return (
            isinstance(rec, dict)
            and "schema_version" not in rec
            and rec.get("D_star_2blk") == 24
            and "D_star_2blk_acyc" not in rec
            and {"a", "n", "D_star", "D_star_2blk"}.issubset(rec.keys())
        )

    def _is_current_v2_record(rec: object) -> bool:
        return isinstance(rec, dict) and (
            rec.get("schema_version") == "section6_v2"
            or ("schema_version" not in rec and "D_star_2blk_acyc" in rec)
        )

    def _put_preserve(dest: dict, key: str, val: object) -> None:
        if key not in dest:
            dest[key] = val
        elif dest[key] != val:
            idx = 1
            while f"{key}__conflict_{idx}" in dest and dest[f"{key}__conflict_{idx}"] != val:
                idx += 1
            dest[f"{key}__conflict_{idx}"] = val

    legacy_raw = dict(cb.get("legacy_historical_pre_even_dstar_derived", {}))
    legacy_note = legacy_raw.pop(
        "deprecated_note",
        "Archived pre-revision analytical snapshot from the original client-timing benchmark session "
        "(verified unversioned D_star_2blk == 24; superseded by current_section6_table3_derived).",
    )
    unclassified = dict(cb.get("unclassified_derived_records", {}))

    for tier_key, arch_key in [
        ("tier_128_classical", "tier_128_classical_evk_and_eval"),
        ("tier_128_pq", "tier_128_pq_evk_and_eval"),
    ]:
        tier_obj = cb.get(tier_key, {})
        if isinstance(tier_obj, dict) and "evk_and_eval" in tier_obj:
            cand = tier_obj.pop("evk_and_eval")
            if _is_legacy_v1_record(cand):
                _put_preserve(legacy_raw, arch_key, cand)
            elif _is_current_v2_record(cand):
                _put_preserve(tier_obj, "current_evk_and_eval", cand)
            else:
                _put_preserve(unclassified, arch_key, cand)

    if "crossover" in cb:
        cross_obj = cb.pop("crossover")
        if isinstance(cross_obj, dict) and cross_obj:
            for ck, cv in cross_obj.items():
                if _is_legacy_v1_record(cv):
                    if "crossover" not in legacy_raw:
                        legacy_raw["crossover"] = {ck: cv}
                    elif isinstance(legacy_raw["crossover"], dict):
                        _put_preserve(legacy_raw["crossover"], ck, cv)
                    else:
                        _put_preserve(unclassified, f"crossover_{ck}", cv)
                elif _is_current_v2_record(cv):
                    if "current_crossover_preview" not in cb:
                        cb["current_crossover_preview"] = {ck: cv}
                    elif isinstance(cb["current_crossover_preview"], dict):
                        _put_preserve(cb["current_crossover_preview"], ck, cv)
                    else:
                        _put_preserve(unclassified, f"crossover_{ck}", cv)
                else:
                    sub = unclassified.setdefault("crossover", {})
                    if isinstance(sub, dict):
                        _put_preserve(sub, ck, cv)
                    else:
                        _put_preserve(unclassified, f"crossover_{ck}", cv)
        else:
            _put_preserve(unclassified, "crossover", cross_obj)

    if legacy_raw:
        cb["legacy_historical_pre_even_dstar_derived"] = {
            "deprecated_note": legacy_note,
            **legacy_raw,
        }
    if unclassified:
        cb["unclassified_derived_records"] = unclassified
    return cb


def assemble_bench_output(
    existing: dict,
    *,
    tier_cl128: dict,
    tier_pq128: dict,
    proto_n4: dict,
    crossover_preview: dict,
    reuse_timings: bool,
    host_env: dict | None = None,
) -> dict:
    """Assemble results_clean_bench.json keeping timings paired with their measurement host."""
    if reuse_timings:
        env_record = normalize_environment_record(existing.get("environment"))
    else:
        env_record = normalize_environment_record(
            host_env if host_env is not None else probe_host_environment()
        )

    out: dict = {
        "environment": env_record,
        "tier_128_classical": tier_cl128,
        "tier_128_pq": tier_pq128,
        "current_crossover_preview": crossover_preview,
        "prototype_n4": proto_n4,
    }
    for carry_key in (
        "current_section6_table3_derived",
        "legacy_historical_pre_even_dstar_derived",
        "unclassified_derived_records",
    ):
        if carry_key in existing:
            out[carry_key] = existing[carry_key]
    return out

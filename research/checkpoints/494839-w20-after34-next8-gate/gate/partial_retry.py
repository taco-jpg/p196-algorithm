#!/usr/bin/env python3
"""Restore five authenticated, unreplayed objects from retained Git byte copies.

Source-bound metadata preserves the original191 foundation, five exact compile
costs, three completed failures and the separate earlier zero-success history.
Only35 absent selected outputs are written. This helper has no archive/native
process, prior payload reader, object-key calculation or ledger writer.
"""
import hashlib
import json
import math
import os
from pathlib import Path
import re
import runpy
import sys

ORIGINAL = "3e36ce14f11d820bb007aa9d0bc205b637c10dfd"
RUN_ID = 51848750338
JOB_ID = 160296357412
REUSED = frozenset(["P196.W20ScalarT240.Terminal14SecondLowerBound","P196.W20ScalarT240.Terminal16BadFourCells","P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut","P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut","P196.W20ScalarT240.Terminal31Phase36FifteenProfile"])
FAILED = frozenset(["P196.W20ScalarT240.Terminal16ElevenFiveThreeCut","P196.W20ScalarT240.Terminal16ElevenFiveTwelveTailCut","P196.W20ScalarT240.Terminal16ElevenFourteenOneCut"])
OBJECT_KEYS = {
    "P196.W20ScalarT240.Terminal14SecondLowerBound": "fd6a726a5b3faaf543aef5836462bdf6800b6a3e8d1fd2def069f0461061eaf3",
    "P196.W20ScalarT240.Terminal16BadFourCells": "c02817241f79c28ef08382cbdb383dbe4c01b02bea4ebfd11beb78e05750a1bf",
    "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut": "008eb3b38712907103e894a156c4acf98c528327ac93a858f9c6f8ec2bcea6cf",
    "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut": "edcf30830fbc9f4cf6fc74a2147fd9e69b3260fc92399f6c88e2d90abf866c65",
    "P196.W20ScalarT240.Terminal31Phase36FifteenProfile": "9e5df4da527d5021454aad5481bddbb047634e6ac4df488e381de4315d939ad7"
}
COMPILE_SECONDS = {
    "P196.W20ScalarT240.Terminal14SecondLowerBound": 2.380317488000003,
    "P196.W20ScalarT240.Terminal16BadFourCells": 11.183795778000047,
    "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut": 30.20799748799999,
    "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut": 11.625918410999986,
    "P196.W20ScalarT240.Terminal31Phase36FifteenProfile": 14.172818401000029
}
FAILED_SECONDS = {
    "P196.W20ScalarT240.Terminal16ElevenFiveThreeCut": 141.78403843599995,
    "P196.W20ScalarT240.Terminal16ElevenFiveTwelveTailCut": 7.440385356999968,
    "P196.W20ScalarT240.Terminal16ElevenFourteenOneCut": 16.61471113999994
}
EARLIER_FAILURE = json.loads(r'''{
  "acceptance_inferred": false,
  "active_target": {
    "capture": {
      "command": [
        "lake",
        "build",
        "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut"
      ],
      "elapsed_wall_seconds": 1200.0694691079998,
      "finished_boot_seconds": 1966.075416452,
      "full_capture": false,
      "pid": 7053,
      "returncode": null,
      "started_boot_seconds": 766.005947344,
      "status": "running",
      "stderr": {
        "bytes": 0,
        "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut.stderr.log",
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
      },
      "stdout": {
        "bytes": 15040,
        "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut.stdout.log",
        "sha256": "03d22f2896aed4e42030de5193792419a3157728eadd9e07989daa06efee0964"
      },
      "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    },
    "layer": 0,
    "module": "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut",
    "reason": "fresh-selected-source",
    "selected_dependencies": [],
    "status": "running"
  },
  "actual_interrupted_module": "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut",
  "actual_interrupted_source_pin": {
    "bytes": 18680,
    "git_blob": "7e26d7a4faefe1bece13c7b72ad9b07776128595",
    "sha256": "696ec3ca3875dd262b7baf4bd68f29e031706f0f6b792ed2f17a96b30311cd05"
  },
  "actual_module_totals_seconds": {
    "P196.W20ScalarT240.Terminal14SecondLowerBound": 1.2501560959999551,
    "P196.W20ScalarT240.Terminal16BadFourCells": 5.5996389770000405,
    "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut": 17.778438804000075,
    "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut": 1200.1507099110001
  },
  "actual_resource_violations": [
    {
      "elapsed_seconds": 1200.015214842,
      "kind": "invocation_wall_limit",
      "kind_detail": "compile",
      "monitor_elapsed_seconds": 1233.5434602349999,
      "observed_at_utc": "2026-12-25T20:03:11.591316+00:00",
      "pid": 7059,
      "target": "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut"
    }
  ],
  "artifact_bytes": 3605705,
  "artifact_id": 17868579636,
  "artifact_sha256": "2dcbeda0fcbe2654294baf9fccc63f8671406381b4dd4591475da94fb3ae2c0d",
  "canonical_started": false,
  "completed_rows": [
    {
      "capture": {
        "command": [
          "lake",
          "build",
          "P196.W20ScalarT240.Terminal14SecondLowerBound"
        ],
        "elapsed_wall_seconds": 9.367586354999958,
        "finished_boot_seconds": 742.165555718,
        "full_capture": true,
        "pid": 6999,
        "returncode": 1,
        "started_boot_seconds": 732.797969363,
        "status": "returned",
        "stderr": {
          "bytes": 184,
          "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal14SecondLowerBound.stderr.log",
          "sha256": "39e85f298b38b1d6c81d89c7f9522682f3902d34be3a5be687eb9818b7a7d244"
        },
        "stdout": {
          "bytes": 27810,
          "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal14SecondLowerBound.stdout.log",
          "sha256": "142232e12b9b4024f28125af81588860c004a3cb1b9c140e575225297e08cc64"
        },
        "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
      },
      "command": [
        "lake",
        "build",
        "P196.W20ScalarT240.Terminal14SecondLowerBound"
      ],
      "layer": 0,
      "module": "P196.W20ScalarT240.Terminal14SecondLowerBound",
      "reason": "fresh-selected-source",
      "returncode": 1,
      "selected_dependencies": [],
      "status": "prebuild-failed"
    },
    {
      "capture": {
        "command": [
          "lake",
          "build",
          "P196.W20ScalarT240.Terminal16BadFourCells"
        ],
        "elapsed_wall_seconds": 5.683849870000017,
        "finished_boot_seconds": 748.137843322,
        "full_capture": true,
        "pid": 7022,
        "returncode": 1,
        "started_boot_seconds": 742.453993452,
        "status": "returned",
        "stderr": {
          "bytes": 20,
          "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal16BadFourCells.stderr.log",
          "sha256": "c4a27db198c4d8632369ee6102944ef46e83c20d685f7c17a6aaff9cfcfc710f"
        },
        "stdout": {
          "bytes": 27965,
          "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal16BadFourCells.stdout.log",
          "sha256": "551b9f146c04fbd9cd6f9df80ff5149ad0362d089511bd901d87cd59d9f7e496"
        },
        "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
      },
      "command": [
        "lake",
        "build",
        "P196.W20ScalarT240.Terminal16BadFourCells"
      ],
      "layer": 0,
      "module": "P196.W20ScalarT240.Terminal16BadFourCells",
      "reason": "fresh-selected-source",
      "returncode": 1,
      "selected_dependencies": [],
      "status": "prebuild-failed"
    },
    {
      "capture": {
        "command": [
          "lake",
          "build",
          "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut"
        ],
        "elapsed_wall_seconds": 17.85624415299992,
        "finished_boot_seconds": 766.000114052,
        "full_capture": true,
        "pid": 7038,
        "returncode": 1,
        "started_boot_seconds": 748.143869899,
        "status": "returned",
        "stderr": {
          "bytes": 20,
          "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut.stderr.log",
          "sha256": "c4a27db198c4d8632369ee6102944ef46e83c20d685f7c17a6aaff9cfcfc710f"
        },
        "stdout": {
          "bytes": 19090,
          "path": "/home/runner/work/_temp/w20-prebuild-logs/P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut.stdout.log",
          "sha256": "526be150580c8b25a0843575f010ca47ac9445442a947b0f2b0b31de33766fc5"
        },
        "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
      },
      "command": [
        "lake",
        "build",
        "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut"
      ],
      "layer": 0,
      "module": "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut",
      "reason": "fresh-selected-source",
      "returncode": 1,
      "selected_dependencies": [],
      "status": "prebuild-failed"
    }
  ],
  "connector_file_id": "file_0000000056c091f7b5363c8eba9d033d",
  "elapsed_seconds": 0.9289769210008672,
  "errors": [
    {
      "message": "Monitor termination signal 15",
      "type": "InterruptedError"
    }
  ],
  "inner_passes": 0,
  "ledger_modified": false,
  "limits": {
    "virtual_memory_bytes": 2147483648,
    "wall_seconds": 120
  },
  "native_invocations": [
    {
      "command": [
        "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
        "././././P196/W20ScalarT240/Terminal14SecondLowerBound.lean",
        "-R",
        "./././.",
        "-o",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.olean",
        "-i",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.ilean",
        "-c",
        "././.lake/build/ir/P196/W20ScalarT240/Terminal14SecondLowerBound.c",
        "--json"
      ],
      "elapsed_seconds": 1.2501560959999551,
      "end_boot_seconds": 742.120156096,
      "end_observed_at_utc": "2026-12-25T19:42:47.654796+00:00",
      "end_reason": "first-absent-zombie-or-non-lean-sample",
      "executable": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
      "first_observed_at_utc": "2026-12-25T19:42:46.469340+00:00",
      "index": 0,
      "kind": "compile",
      "last_observed_at_utc": "2026-12-25T19:42:47.548529+00:00",
      "max_observed_kernel_rss_peak_bytes": 476299264,
      "max_observed_kernel_vm_peak_bytes": 1972715520,
      "max_observed_os_threads": 7,
      "max_sampled_rss_bytes": 476176384,
      "max_sampled_virtual_bytes": 1972715520,
      "mode": "compiler",
      "module": "P196.W20ScalarT240.Terminal14SecondLowerBound",
      "pid": 7014,
      "process_start_ticks": 74087,
      "samples": 11,
      "source_file": "/home/runner/work/p196-algorithm/p196-algorithm/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.lean",
      "start_basis": "process-birth-ticks",
      "start_boot_seconds": 740.87,
      "target_key": "P196.W20ScalarT240.Terminal14SecondLowerBound",
      "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    },
    {
      "command": [
        "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
        "././././P196/W20ScalarT240/Terminal16BadFourCells.lean",
        "-R",
        "./././.",
        "-o",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.olean",
        "-i",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.ilean",
        "-c",
        "././.lake/build/ir/P196/W20ScalarT240/Terminal16BadFourCells.c",
        "--json"
      ],
      "elapsed_seconds": 5.5996389770000405,
      "end_boot_seconds": 748.129638977,
      "end_observed_at_utc": "2026-12-25T19:42:53.664134+00:00",
      "end_reason": "first-absent-zombie-or-non-lean-sample",
      "executable": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
      "first_observed_at_utc": "2026-12-25T19:42:48.091843+00:00",
      "index": 1,
      "kind": "compile",
      "last_observed_at_utc": "2026-12-25T19:42:53.558909+00:00",
      "max_observed_kernel_rss_peak_bytes": 550588416,
      "max_observed_kernel_vm_peak_bytes": 2039812096,
      "max_observed_os_threads": 7,
      "max_sampled_rss_bytes": 550469632,
      "max_sampled_virtual_bytes": 1972715520,
      "mode": "compiler",
      "module": "P196.W20ScalarT240.Terminal16BadFourCells",
      "pid": 7028,
      "process_start_ticks": 74253,
      "samples": 51,
      "source_file": "/home/runner/work/p196-algorithm/p196-algorithm/lean/P196/W20ScalarT240/Terminal16BadFourCells.lean",
      "start_basis": "process-birth-ticks",
      "start_boot_seconds": 742.53,
      "target_key": "P196.W20ScalarT240.Terminal16BadFourCells",
      "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    },
    {
      "command": [
        "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
        "././././P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.lean",
        "-R",
        "./././.",
        "-o",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.olean",
        "-i",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.ilean",
        "-c",
        "././.lake/build/ir/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.c",
        "--json"
      ],
      "elapsed_seconds": 17.778438804000075,
      "end_boot_seconds": 765.958438804,
      "end_observed_at_utc": "2026-12-25T19:43:11.492861+00:00",
      "end_reason": "first-absent-zombie-or-non-lean-sample",
      "executable": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
      "first_observed_at_utc": "2026-12-25T19:42:53.770575+00:00",
      "index": 2,
      "kind": "compile",
      "last_observed_at_utc": "2026-12-25T19:43:11.386696+00:00",
      "max_observed_kernel_rss_peak_bytes": 1273880576,
      "max_observed_kernel_vm_peak_bytes": 1964564480,
      "max_observed_os_threads": 7,
      "max_sampled_rss_bytes": 1273671680,
      "max_sampled_virtual_bytes": 1964564480,
      "mode": "compiler",
      "module": "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut",
      "pid": 7044,
      "process_start_ticks": 74818,
      "samples": 166,
      "source_file": "/home/runner/work/p196-algorithm/p196-algorithm/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.lean",
      "start_basis": "process-birth-ticks",
      "start_boot_seconds": 748.18,
      "target_key": "P196.W20ScalarT240.Terminal16ElevenFourteenTwelveCut",
      "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    },
    {
      "command": [
        "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
        "././././P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.lean",
        "-R",
        "./././.",
        "-o",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.olean",
        "-i",
        "././.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.ilean",
        "-c",
        "././.lake/build/ir/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.c",
        "--json"
      ],
      "elapsed_seconds": 1200.1507099110001,
      "end_boot_seconds": 1966.190709911,
      "end_observed_at_utc": "2026-12-25T20:03:11.721756+00:00",
      "end_reason": "monitor-finalization",
      "executable": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean",
      "first_observed_at_utc": "2026-12-25T19:43:11.599515+00:00",
      "index": 3,
      "kind": "compile",
      "last_observed_at_utc": "2026-12-25T20:03:11.591144+00:00",
      "max_observed_kernel_rss_peak_bytes": 2233384960,
      "max_observed_kernel_vm_peak_bytes": 3038306304,
      "max_observed_os_threads": 7,
      "max_sampled_rss_bytes": 2232958976,
      "max_sampled_virtual_bytes": 3038306304,
      "mode": "compiler",
      "module": "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut",
      "pid": 7059,
      "process_start_ticks": 76604,
      "samples": 11296,
      "source_file": "/home/runner/work/p196-algorithm/p196-algorithm/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.lean",
      "start_basis": "process-birth-ticks",
      "start_boot_seconds": 766.04,
      "target_key": "P196.W20ScalarT240.Terminal16TwoFourteenThreeTailCut",
      "working_directory": "/home/runner/work/p196-algorithm/p196-algorithm/lean"
    }
  ],
  "new_keys_computed": 0,
  "new_objects_authenticated": false,
  "original_artifact_acquisitions": 1,
  "original_job_id": 160260021169,
  "original_run_id": 51837402426,
  "outer_members": 51,
  "outer_passes": 1,
  "partial_zip_acquired": false,
  "prebuild_receipt": {
    "bytes": 666658,
    "git_blob": "e00d676be2ab50a6039725d61830af5af3176ea8",
    "local_path": "/workspace/scratch/494839441414/runtime_next8_51837402426_custody/inspection/outer/_temp/w20-prebuild-verification.json.bin",
    "original_path": "_temp/w20-prebuild-verification.json",
    "sha256": "4a4b514b99136aa20f91114fda34ff50a766ab10a8adf6a94337c4fd21c4e9e9"
  },
  "prebuild_status": "DRIVER_FAILED",
  "resource_receipt": {
    "bytes": 706369,
    "git_blob": "2e9febc8f737ec878685bf42900e4cee503b6d7d",
    "local_path": "/workspace/scratch/494839441414/runtime_next8_51837402426_custody/inspection/outer/_temp/w20-resource-monitor.json.bin",
    "original_path": "_temp/w20-resource-monitor.json",
    "sha256": "f173ad0adf5fa991c432ff79d01ef1bb18a7826d77fe42358b15ff24ea1dbf20"
  },
  "schema": "p196-original-evidence-outer-authentication-v1",
  "source_commit": "d38dc109b204cd2f3b33c71e243ef04d9c7a75e5",
  "status": "ORIGINAL_EVIDENCE_OUTER_AUTHENTICATED"
}''')
FOUNDATION_SHA256 = "09daaf0a55a4323a4781cff11d06c40d7b92886f1e23877f72db69eb42b2e659"
FOUNDATION_INPUT_SHA256 = "73c21fee947ffe23d2979ecaa7d960a5e63d65400c7bfbbffc1e01979976a81a"
RETENTION_ROOT = "research/checkpoints/494839-w20-after34-next8-gate/failure/51848750338/partial"
STAGING = "w20-partial-retry-original"
REPORT = "w20-partial-retry-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
INPUT_SCHEMA = "p196-after34-next8-five-unreplayed-inputs-v1"
MATERIALIZED_SCHEMA = "p196-after34-next8-five-git-bytes-materialized-v1"
COUNTS = dict(selected_modules=8, projects=8, endpoints=8,
              foundation_modules=191, reused_unreplayed_modules=5,
              preserved_modules=196, preserved_outputs=1372, prebuild_modules=3,
              expected_canonical_first_replays=8, expected_final_ledger_entries=6647)
RAW_NAMES = ["INPUTS.json","w20-prebuild-verification.json","w20-resource-monitor.json","w20-downstream-cache-binding.json","w20-foundation191-intake.json"]
RECORD_NAMES = ["AUTHENTICATION.json","NEW_OBJECTS.json","NEW_OBJECT_RESOURCES.json","NEW_OUTPUT_FILES.json","OBJECT_INVENTORY.json","OBJECT_RESOURCES.json","CURRENT_FAILED_SOURCE_HISTORY.json","INNER_PASS.json","EARLIER_SELECTED_SOURCE_FAILURE.json","EARLIER_SOURCE_REPAIR_MAP.json","FAILED_SOURCE_HISTORY.json"]
IMMUTABLE = json.loads(r'''{
  "raw/INPUTS.json": {
    "bytes": 528663,
    "git_blob": "ff3f01a8d90c603f550c1cab2413607f3ec33d47",
    "sha256": "49764d790787ac540b0a430ccd7dfd01cf832aa2088760d4b312b062dac61526"
  },
  "raw/w20-prebuild-verification.json": {
    "bytes": 680896,
    "git_blob": "11d0a98b4cc9320cc32e5d062d0689568d6ec21b",
    "sha256": "537c9ffd577e84e236a263278572f2ce202c92fee4242027e4e3fd5c942f1f52"
  },
  "raw/w20-resource-monitor.json": {
    "bytes": 713500,
    "git_blob": "6443dcde97f32eda857f8b60299a7268bd5d05b4",
    "sha256": "00e01a97d43b8b2122a3bfad08e8100e7a876a1599b9ebbde2cb70b4824cb150"
  },
  "raw/w20-downstream-cache-binding.json": {
    "bytes": 1449400,
    "git_blob": "996fcf287b7c654e5436dd52d7960d895ec0619b",
    "sha256": "c3a70168b41b8b41eeb6e91ec01199a02b03f7ca4e196b3d32f579df22117d7a"
  },
  "raw/w20-foundation191-intake.json": {
    "bytes": 1462183,
    "git_blob": "3c7e6bb7c858da6163331db6266ad596d96aa9df",
    "sha256": "229e62c7bd7249be8037326f2fa3bb24568626bf1b75111f11c36eaf3fd5f659"
  },
  "records/AUTHENTICATION.json": {
    "bytes": 30231,
    "git_blob": "003966db403a26ace1926373b0e8ce9fed21c26a",
    "sha256": "2f30d15614d396f64f768b103dcd4246c73a3c167ab8bf8aa90204e86fcd1480"
  },
  "records/NEW_OBJECTS.json": {
    "bytes": 5517,
    "git_blob": "08636ced44feffef08ce0dc2413b82584888417e",
    "sha256": "42cdd3bafe1d0b0085e2f2f929ec41864c12ba8e1b8b599b279b02a7b9b43f81"
  },
  "records/NEW_OBJECT_RESOURCES.json": {
    "bytes": 14523,
    "git_blob": "c9f9606dc81392bf9a8e28f2d2af1e186946238f",
    "sha256": "5e4c8c622e5d39c19e0e89537b5bd103e5289f7dac495a91608ee8faefed78bf"
  },
  "records/NEW_OUTPUT_FILES.json": {
    "bytes": 8817,
    "git_blob": "270db8f152efcb8136fbc8a9a0230acfc34b777c",
    "sha256": "6677b265cf057b636e2e6477d9faff653589fb9bcb6e6d3d51719fa27b95796e"
  },
  "records/OBJECT_INVENTORY.json": {
    "bytes": 157118,
    "git_blob": "dcfb0f1a64ffbbbbbe3e1d1ab4bf0c28b9c1fc5f",
    "sha256": "f471a155d4d0ef4f3f3911875aefdfa3aea4693a9db450cddd039d541d68f441"
  },
  "records/OBJECT_RESOURCES.json": {
    "bytes": 650332,
    "git_blob": "6b5b38ee3935b799b2f8d9a2251d9f5df2cd71d9",
    "sha256": "1e770c730811082270fa55910b4428a7836167770d857323d794c2af4940c4e8"
  },
  "records/CURRENT_FAILED_SOURCE_HISTORY.json": {
    "bytes": 16856,
    "git_blob": "c9f7c2c7a148ec6a5735e25f5d9089b84298330b",
    "sha256": "0e77f647e5d58064380d9b00f3d4c853bdb87a3cc417be3e86102ac1cb307b97"
  },
  "records/INNER_PASS.json": {
    "bytes": 210,
    "git_blob": "e114e79dbf8c817ebc8a996a43a5d02326a37cf3",
    "sha256": "509a98916f1046e3174b0935948faf4b70c33ea11efd02b371b199f54f4e8902"
  },
  "records/EARLIER_SELECTED_SOURCE_FAILURE.json": {
    "bytes": 15330,
    "git_blob": "ec41baf9c3139929cdc8837feda7784906ee5f2b",
    "sha256": "7cdd8c184101eb2606b57dbb26c985573cebc111caef127b940eefb2b2b56b6c"
  },
  "records/EARLIER_SOURCE_REPAIR_MAP.json": {
    "bytes": 37075,
    "git_blob": "f06e2879039d5372ebd10eee008a2c92834c2cea",
    "sha256": "9abdfda28f0e45ada577bd25e94f60d771aa64ae87c2584d9daf27dd0cca2112"
  },
  "records/FAILED_SOURCE_HISTORY.json": {
    "bytes": 18755,
    "git_blob": "db2b2939005aae03f2e108b9aa70c291360d1e01",
    "sha256": "96ef08f4fbfb21182c40b05d6dedff75a92911335f5066d60825aa72fb8b07b5"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal14SecondLowerBound.c": {
    "bytes": 2075,
    "git_blob": "18a3d9626e6b092d5400f5f2d9eaba24b528cd58",
    "sha256": "40b00ec460b70e2039eb8fd67c55c183aeb8a7676c413838fa42e7df0873cbff"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal14SecondLowerBound.c.hash": {
    "bytes": 19,
    "git_blob": "d6d7137b83acf7c6059229f9b3637231bf4e80af",
    "sha256": "ea93668ba7e44c1ac673861a1d1aa07ff30c15306a232e1c9a633096248212bf"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16BadFourCells.c": {
    "bytes": 2067,
    "git_blob": "93fb382913b5c3bf8a7c27fea5fb08fef323b0df",
    "sha256": "e4b2b04493e9c0c6582f2755c8a667f2f1c506a9582a99db7da6d8dc8ed90736"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16BadFourCells.c.hash": {
    "bytes": 17,
    "git_blob": "1b1b95c0dbe8e9298122c1f7b9655b8f844804d4",
    "sha256": "88c56046143b0c93b79b93278f989fe06570875a9e003b07ec76ccc2f1c3bac7"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.c": {
    "bytes": 2119,
    "git_blob": "3edd6fa876d16d7f1ad9daf026d8632b3e1f6ce3",
    "sha256": "c91c7501464afc3d3e734e6ceede15e9cb734bb41e1ec50729978fa26e4a85bf"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.c.hash": {
    "bytes": 19,
    "git_blob": "633508557dd458b22fd503ccd68bff10f0d5b202",
    "sha256": "fd3e6c223ae91b435750d5586cbc1cb422028016561270d360bd92d85c008422"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.c": {
    "bytes": 2119,
    "git_blob": "f0d8d698e7e499b7128df6561f1cf19c2b9323db",
    "sha256": "98f8c6d91560cff9837607764155a60e0f0abd5d4c593ee252df94845a265f33"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.c.hash": {
    "bytes": 20,
    "git_blob": "05797ce5833403f82034ecab56753ab08e2ec462",
    "sha256": "f9e91193f1dbdea401d5362fc5dad5c1db2277590c77de52522d15b71b079013"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.c": {
    "bytes": 2409,
    "git_blob": "de594c007f01982cc09128a68201d7608101158b",
    "sha256": "705c795bff55681e340c09a1d228e86def46f9257257c2436c4db2205f6f0b4b"
  },
  "outputs/lean/.lake/build/ir/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.c.hash": {
    "bytes": 20,
    "git_blob": "6db767d95cf6e305b9d910ad453df3ae6bee10c1",
    "sha256": "1edb5fc129bd514cc1ec2eef25f2ed3f4bbc16ae4e333fd2abcf629f3194a163"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.ilean": {
    "bytes": 25693,
    "git_blob": "d7b40d476fc97ad1117d958bf2d4f3ec1312c09a",
    "sha256": "d0c5fd558e0bfdf3b29777e3281effccd19e968a39af8115b071127f4f6e9684"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.ilean.hash": {
    "bytes": 20,
    "git_blob": "536ef77c7748ad349abb0887f2b09dec50046a95",
    "sha256": "07ea1124ee5a05466025c78683ac105df40cef4d3babe86b9770f9eea4f502e0"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.olean": {
    "bytes": 784744,
    "git_blob": "fb2f525f074cccbf8a9b94810b5ba468baef4dd2",
    "sha256": "757010b22483e9f33d9e3430e082304df79164f06c81b6cf813ac75d0da0245f"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.olean.hash": {
    "bytes": 19,
    "git_blob": "8734adc2bee64b549217d73f30239efe1d746678",
    "sha256": "1020f07b7c844477e6cc466a1a82f72603f3f2984b0bccedf4116823a44e4903"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.trace": {
    "bytes": 739,
    "git_blob": "1607ddc6a2a3a57b0c51603e0ba87f9bad159da7",
    "sha256": "43b4a4aaeaaa74287a721cf8edd5752c3ab57ed6b07cea7d6613fef0392243c9"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.ilean": {
    "bytes": 31882,
    "git_blob": "9240c5e9fc51b01bcc5a07cbc743c566da42aa13",
    "sha256": "6f9c3d122f66b6c87db73df993b2a15b0d48ae2b2a876f385426a316f492201f"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.ilean.hash": {
    "bytes": 19,
    "git_blob": "a7e1f048f09818405dfad44337aa1e2a9bd3cf27",
    "sha256": "aa6ae2e4b052f0c545c52c166477b31a7b24d632d29d0aa9a3a9fa68fcbd7c90"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.olean": {
    "bytes": 2521224,
    "git_blob": "7ebaeddfb101c9bef0fb874887c95e21c0a6c57e",
    "sha256": "5b6782ffea95f318135e89d0ca7fa17326019491815c398730367e3ac024fd8c"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.olean.hash": {
    "bytes": 20,
    "git_blob": "fa43284a2bdd2d007fb8353212a35862cc4856fe",
    "sha256": "6e213792c49878390fa838b867a8d2fdf540764d4f38ec39ade5c5801841d838"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.trace": {
    "bytes": 725,
    "git_blob": "322ad0a03eeed718cec298a2470366ef6f0a4f72",
    "sha256": "f181eafbe5ca3926595ba94c3e7ee3d9cc3ad054d30f31b83fe5ea441402ccb5"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.ilean": {
    "bytes": 48153,
    "git_blob": "a838fb53d912bd4183e7e0dac1d2dec8b069bc34",
    "sha256": "6a54fd5d667b984d156d60f810342ce9a1855dda757745345b7b921ecc827344"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.ilean.hash": {
    "bytes": 19,
    "git_blob": "973c64511e2e19d81301c11cbcfdb1dd9431f02e",
    "sha256": "490fc725d849bb3bf6fb36845317ffe45b9cc3e5d38cb67e98bbe8eac514ebf6"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.olean": {
    "bytes": 3186304,
    "git_blob": "1101b0012f542c9000bc0e9cd953a67aa5622e84",
    "sha256": "3d9b46f46f561395e4d5e484be88a617f88e92a9faea8398f69551b6a7606846"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.olean.hash": {
    "bytes": 20,
    "git_blob": "3868a2dd4f040a836184f4b6c53a4c823435ad4e",
    "sha256": "12dafd43bd947bfdacb21a869314905903b62867900124a08d2010ddf6073cfe"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.trace": {
    "bytes": 799,
    "git_blob": "bdd80dec90c1300012a6aee23550e1f3fcc9c5c1",
    "sha256": "a2376e4d520f5362739ae558ecb0e57faf139f6af6dea9505d74e5ad82e604b8"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.ilean": {
    "bytes": 67145,
    "git_blob": "ffcd6a0aebabd2b09d74ed22ce0cbfb6ffeca6b1",
    "sha256": "efec03b820e7de8b1af6b6f1b289d13846802d2d144fb903f0ec732412a09381"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.ilean.hash": {
    "bytes": 20,
    "git_blob": "0f8f048fed530ca9be0ea544d5c15927bb479e77",
    "sha256": "06c82e0710df4bc95a9b14e03fd5d897df81c84cc9c18e8bc47a9861cd12fab7"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.olean": {
    "bytes": 3036696,
    "git_blob": "b996565001a23064a22b871b49431ff3ffa7fd9f",
    "sha256": "d44d64e71114916a66c8667d04b8f6ab39f0ecfac380a74725916af6ae55cf6b"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.olean.hash": {
    "bytes": 19,
    "git_blob": "9c8c91993f54afc2bb7b57e32393188b237c7e11",
    "sha256": "47b6989e016a9cddfe31343dee1f8f91a1cb2a61df4feeebd53cc178a6bb3f00"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.trace": {
    "bytes": 800,
    "git_blob": "d489efa4632c3aa5fefcb3a9db2480fbd0e185b3",
    "sha256": "875e6d0f00a1b72704d1c1bcc67eabb3d3049c171897c9f140acf80c01eae214"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.ilean": {
    "bytes": 55605,
    "git_blob": "1391b53d59b6c6837d4488901edc8f7227ba792a",
    "sha256": "c6097af52a92ef460d7055b17b7a6c35554c087a9f9348eedc585383dd007f45"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.ilean.hash": {
    "bytes": 19,
    "git_blob": "3a7aeb008cecd8bb1f3fdcbdc9bafc1328b7fad2",
    "sha256": "d4a9a555cf4f3c342794a8f656ddf9ff5653d4566857bdffab9222ee9556a495"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.olean": {
    "bytes": 2747216,
    "git_blob": "f6c160a3e7485f8ca02e543bae81681d08fe588f",
    "sha256": "336893e08bc36b2263d315c9954b5d41f562789f1fe7d7d4200643a37fa0165d"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.olean.hash": {
    "bytes": 20,
    "git_blob": "9d87a487e37b7a08f76df7e84c01a3640f14a894",
    "sha256": "2548aaa5a57ad2c8be4bcb86c72a06172705505562e1b419431231a25ba1ddd9"
  },
  "outputs/lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.trace": {
    "bytes": 796,
    "git_blob": "f6921229e615efdc29984b61ec820349c0ea369d",
    "sha256": "f2afb244a07e94c5daf8bff9b5723d8a3b5f41cb80b3841a0aab4cce73a2716e"
  },
  "ledger/actual-ledger.json": {
    "bytes": 740298,
    "git_blob": "89f841270c2191b189d3ec64e757b319880b001c",
    "sha256": "4d4310d60c509f506e3c605d6a7f35711fa378ee54eae075e5fcd6e95fd440e4"
  },
  "output_files": {
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal14SecondLowerBound.c": {
      "bytes": 2075,
      "git_blob": "18a3d9626e6b092d5400f5f2d9eaba24b528cd58",
      "sha256": "40b00ec460b70e2039eb8fd67c55c183aeb8a7676c413838fa42e7df0873cbff"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal14SecondLowerBound.c.hash": {
      "bytes": 19,
      "git_blob": "d6d7137b83acf7c6059229f9b3637231bf4e80af",
      "sha256": "ea93668ba7e44c1ac673861a1d1aa07ff30c15306a232e1c9a633096248212bf"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16BadFourCells.c": {
      "bytes": 2067,
      "git_blob": "93fb382913b5c3bf8a7c27fea5fb08fef323b0df",
      "sha256": "e4b2b04493e9c0c6582f2755c8a667f2f1c506a9582a99db7da6d8dc8ed90736"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16BadFourCells.c.hash": {
      "bytes": 17,
      "git_blob": "1b1b95c0dbe8e9298122c1f7b9655b8f844804d4",
      "sha256": "88c56046143b0c93b79b93278f989fe06570875a9e003b07ec76ccc2f1c3bac7"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.c": {
      "bytes": 2119,
      "git_blob": "3edd6fa876d16d7f1ad9daf026d8632b3e1f6ce3",
      "sha256": "c91c7501464afc3d3e734e6ceede15e9cb734bb41e1ec50729978fa26e4a85bf"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.c.hash": {
      "bytes": 19,
      "git_blob": "633508557dd458b22fd503ccd68bff10f0d5b202",
      "sha256": "fd3e6c223ae91b435750d5586cbc1cb422028016561270d360bd92d85c008422"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.c": {
      "bytes": 2119,
      "git_blob": "f0d8d698e7e499b7128df6561f1cf19c2b9323db",
      "sha256": "98f8c6d91560cff9837607764155a60e0f0abd5d4c593ee252df94845a265f33"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.c.hash": {
      "bytes": 20,
      "git_blob": "05797ce5833403f82034ecab56753ab08e2ec462",
      "sha256": "f9e91193f1dbdea401d5362fc5dad5c1db2277590c77de52522d15b71b079013"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.c": {
      "bytes": 2409,
      "git_blob": "de594c007f01982cc09128a68201d7608101158b",
      "sha256": "705c795bff55681e340c09a1d228e86def46f9257257c2436c4db2205f6f0b4b"
    },
    "lean/.lake/build/ir/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.c.hash": {
      "bytes": 20,
      "git_blob": "6db767d95cf6e305b9d910ad453df3ae6bee10c1",
      "sha256": "1edb5fc129bd514cc1ec2eef25f2ed3f4bbc16ae4e333fd2abcf629f3194a163"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.ilean": {
      "bytes": 25693,
      "git_blob": "d7b40d476fc97ad1117d958bf2d4f3ec1312c09a",
      "sha256": "d0c5fd558e0bfdf3b29777e3281effccd19e968a39af8115b071127f4f6e9684"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.ilean.hash": {
      "bytes": 20,
      "git_blob": "536ef77c7748ad349abb0887f2b09dec50046a95",
      "sha256": "07ea1124ee5a05466025c78683ac105df40cef4d3babe86b9770f9eea4f502e0"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.olean": {
      "bytes": 784744,
      "git_blob": "fb2f525f074cccbf8a9b94810b5ba468baef4dd2",
      "sha256": "757010b22483e9f33d9e3430e082304df79164f06c81b6cf813ac75d0da0245f"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.olean.hash": {
      "bytes": 19,
      "git_blob": "8734adc2bee64b549217d73f30239efe1d746678",
      "sha256": "1020f07b7c844477e6cc466a1a82f72603f3f2984b0bccedf4116823a44e4903"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal14SecondLowerBound.trace": {
      "bytes": 739,
      "git_blob": "1607ddc6a2a3a57b0c51603e0ba87f9bad159da7",
      "sha256": "43b4a4aaeaaa74287a721cf8edd5752c3ab57ed6b07cea7d6613fef0392243c9"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.ilean": {
      "bytes": 31882,
      "git_blob": "9240c5e9fc51b01bcc5a07cbc743c566da42aa13",
      "sha256": "6f9c3d122f66b6c87db73df993b2a15b0d48ae2b2a876f385426a316f492201f"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.ilean.hash": {
      "bytes": 19,
      "git_blob": "a7e1f048f09818405dfad44337aa1e2a9bd3cf27",
      "sha256": "aa6ae2e4b052f0c545c52c166477b31a7b24d632d29d0aa9a3a9fa68fcbd7c90"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.olean": {
      "bytes": 2521224,
      "git_blob": "7ebaeddfb101c9bef0fb874887c95e21c0a6c57e",
      "sha256": "5b6782ffea95f318135e89d0ca7fa17326019491815c398730367e3ac024fd8c"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.olean.hash": {
      "bytes": 20,
      "git_blob": "fa43284a2bdd2d007fb8353212a35862cc4856fe",
      "sha256": "6e213792c49878390fa838b867a8d2fdf540764d4f38ec39ade5c5801841d838"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16BadFourCells.trace": {
      "bytes": 725,
      "git_blob": "322ad0a03eeed718cec298a2470366ef6f0a4f72",
      "sha256": "f181eafbe5ca3926595ba94c3e7ee3d9cc3ad054d30f31b83fe5ea441402ccb5"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.ilean": {
      "bytes": 48153,
      "git_blob": "a838fb53d912bd4183e7e0dac1d2dec8b069bc34",
      "sha256": "6a54fd5d667b984d156d60f810342ce9a1855dda757745345b7b921ecc827344"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.ilean.hash": {
      "bytes": 19,
      "git_blob": "973c64511e2e19d81301c11cbcfdb1dd9431f02e",
      "sha256": "490fc725d849bb3bf6fb36845317ffe45b9cc3e5d38cb67e98bbe8eac514ebf6"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.olean": {
      "bytes": 3186304,
      "git_blob": "1101b0012f542c9000bc0e9cd953a67aa5622e84",
      "sha256": "3d9b46f46f561395e4d5e484be88a617f88e92a9faea8398f69551b6a7606846"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.olean.hash": {
      "bytes": 20,
      "git_blob": "3868a2dd4f040a836184f4b6c53a4c823435ad4e",
      "sha256": "12dafd43bd947bfdacb21a869314905903b62867900124a08d2010ddf6073cfe"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16ElevenFourteenTwelveCut.trace": {
      "bytes": 799,
      "git_blob": "bdd80dec90c1300012a6aee23550e1f3fcc9c5c1",
      "sha256": "a2376e4d520f5362739ae558ecb0e57faf139f6af6dea9505d74e5ad82e604b8"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.ilean": {
      "bytes": 67145,
      "git_blob": "ffcd6a0aebabd2b09d74ed22ce0cbfb6ffeca6b1",
      "sha256": "efec03b820e7de8b1af6b6f1b289d13846802d2d144fb903f0ec732412a09381"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.ilean.hash": {
      "bytes": 20,
      "git_blob": "0f8f048fed530ca9be0ea544d5c15927bb479e77",
      "sha256": "06c82e0710df4bc95a9b14e03fd5d897df81c84cc9c18e8bc47a9861cd12fab7"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.olean": {
      "bytes": 3036696,
      "git_blob": "b996565001a23064a22b871b49431ff3ffa7fd9f",
      "sha256": "d44d64e71114916a66c8667d04b8f6ab39f0ecfac380a74725916af6ae55cf6b"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.olean.hash": {
      "bytes": 19,
      "git_blob": "9c8c91993f54afc2bb7b57e32393188b237c7e11",
      "sha256": "47b6989e016a9cddfe31343dee1f8f91a1cb2a61df4feeebd53cc178a6bb3f00"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal16TwoFourteenThreeTailCut.trace": {
      "bytes": 800,
      "git_blob": "d489efa4632c3aa5fefcb3a9db2480fbd0e185b3",
      "sha256": "875e6d0f00a1b72704d1c1bcc67eabb3d3049c171897c9f140acf80c01eae214"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.ilean": {
      "bytes": 55605,
      "git_blob": "1391b53d59b6c6837d4488901edc8f7227ba792a",
      "sha256": "c6097af52a92ef460d7055b17b7a6c35554c087a9f9348eedc585383dd007f45"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.ilean.hash": {
      "bytes": 19,
      "git_blob": "3a7aeb008cecd8bb1f3fdcbdc9bafc1328b7fad2",
      "sha256": "d4a9a555cf4f3c342794a8f656ddf9ff5653d4566857bdffab9222ee9556a495"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.olean": {
      "bytes": 2747216,
      "git_blob": "f6c160a3e7485f8ca02e543bae81681d08fe588f",
      "sha256": "336893e08bc36b2263d315c9954b5d41f562789f1fe7d7d4200643a37fa0165d"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.olean.hash": {
      "bytes": 20,
      "git_blob": "9d87a487e37b7a08f76df7e84c01a3640f14a894",
      "sha256": "2548aaa5a57ad2c8be4bcb86c72a06172705505562e1b419431231a25ba1ddd9"
    },
    "lean/.lake/build/lib/lean/P196/W20ScalarT240/Terminal31Phase36FifteenProfile.trace": {
      "bytes": 796,
      "git_blob": "f6921229e615efdc29984b61ec820349c0ea369d",
      "sha256": "f2afb244a07e94c5daf8bff9b5723d8a3b5f41cb80b3841a0aab4cce73a2716e"
    }
  },
  "failed_sources": {
    "P196.W20ScalarT240.Terminal16ElevenFiveThreeCut": {
      "bytes": 22020,
      "git_blob": "265b28e16d817224bfab0ca5f328bc992f5589f4",
      "sha256": "26f1a698b414249326d2d60dd37b24249a873f432de70d82647b909efbfb99b2"
    },
    "P196.W20ScalarT240.Terminal16ElevenFiveTwelveTailCut": {
      "bytes": 14243,
      "git_blob": "b34442294d4f968d73f3a6814c02c4bfbf4846e2",
      "sha256": "8b86f04d611e6ea2a7e9607a883a7fb6c0870dee77bb001b2bc36e5aef737a4e"
    },
    "P196.W20ScalarT240.Terminal16ElevenFourteenOneCut": {
      "bytes": 18992,
      "git_blob": "53a2e71536625f0cfca82c57e0ac332933f0df3f",
      "sha256": "5e4f8e9560179257f2f4d1c82e82285cf610cc34d195be37b90682145a6b21cc"
    }
  }
}''')


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + x for x in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
        ".lake/build/ir/" + stem + x for x in (".c", ".c.hash")}


def cost(value):
    need(type(value) in (int, float) and math.isfinite(value) and 0 <= value <= 1200,
         "Invalid same-object compile/replay cost")
    return value


def pin3(value):
    return {key: value[key] for key in ("bytes", "sha256", "git_blob")}


def byte_pin(value):
    return {key: value[key] for key in ("bytes", "sha256")}


def check_current_committed(gate, path, raw, message):
    ref = os.environ["GITHUB_SHA"]
    root = Path(os.environ["GATE_ROOT"])
    allowed = {str(root / "gate/partial_retry.py"),
               str(root / "REPAIR3_MAP.json")}
    allowed.update("lean/" + m.replace(".", "/") + ".lean" for m in REUSED | FAILED)
    need(re.fullmatch(r"[0-9a-f]{40}", ref) is not None
         and path in allowed and isinstance(raw, bytes) and 0 < len(raw) <= 1048576,
         "Invalid confined current-source Git read")
    result = gate["git"](
        "-c", "core.packedGitWindowSize=1048576",
        "-c", "core.packedGitLimit=33554432",
        "-c", "core.deltaBaseCacheLimit=8388608",
        "show", ref + ":" + path, check=False)
    evidence = dict(reference=ref, path=path, returncode=result.returncode,
        stdout_bytes=len(result.stdout), stdout_sha256=hashlib.sha256(result.stdout).hexdigest(),
        stderr_bytes=len(result.stderr), stderr_sha256=hashlib.sha256(result.stderr).hexdigest(),
        stderr=result.stderr[:16384].decode("utf-8", "replace"),
        stderr_truncated=len(result.stderr) > 16384,
        packed_git_window_bytes=1048576, packed_git_limit_bytes=33554432,
        delta_base_cache_limit_bytes=8388608)
    need(result.returncode == 0, "Committed Git read failed: " + json.dumps(evidence, sort_keys=True))
    need(result.stdout == raw, message + ": " + json.dumps(evidence, sort_keys=True))


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, checked_root = gate["settings"]()
    need(root == checked_root, "Current gate root differs")
    need(gate["sha"](root / "gate/foundation191.py") == FOUNDATION_SHA256
         and gate["sha"](root / "FOUNDATION191_INPUTS.json") == FOUNDATION_INPUT_SHA256,
         "Unchanged genuine191 helper/ASCII input bytes differ")
    foundation = runpy.run_path(str(root / "gate/foundation191.py"))
    old_cfg, old_root, _, safe, temp, base, _ = foundation["runtime"]()
    need(old_cfg == cfg and old_root == root, "Foundation191 runtime configuration differs")
    relative = str(root / "gate/partial_retry.py")
    raw = safe["read_regular"](Path.cwd(), relative)
    safe["check_pin"](raw, cfg["support_files"]["gate/partial_retry.py"], relative)
    check_current_committed(gate, relative, raw,
                            "Selective helper differs from the current committed source")
    validate_inputs(cfg["partial_retry"])
    return cfg, root, gate, base, safe, temp


def validate_inputs(pins):
    need(pins["schema"] == INPUT_SCHEMA and pins["ready"] is True
         and pins["original_source_commit"] == ORIGINAL
         and pins["run_id"] == RUN_ID and pins["job_id"] == JOB_ID
         and pins["counts"] == COUNTS and pins["reuse_modules"] == sorted(REUSED)
         and pins["failed_modules"] == sorted(FAILED)
         and pins["retention_root"] == RETENTION_ROOT
         and re.fullmatch(r"[0-9a-f]{40}", pins["retention_commit"]) is not None,
         "Actual five-object custody/configuration is pending or differs")
    p = pins["retention_manifest"]
    need(set(p) == {"path", "bytes", "sha256", "git_blob"} and p["path"] == "RETENTION.json"
         and type(p["bytes"]) is int and 0 < p["bytes"] <= 2 * 1024 * 1024
         and re.fullmatch(r"[0-9a-f]{64}", p["sha256"]) is not None
         and re.fullmatch(r"[0-9a-f]{40}", p["git_blob"]) is not None,
         "Exact permanent custody descriptor is absent")
    need(type(pins["retention_manifest_file_count"]) is int
         and pins["retention_manifest_file_count"] == 543,
         "Exact permanent custody must retain all543 original members")
    expected = {"raw/" + n: "raw/partial/evidence/" + n + ".bin" for n in RAW_NAMES}
    expected.update({"records/" + n: n for n in RECORD_NAMES})
    expected.update({"outputs/lean/" + n: "selected-output-bytes/" + n + ".bin"
                     for module in REUSED for n in outputs(module)})
    expected["ledger/actual-ledger.json"] = "actual-ledger.json"
    need(set(pins["files"]) == set(expected) and len(expected) == 52,
         "Only five raw records, eleven metadata records,35 outputs and one ledger are permitted")
    for name, relative in expected.items():
        row = pins["files"][name]
        need(set(row) == {"path", "bytes", "sha256", "git_blob"}
             and row["path"] == relative and pin3(row) == IMMUTABLE[name],
             "Immutable retained-file binding differs: " + name)
    need(pins["output_files"] == IMMUTABLE["output_files"]
         and set(pins["output_files"]) == {"lean/" + p for m in REUSED for p in outputs(m)}
         and len(pins["output_files"]) == 35
         and sum(p["bytes"] for p in pins["output_files"].values()) <= 32 * 1024 * 1024,
         "Exact35-output metadata or bounded size differs")


def repair_map(cfg, gate, safe):
    pin = cfg["repair_map"]
    need(pin["path"] == str(Path(os.environ["GATE_ROOT"]) / "REPAIR3_MAP.json"),
         "Only the active REPAIR3 map is permitted")
    raw = safe["read_regular"](Path.cwd(), pin["path"])
    safe["check_pin"](raw, pin, "active three-source repair map")
    check_current_committed(gate, pin["path"], raw, "Repair map differs from committed bytes")
    value = safe["json_data"](raw)
    selected = {path[5:-5].replace("/", ".") for path in cfg["source_files"]}
    revisions = {row["module"]: row for row in value["replacements"]}
    need(value["schema"] == "p196-after34-next8-three-source-repair-map-v1"
         and value["source_changes_ready"] is True and value["proof_acceptance_inferred"] is False
         and value["original_source_commit"] == ORIGINAL
         and value["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and value["original_canonical_status"] == "not-invoked"
         and value["original_ledger_entries"] == 6639 and value["counts"] == COUNTS
         and len(value["selected_modules"]) == len(selected) == 8
         and set(value["selected_modules"]) == selected == REUSED | FAILED
         and value["reused_unreplayed_modules"] == sorted(REUSED)
         and len(value["prebuild_modules"]) == 3
         and set(value["prebuild_modules"]) == selected - REUSED == FAILED
         and len(value["replacements"]) == len(revisions) == 3
         and set(revisions) == FAILED, "Exact repair/reuse source scope differs")
    for module, row in revisions.items():
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(row["path"] == path and row["successor"] == cfg["source_files"][path]
             and row["original"] == IMMUTABLE["failed_sources"][module]
             and row["public_statements_imports_options_unchanged"] is True,
             "Proof-only successor or original failed-source identity differs: " + module)
    return value, revisions


def retained_plan(pins):
    validate_inputs(pins)
    return pins["files"]


def validate_retention(manifest, pins):
    need(manifest["schema"] == "p196-original-failure-artifact-retention-v1"
         and manifest["status"] == "ORIGINAL_FAILURE_BYTES_RETAINED_NOT_ACCEPTANCE"
         and manifest["original_source_commit"] == ORIGINAL
         and manifest["original_run_id"] == RUN_ID and manifest["original_job_id"] == JOB_ID
         and manifest["original_conclusion"] == "failure"
         and manifest["retention_job_run_id"] == "51855802019"
         and manifest["retention_job_source"] == "c218f0c71c2c3c379d4c8ca24be930192061106a"
         and manifest["retention_root"] == RETENTION_ROOT
         and manifest["inner_archive_opened"] is True
         and manifest["current_object_keys_recomputed"] == 5
         and manifest["prior_foundation_output_files_rehashed"] == 0
         and manifest["inner_pass"] == dict(actual_ledger_bytes_read=True, completed=True,
             member_headers_read=1376, new_object_keys_computed=5,
             new_output_files_read=35, prior_output_files_rehashed=0, started=True)
         and len(manifest["files"]) == pins["retention_manifest_file_count"] == 543,
         "Original one-pass permanent custody statement differs")
    for flag in ("acceptance_inferred", "cache_installed", "compiler_invoked",
                 "ledger_modified", "ref_mutated", "replay_invoked"):
        need(manifest[flag] is False, "Retained one-pass outcome flag differs: " + flag)
    for name, row in retained_plan(pins).items():
        need(manifest["files"].get(row["path"]) == pin3(row),
             "Permanent custody does not bind requested bytes: " + name)


def materialized_marker(cfg, pins, gate, root):
    return dict(schema=MATERIALIZED_SCHEMA, source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"], helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, retention_commit=pins["retention_commit"],
        retention_manifest=pins["retention_manifest"], materialized_file_count=52,
        selected_output_count=35, original_zip_read=False, original_inner_archive_read=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False, cache_installed=False)


def materialize():
    cfg, root, gate, base, safe, temp = runtime()
    pins = cfg["partial_retry"]
    gate["fetch_commit"](pins["retention_commit"])
    directory = temp / STAGING
    need(not directory.is_symlink(), "Selective staging redirects")
    directory.mkdir(exist_ok=True)
    need(directory.resolve() == directory
         and safe["read_regular"](directory, "MATERIALIZED.json", missing=True) is None,
         "Selective staging redirects or already contains a completed materialization")
    raw = base["retained_bytes"](pins["retention_commit"], RETENTION_ROOT,
                                  pins["retention_manifest"], safe)
    validate_retention(safe["json_data"](raw), pins)
    base["store_exact"](directory, "RETENTION.json", raw, safe)
    for name, row in sorted(retained_plan(pins).items()):
        safe["checked_parts"](name)
        safe["checked_parts"](row["path"])
        raw = base["retained_bytes"](pins["retention_commit"], RETENTION_ROOT, row, safe)
        base["store_exact"](directory, name, raw, safe)
    base["store_exact"](directory, "MATERIALIZED.json",
        safe["json_bytes"](materialized_marker(cfg, pins, gate, root)), safe)
    print("Five-object original metadata and35 retained Git byte copies materialized.")


def read_materialized(cfg, safe, temp):
    pins = cfg["partial_retry"]
    directory = temp / STAGING
    need(not directory.is_symlink() and directory.resolve() == directory,
         "Selective materialized directory redirects")
    marker = safe["json_data"](safe["read_regular"](directory, "MATERIALIZED.json"))
    expected = dict(schema=MATERIALIZED_SCHEMA, source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=cfg["support_files"]["gate/partial_retry.py"]["sha256"],
        original_source_commit=ORIGINAL, retention_commit=pins["retention_commit"],
        retention_manifest=pins["retention_manifest"], materialized_file_count=52,
        selected_output_count=35, original_zip_read=False, original_inner_archive_read=False,
        object_keys_recomputed=False, prior_foundation_payloads_read=False, cache_installed=False)
    need(marker == expected, "Current materialized-byte binding differs")
    manifest_raw = safe["read_regular"](directory, "RETENTION.json")
    safe["check_pin"](manifest_raw, pins["retention_manifest"], "Original permanent custody")
    manifest = safe["json_data"](manifest_raw)
    validate_retention(manifest, pins)
    files = {}
    for name, row in retained_plan(pins).items():
        data = safe["read_regular"](directory, name)
        safe["check_pin"](data, row, "Materialized retained bytes: " + name)
        files[name] = data
    return dict(files=files, manifest=manifest)


def authenticate(raw, pins, cfg, revisions, base, safe, temp):
    validate_inputs(pins)
    validate_retention(raw["manifest"], pins)
    need(set(raw["files"]) == set(retained_plan(pins)), "Materialized file scope differs")
    for name, record in retained_plan(pins).items():
        safe["check_pin"](raw["files"][name], record, "Original retained file: " + name)
    data = {name: safe["json_data"](value) for name, value in raw["files"].items()
            if name.startswith(("raw/", "records/"))}
    auth = data["records/AUTHENTICATION.json"]
    objects = data["records/NEW_OBJECTS.json"]
    resources = data["records/NEW_OBJECT_RESOURCES.json"]
    output_files = data["records/NEW_OUTPUT_FILES.json"]
    inventory = data["records/OBJECT_INVENTORY.json"]
    all_resources = data["records/OBJECT_RESOURCES.json"]
    failed = data["records/CURRENT_FAILED_SOURCE_HISTORY.json"]
    inner = data["records/INNER_PASS.json"]
    earlier = data["records/EARLIER_SELECTED_SOURCE_FAILURE.json"]
    lineage = data["records/FAILED_SOURCE_HISTORY.json"]
    earlier_map = data["records/EARLIER_SOURCE_REPAIR_MAP.json"]
    old = data["raw/INPUTS.json"]
    prebuild = data["raw/w20-prebuild-verification.json"]
    monitor = data["raw/w20-resource-monitor.json"]
    binding = data["raw/w20-downstream-cache-binding.json"]
    intake = data["raw/w20-foundation191-intake.json"]
    original_inputs_sha = IMMUTABLE["raw/INPUTS.json"]["sha256"]
    selected = {name[5:-5].replace("/", ".") for name in old["source_files"]}
    foundation = set(old["expected_existing191_sha256"])
    current_selected = {name[5:-5].replace("/", ".") for name in cfg["source_files"]}
    need(len(selected) == 8 and selected == current_selected == REUSED | FAILED
         and len(foundation) == 191 and not selected & foundation
         and cfg["expected_existing191_sha256"] == old["expected_existing191_sha256"]
         and cfg["foundation191"] == old["foundation191"]
         and cfg["foundation191_inputs"] == old["foundation191_inputs"]
         and cfg["foundation157"] == old["foundation157"]
         and cfg["projects"] == old["projects"] and len(cfg["projects"]) == 8
         and sum(len(p["endpoints"]) for p in cfg["projects"].values()) == 8
         and cfg["registry_files"] == old["registry_files"]
         and cfg["topological_layers"] == old["topological_layers"]
         and cfg["operating_limits"] == old["operating_limits"],
         "Original selected8/foundation191 sources, registrations or unchanged limits differ")
    need(set(revisions) == FAILED, "Only the three failed sources may be replaced")
    for path, original in old["source_files"].items():
        module = path[5:-5].replace("/", ".")
        if module in FAILED:
            need(original == revisions[module]["original"] == IMMUTABLE["failed_sources"][module]
                 and cfg["source_files"][path] == revisions[module]["successor"],
                 "Exact failed-source predecessor/successor differs")
        else:
            need(cfg["source_files"][path] == original, "Unchanged selected source differs: " + module)
    old_closure = old["preservation_import_closure_sha256"]
    closure = cfg["preservation_import_closure_sha256"]
    need(len(closure) == len(old_closure) == 199
         and set(closure) == set(old_closure) == foundation | selected
         and all(closure[m] == old_closure[m] for m in closure if m not in FAILED)
         and all(closure[m] == revisions[m]["successor"]["sha256"] for m in FAILED)
         and len(cfg["required_import_closure_sha256"]) == 66
         and set(cfg["required_import_closure_sha256"]) == set(old["required_import_closure_sha256"])
         and all(v == closure[m] for m, v in cfg["required_import_closure_sha256"].items()),
         "Current199/required66 source hash union differs")
    need(auth["schema"] == "p196-after34-next8-five-partial-original-authentication-v1"
         and auth["status"] == "ORIGINAL_FIVE_NEW_UNREPLAYED_OBJECTS_AUTHENTICATED_NOT_ACCEPTANCE"
         and auth["source_commit"] == ORIGINAL and auth["original_run_id"] == RUN_ID
         and auth["original_job_id"] == JOB_ID and auth["original_run_conclusion"] == "failure"
         and auth["selected_module_count"] == 8 and auth["preserved_foundation_count"] == 191
         and auth["prior_declared_output_count"] == 1337 and auth["preserved_unreplayed_count"] == 0
         and auth["authenticated_object_count_after_intake"] == 196
         and auth["declared_output_count_after_intake"] == 1372
         and auth["unreplayed_object_count"] == 5 and auth["new_authenticated_output_count"] == 35
         and auth["new_successful_objects"] == sorted(REUSED)
         and auth["failed_modules"] == sorted(FAILED) and auth["interrupted_target"] is None
         and auth["not_invoked_modules"] == [] and auth["all_selected_compilers_returned"] is True
         and auth["actual_hosted_fixture_count"] == 81
         and auth["actual_native_compile_count"] == 8 and auth["actual_native_replay_count"] == 0
         and auth["new_selected_ledger_keys"] == []
         and auth["all191_declared_output_hashes_match_authenticated_metadata"] is True
         and auth["all191_original_resource_histories_unchanged"] is True
         and auth["prior_resource_lineage_preserved_exactly"] is True,
         "Original five-object authentication scope differs")
    for flag in ("acceptance_inferred", "cache_installed", "canonical_started",
                 "compiler_invoked_by_retention", "kernel_replay_invoked_by_retention",
                 "ledger_modified_by_retention", "failed_source_budget_reset",
                 "evidence_artifact_acquired_by_this_workflow", "evidence_artifact_opened_by_this_workflow"):
        need(auth[flag] is False, "Original authentication flag differs: " + flag)
    need(inner == auth["inner_pass"] == dict(actual_ledger_bytes_read=True, completed=True,
         member_headers_read=1376, new_object_keys_computed=5, new_output_files_read=35,
         prior_output_files_rehashed=0, started=True)
         and auth["actual_inner_header_count"] == 1376,
         "The sole original35-output/ledger pass or zero old-payload reading differs")
    for field, name in (("new_objects", "NEW_OBJECTS.json"),
                        ("new_object_resources", "NEW_OBJECT_RESOURCES.json"),
                        ("new_output_files", "NEW_OUTPUT_FILES.json"),
                        ("object_inventory", "OBJECT_INVENTORY.json"),
                        ("object_resources", "OBJECT_RESOURCES.json"),
                        ("current_failed_source_history", "CURRENT_FAILED_SOURCE_HISTORY.json"),
                        ("failed_source_history", "FAILED_SOURCE_HISTORY.json"),
                        ("earlier_selected_source_failure", "EARLIER_SELECTED_SOURCE_FAILURE.json"),
                        ("earlier_source_repair_map", "EARLIER_SOURCE_REPAIR_MAP.json")):
        need(auth[field] == IMMUTABLE["records/" + name], "Original record pin differs: " + field)
    for field, name in (("raw_prebuild", "w20-prebuild-verification.json"),
                        ("raw_resource", "w20-resource-monitor.json"),
                        ("raw_cache_binding", "w20-downstream-cache-binding.json"),
                        ("raw_foundation191_intake", "w20-foundation191-intake.json")):
        need(auth[field] == IMMUTABLE["raw/" + name], "Original raw receipt pin differs: " + field)
    need(prebuild["schema"] == "p196-after34-next8-prebuild-then-canonical-v1"
         and prebuild["source_commit"] == ORIGINAL and prebuild["inputs_sha256"] == original_inputs_sha
         and prebuild["status"] == auth["raw_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and prebuild["phase"] == "complete" and prebuild["active_target"] is None
         and prebuild["canonical_started"] is False and prebuild["canonical_returncode"] is None
         and prebuild["errors"] == auth["raw_prebuild_errors"] == []
         and prebuild["prebuild_target_count"] == 8 and prebuild["preserved_foundation_count"] == 191
         and prebuild["preserved_unreplayed_count"] == 0
         and prebuild["preserved_unreplayed_modules"] == []
         and prebuild["prior_unreplayed_object_resources"] == {}
         and prebuild["all_selected_modules_fresh"] is True
         and prebuild["prebuild_ledger_modified"] is False
         and prebuild["replay_keys_written_by_driver"] is False
         and prebuild["mathematical_acceptance_inferred"] is False
         and prebuild["prior_failed_costs_applied_to_new_objects"] is False,
         "Original completed failed prebuild receipt differs")
    need(len(prebuild["rows"]) == 8 and prebuild["rows"] == auth["completed_driver_rows"]
         and sum(r["status"] == "built-unreplayed" for r in prebuild["rows"]) == 5
         and sum(r["status"] == "prebuild-failed" for r in prebuild["rows"]) == 3,
         "Original five successful rows and three completed failures differ")
    rows = {r["module"]: r for r in prebuild["rows"]}
    need(set(rows) == selected and len(rows) == 8, "Original row modules differ")
    for module in sorted(selected):
        row = rows[module]
        rc = 1 if module in FAILED else 0
        status = "prebuild-failed" if module in FAILED else "built-unreplayed"
        dependencies = (["P196.W20ScalarT240.Terminal14SecondLowerBound"]
                        if module in FAILED else [])
        need(row["status"] == status and row["returncode"] == rc
             and row["command"] == ["lake", "build", module]
             and row["selected_dependencies"] == dependencies
             and row["layer"] == (1 if module in FAILED else 0)
             and row["capture"]["full_capture"] is True and row["capture"]["returncode"] == rc
             and row["capture"]["command"] == row["command"],
             "Original completed compiler row differs: " + module)
        for stream in ("stdout", "stderr"):
            need(byte_pin(row["capture"][stream]) == byte_pin(auth["original_compiler_streams"][module][stream]),
                 "Original compiler stream metadata differs: " + module + "/" + stream)
    expected_command = ["python3", "tools/verify.py", "--changed", old["comparison_base_commit"],
                        "--report-json", "/home/runner/work/_temp/w20-downstream-verification.json"]
    need(old["canonical_command"] == expected_command[:5] + ["$" + "{RUNNER_TEMP}/w20-downstream-verification.json"]
         and prebuild["canonical_command"] == expected_command
         and monitor["canonical_command"] == expected_command
         and monitor["command"] == ["python3", old["gate_root"] + "/gate/prebuild_verify.py"]
         and monitor["source_commit"] == ORIGINAL and monitor["status"] == "failed"
         and monitor["driver_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN" and monitor["driver_returncode"] == 1
         and monitor["canonical_was_started"] is False and monitor["actual_canonical_returncode"] is None
         and monitor["monitored_command_kind"] == "prebuild8-then-unchanged-canonical"
         and monitor["module_limit_seconds"] == monitor["invocation_limit_seconds"] == 1200
         and monitor["memory_limit_bytes"] == 6442450944
         and monitor["original_monitor_file_unchanged"] is True
         and monitor["original_resource_observation_and_termination_core_unchanged"] is True
         and monitor["replay_ledger_modified_by_monitor"] is False,
         "Original command/resource limits or canonical-not-invoked state differs")
    need(monitor["driver_receipt_sha256"] == IMMUTABLE["raw/w20-prebuild-verification.json"]["sha256"]
         and monitor["foundation_intake_sha256"] == prebuild["intake_sha256"]
             == IMMUTABLE["raw/w20-foundation191-intake.json"]["sha256"]
         and monitor["scope_driver_sha256"] == prebuild["driver_sha256"]
             == old["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and monitor["scope_adapter_sha256"] == old["support_files"]["gate/prebuild_monitor.py"]["sha256"],
         "Original resource/source/receipt fingerprints differ")
    invocations = {v["module"]: v for v in monitor["invocations"]}
    need(len(monitor["invocations"]) == len(invocations) == 8
         and all(v["kind"] == "compile" for v in monitor["invocations"])
         and set(invocations) == selected
         and monitor["violations"] == auth["resource_violations"] == [],
         "Original eight native invocation histories or zero violations differ")
    need(set(objects) == set(resources) == REUSED and set(failed) == FAILED
         and inventory == {**intake["objects"], **objects}
         and all_resources == {**intake["prior_object_resources"], **resources},
         "Original196 object/resource metadata does not preserve exact191 histories")
    for module in sorted(REUSED):
        obj, resource, invocation = objects[module], resources[module], invocations[module]
        source_path = "lean/" + module.replace(".", "/") + ".lean"
        need(obj["status"] == "BUILT_UNREPLAYED_ACTUAL_OBJECT"
             and obj["actual_object_key"] == OBJECT_KEYS[module]
             and obj["source_sha256"] == old["source_files"][source_path]["sha256"]
                 == cfg["source_files"][source_path]["sha256"]
             and obj["source_git_blob"] == old["source_files"][source_path]["git_blob"],
             "Authenticated unreplayed object is not bound to its unchanged source: " + module)
        need(resource["actual_object_key"] == OBJECT_KEYS[module]
             and resource["source_sha256"] == obj["source_sha256"]
             and resource["olean_sha256"] == obj["olean_sha256"]
             and resource["trace_sha256"] == obj["trace_sha256"]
             and cost(resource["compile_replay_seconds"])
                 == cost(resource["known_same_object_compile_replay_seconds"]) == COMPILE_SECONDS[module]
             and resource["cost_kind"] == "observed_compile_only_in_original_failed_run"
             and resource["original_source_commit"] == ORIGINAL
             and resource["original_run_id"] == RUN_ID and resource["original_job_id"] == JOB_ID
             and resource["original_invocation"] == invocation
             and resource["raw_resource"] == IMMUTABLE["raw/w20-resource-monitor.json"]
             and invocation["elapsed_seconds"] == COMPILE_SECONDS[module]
             and monitor["module_totals_seconds"][module] == COMPILE_SECONDS[module],
             "Original same-object compile cost was replaced, reset or detached: " + module)
        for flag in ("accepted", "official_replay_performed", "failed_source_costs_applied", "prior_costs_replaced"):
            need(resource[flag] is False, "Same-object resource flag differs: " + module + "/" + flag)
    for module in sorted(FAILED):
        failure = failed[module]
        need(failure["status"] == "COMPLETED_COMPILER_RC1_NOT_ACCEPTED"
             and failure["schema"] == "p196-original-completed-failed-compiler-history-v1"
             and failure["module"] == module and failure["source_commit"] == ORIGINAL
             and failure["run_id"] == RUN_ID and failure["job_id"] == JOB_ID
             and failure["source"] == revisions[module]["original"] == IMMUTABLE["failed_sources"][module]
             and failure["observed_compile_seconds"] == FAILED_SECONDS[module]
                 == monitor["module_totals_seconds"][module] == invocations[module]["elapsed_seconds"]
             and failure["original_invocation"] == invocations[module]
             and failure["raw_prebuild_row"] == rows[module]
             and failure["actual_outer_streams"] == auth["original_compiler_streams"][module]
             and failure["raw_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
             and failure["raw_prebuild_errors"] == prebuild["errors"] == []
             and failure["resource_violations"] == monitor["violations"] == []
             and failure["raw_prebuild"] == IMMUTABLE["raw/w20-prebuild-verification.json"]
             and failure["raw_resource"] == IMMUTABLE["raw/w20-resource-monitor.json"]
             and failure["stream_completeness_claimed"] is True,
             "Distinct original completed failure or actual failed-source cost differs: " + module)
        for flag in ("acceptance_inferred", "budget_reset", "canonical_started", "ledger_modified",
                     "failed_module_object_adopted", "failed_payload_bytes_read"):
            need(failure[flag] is False, "Original failed-source flag differs: " + module + "/" + flag)
    need(earlier == EARLIER_FAILURE
         and earlier["original_run_id"] == 51837402426
         and earlier["source_commit"] == "d38dc109b204cd2f3b33c71e243ef04d9c7a75e5"
         and earlier["new_objects_authenticated"] is False and earlier["new_keys_computed"] == 0
         and earlier_map["schema"] == "p196-next8-four-source-proof-repair-map-v1"
         and earlier_map["original_source_commit"] == earlier["source_commit"]
         and earlier_map["original_run_id"] == earlier["original_run_id"]
         and earlier_map["original_failure_summary"] == IMMUTABLE["records/EARLIER_SELECTED_SOURCE_FAILURE.json"]
         and earlier_map["original_completed_success_count"] == 0
         and earlier_map["original_completed_failure_count"] == 3
         and earlier_map["original_active_timeout_count"] == 1
         and earlier_map["original_canonical_started"] is False
         and lineage["schema"] == "p196-after34-next8-original-failure-lineage-v1"
         and lineage["current_run_id"] == RUN_ID and lineage["current_source_commit"] == ORIGINAL
         and lineage["current_failures"] == failed
         and lineage["earlier_failed_run_id"] == earlier["original_run_id"]
         and lineage["earlier_failed_source_commit"] == earlier["source_commit"]
         and lineage["earlier_selected_source_failure"] == IMMUTABLE["records/EARLIER_SELECTED_SOURCE_FAILURE.json"]
         and lineage["earlier_source_repair_map"] == IMMUTABLE["records/EARLIER_SOURCE_REPAIR_MAP.json"]
         and lineage["accepted191_resource_lineage"] == {
             "bytes": 182909, "git_blob": "e81c419944bbba1d1acb7b8f6ba0d17b6d0ac06a",
             "sha256": "86d62b5c06c5e6899ef463ddea38a5a878d6cd9ff6560e356d74cd2c1d64e656"}
         and lineage["accepted191_resource_lineage_preserved_exactly"] is True,
         "Separate earlier zero-success failure/map or accepted191 resource lineage differs")
    for flag in ("acceptance_inferred", "budget_reset", "failed_costs_applied_to_successful_objects"):
        need(lineage[flag] is False, "Original combined failure-lineage flag differs: " + flag)
    need(output_files == pins["output_files"] == IMMUTABLE["output_files"],
         "Original35 retained output identities differ")
    payload = {name: raw["files"]["outputs/" + name] for name in output_files}
    for name, p in output_files.items():
        need(name.startswith("lean/.lake/") and ".." not in Path(name).parts,
             "Unsafe selected output path")
        safe["checked_parts"](name)
        safe["check_pin"](payload[name], p, "Retained selected output: " + name)
    for module in sorted(REUSED):
        module_outputs = {"lean/" + name for name in outputs(module)}
        need(rows[module]["output_files"] == {name: byte_pin(output_files[name]) for name in module_outputs},
             "Original successful row does not bind its seven retained outputs: " + module)
        obj = objects[module]
        for suffix in (".olean", ".ilean", ".trace"):
            name = "lean/.lake/build/lib/lean/" + module.replace(".", "/") + suffix
            need(obj[suffix] == output_files[name], "Original selected object file identity differs")
        need(obj["olean_sha256"] == obj[".olean"]["sha256"]
             and obj["trace_sha256"] == obj[".trace"]["sha256"],
             "Original selected object header hashes differ")
    ledger_raw = raw["files"]["ledger/actual-ledger.json"]
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6639 and not selected & set(ledger)
         and auth["ledger_evidence"]["pin"] == IMMUTABLE["ledger/actual-ledger.json"]
         and auth["ledger_evidence"]["entries"] == 6639
         and auth["ledger_evidence"]["current_inner_ledger_bytes_read"] is True
         and prebuild["ledger_before_sha256"] == safe["digest"](ledger_raw),
         "Original6639 ledger bytes contain new keys or differ")
    need(intake["schema"] == 1
         and intake["status"] == "accepted34-and-authenticated-foundation191-restored"
         and intake["source_commit"] == binding["source_commit"] == ORIGINAL
         and intake["inputs_sha256"] == binding["inputs_sha256"] == original_inputs_sha
         and intake["helper_sha256"] == FOUNDATION_SHA256
         and intake["foundation_input_sha256"] == FOUNDATION_INPUT_SHA256
         and intake["full_closure_source_count"] == len(intake["objects"]) == len(intake["prior_object_resources"]) == 191
         and set(intake["objects"]) == set(intake["prior_object_resources"]) == foundation
         and intake["full_closure_file_count"] == 1338 and intake["installed_output_count"] == 1337
         and len(intake["foundation_output_files"]) == 1337
         and intake["actual_ledger_entries"] == 6639
         and intake["actual_ledger_sha256"] == intake["ledger_after_closure_sha256"] == safe["digest"](ledger_raw)
         and intake["ledger_entries_for_closure"] == {m: ledger.get(m) for m in foundation}
         and intake["original157_outputs_unchanged"] is True
         and intake["original157_resources_unchanged"] is True
         and intake["original_retained_bytes_authenticated"] is True
         and intake["object_keys_recomputed"] is False
         and intake["compiler_or_checker_executed"] is False
         and intake["ledger_entries_synthesized"] is False
         and intake["no_ledger_keys_synthesized"] is True,
         "Original authenticated191 foundation/6639 ledger metadata differs")
    expected_foundation_outputs = {path for m in foundation for path in outputs(m)}
    need(set(intake["foundation_output_files"]) == expected_foundation_outputs
         and not expected_foundation_outputs & {p for m in REUSED for p in outputs(m)}
         and all(intake["objects"][m]["source_sha256"] == old["expected_existing191_sha256"][m]
                 for m in foundation), "Foundation source/output identity scope differs")
    previous_keys, added_keys = intake["accepted_prior_module_keys"], intake["accepted_module_keys"]
    absent = intake["receipt_authenticated_unselected_keys"]
    need(len(previous_keys) == 120 and len(added_keys) == 34
         and not set(previous_keys) & set(added_keys) and len(absent) == 7
         and set(absent) <= foundation and not set(absent) & set(ledger)
         and all(ledger.get(m) == key for m, key in {**previous_keys, **added_keys}.items())
         and all(v["archived_ledger_entry_available"] is False and v["ledger_entry_inserted"] is False
                 and v["accepted_key"] == intake["objects"][m]["actual_object_key"] for m, v in absent.items()),
         "Original154 explicit keys or seven documented absences differ")
    need(binding["status"] == "actual191-foundation-bound-before-fresh8"
         and binding["authenticated_foundation_objects"] == intake["objects"]
         and binding["prior_object_resources"] == intake["prior_object_resources"]
             == prebuild["prior_foundation_object_resources"] == monitor["prior_foundation_object_resources"]
         and binding["foundation_output_files"] == intake["foundation_output_files"]
         and binding["foundation_ledger_entries"] == intake["ledger_entries_for_closure"]
         and binding["accepted_prior_module_keys"] == {**previous_keys, **added_keys}
         and binding["receipt_authenticated_unselected_keys"] == absent
         and binding["current_import_closure_sha256"] == old_closure
         and binding["prebuild_ledger_entries"] == 6639
         and binding["prebuild_ledger_sha256"] == safe["digest"](ledger_raw)
         and binding["inherited191_graph_reused_without_source_reparse"] is True,
         "Original prebuild/cache/foundation resource lineage differs")
    return dict(objects=objects, costs=resources, output_files=output_files, payload=payload,
        selected=selected, foundation=foundation, failed_source_history=failed,
        earlier_failed_source_history=earlier, combined_failed_source_history=lineage,
        earlier_source_repair_map=earlier_map,
        foundation_objects=intake["objects"], foundation_resources=intake["prior_object_resources"],
        foundation_outputs=intake["foundation_output_files"], original_intake=intake,
        original_inputs=old, original_binding=binding, original_authentication=auth,
        original_files=raw["files"], ledger_raw=ledger_raw, ledger=ledger,
        original_retained_bytes_authenticated=True)


def bind_current(cfg, root, gate, safe, temp, bundle, revisions):
    repo = Path.cwd()
    for path, record in cfg["source_files"].items():
        current = safe["read_regular"](repo, path)
        safe["check_pin"](current, record, "Current selected source")
        check_current_committed(gate, path, current, "Uncommitted selected source")
    old = bundle["original_inputs"]
    protected = bundle["original_binding"]["preserved_files_sha256"]
    for path in ("tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain"):
        need(gate["sha"](path) == protected[path], "Protected verification/toolchain bytes differ")
    need(cfg["operating_limits"] == old["operating_limits"], "Normal resource limits changed")
    intake_raw = safe["read_regular"](temp, "w20-foundation191-intake.json")
    current = safe["json_data"](intake_raw)
    original = bundle["original_intake"]
    need(current["schema"] == 1 and current["status"] == "accepted34-and-authenticated-foundation191-restored"
         and current["source_commit"] == os.environ["GITHUB_SHA"]
         and current["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and current["helper_sha256"] == FOUNDATION_SHA256
         and current["foundation_input_sha256"] == FOUNDATION_INPUT_SHA256
         and current["objects"] == bundle["foundation_objects"]
         and current["prior_object_resources"] == bundle["foundation_resources"]
         and current["foundation_output_files"] == bundle["foundation_outputs"]
         and current["accepted_prior_module_keys"] == original["accepted_prior_module_keys"]
         and current["accepted_module_keys"] == original["accepted_module_keys"]
         and current["receipt_authenticated_unselected_keys"] == original["receipt_authenticated_unselected_keys"]
         and current["ledger_entries_for_closure"] == original["ledger_entries_for_closure"]
         and current["actual_ledger_entries"] == 6639
         and current["actual_ledger_sha256"] == current["ledger_after_closure_sha256"]
             == safe["digest"](bundle["ledger_raw"])
         and current["full_closure_source_count"] == 191 and current["installed_output_count"] == 1337
         and current["original157_outputs_unchanged"] is True and current["original157_resources_unchanged"] is True
         and current["original_retained_bytes_authenticated"] is True
         and current["object_keys_recomputed"] is False
         and current["compiler_or_checker_executed"] is False
         and current["ledger_entries_synthesized"] is False,
         "Selective install must follow the unchanged current authenticated191 intake")
    need(safe["read_regular"](repo / "lean", LEDGER) == bundle["ledger_raw"],
         "The installed actual6639 ledger bytes differ")
    for module in bundle["selected"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unbound selected output already exists: " + name)
    return dict(ledger_raw=bundle["ledger_raw"], foundation_intake_raw=intake_raw,
                foundation_intake_sha256=safe["digest"](intake_raw))


def installed_objects(repo, bundle, safe):
    for path, record in bundle["output_files"].items():
        safe["check_pin"](safe["read_regular"](repo, path), record, "Installed selected output")
    # The authenticated original keys are compared, never recalculated from payloads.
    need(set(bundle["objects"]) == REUSED
         and {m: bundle["objects"][m]["actual_object_key"] for m in REUSED} == OBJECT_KEYS,
         "Authenticated original selected keys differ")
    return bundle["objects"]


def install_outputs(repo, bundle, plan, safe):
    need(set(bundle["output_files"]) == {"lean/" + p for m in REUSED for p in outputs(m)},
         "Only the exact35 selected targets may be written")
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Actual ledger changed before selective installation")
    for path in bundle["output_files"]:
        need(safe["read_regular"](repo, path, missing=True) is None,
             "A selected output appeared before installation")
        safe["check_pin"](bundle["payload"][path], bundle["output_files"][path], "Selected install payload")
    actions = {}
    for path in sorted(bundle["output_files"]):
        actions[path] = safe["atomic_write"](repo, path, bundle["payload"][path], None)
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Selective output installation changed actual ledger bytes")
    installed_objects(repo, bundle, safe)
    return actions


def main():
    need(sys.argv[1:] in (["materialize"], ["install"]), "Use materialize or install")
    if sys.argv[1] == "materialize":
        materialize()
        return
    cfg, root, gate, base, safe, temp = runtime()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Selective intake receipt already exists")
    _, revisions = repair_map(cfg, gate, safe)
    raw = read_materialized(cfg, safe, temp)
    bundle = authenticate(raw, cfg["partial_retry"], cfg, revisions, base, safe, temp)
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for destination, original in (
        ("w20-partial-retry-prior-resource.json", "raw/w20-resource-monitor.json"),
        ("w20-partial-retry-prior-prebuild.json", "raw/w20-prebuild-verification.json"),
        ("w20-partial-retry-failed-source-history.json", "records/CURRENT_FAILED_SOURCE_HISTORY.json"),
        ("w20-partial-retry-earlier-failed-source-history.json", "records/EARLIER_SELECTED_SOURCE_FAILURE.json"),
        ("w20-partial-retry-combined-failed-source-history.json", "records/FAILED_SOURCE_HISTORY.json")):
        base["store_exact"](temp, destination, raw["files"][original], safe)
    actions = install_outputs(Path.cwd(), bundle, plan, safe)
    need(safe["read_regular"](temp, "w20-foundation191-intake.json") == plan["foundation_intake_raw"],
         "Current foundation191 receipt changed during selective installation")
    ledger_after = safe["read_regular"](Path.cwd() / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Actual6639 ledger changed after installation")
    pins = cfg["partial_retry"]
    receipt = dict(schema="p196-after34-next8-five-unreplayed-intake-v1",
        status="UNACCEPTED_FIVE_OBJECTS_RESTORED", source_commit=os.environ["GITHUB_SHA"],
        inputs_sha256=os.environ["INPUTS_SHA256"], helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, original_run_id=RUN_ID, original_job_id=JOB_ID,
        original_canonical_status="not-invoked", original_prebuild_status="PREBUILD_FAILED_CANONICAL_NOT_RUN",
        retention_commit=pins["retention_commit"], retention_manifest=pins["retention_manifest"],
        original_authentication=IMMUTABLE["records/AUTHENTICATION.json"], repair_map=cfg["repair_map"],
        objects=installed_objects(Path.cwd(), bundle, safe), output_files=bundle["output_files"],
        outputs=actions, restored_module_count=5, installed_output_count=35, restored_output_count=35,
        prior_object_resources=bundle["costs"], failed_source_cost_history=bundle["failed_source_history"],
        earlier_failed_source_cost_history=bundle["earlier_failed_source_history"],
        combined_failed_source_cost_history=bundle["combined_failed_source_history"],
        earlier_source_repair_map=IMMUTABLE["records/EARLIER_SOURCE_REPAIR_MAP.json"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6639,
        foundation_intake_sha256=plan["foundation_intake_sha256"], preserved_foundation_count=191,
        preserved_output_count=1337, original_retained_bytes_authenticated=True,
        current_successful_object_count=5, current_failed_source_count=3,
        original_completed_failure_preserved=True, earlier_selected_source_failure_preserved=True,
        failed_source_costs_applied_to_other_objects=False,
        object_keys_recomputed=False, original_zip_read=False, original_inner_archive_read=False,
        prior_foundation_payloads_read=False, existing_original_import_graph_reused=True,
        diagnostic_accepted_olean_files_adopted=0, diagnostic_accepted_olean_files_read=0,
        new_parser_execution=False, all_foundation_outputs_unchanged=True,
        foundation_preservation_basis="Exact source-bound191 intake metadata and35 disjoint absent-target writes; no foundation payload reread by this helper.",
        archived_ledger_installed=False, ledger_modified=False, new_replay_entries=0,
        acceptance_inferred=False, compiler_or_checker_executed=False,
        cost_policy="Carry each of the five exact original compile costs on its authenticated same object. Preserve the three distinct completed rc1 costs and the earlier zero-success history/map; changed sources use unchanged normal limits.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Five genuine unreplayed objects restored from35 retained copies; original191 metadata and6639 ledger unchanged.")


if __name__ == "__main__":
    main()

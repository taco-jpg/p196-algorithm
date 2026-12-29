#!/usr/bin/env python3
"""Read the one fixed failed236r1 artifact; no Lean, provider execution, or Git writes."""
import ast, base64, hashlib, io, json, os, pathlib, re, resource, stat, time
import urllib.error, urllib.parse, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
BRANCH = "p196-custody/f86-v163-recovery"
MAX = 32 * 1024 * 1024
START = time.monotonic()
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
SCOPE = os.environ.get("P196_DATA_SCOPE", "")
API = "https://api.github.com/repos/" + REPO
SPECS = {
  "236r1": {
    "run_id": 52577296315,
    "head": "710860545616c2506872a1d5840c3f815912818b",
    "job_id": 162684743987,
    "artifact_id": 18168171769,
    "artifact_bytes": 1577203,
    "artifact_sha256": "a9c0bbdd5527af8fd2e7968f02fa54e6c4c1a3a8d082c756f171178d4e21c766",
    "workflow_path": ".github/workflows/p196-thirteen-seven-contraction-repair01-core.yml",
    "runner_sha256": "c437a60f51cec6162e8e940bba964410e79a2bf4a619d527faed919d5f577aae",
    "targets": [
      "OneEightLow111ThirteenSevenContraction"
    ],
    "conclusion": "failure",
    "extra_public_log": {
      "path": "logs/01_OneEightLow111ThirteenSevenContraction_compile.log",
      "expected_bytes": 30243,
      "source_log_bytes_read": 16384,
      "rendered_prefix_characters": 12037,
      "known_rendered_hook_prefix": "OneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → True) ∧\n      (q = 1 → 4 ≤ 4 ∧ 4 ≤ 7) ∧\n        (q = 2 → 7 ≤ 4 ∧ 4 ≤ 9) ∧\n          (q = 3 → 4 = 9 ∨ 4 = 10 ∨ 4 = 11 ∨ 4 = 12 ∨ 4 = 14) ∧\n            (q = 4 → 4 = 9 ∨ 4 = 12 ∨ 4 = 13 ∨ 4 = 14) ∧ (q = 5 → 4 = 9 ∨ 4 = 14 ∨ 4 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → True) ∧\n      (q = 1 → 4 ≤ 4 ∧ 4 ≤ 7) ∧\n        (q = 2 → 7 ≤ 4 ∧ 4 ≤ 9) ∧\n          (q = 3 → 4 = 9 ∨ 4 = 10 ∨ 4 = 11 ∨ 4 = 12 ∨ 4 = 14) ∧\n            (q = 4 → 4 = 9 ∨ 4 = 12 ∨ 4 = 13 ∨ 4 = 14) ∧ (q = 5 → 4 = 9 ∨ 4 = 14 ∨ 4 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → True) ∧\n      (q = 1 → 4 ≤ 4 ∧ 4 ≤ 7) ∧\n        (q = 2 → 7 ≤ 4 ∧ 4 ≤ 9) ∧\n          (q = 3 → 4 = 9 ∨ 4 = 10 ∨ 4 = 11 ∨ 4 = 12 ∨ 4 = 14) ∧\n            (q = 4 → 4 = 9 ∨ 4 = 12 ∨ 4 = 13 ∨ 4 = 14) ∧ (q = 5 → 4 = 9 ∨ 4 = 14 ∨ 4 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → True) ∧\n      (q = 1 → 4 ≤ 4 ∧ 4 ≤ 7) ∧\n        (q = 2 → 7 ≤ 4 ∧ 4 ≤ 9) ∧\n          (q = 3 → 4 = 9 ∨ 4 = 10 ∨ 4 = 11 ∨ 4 = 12 ∨ 4 = 14) ∧\n            (q = 4 → 4 = 9 ∨ 4 = 12 ∨ 4 = 13 ∨ 4 = 14) ∧ (q = 5 → 4 = 9 ∨ 4 = 14 ∨ 4 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → True) ∧\n      (q = 1 → 4 ≤ 4 ∧ 4 ≤ 7) ∧\n        (q = 2 → 7 ≤ 4 ∧ 4 ≤ 9) ∧\n          (q = 3 → 4 = 9 ∨ 4 = 10 ∨ 4 = 11 ∨ 4 = 12 ∨ 4 = 14) ∧\n            (q = 4 → 4 = 9 ∨ 4 = 12 ∨ 4 = 13 ∨ 4 = 14) ∧ (q = 5 → 4 = 9 ∨ 4 = 14 ∨ 4 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 9 = 4) ∧\n      (q = 1 → 4 ≤ 9 ∧ 9 ≤ 7) ∧\n        (q = 2 → 7 ≤ 9 ∧ 9 ≤ 9) ∧\n          (q = 3 → True ∨ 9 = 10 ∨ 9 = 11 ∨ 9 = 12 ∨ 9 = 14) ∧\n            (q = 4 → True ∨ 9 = 12 ∨ 9 = 13 ∨ 9 = 14) ∧ (q = 5 → True ∨ 9 = 14 ∨ 9 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 9 = 4) ∧\n      (q = 1 → 4 ≤ 9 ∧ 9 ≤ 7) ∧\n        (q = 2 → 7 ≤ 9 ∧ 9 ≤ 9) ∧\n          (q = 3 → True ∨ 9 = 10 ∨ 9 = 11 ∨ 9 = 12 ∨ 9 = 14) ∧\n            (q = 4 → True ∨ 9 = 12 ∨ 9 = 13 ∨ 9 = 14) ∧ (q = 5 → True ∨ 9 = 14 ∨ 9 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 9 = 4) ∧\n      (q = 1 → 4 ≤ 9 ∧ 9 ≤ 7) ∧\n        (q = 2 → 7 ≤ 9 ∧ 9 ≤ 9) ∧\n          (q = 3 → True ∨ 9 = 10 ∨ 9 = 11 ∨ 9 = 12 ∨ 9 = 14) ∧\n            (q = 4 → True ∨ 9 = 12 ∨ 9 = 13 ∨ 9 = 14) ∧ (q = 5 → True ∨ 9 = 14 ∨ 9 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 9 = 4) ∧\n      (q = 1 → 4 ≤ 9 ∧ 9 ≤ 7) ∧\n        (q = 2 → 7 ≤ 9 ∧ 9 ≤ 9) ∧\n          (q = 3 → True ∨ 9 = 10 ∨ 9 = 11 ∨ 9 = 12 ∨ 9 = 14) ∧\n            (q = 4 → True ∨ 9 = 12 ∨ 9 = 13 ∨ 9 = 14) ∧ (q = 5 → True ∨ 9 = 14 ∨ 9 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 10 = 4) ∧\n      (q = 1 → 4 ≤ 10 ∧ 10 ≤ 7) ∧\n        (q = 2 → 7 ≤ 10 ∧ 10 ≤ 9) ∧\n          (q = 3 → 10 = 9 ∨ True ∨ 10 = 11 ∨ 10 = 12 ∨ 10 = 14) ∧\n            (q = 4 → 10 = 9 ∨ 10 = 12 ∨ 10 = 13 ∨ 10 = 14) ∧ (q = 5 → 10 = 9 ∨ 10 = 14 ∨ 10 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 11 = 4) ∧\n      (q = 1 → 4 ≤ 11 ∧ 11 ≤ 7) ∧\n        (q = 2 → 7 ≤ 11 ∧ 11 ≤ 9) ∧\n          (q = 3 → 11 = 9 ∨ 11 = 10 ∨ True ∨ 11 = 12 ∨ 11 = 14) ∧\n            (q = 4 → 11 = 9 ∨ 11 = 12 ∨ 11 = 13 ∨ 11 = 14) ∧ (q = 5 → 11 = 9 ∨ 11 = 14 ∨ 11 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 12 = 4) ∧\n      (q = 1 → 4 ≤ 12 ∧ 12 ≤ 7) ∧\n        (q = 2 → 7 ≤ 12 ∧ 12 ≤ 9) ∧\n          (q = 3 → 12 = 9 ∨ 12 = 10 ∨ 12 = 11 ∨ True ∨ 12 = 14) ∧\n            (q = 4 → 12 = 9 ∨ True ∨ 12 = 13 ∨ 12 = 14) ∧ (q = 5 → 12 = 9 ∨ 12 = 14 ∨ 12 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expected type must not contain free variables\n  q ≤ 5 ∧\n    (q = 0 → 12 = 4) ∧\n      (q = 1 → 4 ≤ 12 ∧ 12 ≤ 7) ∧\n        (q = 2 → 7 ≤ 12 ∧ 12 ≤ 9) ∧\n          (q = 3 → 12 = 9 ∨ 12 = 10 ∨ 12 = 11 ∨ True ∨ 12 = 14) ∧\n            (q = 4 → 12 = 9 ∨ True ∨ 12 = 13 ∨ 12 = 14) ∧ (q = 5 → 12 = 9 ∨ 12 = 14 ∨ 12 = 15)\nUse the '+revert' option to automatically cleanup and revert free variables.\nOneEightLow111ThirteenSevenContraction.lean:135:20: error: expe"
    }
  }
}
HELPER_SHA256 = "8ad6dd0ebf3f35571492f8942f0e88b3ff19e8020734906d6b05fec3f53487ac"

def require(value, label):
    if not value:
        raise ValueError(label)

def digest(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

AUTH = urllib.request.build_opener(NoRedirect())

def get_api(path):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    require(path.startswith("/") and "?" not in path and ".." not in path, "FIXED_API_PATH")
    req = urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-existing-artifact-DATA236R1"})
    with AUTH.open(req, timeout=30) as response:
        raw = response.read(MAX + 1)
    require(len(raw) <= MAX, "API_SIZE")
    return json.loads(raw)

def archive_bytes(spec):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "User-Agent": "P196-existing-artifact-DATA236R1"})
    try:
        with AUTH.open(request, timeout=30) as response:
            data = response.read(spec["artifact_bytes"] + 1)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308):
            raise
        location = error.headers["Location"]
        parsed = urllib.parse.urlsplit(location)
        require(parsed.scheme == "https" and parsed.hostname and
                parsed.username is None and parsed.password is None, "HTTPS_ARTIFACT_REDIRECT")
        # Send no GitHub authorization to the signed artifact storage endpoint.
        redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA236R1"})
        with urllib.request.urlopen(redirected, timeout=40) as response:
            data = response.read(spec["artifact_bytes"] + 1)
    require(len(data) == spec["artifact_bytes"] and
            hashlib.sha256(data).hexdigest() == spec["artifact_sha256"], "ORIGINAL_ZIP_IDENTITY")
    return data

def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_REF_NAME") == BRANCH and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "CURRENT_OWNED_SINGLE_RUN")
    require(SCOPE in SPECS and TOKEN, "FIXED_SCOPE_AND_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and
            ACTIVATION["status"] == "ROOT_APPROVED_EXISTING_ARTIFACT_DATA236R1" and
            ACTIVATION["scopes"] == ["236r1"] and
            ACTIVATION["native_runs"] == 0 and ACTIVATION["git_writes"] == 0, "CURRENT_DATA_ACTIVATION")
    task = ACTIVATION["task"]
    require(isinstance(task.get("taskId"), str) and bool(task["taskId"].strip()) and
            isinstance(ACTIVATION.get("approved_task_id"), str) and
            bool(ACTIVATION["approved_task_id"].strip()), "NONEMPTY_CURRENT_DATA_TASK_ID")
    require(task["agentNumber"] == 797 and task["owner"] == "bowen" and
            task["status"] == "active" and task["resultEventId"] is None and
            type(task["fence"]) is int and task["fence"] >= 1 and
            task["taskId"] == ACTIVATION["approved_task_id"] and
            time.time() * 1000 < task["expiresAt"], "CURRENT_DATA_CLAIM")
    require(hashlib.sha256(HELPER_SOURCE).hexdigest() == HELPER_SHA256, "REVIEWED_HELPER_IDENTITY")
    resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_FSIZE, (64 * 1024**2, 64 * 1024**2))
    spec = SPECS[SCOPE]
    run = get_api("/actions/runs/" + str(spec["run_id"]))
    require(run["head_sha"] == spec["head"] and run["head_branch"] == BRANCH and
            run["status"] == "completed" and run["conclusion"] == spec["conclusion"] and
            run["run_attempt"] == 1 and run["path"] == spec["workflow_path"], "ORIGINAL_RUN_BINDING")
    metadata = get_api("/actions/artifacts/" + str(spec["artifact_id"]))
    require(metadata["workflow_run"]["id"] == spec["run_id"] and
            metadata["workflow_run"]["head_sha"] == spec["head"] and
            metadata["size_in_bytes"] == spec["artifact_bytes"] and
            metadata["digest"] == "sha256:" + spec["artifact_sha256"] and
            metadata["expired"] is False, "ORIGINAL_ARTIFACT_BINDING")
    archive = archive_bytes(spec)
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-data236-repair01-" + SCOPE)
    root.mkdir(mode=0o700, exist_ok=False)
    evidence = root / "evidence"
    evidence.mkdir(mode=0o700)
    members, total = {}, 0
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        require(len(z.infolist()) <= 256, "ZIP_MEMBER_LIMIT")
        for item in z.infolist():
            path = pathlib.PurePosixPath(item.filename.rstrip("/") if item.is_dir() else item.filename)
            require(re.fullmatch(r"[A-Za-z0-9_./-]+", str(path)) and path.parts and
                    not path.is_absolute() and ".." not in path.parts and
                    str(path) == (item.filename.rstrip("/") if item.is_dir() else item.filename),
                    "ZIP_PATH")
            mode = item.external_attr >> 16
            if item.is_dir():
                require(item.file_size == 0 and stat.S_IFMT(mode) in (0, stat.S_IFDIR), "ZIP_DIRECTORY")
                continue
            require(stat.S_IFMT(mode) in (0, stat.S_IFREG) and str(path) not in members, "ZIP_REGULAR_UNIQUE")
            require(item.file_size <= MAX and total + item.file_size <= MAX, "ZIP_RAW_LIMIT")
            data = z.read(item)
            require(len(data) == item.file_size, "ZIP_MEMBER_SIZE")
            total += len(data)
            members[str(path)] = data
            target = evidence.joinpath(*path.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as output:
                output.write(data)
            target.chmod(stat.S_IMODE(mode) or 0o644)
    original = members["LEAN_VERIFICATION.json"]
    report = json.loads(original)
    require(report["github"]["GITHUB_SHA"] == spec["head"] and
            report["github"]["GITHUB_RUN_ID"] == str(spec["run_id"]) and
            report["github"]["GITHUB_RUN_ATTEMPT"] == "1" and
            report["target_order"] == spec["targets"] and report["canonical_pool_admission"] is False,
            "ORIGINAL_RECEIPT_BINDING")
    require(report["accepted_modules"] == [] and report["component_verified_prefix"] == [],
            "FAILED_SCOPE_HAS_NO_ACCEPTED_COMPONENT")
    native_source = members["control/HOSTED_RUNNER.py"]
    require(hashlib.sha256(native_source).hexdigest() == spec["runner_sha256"], "ORIGINAL_RUNNER_BINDING")
    # Parse the authenticated original data literal; never execute the original runner.
    tree = ast.parse(native_source.decode("utf-8"))
    nodes = [n.value for n in tree.body if isinstance(n, ast.Assign) and
             len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "TARGETS"]
    require(len(nodes) == 1, "SINGLE_TARGET_LITERAL")
    targets = ast.literal_eval(nodes[0])
    require([row["module"] for row in targets] == spec["targets"], "ORIGINAL_TARGETS")
    closure = json.loads(members["control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"])
    provider_modules = [row["module"] for row in closure["objects"]]
    require(not (set(spec["targets"]) & set(provider_modules)), "NO_PROVIDER_EXPORT")
    helper_scope = {"__name__": "p196_reviewed_optional_export"}
    exec(compile(HELPER_SOURCE, "REVIEWED_PUBLIC_EVIDENCE_EXPORT.py", "exec"), helper_scope)
    print("P196_DATA236R1_BOUND " + json.dumps({
        "scope": SCOPE, "native_run_id": spec["run_id"], "native_head": spec["head"],
        "artifact_id": spec["artifact_id"], "original_archive": digest(archive),
        "original_receipt": digest(original), "original_runner": digest(native_source),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0}, sort_keys=True), flush=True)
    helper_scope["emit_public_admitted_evidence"](evidence, targets, provider_modules)
    if "extra_public_log" in spec:
        row = spec["extra_public_log"]
        extra = members[row["path"]]
        matching = [stage for stage in report["stages"] if
                    stage.get("log", {}).get("path") == row["path"]]
        require(len(matching) == 1 and matching[0]["kind"] == "compile" and
                matching[0]["returncode"] == 1, "ORIGINAL_FAILED_LOG_STAGE")
        identity = digest(extra)
        require(all(identity[key] == matching[0]["log"][key]
                    for key in ("bytes", "sha256")) and
                identity["bytes"] == row["expected_bytes"], "ORIGINAL_FAILED_LOG_IDENTITY")
        # Raw bytes are bound above; this independent comparison is rendered hook text.
        require(row["source_log_bytes_read"] == 16 * 1024 and
                row["rendered_prefix_characters"] == len(row["known_rendered_hook_prefix"]) and
                row["rendered_prefix_characters"] == 12037 and
                row["expected_bytes"] > row["source_log_bytes_read"],
                "ACTUAL_TRUNCATED_HOOK_BOUNDARY")
        text = extra[:row["source_log_bytes_read"]].decode("utf-8", errors="replace")
        safe_lines = []
        for line in text.splitlines():
            if re.search(r"(?i)(authorization|bearer|BEGIN .*PRIVATE KEY|"
                         r"(?:password|passwd|credentials?|secret|token|cookie|"
                         r"access[_ -]?key|private[_ -]?key)\s*[:=]|"
                         r"gh[pousr]_[A-Za-z0-9]|github_pat_|AKIA[0-9A-Z]{16})", line):
                safe_lines.append("[REDACTED_SENSITIVE_LINE]")
            else:
                safe_lines.append(re.sub(r"(?i)[a-z][a-z0-9+.-]*://\S+",
                                         "[REDACTED_URL]", line))
        safe_text = "\n".join(safe_lines)
        require(safe_text[:row["rendered_prefix_characters"]] ==
                row["known_rendered_hook_prefix"], "KNOWN_RENDERED_FAILED_LOG_PREFIX")
        print("P196_DATA236R1_EXTRA " + json.dumps({
            "scope": SCOPE, "path": row["path"], **identity,
            "base64": base64.b64encode(extra).decode("ascii")}, sort_keys=True), flush=True)
    print("P196_DATA236R1_DONE " + json.dumps({
        "scope": SCOPE, "transport_elapsed_seconds": format(time.monotonic() - START, ".9f"),
        "native_calls": 0, "provider_calls": 0, "git_writes": 0,
        "component_admission": False}, sort_keys=True), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        safe = {"scope": SCOPE if SCOPE in SPECS else None,
                "status": "DATA_EXPORT_FAILED_NO_NATIVE", "error_type": type(error).__name__}
        if isinstance(error, urllib.error.HTTPError):
            safe["http_status"] = error.code
            safe["rate_limit_remaining"] = error.headers.get("X-RateLimit-Remaining")
            safe["rate_limit_reset"] = error.headers.get("X-RateLimit-Reset")
        print("P196_DATA236R1_FAILED " + json.dumps(safe, sort_keys=True), flush=True)
        raise SystemExit(1)

#!/usr/bin/env python3
"""Read the one fixed failed231r1 artifact; no Lean, provider execution, or Git writes."""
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
  "231r1": {
    "run_id": 52574863327,
    "head": "cf93c40b79d8b5272d3b2c1c325687b78a678bc1",
    "job_id": 162676251499,
    "artifact_id": 18169030425,
    "artifact_bytes": 1520671,
    "artifact_sha256": "affbd8e2770648eed66b59ff1fae19c8f0043fdc0dd13ddd83dea120ec755e8a",
    "workflow_path": ".github/workflows/p196-small-four-finite-high-exit-core-repair01.yml",
    "runner_sha256": "7c11da3324e61f355526a5474c50d0bc99b80014b62384c50c91932c80cb28e3",
    "targets": [
      "OneEightLow111SmallFourFiniteExit"
    ],
    "conclusion": "failure",
    "extra_public_log": {
      "path": "logs/01_OneEightLow111SmallFourFiniteExit_compile.log",
      "expected_bytes": 17513,
      "source_log_bytes_read": 16384,
      "rendered_prefix_characters": 13394,
      "known_rendered_hook_prefix": "OneEightLow111SmallFourFiniteExit.lean:283:61: error: application type mismatch\n  Lean.Omega.Int.add_congr\n    (Eq.trans (id (Eq.refl ↑base))\n      (Eq.symm\n        (Lean.Omega.LinearCombo.coordinate_eval 19\n          (Lean.Omega.Coeffs.ofList\n            [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑i, ↑(U i), ↑(carry U i),\n              ↑(carry U (L - (i + 1))), ↑(carry (nextColumns (nextColumns U L) L) (L - (i + 1))), ↑(T i), ↑(R i),\n              ↑(carry T i), ↑(carry R i), ↑(carry T (L - j)), ↑(Q i), ↑(carry R (L - j)), ↑base, ↑(carry P (W - i)),\n              ↑(P i), ↑(carry U (L - (j + 1))), ↑(carry T (L - (j + 1))), ↑(carry R (L - (j + 1))), ↑(carry U j),\n              ↑(carry T j), ↑(carry R j), ↑(carry U (L - j)), ↑(U j + a) / 10, ↑(U j), ↑(T j + b) / 10, ↑(T j),\n              ↑(R j + c) / 10, ↑(R j), ↑(U j) / 10, ↑(T j + 1) / 10, ↑(Q j), ↑(R j) / 10, ↑nextBase, ↑small,\n              ↑(Exists.choose _fvar.59650)]))))\n    (Eq.trans (id (Eq.refl ↑h₁✝¹.choose))\n      (Eq.symm\n        (Lean.Omega.LinearCombo.coordinate_eval 41\n          (Lean.Omega.Coeffs.ofList\n            [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑i, ↑(U i), ↑(carry U i),\n              ↑(carry U (L - (i + 1))), ↑(carry (nextColumns (nextColumns U L) L) (L - (i + 1))), ↑(T i), ↑(R i),\n              ↑(carry T i), ↑(carry R i), ↑(carry T (L - j)), ↑(Q i), ↑(carry R (L - j)), ↑base, ↑(carry P (W - i)),\n              ↑(P i), ↑(carry U (L - (j + 1))), ↑(carry T (L - (j + 1))), ↑(carry R (L - (j + 1))), ↑(carry U j),\n              ↑(carry T j), ↑(carry R j), ↑(carry U (L - j)), ↑(U j + a) / 10, ↑(U j), ↑(T j + b) / 10, ↑(T j),\n              ↑(R j + c) / 10, ↑(R j), ↑(U j) / 10, ↑(T j + 1) / 10, ↑(Q j), ↑(R j) / 10, ↑nextBase, ↑small,\n              ↑(Exists.choose _fvar.59650)]))))\nargument\n  Eq.trans (id (Eq.refl ↑h₁✝¹.choose))\n    (Eq.symm\n      (Lean.Omega.LinearCombo.coordinate_eval 41\n        (Lean.Omega.Coeffs.ofList\n          [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑i, ↑(U i), ↑(carry U i),\n            ↑(carry U (L - (i + 1))), ↑(carry (nextColumns (nextColumns U L) L) (L - (i + 1))), ↑(T i), ↑(R i),\n            ↑(carry T i), ↑(carry R i), ↑(carry T (L - j)), ↑(Q i), ↑(carry R (L - j)), ↑base, ↑(carry P (W - i)),\n            ↑(P i), ↑(carry U (L - (j + 1))), ↑(carry T (L - (j + 1))), ↑(carry R (L - (j + 1))), ↑(carry U j),\n            ↑(carry T j), ↑(carry R j), ↑(carry U (L - j)), ↑(U j + a) / 10, ↑(U j), ↑(T j + b) / 10, ↑(T j),\n            ↑(R j + c) / 10, ↑(R j), ↑(U j) / 10, ↑(T j + 1) / 10, ↑(Q j), ↑(R j) / 10, ↑nextBase, ↑small,\n            ↑(Exists.choose _fvar.59650)])))\nhas type\n  ↑h₁✝¹.choose =\n    (Lean.Omega.LinearCombo.coordinate 41).eval\n      (Lean.Omega.Coeffs.ofList\n        [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑i, ↑(U i), ↑(carry U i),\n          ↑(carry U (L - (i + 1))), ↑(carry (nextColumns (nextColumns U L) L) (L - (i + 1))), ↑(T i), ↑(R i),\n          ↑(carry T i), ↑(carry R i), ↑(carry T (L - j)), ↑(Q i), ↑(carry R (L - j)), ↑base, ↑(carry P (W - i)), ↑(P i),\n          ↑(carry U (L - (j + 1))), ↑(carry T (L - (j + 1))), ↑(carry R (L - (j + 1))), ↑(carry U j), ↑(carry T j),\n          ↑(carry R j), ↑(carry U (L - j)), ↑(U j + a) / 10, ↑(U j), ↑(T j + b) / 10, ↑(T j), ↑(R j + c) / 10, ↑(R j),\n          ↑(U j) / 10, ↑(T j + 1) / 10, ↑(Q j), ↑(R j) / 10, ↑nextBase, ↑small, ↑(Exists.choose _fvar.59650)]) : Prop\nbut is expected to have type\n  ?c = ?d : Prop\nOneEightLow111SmallFourFiniteExit.lean:297:8: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (8000000) has been reached\nUse `set_option maxHeartbeats <num>` to set the limit.\n\nAdditional diagnostic information may be available using the `set_option diagnostics true` command.\nOneEightLow111SmallFourFiniteExit.lean:295:36: error: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (8000000) has been reached\nUse `set_option maxHeartbeats <num>` to set the limit.\n\nAdditional diagnostic information may be available using the `set_option diagnostics true` command.\nOneEightLow111SmallFourFiniteExit.lean:308:4: error: (deterministic) timeout at `«tactic execution»`, maximum number of heartbeats (8000000) has been reached\nUse `set_option maxHeartbeats <num>` to set the limit.\n\nAdditional diagnostic information may be available using the `set_option diagnostics true` command.\nOneEightLow111SmallFourFiniteExit.lean:662:24: error: application type mismatch\n  Lean.Omega.Int.add_congr\n    (Eq.trans (Int.ofNat_emod (T i + 1) 10)\n      (Eq.trans (Int.emod_def (↑(T i + 1)) 10)\n        (Eq.trans\n          (Lean.Omega.Int.sub_congr\n            (Eq.trans (Int.ofNat_add (T i) 1)\n              (Eq.trans\n                (Lean.Omega.Int.add_congr\n                  (Eq.trans (id (Eq.refl ↑(T i)))\n                    (Eq.symm\n                      (Lean.Omega.LinearCombo.coordinate_eval 17\n                        (Lean.Omega.Coeffs.ofList\n                          [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i),\n                            ↑base, ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                            ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                            ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                            ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)]))))\n                  (id (Eq.refl ↑1)))\n                (Eq.symm\n                  (Lean.Omega.LinearCombo.add_eval { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n                    { const := 1 }\n                    (Lean.Omega.Coeffs.ofList\n                      [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i),\n                        ↑base, ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                        ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                        ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                        ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\n            (Eq.trans\n              (Lean.Omega.Int.mul_congr (id (Eq.refl 10))\n                (Eq.trans (id (Eq.refl (↑(T i + 1) / 10)))\n                  (Eq.symm\n                    (Lean.Omega.LinearCombo.coordinate_eval 21\n                      (Lean.Omega.Coeffs.ofList\n                        [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i),\n                          ↑base, ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                          ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                          ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                          ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\n              (Eq.symm\n                (Lean.Omega.LinearCombo.mul_eval { const := 10 }\n                  { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n                  (Lean.Omega.Coeffs.ofList\n                    [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i), ↑base,\n                      ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                      ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                      ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                      ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])\n                  (of_decide_eq_true (id (Eq.refl true)))))))\n          (Eq.symm\n            (Lean.Omega.LinearCombo.sub_eval\n              { const := 1, coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n              { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] }\n              (Lean.Omega.Coeffs.ofList\n                [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i), ↑base,\n                  ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)), ↑(carry R (L - j)),\n                  ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10, ↑(T i + b) / 10, ↑(Q i),\n                  ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632), ↑(U (i + 1)),\n                  ↑(nextColumns (nextColumns (nextColumns U L) L) L i)]))))))\nargument\n  Eq.trans (Int.ofNat_emod (T i + 1) 10)\n    (Eq.trans (Int.emod_def (↑(T i + 1)) 10)\n      (Eq.trans\n        (Lean.Omega.Int.sub_congr\n          (Eq.trans (Int.ofNat_add (T i) 1)\n            (Eq.trans\n              (Lean.Omega.Int.add_congr\n                (Eq.trans (id (Eq.refl ↑(T i)))\n                  (Eq.symm\n                    (Lean.Omega.LinearCombo.coordinate_eval 17\n                      (Lean.Omega.Coeffs.ofList\n                        [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i),\n                          ↑base, ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                          ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                          ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                          ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)]))))\n                (id (Eq.refl ↑1)))\n              (Eq.symm\n                (Lean.Omega.LinearCombo.add_eval { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n                  { const := 1 }\n                  (Lean.Omega.Coeffs.ofList\n                    [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i), ↑base,\n                      ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                      ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                      ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                      ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\n          (Eq.trans\n            (Lean.Omega.Int.mul_congr (id (Eq.refl 10))\n              (Eq.trans (id (Eq.refl (↑(T i + 1) / 10)))\n                (Eq.symm\n                  (Lean.Omega.LinearCombo.coordinate_eval 21\n                    (Lean.Omega.Coeffs.ofList\n                      [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i),\n                        ↑base, ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                        ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                        ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632),\n                        ↑(U (i + 1)), ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\n            (Eq.symm\n              (Lean.Omega.LinearCombo.mul_eval { const := 10 }\n                { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n                (Lean.Omega.Coeffs.ofList\n                  [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i), ↑base,\n                    ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)),\n                    ↑(carry R (L - j)), ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10,\n                    ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10, ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632), ↑(U (i + 1)),\n                    ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])\n                (of_decide_eq_true (id (Eq.refl true)))))))\n        (Eq.symm\n          (Lean.Omega.LinearCombo.sub_eval\n            { const := 1, coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] }\n            { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] }\n            (Lean.Omega.Coeffs.ofList\n              [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), ↑(U j), ↑i, ↑(U i), ↑base,\n                ↑(carry U i), ↑(carry T i), ↑(carry R i), ↑(carry U (L - j)), ↑(carry T (L - j)), ↑(carry R (L - j)),\n                ↑(T i), ↑(U i + 1) / 10, ↑(U i + a) / 10, ↑(R i), ↑(T i + 1) / 10, ↑(T i + b) / 10, ↑(Q i), ↑(R i) / 10,\n                ↑(R i + c) / 10, ↑(Exists.choose _fvar.2786632), ↑(U (i + 1)),\n                ↑(nextColumns (nextColumns (nextColumns U L) L) L i)])))))\nhas type\n  ↑((T i + 1) % 10) =\n    ({ const := 1, coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] } -\n          { coeffs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] }).eval\n      (Lean.Omega.Coeffs.ofList\n        [↑L, ↑W, ↑(carry P W), ↑(P 0), ↑(carry U L), ↑(carry T L), ↑(carry R L), "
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
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "P196-existing-artifact-DATA231R1"})
    with AUTH.open(req, timeout=30) as response:
        raw = response.read(MAX + 1)
    require(len(raw) <= MAX, "API_SIZE")
    return json.loads(raw)

def archive_bytes(spec):
    require(time.monotonic() - START < 180, "DATA_DEADLINE")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "User-Agent": "P196-existing-artifact-DATA231R1"})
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
        redirected = urllib.request.Request(location, headers={"User-Agent": "P196-existing-artifact-DATA231R1"})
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
            ACTIVATION["status"] == "ROOT_APPROVED_EXISTING_ARTIFACT_DATA231R1" and
            ACTIVATION["scopes"] == ["231r1"] and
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
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("p196-data231-repair01-" + SCOPE)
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
    print("P196_DATA231R1_BOUND " + json.dumps({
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
                row["rendered_prefix_characters"] == 13394 and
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
        print("P196_DATA231R1_EXTRA " + json.dumps({
            "scope": SCOPE, "path": row["path"], **identity,
            "base64": base64.b64encode(extra).decode("ascii")}, sort_keys=True), flush=True)
    print("P196_DATA231R1_DONE " + json.dumps({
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
        print("P196_DATA231R1_FAILED " + json.dumps(safe, sort_keys=True), flush=True)
        raise SystemExit(1)

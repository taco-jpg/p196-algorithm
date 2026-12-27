"""Shared fixed scope and exact saved-source loading; no search on import."""
from __future__ import annotations
import hashlib
import importlib.util
import json
import sys
from pathlib import Path

CASE = "d64b-actual196-checkpoint100-catalog20-root171-source01"
STATES = 20
ROOT_ROW_UNITS = {
    "enabled": True,
    "unit_clauses": 171,
    "new_variables": 0,
    "root": 0,
    "regular_letters": 19,
    "states": 20,
    "condition": "d(0,a,p) implies p <= a+1",
    "vendor_bfs_sb": False,
    "earlier_parents": False,
    "all_states_reachable_required": False,
    "helper": {
        "bytes": 1812,
        "sha256": "c4743da5384c126e1ea459626eb7b94ffd56cf48f158fc938a846a23a7bcf06a",
        "git_blob": "d395e746bf27ea7d215dd6115d6de17bec345289"
    },
    "kernel_source": {
        "bytes": 5033,
        "sha256": "602a8c494fd877987a607cf5c59fdd89cec28049cc0cc215ac600a7a522c55d2",
        "git_blob": "cf37f677efb4fecf34e9bb8ee3ac7e878365f1cf"
    },
    "kernel_outcome": {
        "bytes": 6042,
        "sha256": "7124d572554f4fdced07c50981f9b531516846b1388f40da002a82c17166a52e",
        "git_blob": "b02b37ec8c761edf6f3448dd2500e255665e3bfd"
    },
    "kernel_actual": {
        "bytes": 4256,
        "sha256": "5afa32ff8f433ea6aff94b8b28adb883283eba15a2b5d6bcb8dfba23882977e7",
        "git_blob": "ea5f630c2396c68ee1438f1490a6a4d5e9170a8f"
    },
    "theorem": "Actual196StateRenaming.CatalogSymmetry.RootClauses.catalog_closed_safe_seed_units",
    "equivalence_theorem": "Actual196StateRenaming.CatalogSymmetry.RootClauses.catalog_units_equivalence",
    "semantic_qualification": "Strictly restricts labelled tables; equisatisfiable by root-fixing state relabeling preserving full accepted language and every Catalog flag. No same-table equivalence claim."
}
GLOBAL_CATALOG = {
    "rows": {
        "bytes": 264671,
        "sha256": "9cd06be14f482629cc16623f73b52af07599f9fd5015f7adbdf695fb26b5f385",
        "git_blob": "9318bfbe41fd28120110eb3d46b11ebab4dcbb37"
    },
    "catalog_source": {
        "bytes": 15084,
        "sha256": "851d07e9b2e0c000c8af122570338a5f3caeacdfe66465f747cdf86aaa926c0b",
        "git_blob": "36405d7b8241f44140518801e0617b1598c64569"
    },
    "canonical_receipt": {
        "bytes": 856990,
        "sha256": "ddb3b11eb804e754eb1fa6d81c8c88398d118990846be4286eb3457552ce66f9",
        "git_blob": "cb28f79cb0723d1b607883aec09b2ed4f3b7956d"
    },
    "negative_words": 1491,
    "implication_edges": 877,
    "qualification": "Consequences of global Closed/Safe only; no original-seed acceptance premise."
}
N100_TEXT = "44757771534490515617290699271561508443627774644"
VENDOR = {
    "folded.py": {"bytes": 4800, "sha256": "5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a"},
    "synth.py": {"bytes": 9556, "sha256": "71c850dadc462113ff38415276a8288ef30c8e927ac924c3e9e0b4d0212a8754"},
    "check.py": {"bytes": 5419, "sha256": "75af713ff05d8dcbb686671bdfdac30f3a0551033a20e104d25ff1f4fe2acda7"},
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def read_exact(path, expected, maximum=4 * 1024 * 1024):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "regular pinned file required")
    require(path.stat().st_size <= maximum, "input size cap")
    data = path.read_bytes()
    actual = identity(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], "input identity mismatch: " + key)
    return data

def read_scope(path):
    data = Path(path).read_bytes()
    require(len(data) < 65536, "scope size cap")
    scope = json.loads(data)
    require(scope["schema"] == "d64b-seed100-catalog-root171-scope-v1", "scope schema")
    require(scope["case"] == CASE and scope["base"] == 10 and scope["states"] == STATES, "fixed relation")
    require(scope["checkpoint_decimal"] == N100_TEXT and scope["checkpoint_width"] == 47, "checkpoint literal")
    require(scope["seed_time"] == 100 and scope["acceptance"] == "word100_only", "seed scope")
    require(scope["partial"] is False and scope["symmetry_breaking"] is False, "total scope with vendor BFS disabled")
    require(scope["original_seed_required"] is False, "original seed excluded")
    for key in ("anchors", "positive_samples", "negative_cuts", "implication_samples", "refinements"):
        require(scope[key] == [], "no inherited seed-dependent constraints: " + key)
    require(scope["vendor"] == VENDOR, "vendor pins")
    require(scope["global_catalog"] == GLOBAL_CATALOG, "complete seed-independent Catalog authority")
    require(scope["encoding"] == "shared_prefix_catalog_root171_v1", "exact material encoding")
    require(scope["certificate_relation"] == "root_bounded_relabeling_class_checkpoint100", "same full seed language up to state relabeling")
    require(scope["root_row_units"] == ROOT_ROW_UNITS, "exact accepted root-unit contract")
    return scope, identity(data)

def checkpoint_word():
    # This is a digit/fold conversion of the already proved N100 literal.
    # There is no reverse-and-add orbit calculation.
    n = int(N100_TEXT)
    digits = []
    while n:
        digits.append(n % 10)
        n //= 10
    require(len(digits) == 47, "checkpoint width")
    pairs = [digits[i] + digits[46 - i] for i in range(23)]
    center_digit = digits[23]
    return pairs, center_digit

def load_vendor(directory, with_checker=False):
    directory = Path(directory).resolve()
    names = ["folded.py", "synth.py"] + (["check.py"] if with_checker else [])
    for name in names:
        read_exact(directory / name, VENDOR[name])
    require("folded" not in sys.modules, "isolated vendor module context required")
    modules = {}
    for filename in names:
        name = "folded" if filename == "folded.py" else "_seed100_" + filename[:-3]
        spec = importlib.util.spec_from_file_location(name, directory / filename)
        require(spec is not None and spec.loader is not None, "module loader")
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        modules[filename] = module
    return modules

def write_json_new(path, value):
    data = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    with Path(path).open("xb") as f:
        f.write(data)
    return identity(data)

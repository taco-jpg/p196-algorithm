#!/usr/bin/env python3
"""Restore the unchanged315-product completed208 authority for eighteen-source incoming refinement.

Usage: restore_inputs.py NESTED_ORIGINAL211_DONOR RECEIPT
The immutable original202 helper is read-only authority. No old main, source
compilation, official replay, guessed provider identity or ledger union is allowed.
"""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys

sys.dont_write_bytecode = True
_PACKET_DIR = Path(__file__).resolve(strict=True).parent
_CHECKOUT = Path.cwd().resolve(strict=True)
PARENT_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions"
PARENT_HELPER = PARENT_PACKET + "/continue_original202.py"
PARENT_HELPER_BLOB = "a98c4482e1e198ae16debbeccdb4aefd1d226fc7"
TARGET_CONSTANTS_BLOB = "3fb33afcb1284ce86336a11ee69f8db337ae6213"
REGISTRY_BLOB = "f3084b243543120b45b4df92bf8bffa17a2ccbee"
CONTINUATION_PRODUCER = json.loads(r'''{
  "status": "BOUND_ORIGINAL208_SUCCESS_RAW_RUNTIME_VALIDATION_REQUIRED",
  "source_commit": "5b99425ec1064006ba4aa759ca8544fc74bec0e5",
  "base_commit": "c01b53f781e51e0a4bbe6446c59b8735d429688c",
  "run_id": 51898600920,
  "job_id": 160456502120,
  "run_attempt": 1,
  "artifact": {
    "id": 17892881541,
    "name": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-evidence-51898600920-1",
    "bytes": 1553711256,
    "sha256": "b41f709beec04edf4f154ed220d91385510579f0fb98dca5408199d866fd0eeb"
  },
  "expected_bound_payloads": 18964,
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions",
  "runtime": "serotine90-actual-incoming-prefix-exclusions-original202-continuation",
  "manifest": "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-inputs.json",
  "intake": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-intake.json",
  "imported": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-full-imported-audits.json",
  "acceptance": "serotine90-actual-incoming-prefix-exclusions-original202-continuation-acceptance.json",
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 7168630,
      "sha256": "8292cd8e3b30d72ef951f687657f58b8fa96053082273525a7d53265a454deb9",
      "computed_git_blob": "61ba55c7a0bc912592eb99de5495b1ab5cc85f3b"
    },
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-inputs.json": {
      "bytes": 43406,
      "sha256": "0ed577c039d279c4d140fe68a14522a85d384f75a213c4242d0154740c737162",
      "computed_git_blob": "807cb3c59dab8026d03482f2272ce501a8423c4c"
    },
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-intake.json": {
      "bytes": 344663,
      "sha256": "8de6e50881e04fcd5049664337952bf12b6ce2de8c03abcf1b1c8e29a050cd7b",
      "computed_git_blob": "ac00d3d8c29e235a1d428cda85a8741c3c88fe7a"
    },
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-full-imported-audits.json": {
      "bytes": 255867,
      "sha256": "3d6cb0acc9d03127525135d6327cbca091d86c5f9ede5158170b50d290b282e0",
      "computed_git_blob": "4458a7c576cd1674282f0189da658355bb41d5f1"
    },
    "serotine90-actual-incoming-prefix-exclusions-original202-continuation-acceptance.json": {
      "bytes": 398029,
      "sha256": "d8b853360cd48d8b69242ec64da04899563b0fe767fe622661feec0564ed6d90",
      "computed_git_blob": "8af71f05851d4685b7101e75c6ce5d25a194bbe4"
    }
  },
  "original_first_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes": "a145de632575859ec563b1888845a0c3eb3081b83055f6ff2b9a117c40b5728b",
    "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric": "5b7b1f0bf72efa920ae0680ef72e48dc697201896a00ac27c266ecc3abf4c0a5",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth": "4ad0bee266f23c76b0efa2cae5eecdb54a133b4236835996eec7db687b69aa69",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingComposition": "de1ff56bb9cfc0910772f1a56be4f6e5831c04008de026eab20516156e003799",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric": "43c716a20b5df89530a910a5d41b1024bfa28b7f0141018c399b19e771a4326c",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming": "d0fbe6cb30465da7e6e07dabb3900307a49d2906dbde8a54c98f25d2b57a9d19"
  },
  "original202_source_commit": "0f076d732ed86cbfed47ad161256fac0dbdc4fbe",
  "original202_run_id": 51890937196,
  "original202_artifact_id": 17889833128,
  "original202_view": "original/original205/original/original202/",
  "ledger_pin": {
    "bytes": 7514,
    "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
    "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
  },
  "compiled_source_modules": 7,
  "original_first_official_replays": 7,
  "source_axiom_endpoints": 20,
  "original_imported_examples": 5,
  "continuation_imported_examples": 15,
  "complete_imported_examples": 20,
  "explicit_arguments": 188,
  "current_continuation_source_compilations": 0,
  "current_continuation_official_replays": 0,
  "protected_products": 315,
  "fixed_source_files": {
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_original202.py": "a98c4482e1e198ae16debbeccdb4aefd1d226fc7",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continue_imported_audits.py": "0f22befed682b47c3c3d02d3bf097646db5ab331",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-workflow.yml": "65da3c4c10d4d46503d64a36a8910d5aa7ca6afb",
    "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions/continuation-audits/Audit2.lean.txt": "06c14a43c24dc0eadcfb570f81f43b7620c46ad8"
  },
  "recovery_carrier205_source_commit": "9d908cba568326b4c3e2d90ac2be5fc074889db4",
  "recovery_carrier205_artifact_id": 17891790786
}''')

CARRIER211 = json.loads(r'''{
  "status": "BOUND_ORIGINAL211_FAILED_TRANSPORT_CARRIER_ONLY",
  "source_commit": "65eaba2e39b3b30f590d1f5d0dcf8eadc802b5ae",
  "base_commit": "8fa565ca7d64d1a69a51e7928ae36b5e6520344d",
  "run_id": 51901881711,
  "job_id": 160467011697,
  "run_attempt": 1,
  "artifact": {
    "id": 17894378096,
    "name": "serotine90-actual-four-incoming-prefix-exclusions-evidence-51901881711-1",
    "bytes": 1583817843,
    "sha256": "3e13712e1367a282b017ccd0b441455c940632769b91beecad98e4e459dfcd88"
  },
  "binding_pin": {
    "bytes": 7756877,
    "computed_git_blob": "5d87239a9219f7bf0935b2024d6d129c2236aed2",
    "sha256": "abcfeed32efbb6e316757b2fe986c3f3b051a01da24ba07b5ddae38e27609ee5"
  },
  "expected_bound_payloads": 19474,
  "expected_missing": [
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.c.hash",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFiveZeroNineIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenNineNineIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenFourteenZeroIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFiveZeroNineIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenNineNineIncomingReturn.trace",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenFourteenZeroIncomingReturn.trace",
    "serotine90-actual-four-incoming-prefix-exclusions-acceptance.json",
    "serotine90-actual-four-incoming-prefix-exclusions-full-imported-audits.json"
  ],
  "expected_custody_errors": [],
  "original208_view": "original/continuation202/",
  "native_outcomes_required": false,
  "excluded_native_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenZeroIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroNineIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroNineIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenNineNineIncomingReturn",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourteenNineNineIncomingReturn"
  ],
  "raw_receipt_pins": {
    "artifact-bindings.json": {
      "bytes": 7756877,
      "computed_git_blob": "5d87239a9219f7bf0935b2024d6d129c2236aed2",
      "sha256": "abcfeed32efbb6e316757b2fe986c3f3b051a01da24ba07b5ddae38e27609ee5"
    },
    "lean/.lake/kernel-replay-ok.json": {
      "bytes": 7514,
      "computed_git_blob": "32788c91bf6b1744dcfbd3671b64cac0702b2ddc",
      "sha256": "1e840d022c12606d2ba7515f13d3f4f4abe9a69bca5002c7c2928525933f88ca"
    },
    "serotine90-actual-four-incoming-prefix-exclusions-intake.json": {
      "bytes": 18790431,
      "computed_git_blob": "7c620d1c87eeabb694cd4bb325cc49fdfa057011",
      "sha256": "7f33ac18efcb340f31d64a9ccae393fb790a38cf805812803832974746d07496"
    },
    "serotine90-actual-four-incoming-prefix-exclusions-verification.json": {
      "bytes": 834998,
      "computed_git_blob": "5a88cc18637ab1ad653c16b05588226b24a42fb1",
      "sha256": "79b1e4912344660b090171ed5264c7ab96e45fb3c866c1f83385ef25b130abb5"
    }
  },
  "diagnostic_report": "serotine90-actual-four-incoming-prefix-exclusions-verification.json",
  "saved_original_log": {
    "git_blob": "a1134e01af685799e8897b775c4761ebd01fe1af",
    "bytes": 1425706,
    "acquisition_by": "root",
    "new_original_log_acquisitions": 0
  },
  "authority_scope": "Transport only. No outer211 fresh product, key, ledger, proof, replay or audit is admitted. Complete nested208 is independently authenticated by unchanged reader and validator.",
  "metadata_provenance": "Root terminal metadata plus exact saved original211 log stdout. No provider/archive acquisition by this author."
}''')
SOURCE_PEER_INDEXES = ["5654135da72c5d4638206b9933fb0441a6203728","bd4157167cdace3767ff50ffdd7cab953b90ab3c","af534180dc1e9b2d73b96ae984bd43c85057bc83","49bf2677258487dc8b3574186ccb1cf3022db394","d3b267bc27df61296460199619b0433f02c4ec85","c9e3aef6b85a5043658adc2c45d87745c1c35493","2b20eb218c8afd89fa9273d7cbbbc4d2bc49c8de","a846d4b24a33eadf078f1d61c19ca3f83c00ed30","fce5047d52a49e3670bad0fe19c57effd0505379","a65c719132c5a39d253906201e32318198882f24","0aad776da56035b452041e8184c9292fc684baa1","e70aa97fc8daf82eef6af933d1b9ce7761ea66bc","50942bc02ca4680cacf91d2ff6878378c9a8909a"]
SOURCE_REPAIR_PEER = "0950ac3b8785317e0a7e3c5b3a812102b6f3b420"
CURRENT235_REPAIR_PEERS = ["bdfdf3ecc60dceb12b027745edd0186e44a98523", "98569e9f175196f0e3b82da0774d24a45c002d23"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def _git(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def _import_exact(path, expected, label):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), "Missing immutable helper: " + label)
    require(_git(path.read_bytes()) == expected, "Immutable helper changed: " + label)
    spec = importlib.util.spec_from_file_location("actual_four_incoming_immutable_" + label, path)
    require(spec is not None and spec.loader is not None, "Immutable loader unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    require(module.__name__ != "__main__", "A historical main must not run")
    return module


_c = _import_exact(_CHECKOUT / PARENT_HELPER, PARENT_HELPER_BLOB, "continuation202")
_t = _c.import_authority(_CHECKOUT)
_targets = _import_exact(_PACKET_DIR / "target_constants.py", TARGET_CONSTANTS_BLOB, "targets")

for _name in ("sha", "record", "git_blob", "source_path", "object_stem", "build_paths",
              "safe_path", "regular_bytes", "check_record", "parse_json", "replay_key",
              "validate_report", "write_receipt", "install_exact", "installed_file_fingerprint",
              "declared_audits", "load_pinned_parser"):
    globals()[_name] = getattr(_t, _name)
for _name in ("TOOLCHAIN", "CONTROLS", "CONTROL_PINS", "LEDGER", "FOUNDATION", "AXIOMS"):
    globals()[_name] = copy.deepcopy(getattr(_t, _name))
for _name in vars(_targets):
    if _name.startswith("APPLICATION_"):
        globals()[_name] = copy.deepcopy(getattr(_targets, _name))

PRODUCER_TAGS = ["continuation202"]
APPLICATION_ACCEPTED_MODULES = [*_t.APPLICATION_ACCEPTED_MODULES, *_t.APPLICATION_MODULES]
APPLICATION_ACCEPTED_KEYS = {
    **_t.APPLICATION_ACCEPTED_KEYS, **CONTINUATION_PRODUCER["original_first_replay_keys"]}
APPLICATION_ACCEPTED_SOURCE_BLOBS = {
    **_t.APPLICATION_ACCEPTED_SOURCE_BLOBS, **_t.APPLICATION_BLOBS}
APPLICATION_ACCEPTED_IMPORTS = copy.deepcopy({
    **_t.APPLICATION_ACCEPTED_IMPORTS, **_t.APPLICATION_IMPORTS})
APPLICATION_IMPORTED_KEYS = {m: APPLICATION_ACCEPTED_KEYS[m] for m in APPLICATION_IMPORTED_MODULES}
APPLICATION_MODULE_DONORS = {m: "continuation202" for m in APPLICATION_ACCEPTED_MODULES}
APPLICATION_RETAINED_NOT_IMPORTED_MODULES = [
    m for m in APPLICATION_ACCEPTED_MODULES if m not in APPLICATION_IMPORTED_MODULES]
APPLICATION_OWNER_PINS = {
    **_t.APPLICATION_OWNER_PINS,
    "lean/registry.d/" + _t.APPLICATION_PROJECT + ".json": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2"}
APPLICATION_OWNER_DONORS = {name: "continuation202" for name in APPLICATION_OWNER_PINS}
APPLICATION_SUPPORT_FILES = copy.deepcopy(_t.APPLICATION_SUPPORT_FILES)
APPLICATION_KNOWN_ABSENT_KEYS = copy.deepcopy(_t.APPLICATION_KNOWN_ABSENT_KEYS)
APPLICATION_PROVENANCE_ONLY_MODULES = list(dict.fromkeys([
    *[m for m in _t.APPLICATION_PROVENANCE_ONLY_MODULES if m not in APPLICATION_IMPORTED_MODULES],
    *APPLICATION_RETAINED_NOT_IMPORTED_MODULES]))
APPLICATION_AUTHORITY_HELPERS = {
    **copy.deepcopy(_t.APPLICATION_AUTHORITY_HELPERS),
    "original_seven_target_wrapper": {
        "path": PARENT_PACKET + "/restore_inputs.py",
        "git_blob": "6ddc03aa51c748ae7499374e3d367738414245b9"},
    "completed_original202_continuation": {"path": PARENT_HELPER, "git_blob": PARENT_HELPER_BLOB},
    "current_target_constants": {"path": APPLICATION_PACKET + "/target_constants.py",
                              "git_blob": TARGET_CONSTANTS_BLOB},
}

APPLICATION_ACCEPTANCE_AUTHORITIES = {}
for _module in APPLICATION_ACCEPTED_MODULES:
    if _module in _t.APPLICATION_ACCEPTED_MODULES:
        _old_authority = _t.APPLICATION_ACCEPTANCE_AUTHORITIES[_module]
        _relative = (_c.SPEC["view_prefixes"][_old_authority["donor"]]
                     + _old_authority["path"])
    else:
        _relative = _c.SPEC["original_report"]
    APPLICATION_ACCEPTANCE_AUTHORITIES[_module] = {
        "donor": "continuation202",
        "path": CONTINUATION_PRODUCER["original202_view"] + _relative,
    }

identity = _c.identity
check_pin = _c.check_pin


def producer_metadata(tag="continuation202"):
    require(tag == "continuation202", "Only the completed continuation is a live producer")
    return copy.deepcopy(CONTINUATION_PRODUCER)


def producer_receipt(tag="continuation202"):
    row = producer_metadata(tag)
    return {"source_commit": row["source_commit"], "base_commit": row["base_commit"],
            "run_id": row["run_id"], "job_id": row["job_id"],
            "run_attempt": row["run_attempt"], "artifact": row["artifact"],
            "raw_receipt_pins": row["raw_receipt_pins"],
            "original_first_replay_keys": row["original_first_replay_keys"],
            "original202_source_commit": row["original202_source_commit"],
            "original202_run_id": row["original202_run_id"],
            "source_compilations_in_continuation": 0,
            "official_replays_in_continuation": 0,
            "complete_imported_examples": 20, "explicit_arguments": 188}


def require_continuation_producer_pins():
    p = CONTINUATION_PRODUCER
    def no_null(value):
        if isinstance(value, dict):
            return all(no_null(v) for v in value.values())
        if isinstance(value, list):
            return all(no_null(v) for v in value)
        return value is not None
    require(no_null(p), "Successful continuation provider identities remain unbound")
    require(re.fullmatch(r"[0-9a-f]{40}", p["source_commit"])
            and re.fullmatch(r"[0-9a-f]{40}", p["base_commit"])
            and p["source_commit"] != _c.SPEC["source_commit"],
            "A distinct completed-continuation source is required")
    require(all(type(p[k]) is int and p[k] > 0 for k in ("run_id", "job_id", "run_attempt"))
            and p["run_attempt"] == 1
            and type(p["artifact"]["id"]) is int and p["artifact"]["id"] > 0
            and type(p["artifact"]["bytes"]) is int and p["artifact"]["bytes"] > 0
            and isinstance(p["artifact"]["name"], str) and p["artifact"]["name"]
            and re.fullmatch(r"[0-9a-f]{64}", p["artifact"]["sha256"])
            and type(p["expected_bound_payloads"]) is int and p["expected_bound_payloads"] > 18268,
            "Original continuation provider metadata is incomplete")
    for name, pin in p["raw_receipt_pins"].items():
        require(set(pin) == {"bytes", "sha256", "computed_git_blob"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                and re.fullmatch(r"[0-9a-f]{40}", pin["computed_git_blob"]),
                "A complete raw continuation receipt pin is required: " + name)
    require(set(p["original_first_replay_keys"]) == set(_t.APPLICATION_MODULES)
            and all(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key)
                    for key in p["original_first_replay_keys"].values()),
            "The seven original FIRST keys must be actual bound values")
    require(p["ledger_pin"] == _c.SPEC["raw_receipt_pins"][LEDGER]
            and p["ledger_pin"]["bytes"] == 7514,
            "The completed continuation must retain the genuine7514 ledger")


def carrier_metadata():
    return copy.deepcopy(CARRIER211)


def require_carrier211_pins():
    p = CARRIER211
    require(p["status"] == "BOUND_ORIGINAL211_FAILED_TRANSPORT_CARRIER_ONLY"
            and p["source_commit"] == "65eaba2e39b3b30f590d1f5d0dcf8eadc802b5ae"
            and p["base_commit"] == "8fa565ca7d64d1a69a51e7928ae36b5e6520344d"
            and (p["run_id"], p["job_id"], p["run_attempt"]) == (51901881711, 160467011697, 1)
            and p["artifact"] == {
                "id": 17894378096,
                "name": "serotine90-actual-four-incoming-prefix-exclusions-evidence-51901881711-1",
                "bytes": 1583817843,
                "sha256": "3e13712e1367a282b017ccd0b441455c940632769b91beecad98e4e459dfcd88"},
            "Exact original211 transport identity is unavailable or changed")
    require(p["binding_pin"] == {
                "bytes": 7756877, "computed_git_blob": "5d87239a9219f7bf0935b2024d6d129c2236aed2",
                "sha256": "abcfeed32efbb6e316757b2fe986c3f3b051a01da24ba07b5ddae38e27609ee5"}
            and p["expected_bound_payloads"] == 19474
            and len(p["expected_missing"]) == 42
            and p["expected_custody_errors"] == []
            and p["original208_view"] == "original/continuation202/"
            and p["native_outcomes_required"] is False,
            "Original211 binding/view or failure classification changed")
    require(len(p["excluded_native_modules"]) == 9
            and not (set(p["excluded_native_modules"]) & set(APPLICATION_ACCEPTED_MODULES))
            and not (set(p["excluded_native_modules"]) & set(APPLICATION_MODULES)),
            "Outer211 new proof outputs must remain outside selected custody and targets")
    require(p["raw_receipt_pins"][LEDGER] == CONTINUATION_PRODUCER["ledger_pin"]
            and p["raw_receipt_pins"]["artifact-bindings.json"] == p["binding_pin"]
            and p["raw_receipt_pins"][p["diagnostic_report"]] == {
                "bytes": 834998, "computed_git_blob": "5a88cc18637ab1ad653c16b05588226b24a42fb1",
                "sha256": "79b1e4912344660b090171ed5264c7ab96e45fb3c866c1f83385ef25b130abb5"},
            "Exact carrier receipts or bounded diagnostic export identity changed")
    for pin in p["raw_receipt_pins"].values():
        require(isinstance(pin["bytes"], int) and pin["bytes"] > 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                and re.fullmatch(r"[0-9a-f]{40}", pin["computed_git_blob"]),
                "Unbound original211 raw receipt")
    require_continuation_producer_pins()


def read_carried_completed_continuation(directory, checkout):
    require_carrier211_pins()
    carrier = Path(directory)
    require(carrier.is_dir() and not carrier.is_symlink(),
            "Only the actual original211 extracted carrier is admitted")
    carrier = carrier.resolve(strict=True)
    p = CARRIER211
    raw = regular_bytes(carrier, "artifact-bindings.json")
    check_pin(raw, p["binding_pin"], "Complete pinned original211 binding")
    binding = parse_json(raw, "Original211 transport binding")
    require(binding["source_commit"] == p["source_commit"]
            and str(binding["run_id"]) == str(p["run_id"])
            and str(binding["run_attempt"]) == str(p["run_attempt"])
            and binding["missing"] == p["expected_missing"]
            and binding["custody_errors"] == p["expected_custody_errors"]
            and binding["preserved_original_view_prefixes"] == {
                "continuation202": p["original208_view"]},
            "Wrong actual outer211 identity, missing set or preserved208 view")
    files = binding["files"]
    require(isinstance(files, dict) and len(files) == p["expected_bound_payloads"]
            and "artifact-bindings.json" not in files
            and not (set(files) & set(p["expected_missing"]))
            and not any(name.startswith(p["original208_view"]) for name in p["expected_missing"]),
            "Wrong whole carrier inventory or incomplete nested208 view")
    disk = set()
    for path in carrier.rglob("*"):
        require(not path.is_symlink(), "Symlink in original211 carrier")
        if path.is_file():
            disk.add(path.relative_to(carrier).as_posix())
        else:
            require(path.is_dir(), "Special member in original211 carrier")
    require(disk == set(files) | {"artifact-bindings.json"},
            "Unbound, missing or extra original211 carrier member")
    for name, pin in files.items():
        require(isinstance(name, str) and name == Path(name).as_posix()
                and not Path(name).is_absolute() and ".." not in Path(name).parts
                and isinstance(pin, dict) and set(pin) == {"bytes", "sha256"},
                "Noncanonical original211 member record")
        require(_c.stream_record(safe_path(carrier, name)) == pin,
                "Original211 member bytes differ: " + name)
    for name, pin in p["raw_receipt_pins"].items():
        check_pin(regular_bytes(carrier, name), pin, "Pinned raw original211 record: " + name)
    inner = safe_path(carrier, p["original208_view"].rstrip("/"))
    inner, inner_binding = read_completed_continuation(inner, checkout)
    # No outer source, object, replay key, proof result or ledger is selected.
    return carrier, binding, inner, inner_binding



def require_application_target_pins():
    require(APPLICATION_PACKET == "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement",
            "Wrong fixed eighteen-source packet")
    require(len(APPLICATION_MODULES) == len(set(APPLICATION_MODULES)) == 18
            and len(APPLICATION_AUDITS) == len(set(APPLICATION_AUDITS)) == 29
            and list(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [13, 10, 10, 12, 9, 9, 23, 10, 10, 6, 11, 23, 10, 10, 8, 23, 10, 10, 5, 5, 8, 23, 10, 10, 23, 0, 0, 10, 10]
            and sum(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321,
            "Exact eighteen-target/full-twenty-nine audit scope is required")
    require(len(APPLICATION_ACCEPTED_MODULES) == len(set(APPLICATION_ACCEPTED_MODULES)) == 45
            and len(APPLICATION_OWNER_PINS) == 24
            and len(APPLICATION_AUTHORITY_HELPERS) == 12
            and len(APPLICATION_IMPORTED_MODULES) == 3
            and len(APPLICATION_RETAINED_NOT_IMPORTED_MODULES) == 42,
            "Exact45/315/24 restored scope and3 imports are required")
    require(APPLICATION_ACCEPTED_MODULES == [
                *_t.APPLICATION_ACCEPTED_MODULES, *_t.APPLICATION_MODULES]
            and APPLICATION_IMPORTED_MODULES == [
                FOUNDATION,
                "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
                "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"],
            "Original source ordering or actual imported closure changed")
    require(not (set(APPLICATION_MODULES) & set(APPLICATION_ACCEPTED_MODULES)),
            "A fresh module overlaps an accepted original")
    require(APPLICATION_OWNER_PINS == {
                **_t.APPLICATION_OWNER_PINS,
                "lean/registry.d/" + _t.APPLICATION_PROJECT + ".json":
                    "70433433d7f306f38dd5ef7f7725d09cbdb7dee2"},
            "Actual24 ownership-file map differs")
    require(APPLICATION_KNOWN_ABSENT_KEYS == _t.APPLICATION_KNOWN_ABSENT_KEYS,
            "Historical absence authority must remain unchanged")
    declared = []
    for module in APPLICATION_MODULES:
        require(re.fullmatch(r"[0-9a-f]{40}", APPLICATION_BLOBS[module])
                and APPLICATION_SOURCE_AUDITS[module] == APPLICATION_ENDPOINTS[module]
                and APPLICATION_FRESH_DEPENDENCIES[module] == [
                    dep for dep in APPLICATION_IMPORTS[module] if dep in APPLICATION_MODULES],
                "Fresh literal source/audit/dependency identity differs")
        for dep in APPLICATION_IMPORTS[module]:
            require(dep in APPLICATION_ACCEPTED_MODULES or dep in APPLICATION_MODULES,
                    "Unbound project dependency")
            if dep in APPLICATION_MODULES:
                require(APPLICATION_MODULES.index(dep) < APPLICATION_MODULES.index(module),
                        "Fresh source order is not topological")
        declared.extend(APPLICATION_ENDPOINTS[module])
    require(declared == APPLICATION_AUDITS and APPLICATION_STANDARD_IMPORTS == [],
            "Full selected audit order or standard-import allowance differs")
    require(set(APPLICATION_PUBLIC_TYPES) == set(APPLICATION_RESULT_TYPES)
            == set(APPLICATION_EXPLICIT_ARGUMENT_COUNTS) == set(APPLICATION_AUDITS),
            "Full public type/result maps differ")
    require_carrier211_pins()
    require(isinstance(SOURCE_REPAIR_PEER, str)
            and re.fullmatch(r"[0-9a-f]{40}", SOURCE_REPAIR_PEER)
            and len(SOURCE_PEER_INDEXES) == 13
            and CURRENT235_REPAIR_PEERS == ["bdfdf3ecc60dceb12b027745edd0186e44a98523",
                                           "98569e9f175196f0e3b82da0774d24a45c002d23"],
            "Actual223 source repair and complete mathematical reviews remain unbound")

def require_application_audit_contract(manifest, module, source):
    text = source.decode("utf-8")
    require(manifest["audit_public_types"] == APPLICATION_PUBLIC_TYPES
            and manifest["audit_result_types"] == APPLICATION_RESULT_TYPES
            and manifest["audit_explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
            "Candidate public interface differs")
    for endpoint in APPLICATION_ENDPOINTS[module]:
        header = APPLICATION_PUBLIC_TYPES[endpoint]
        require(text.count(header + " := by") == 1
                and header.rstrip().endswith(APPLICATION_RESULT_TYPES[endpoint].rstrip()),
                "Complete unspecialized source type/result differs: " + endpoint)


def read_completed_continuation(directory, checkout):
    require_continuation_producer_pins()
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(),
            "Only the completed continuation's extracted archive is admitted")
    directory = directory.resolve(strict=True)
    binding_raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(binding_raw, CONTINUATION_PRODUCER["raw_receipt_pins"]["artifact-bindings.json"],
              "Completed continuation binding")
    binding = parse_json(binding_raw, "Completed continuation complete binding")
    p = CONTINUATION_PRODUCER
    require(binding["schema"] == "p196-original202-continuation-artifact-binding-v1"
            and binding["source_commit"] == p["source_commit"]
            and str(binding["run_id"]) == str(p["run_id"])
            and str(binding["run_attempt"]) == str(p["run_attempt"])
            and binding["missing"] == [] and binding["custody_errors"] == []
            and binding["original_source_commit"] == _c.SPEC["source_commit"]
            and binding["original_run_id"] == _c.SPEC["run_id"]
            and binding["original_artifact"] == _c.SPEC["artifact"]
            and binding["original_view_prefix"] == "original/original205/original/original202/"
            and binding["recovery_carrier205"] == _c.RECOVERY205
            and binding["recovery_carrier_prefix"] == "original/original205/"
            and binding["historical_instruction_archive_omissions"] == ["AGENTS.md"],
            "Completed continuation identity or final custody differs")
    files = binding["files"]
    require(isinstance(files, dict) and len(files) == p["expected_bound_payloads"]
            and "artifact-bindings.json" not in files, "Wrong complete parent inventory")
    disk = set()
    for path in directory.rglob("*"):
        require(not path.is_symlink(), "Symlink in completed continuation artifact")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special parent archive member")
    require(disk == set(files) | {"artifact-bindings.json"},
            "Unbound, missing or extra parent member")
    for name, pin in files.items():
        require(isinstance(name, str) and name == Path(name).as_posix()
                and not Path(name).is_absolute() and ".." not in Path(name).parts
                and isinstance(pin, dict) and set(pin) == {"bytes", "sha256"},
                "Noncanonical parent member record")
        require(_c.stream_record(safe_path(directory, name)) == pin,
                "Completed parent member bytes differ: " + name)
    for name, pin in p["raw_receipt_pins"].items():
        check_pin(regular_bytes(directory, name), pin, "Actual completed parent receipt: " + name)
    check_pin(regular_bytes(directory, LEDGER), p["ledger_pin"],
              "Completed parent's real unchanged ledger")
    for name, blob in p["fixed_source_files"].items():
        require(git_blob(regular_bytes(directory, name)) == blob
                and regular_bytes(checkout, name) == regular_bytes(directory, name),
                "Pinned continuation source differs: " + name)
    require(regular_bytes(directory, _c.SPEC["workflow"]) ==
            regular_bytes(directory, PARENT_PACKET + "/continuation-workflow.yml"),
            "Actual active/archive parent workflow bytes differ")
    return directory, binding


def validate_completed_continuation(checkout, directory, binding):
    """Authenticate the full successful parent and both untouched historical archives."""
    t, p = _t, CONTINUATION_PRODUCER
    SPEC, RUNTIME, PACKET = _c.SPEC, _c.RUNTIME, _c.PACKET
    MANIFEST_NAME, RECOVERY205 = _c.MANIFEST_NAME, _c.RECOVERY205
    root, tmp = directory, directory
    manifest = parse_json(regular_bytes(directory, p["manifest"]), "Actual parent continuation manifest")
    require(manifest == _c.expected_manifest(t, PARENT_HELPER_BLOB, p["base_commit"]),
            "Exact completed parent manifest differs")
    completed_imported = parse_json(regular_bytes(directory, p["imported"]),
                                    "Actual completed parent imported receipt")
    prepared_input = parse_json(regular_bytes(directory, p["intake"]),
                                "Actual completed parent restoration receipt")
    historical_carrier = Path(prepared_input["carrier_directory"])
    historical_directory = Path(prepared_input["original_directory"])
    parent_tmp = historical_carrier.parent
    require(historical_carrier.is_absolute()
            and str(parent_tmp).startswith("/home/runner/work/")
            and historical_carrier.name == RUNTIME + "-original205-donor"
            and historical_directory == historical_carrier / "original" / "original202",
            "Original parent's recorded carrier and nested paths differ")
    receipt = t.parse_json(t.regular_bytes(tmp, RUNTIME + "-intake.json"),
                           "Current continuation intake")
    require(receipt["schema"] == "p196-original202-continuation-intake-v1"
            and receipt["status"] == "EXACT_ORIGINAL202_PRODUCTS_READY_FOR_REMAINING_IMPORTED_EXAMPLES"
            and receipt["source_commit"] == p["source_commit"]
            and receipt["base_commit"] == manifest["base_commit"]
            and receipt["manifest"] == identity(t.regular_bytes(root / PACKET, MANIFEST_NAME))
            and receipt["carrier_directory"] == str(parent_tmp / (RUNTIME + "-original205-donor"))
            and receipt["original_directory"] == str(parent_tmp / (RUNTIME + "-original205-donor") / "original" / "original202")
            and receipt["source_module_compilations"] == receipt["kernel_replay_invocations"]
                == receipt["ledger_entries_synthesized"] == 0,
            "Current continuation preparation identity differs")
    require(receipt["original"]["source_commit"] == SPEC["source_commit"]
            and receipt["original"]["run_id"] == SPEC["run_id"]
            and receipt["original"]["raw_receipt_pins"] == SPEC["raw_receipt_pins"]
            and receipt["original"]["original_imported_status"] == "FAILED_CLOSED"
            and receipt["original"]["original_after315_record_present"] is False
            and receipt["original"]["original_final_acceptance_present"] is False,
            "Historical incomplete status changed")
    require(receipt["recovery_carrier"]["source_commit"] == RECOVERY205["source_commit"]
            and receipt["recovery_carrier"]["run_id"] == RECOVERY205["run_id"]
            and receipt["recovery_carrier"]["raw_receipt_pins"] == RECOVERY205["raw_receipt_pins"]
            and receipt["recovery_carrier"]["source_module_compilations"]
                == receipt["recovery_carrier"]["kernel_replay_invocations"]
                == receipt["recovery_carrier"]["imported_examples_executed"] == 0,
            "Original205 failed-carrier context changed")
    products = _c.all_product_names(t)
    require(set(receipt["installed315_fingerprints"]) == set(products)
            and set(receipt["validated_install_plan"]) == set(products) | {t.LEDGER},
            "Current315 preservation coverage differs")
    for name in products:
        require(completed_imported["all315_product_fingerprints_after"][name] == receipt["installed315_fingerprints"][name],
                "A restored product changed or was regenerated: " + name)
        t.check_record(t.regular_bytes(root, name), receipt["validated_install_plan"][name], name)
    check_pin(t.regular_bytes(root, t.LEDGER), SPEC["raw_receipt_pins"][t.LEDGER],
              "Unchanged original202 real ledger")
    require(receipt["ledger"] == SPEC["raw_receipt_pins"][t.LEDGER],
            "Prepared ledger identity differs")
    for name, pin in receipt["protected_checkout_files"].items():
        t.check_record(t.regular_bytes(root, name), pin, "Protected continuation checkout: " + name)
    for name in receipt["protected_absent_agents_files"]:
        require(not t.safe_path(root, name).exists(), "Instruction file appeared during continuation: " + name)

    prepared = receipt
    carrier, carrier_binding, failure = _c.authenticate_recovery_carrier(
        directory / "original" / "original205", checkout, t)
    require(prepared["recovery_carrier"] == _c.recovery_carrier_context(
                carrier, carrier_binding, failure, t),
            "Completed parent preserves a different original205 failure context")
    original_directory, original_binding = _c.authenticate_archive(
        carrier / "original" / "original202", checkout, t)
    validated = _c.validate_original202_content(checkout, original_directory, t, original_binding)
    require(prepared["original"] == _c.original_context(validated, original_directory, t),
            "Completed parent preserves a different original202 context")
    require(validated["new_keys"] == p["original_first_replay_keys"],
            "Actual bound parent keys differ from original202 SAME-object keys")
    for name in _c.all_product_names(t):
        raw = regular_bytes(directory, name)
        _c.check_fingerprint(t, raw, prepared["installed315_fingerprints"][name], name)
        require(raw == regular_bytes(original_directory, name),
                "Parent315 bytes differ from the original202 objects")
    current_raw = t.regular_bytes(tmp, RUNTIME + "-full-imported-audits.json")
    current = t.parse_json(current_raw, "Completed imported continuation")
    expected_inputs = _c.current_audit_inputs(t)
    require(current["schema"] == "p196-original202-imported-continuation-v1"
            and current["status"] == "ALL_TWENTY_FULL_IMPORTED_EXAMPLES_COMPLETED_ACROSS_ORIGINAL202_AND_CONTINUATION"
            and current["source_commit"] == p["source_commit"]
            and current["original_source_commit"] == SPEC["source_commit"]
            and current["original_run_id"] == SPEC["run_id"]
            and current["inputs"] == expected_inputs
            and current["original_partial_receipt"] == SPEC["raw_receipt_pins"][SPEC["original_imported_receipt"]]
            and current["original_failed_audit2"] == SPEC["original_error"]
            and current["retained_original_ordinals"] == [0, 1]
            and current["current_ordinals"] == [2, 3, 4, 5, 6]
            and current["source_module_compilations"] == current["kernel_replay_invocations"] == 0
            and current["retained_original_imported_examples"] == 5
            and current["new_imported_example_file_invocations"] == 5
            and current["current_full_example_count"] == 15
            and current["full_example_count"] == 20
            and len(current["new_results"]) == 5 and len(current["results"]) == 7,
            "Complete current/imported-original scope differs")
    original_results = validated["partial_imported"]["results"][:2]
    require(current["retained_original_results"] == original_results
            and current["results"][:2] == original_results
            and [row["ordinal"] for row in current["new_results"]] == [2, 3, 4, 5, 6]
            and current["results"][2:] == [row["outcome"] for row in current["new_results"]],
            "Successful original audits were changed or a current audit was omitted")
    work = directory / "full-imported-audits"
    require(work.is_dir() and not work.is_symlink(), "Current imported work directory absent")
    expected_names = {"Audit" + str(i) + ext for i in range(7) for ext in (".lean", ".log")}
    require({p.name for p in work.iterdir()} == expected_names
            and all(p.is_file() and not p.is_symlink() for p in work.iterdir()),
            "Imported examples produced unexpected files or output objects")
    for i, (row, outcome) in enumerate(zip(expected_inputs, current["results"])):
        raw = t.regular_bytes(root, row["path"])
        _c.validate_audit_source(t, row, raw)
        local_name, log_name = "Audit" + str(i) + ".lean", "Audit" + str(i) + ".log"
        require(t.regular_bytes(work, local_name) == raw
                and outcome["module"] == row["module"]
                and outcome["source_git_blob"] == row["git_blob"]
                and outcome["source"] == record(raw)
                and outcome["endpoints"] == row["endpoints"]
                and outcome["explicit_arguments"] == row["explicit_arguments"]
                and outcome["returncode"] == 0
                and outcome["log"] == record(t.regular_bytes(work, log_name)),
                "Complete imported outcome/source/log differs: " + str(i))
        if i < 2:
            require(outcome == original_results[i]
                    and t.regular_bytes(work, log_name) == t.regular_bytes(original_directory / "full-imported-audits", log_name),
                    "Original successful imported evidence was rewritten")
        else:
            require(outcome["command"] == ["lake", "env", "lean", str(parent_tmp / (RUNTIME + "-full-imported-audits") / local_name)]
                    and outcome["timed_out"] is False
                    and type(outcome["elapsed_seconds"]) in (int, float)
                    and 0 <= outcome["elapsed_seconds"] <= 61,
                    "Current command/elapsed scope differs")
    products = _c.all_product_names(t)
    after = copy.deepcopy(current["all315_product_fingerprints_after"])
    require(after == prepared["installed315_fingerprints"]
            == current["all315_product_fingerprints_before"]
            == current["all315_product_fingerprints_after"],
            "A reused product changed or was regenerated")
    ledger_raw = t.regular_bytes(root, t.LEDGER)
    require(current["ledger_before"] == current["ledger_after"] == identity(ledger_raw)
            == SPEC["raw_receipt_pins"][t.LEDGER]
            and ledger_raw == t.regular_bytes(original_directory, t.LEDGER),
            "Original202 real ledger changed or was supplemented")
    for name in products:
        require(t.regular_bytes(root, name) == t.regular_bytes(original_directory, name),
                "A continued product differs from the original archive")
    for module, key in validated["new_keys"].items():
        stem = t.object_stem(module)
        require(t.replay_key(t.regular_bytes(root, stem + ".olean"),
                             t.regular_bytes(root, stem + ".trace")) == key,
                "Current SAME-object original replay key differs")
    error_copy = t.regular_bytes(tmp, RUNTIME + "-original-Audit2.log")
    require(error_copy == t.regular_bytes(original_directory, SPEC["original_error"]["path"]),
            "Original935-byte diagnostic was not retained exactly")
    result = {
        "schema": "p196-original202-completed-imported-continuation-acceptance-v1",
        "status": "EXACT_ORIGINAL202_SOURCE_REPLAYS_AND_TWENTY_FULL_IMPORTED_EXAMPLES_ACCEPTED",
        "source_commit": p["source_commit"], "base_commit": manifest["base_commit"],
        "original_source_commit": SPEC["source_commit"], "original_run_id": SPEC["run_id"],
        "original_job_id": SPEC["job_id"], "original_run_attempt": 1,
        "original_artifact": copy.deepcopy(SPEC["artifact"]),
        "recovery_carrier205": copy.deepcopy(prepared["recovery_carrier"]),
        "original_instruction_omissions": copy.deepcopy(validated["instruction_omissions"]),
        "source_modules": list(t.APPLICATION_MODULES),
        "original_first_replay_keys": dict(validated["new_keys"]),
        "original_source_module_compilations": 7,
        "original_first_official_replays": 7, "original_source_axiom_endpoints": 20,
        "current_source_module_compilations": 0, "current_kernel_replay_invocations": 0,
        "preserved_original_imported_examples": 5, "current_imported_example_files": 5,
        "current_imported_examples": 15, "complete_imported_examples": 20,
        "audited_endpoints": list(t.APPLICATION_AUDITS),
        "explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "complete_source_public_types": dict(t.APPLICATION_PUBLIC_TYPES),
        "public_result_types": dict(t.APPLICATION_RESULT_TYPES),
        "observed_source_axioms": copy.deepcopy(validated["source_axioms"]),
        "original_raw_receipt_pins": copy.deepcopy(SPEC["raw_receipt_pins"]),
        "original_intake_authority_path": "original/original205/original/original202/" + SPEC["original_intake"],
        "original_intake_authority": copy.deepcopy(SPEC["raw_receipt_pins"][SPEC["original_intake"]]),
        "original_older38_authorities_validated": True,
        "original_dependency_identities": copy.deepcopy(validated["dependency_records"]),
        "original_incomplete_imported_receipt": copy.deepcopy(SPEC["raw_receipt_pins"][SPEC["original_imported_receipt"]]),
        "original_imported_after315_existed": False,
        "original_final_acceptance_existed": False,
        "original_before315_fingerprints": copy.deepcopy(validated["partial_imported"]["all315_product_fingerprints_before"]),
        "continuation_intake": identity(t.regular_bytes(tmp, RUNTIME + "-intake.json")),
        "continuation_imported_receipt": identity(current_raw),
        "all315_product_fingerprints_before": copy.deepcopy(prepared["installed315_fingerprints"]),
        "all315_product_fingerprints_after": after,
        "all315_original_bytes_and_continuation_stats_unchanged": True,
        "live_ledger": identity(ledger_raw), "ledger_entries_synthesized": 0,
        "known_absent_accepted_keys": dict(t.APPLICATION_KNOWN_ABSENT_KEYS),
        "observed_older_ledger_membership": copy.deepcopy(validated["original_membership"]),
        "original_error": {**copy.deepcopy(SPEC["original_error"]), "preserved_exact": True},
        "evidence_limit": "The seven source compilations, FIRST official SAME-object replays and20 source-axiom endpoints occurred only in original202. This continuation compiles only15 previously incomplete imported examples in files2..6, retains five successful original examples, and preserves315 reused product bytes/current stat identities plus the authentic7514-byte ledger. The original failed imported status and absent original final acceptance/after315 are never rewritten.",
    }
    acceptance = parse_json(regular_bytes(directory, p["acceptance"]),
                            "Actual completed-continuation acceptance")
    require(acceptance == result,
            "The complete actual parent acceptance differs from its unchanged validator")
    require(acceptance["all315_original_bytes_and_continuation_stats_unchanged"] is True
            and acceptance["current_source_module_compilations"] == 0
            and acceptance["current_kernel_replay_invocations"] == 0
            and acceptance["complete_imported_examples"] == 20
            and acceptance["explicit_endpoint_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
            "Parent source/replay/imported scopes differ")
    keys = {**t.APPLICATION_ACCEPTED_KEYS, **validated["new_keys"]}
    ledger_raw = regular_bytes(directory, LEDGER)
    ledger = parse_json(ledger_raw, "Completed parent real ledger")
    check_pin(ledger_raw, p["ledger_pin"], "Selected genuine parent ledger")
    require(ledger == validated["ledger"] and FOUNDATION not in ledger,
            "The real parent ledger was changed or merged")
    for module in APPLICATION_ACCEPTED_MODULES:
        source = regular_bytes(directory, source_path(module))
        require(git_blob(source) == APPLICATION_ACCEPTED_SOURCE_BLOBS[module],
                "Parent source identity differs")
        stem = object_stem(module)
        require(replay_key(regular_bytes(directory, stem + ".olean"),
                           regular_bytes(directory, stem + ".trace")) == keys[module],
                "Parent SAME-object accepted key differs")
    for name, blob in APPLICATION_OWNER_PINS.items():
        require(git_blob(regular_bytes(directory, name)) == blob,
                "Parent original24 owner map differs: " + name)
    return {"directory": directory, "binding": binding,
            "manifest": manifest, "intake": prepared,
            "imported": current, "acceptance": acceptance,
            "original202": validated, "original202_directory": original_directory,
            "accepted_keys": keys, "ledger": ledger, "ledger_raw": ledger_raw,
            "original315_fingerprints": prepared["installed315_fingerprints"],
            "raw_receipt_pins": copy.deepcopy(p["raw_receipt_pins"])}



def load_authorities(root):
    for row in APPLICATION_AUTHORITY_HELPERS.values():
        require(git_blob(regular_bytes(root, row["path"])) == row["git_blob"],
                "Immutable current authority helper differs: " + row["path"])
    return _t.load_authorities(root)


def application_input_path(module, name):
    require(module in APPLICATION_ACCEPTED_MODULES
            and name in [source_path(module), *build_paths(module)],
            "Unselected original member")
    return name


def observed_ledger_membership(ledger):
    require(isinstance(ledger, dict), "Original replay ledger is not an object")
    result = {}
    for module in APPLICATION_ACCEPTED_MODULES:
        present = module in ledger
        require(not present or ledger[module] == APPLICATION_ACCEPTED_KEYS[module],
                "Original genuine ledger conflicts with accepted key: " + module)
        result[module] = {"present": present, "accepted_key": APPLICATION_ACCEPTED_KEYS[module]}
    for module in APPLICATION_KNOWN_ABSENT_KEYS:
        require(module not in ledger, "A proved-absent key was inserted into the original ledger")
    return result


def validate_selected_inputs(parent, parser):
    directory = parent["directory"]
    require(parent["accepted_keys"] == APPLICATION_ACCEPTED_KEYS,
            "The complete original45 accepted-key authority differs")
    selected = {}
    for module in APPLICATION_ACCEPTED_MODULES:
        name = source_path(module)
        raw = regular_bytes(directory, name)
        require(git_blob(raw) == APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(raw.decode("utf-8")) == APPLICATION_ACCEPTED_IMPORTS[module],
                "Original accepted source/import identity differs: " + module)
        members = {name: raw}
        for name in build_paths(module):
            raw = regular_bytes(directory, name)
            _c.check_fingerprint(_t, raw, parent["original315_fingerprints"][name], name)
            members[name] = raw
        stem = object_stem(module)
        require(replay_key(members[stem + ".olean"], members[stem + ".trace"])
                == APPLICATION_ACCEPTED_KEYS[module],
                "The original SAME-object key differs: " + module)
        authority = APPLICATION_ACCEPTANCE_AUTHORITIES[module]
        require(authority["donor"] == "continuation202"
                and authority["path"] in parent["binding"]["files"],
                "Retained accepted report authority is missing: " + module)
        selected[module] = members
    require(len(selected) == 45
            and sum(len(build_paths(m)) for m in selected) == 315,
            "Exact original45/315 selected input scope differs")
    return selected


def original_producer_history(parent):
    return {
        "completed_continuation": copy.deepcopy(parent["acceptance"]),
        "original202_intake_histories": copy.deepcopy(
            parent["original202"]["intake"]["original_producer_histories"]),
        "original202_preserved_ledgers": copy.deepcopy(
            parent["original202"]["intake"]["preserved_original_ledgers"]),
        "original205_failure": copy.deepcopy(parent["intake"]["recovery_carrier"]),
        "original202_intake_authority": {
            "path": CONTINUATION_PRODUCER["original202_view"] + _c.SPEC["original_intake"],
            **copy.deepcopy(_c.SPEC["raw_receipt_pins"][_c.SPEC["original_intake"]]),
        },
        "original202_source_first_replays": 7,
        "original202_source_axiom_endpoints": 20,
        "preserved_original_imported_examples": 5,
        "completed_continuation_imported_examples": 15,
        "complete_original_imported_examples": 20,
        "new_source_or_replay_execution_in_parent_continuation": 0,
    }


def expected_manifest(restorer_blob, base_commit):
    return {
        "base_commit": base_commit,
        "targets": [{
            "module": m, "source_path": source_path(m), "source_git_blob": APPLICATION_BLOBS[m],
            "source_checkpoint_path": APPLICATION_PACKET + "/" + m.rsplit(".", 1)[1] + ".lean.txt",
            "imports": APPLICATION_IMPORTS[m], "endpoints": APPLICATION_ENDPOINTS[m],
        } for m in APPLICATION_MODULES],
        "registry_path": "lean/registry.d/" + APPLICATION_PROJECT + ".json",
        "registry_key": APPLICATION_PROJECT, "workflow_path": APPLICATION_WORKFLOW,
        "endpoints": list(APPLICATION_AUDITS),
        "imported_audit_inputs": list(APPLICATION_IMPORTED_AUDIT_INPUTS),
        "audit_explicit_argument_counts": dict(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "audit_public_types": dict(APPLICATION_PUBLIC_TYPES),
        "audit_result_types": dict(APPLICATION_RESULT_TYPES),
        "source_audit_declarations": dict(APPLICATION_SOURCE_AUDITS),
        "allowed_standard_imports": list(APPLICATION_STANDARD_IMPORTS),
        "fresh_module_dependencies": dict(APPLICATION_FRESH_DEPENDENCIES),
        "expected_fresh_modules": 18, "expected_fresh_replays": 18,
        "expected_audited_endpoints": 29, "expected_imported_project_modules": 3,
        "expected_restored_project_modules": 45,
        "expected_original_product_count": 315, "expected_installed_file_count": 316,
        "accepted_dependencies": dict(APPLICATION_ACCEPTED_KEYS),
        "imported_dependencies": dict(APPLICATION_IMPORTED_KEYS),
        "dependency_donors": dict(APPLICATION_MODULE_DONORS),
        "retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
        "acceptance_authorities": dict(APPLICATION_ACCEPTANCE_AUTHORITIES),
        "ownership_files": list(APPLICATION_OWNER_PINS),
        "ownership_file_blobs": dict(APPLICATION_OWNER_PINS),
        "ownership_file_donors": dict(APPLICATION_OWNER_DONORS),
        "support_file_blobs": dict(APPLICATION_SUPPORT_FILES),
        "authority_helper_blobs": {
            row["path"]: row["git_blob"] for row in APPLICATION_AUTHORITY_HELPERS.values()},
        "donors": [producer_metadata(tag) for tag in PRODUCER_TAGS],
        "acquisition_carrier": carrier_metadata(),
        "source_peer_indexes": [*SOURCE_PEER_INDEXES, SOURCE_REPAIR_PEER, *CURRENT235_REPAIR_PEERS],
        "live_ledger_donor": "continuation202",
        "known_absent_accepted_ledger_keys": dict(APPLICATION_KNOWN_ABSENT_KEYS),
        "additional_ledger_membership": "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
        "provenance_only_modules": list(APPLICATION_PROVENANCE_ONLY_MODULES),
        "resource_limits": {"restore_wall_seconds": 300, "native_wall_seconds": 1800,
                            "native_cpu_seconds": 1800, "virtual_memory_kib": 8388608,
                            "imported_audit_wall_seconds": 900, "audit_file_wall_seconds": 60,
                            "lean_num_threads": 1},
        "restorer_source_git_blob": restorer_blob,
    }


def main(input_arguments=None, verified_context=None):
    arguments = sys.argv[1:] if input_arguments is None else list(input_arguments)
    require(len(arguments) == 2,
            "Usage: restore_inputs.py NESTED_ORIGINAL211_DONOR RECEIPT")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    require(packet.relative_to(root).as_posix() == APPLICATION_PACKET,
            "Wrong fixed application packet")
    original = Path(arguments[0])
    require(original.is_dir() and not original.is_symlink(),
            "Original211 carrier directory required")
    carrier = original.resolve(strict=True)
    require(carrier == (tmp / (APPLICATION_RUNTIME + "-compiled235-carrier-donor")
                        / "original/compiled231-carrier/original/compiled223-carrier/original/compiled215-carrier/original/compiled211-carrier/original/carrier211"),
            "Only the authenticated nested original211 view of the single future carrier is allowed")
    receipt = Path(arguments[1]).absolute()
    require(receipt == tmp / (APPLICATION_RUNTIME + "-intake.json")
            and not receipt.exists() and not receipt.is_symlink(),
            "Unexpected or existing current intake path")
    state = {
        "schema": "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-application",
        "status": "VALIDATING_ORIGINAL_INPUTS", "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "used_original_files": {"continuation202": {}},
    }
    write_receipt(receipt, state)
    try:
        require_application_target_pins()
        require_continuation_producer_pins()
        require(isinstance(state["carrier_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", state["carrier_commit"]),
                "Actual candidate identity is unavailable")
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "application candidate manifest")
        base = manifest["base_commit"]
        require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
                "Fresh application base remains unresolved")
        runner_raw = regular_bytes(packet, "restore_inputs.py")
        require(manifest == expected_manifest(git_blob(runner_raw), base),
                "Fixed application manifest/source/authority/scope differs")
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = base
        state["target_modules"] = list(APPLICATION_MODULES)
        state["requested_new_audits"] = list(APPLICATION_AUDITS)
        state["explicit_endpoint_argument_counts"] = dict(APPLICATION_EXPLICIT_ARGUMENT_COUNTS)
        state["complete_source_public_types"] = dict(APPLICATION_PUBLIC_TYPES)
        state["public_result_types"] = dict(APPLICATION_RESULT_TYPES)
        authorities = load_authorities(root)
        parser = load_pinned_parser(root)
        if verified_context is None:
            carrier, carrier_binding, directory, binding = read_carried_completed_continuation(carrier, root)
            parent = validate_completed_continuation(root, directory, binding)
            selected = validate_selected_inputs(parent, parser)
        else:
            require(isinstance(verified_context, dict)
                    and verified_context["current"].main is main
                    and verified_context["root"] == root and verified_context["tmp"] == tmp
                    and verified_context["manifest"] == manifest
                    and verified_context["manifest_raw"] == manifest_raw,
                    "An exact same-process authenticated context is required")
            admission = verified_context["admission"]
            require(admission.git_blob(Path(admission.__file__).read_bytes()) ==
                        verified_context["pinned_admission_git_blob"]
                    and admission.SPEC["current_core"]["git_blob"] == git_blob(runner_raw),
                    "The same-process admission source binding differs")
            validated = verified_context["validated"]
            bundle = validated["bundle"]
            require(bundle["checkout"] == root and bundle["inner211"] == carrier
                    and bundle["inner208"] ==
                        carrier / CARRIER211["original208_view"].rstrip("/"),
                    "The cached original directories differ from the exact current CLI")
            carrier_binding = bundle["inner211_binding"]
            directory, binding = bundle["inner208"], bundle["inner208_binding"]
            parent, selected = validated["parent"], validated["selected_old"]
            require(set(selected) == set(APPLICATION_ACCEPTED_MODULES)
                    and len(selected) == 45
                    and validated["ledger_raw"] == parent["ledger_raw"],
                    "The authenticated original315 context changed")
            check_pin(parent["ledger_raw"], CONTINUATION_PRODUCER["ledger_pin"],
                      "Same-process genuine7514 ledger")
        state["acquisition_carrier"] = carrier_metadata()
        state["carrier_binding"] = record(regular_bytes(carrier, "artifact-bindings.json"))
        state["carrier_raw_receipts"] = {
            name: record(regular_bytes(carrier, name)) for name in CARRIER211["raw_receipt_pins"]}
        state["carrier_original208_view"] = CARRIER211["original208_view"]
        original_ledger_raw = parent["ledger_raw"]
        original_ledger = parent["ledger"]
        membership = observed_ledger_membership(original_ledger)
        absent = [m for m in APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]
        require(all(m not in original_ledger for m in APPLICATION_MODULES),
                "A fresh application replay key exists in the genuine original ledger")
        protected = {name: regular_bytes(root, name) for name in CONTROLS}
        for name in CONTROLS:
            require(protected[name] == regular_bytes(directory, name),
                    "Original/current canonical controls differ: " + name)
        for path in packet.rglob("*"):
            require(not path.is_symlink(), "Symlink in current packet")
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
            else:
                require(path.is_dir(), "Special member in current packet")
        for module in APPLICATION_ACCEPTED_MODULES:
            name = source_path(module)
            data = selected[module][name]
            require(regular_bytes(root, name) == data,
                    "Checkout does not contain the exact accepted source: " + module)
            protected[name] = data
        for name, pin in APPLICATION_OWNER_PINS.items():
            data = regular_bytes(directory, name)
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Original ownership/custody source differs: " + name)
            protected[name] = data
        for name, pin in APPLICATION_SUPPORT_FILES.items():
            data = regular_bytes(directory, name)
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Unchanged original authority support differs: " + name)
            protected[name] = data
        for row in APPLICATION_AUTHORITY_HELPERS.values():
            data = regular_bytes(root, row["path"])
            require(git_blob(data) == row["git_blob"], "Immutable authority helper changed")
            protected[row["path"]] = data

        for target in manifest["targets"]:
            module = target["module"]
            data = regular_bytes(root, target["source_path"])
            require(git_blob(data) == APPLICATION_BLOBS[module]
                    and regular_bytes(root, target["source_checkpoint_path"]) == data
                    and parser.imports(data.decode("utf-8")) == APPLICATION_IMPORTS[module]
                    and declared_audits(module, data) == APPLICATION_SOURCE_AUDITS[module],
                    "Fresh application source/import/full-endpoint binding differs")
            require_application_audit_contract(manifest, module, data)
            protected[target["source_path"]] = data
            protected[target["source_checkpoint_path"]] = data
        for row in APPLICATION_IMPORTED_AUDIT_INPUTS:
            raw = regular_bytes(root, row["path"])
            require(git_blob(raw) == row["git_blob"], "Imported full-example source differs")
            text = raw.decode("utf-8")
            require(len(re.findall(r"^example\b", text, re.MULTILINE)) == len(row["endpoints"]),
                    "Imported full-example count differs")
            for endpoint in row["endpoints"]:
                header = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example",
                                APPLICATION_PUBLIC_TYPES[endpoint], count=1)
                require(text.count(header + " := by") == 1,
                        "Complete imported statement/proof boundary differs: " + endpoint)
            protected[row["path"]] = raw
        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        require(git_blob(registry_raw) == REGISTRY_BLOB, "Fresh registry bytes differ")
        registry = parse_json(registry_raw, "Fresh application registry")
        require(list(registry) == [APPLICATION_PROJECT], "Unexpected fresh registry owner")
        entry = registry[APPLICATION_PROJECT]
        require(entry["roots"] == entry["modules"] == APPLICATION_MODULES
                and entry["endpoints"] == APPLICATION_AUDITS
                and entry["endpoint_modules"] == {
                    e: m for m in APPLICATION_MODULES for e in APPLICATION_ENDPOINTS[m]},
                "Fresh registry source/endpoint ownership differs")
        protected[registry_name] = registry_raw
        protected[APPLICATION_WORKFLOW] = regular_bytes(root, APPLICATION_WORKFLOW)
        present_agents, absent_agents = authorities["uniform"].agent_snapshots(root, list(protected))
        protected.update(present_agents)
        target_products = [name for m in APPLICATION_MODULES for name in build_paths(m)]
        require(len(target_products) == 126, "Wrong eighteen-target126-product scope before pending21 admission")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target product already exists: " + name)
        install = {name: selected[m][name] for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(install) == 315, "Wrong original315-product scope")
        install[LEDGER] = original_ledger_raw
        require(len(install) == 316, "Wrong original316-file plan")
        for name, data in install.items():
            destination = safe_path(root, name)
            if destination.exists():
                require(destination.is_file() and regular_bytes(root, name) == data,
                        "Different preexisting original destination: " + name)
        state["accepted_module_keys"] = dict(APPLICATION_ACCEPTED_KEYS)
        state["imported_module_keys"] = dict(APPLICATION_IMPORTED_KEYS)
        state["retained_not_imported_modules"] = list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES)
        state["dependency_donors"] = dict(APPLICATION_MODULE_DONORS)
        state["acceptance_authorities"] = dict(APPLICATION_ACCEPTANCE_AUTHORITIES)
        state["producers"] = {"continuation202": producer_receipt("continuation202")}
        state["original_producer_histories"] = {"continuation202": original_producer_history(parent)}
        state["original_bindings"] = {
            "continuation202": record(regular_bytes(directory, "artifact-bindings.json"))}
        state["original_raw_receipts"] = {"continuation202": {
            name: record(regular_bytes(directory, name))
            for name in CONTINUATION_PRODUCER["raw_receipt_pins"]}}
        state["used_original_files"] = {"continuation202": {
            **copy.deepcopy(binding["files"]),
            "artifact-bindings.json": record(regular_bytes(directory, "artifact-bindings.json"))}}
        state["authority_helpers"] = {
            tag: {"path": row["path"], "git_blob": row["git_blob"],
                  **record(regular_bytes(root, row["path"]))}
            for tag, row in APPLICATION_AUTHORITY_HELPERS.items()}
        state["dependency_original_files"] = {
            m: {name: application_input_path(m, name) for name in [source_path(m), *build_paths(m)]}
            for m in APPLICATION_ACCEPTED_MODULES}
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}

        state["live_ledger"] = {
            "donor": "continuation202", "path": LEDGER,
            **record(original_ledger_raw), "entries_synthesized": 0}
        state["known_absent_accepted_ledger_keys"] = dict(APPLICATION_KNOWN_ABSENT_KEYS)
        state["observed_ledger_membership"] = membership
        state["absent_accepted_ledger_keys"] = absent
        state["separately_accepted_keys_absent_from_live_ledger"] = {
            m: APPLICATION_ACCEPTED_KEYS[m] for m in absent}
        state["preserved_original_ledgers"] = {
            "continuation202": {"path": LEDGER, **record(original_ledger_raw), "installed_live": True}}
        state["foundation_entry_present_in_original_ledger"] = FOUNDATION in original_ledger
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(APPLICATION_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "The separately authenticated original231 carrier retains complete original223, original218 and original215 "
            "with its original211 subtree. This restoration reads the unchanged completed208 continuation through all19474 "
            "original211 payloads. No outer211 new source, object, key, "
            "ledger or proof result is selected. The completed208 validates its original205 carrier "
            "and untouched nested original202, including all seven original source compilations, "
            "seven FIRST SAME-object replay keys, twenty source axiom endpoints and five original "
            "plus fifteen completed full imported examples. All original authorities and archived "
            "ledgers remain separately authenticated. Only the genuine7514-byte ledger is installed; "
            "no keys are inserted or unioned. The exact original AGENTS singleton omission remains "
            "explicit and is authenticated against the unchanged checkout and historical Git identity. "
            "This extracted-directory reader does not claim to rehash unavailable ZIP bytes.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Original installed bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(), "Intake created an instruction file: " + name)
        require(regular_bytes(root, LEDGER) == original_ledger_raw
                and parse_json(regular_bytes(root, LEDGER), "Installed genuine ledger") == original_ledger,
                "Original live ledger bytes changed or were supplemented")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(state["installed_dependency_fingerprints"]) == 315,
                "Wrong original315-product fingerprint coverage")
        state["status"] = APPLICATION_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": APPLICATION_SUCCESS, "receipt": str(receipt),
            "target_modules": APPLICATION_MODULES,
            "accepted_dependency_modules": 45, "imported_dependency_modules": 3,
            "installed_build_products": 315, "installed_original_files": 316,
            "ownership_files": 24, "registry_files": 24,
            "original_source_compilations": 7, "original_first_replays": 7,
            "original_source_audits": 20, "complete_original_imported_examples": 20,
            "nested211_run_id": CARRIER211["run_id"],
            "nested211_artifact_id": CARRIER211["artifact"]["id"],
            "outer211_new_results_admitted": 0,
            "known_absent_keys": len(APPLICATION_KNOWN_ABSENT_KEYS),
            "observed_absent_selected_keys": len(absent), "live_ledger_donor": "continuation202",
            "target_modules_pending": 18, "fresh_builds_pending": 7,
            "compiled_pending_modules_to_admit": 11, "first_replays_pending": 18, "fresh_audits_pending": 29,
            "compiler_invocations": 0, "lake_build_invocations": 0, "kernel_replay_invocations": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()

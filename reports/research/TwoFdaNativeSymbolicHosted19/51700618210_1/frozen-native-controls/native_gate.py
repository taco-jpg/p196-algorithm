#!/usr/bin/env python3
"""Strict hosted19 continuation after the six completed hosted18 targets.

All 270 accepted pairs are linked read-only after independent byte recovery.
The separate native11 audit completion is validated before native12 restoration;
the original ten chain layers and three width-seven pairs stay unchanged.
A separate historical Moving pair retains its original two-stage provenance.
Only declared pending targets reach the unchanged strict verification utility.
"""
from pathlib import Path, PurePosixPath
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import traceback

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RS = "60929e776bf4c9fdeee5d9b717090407bd20091d002f7a7fa754af668d9b21e9"
BP = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BZ = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
IP = "ba57275803f143c35ae16c28db0d6f565778316fc81bc96cd89654bedd3feae9"
NS = "a510c46c13eb735945988a8156006be3706a24396c08bb92c45e39814d341501"
WS = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"
AS = "78cd7679be6d7f0cd9170d7b5d99fa6a2fdf72c44f63f3c126b80b564523d532"
MS = "6a10041453936ef9da54d7f953732975a1ec643f87c3f716336d8f687557bf3f"
H14S = "10eef6aa32188d06f102e1275de18c44ae83ce3aab5748ebf3165b960d353384"
H15S = "4f55ef0e594284969ccdc4dde32bbe3d1eb7a276e989e15a1fc1e23e071fba9a"
H16S = "afbd2c890323ec50f829bc3d1a7e89a7edb73a7b702c67577bf4b016b8f206dd"
H17S = "ebaa34cfdf9b6e7391c247b233d25fcb2c8794f4c3b1342543cfa88b014aec90"
H18S = "790dedc78e821d31db318a1074eac24cfd3acda797c3a1c5c856a5ce3ecee3d7"
MIN_FREE_BYTES = 64 * 1024**2
TARGET_PINS = {
    "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors": "2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999",
    "P196.NeutralNineCap.EightBulkSeventeenSecondPredecessors": "b13d1198759496e912d46f51c6284925eaceaa955270f8867054f50acec757d0",
    "P196.NeutralNineCap.EightBulkSeventeenFiveSeven": "d54af1e532690579e0045c063b1326522018a7d57edbc6046cb7d447f1a98f97",
    "P196.NeutralNineCap.EightBulkSeventeenSevenObstruction": "4f2e9395927f05f798fc87f3240da6938e65c2bb86f0fc6584ca353a5d99b9ea",
    "P196.NeutralNineCap.EightBulkSeventeenTail": "a649b549f43297b63454b5aad928c236fca5d3f0b90e5f2237c17111eb3f1cd6",
    "P196.NeutralNineCap.EightBulkZeroOneOneFourTail": "bc3722f3c13ffad15c4371001d3159b65e3346ef35561703ffc2e93284f4f8e5",
    "P196.NeutralNineCap.EightBulkPhaseOneSevenTail": "bb1ecc2119d065df9d1cb4d7ea7602f94000e6e8b9f0383f0592acf3840ebe48",
    "P196.NeutralNineCap.EightBulkTenOpeningImages": "737790ed7d7cedd16226d02335636bc415ab2d9999eaaeea576108c8def52770",
    "P196.NeutralNineCap.EightBulkTenSixteenTail": "d50691375bdace15e9ef0ffa1c8d4632f76582b23b6035922b94ba6d9d965d61",
    "P196.NeutralNineCap.EightBulkTenRootAlphabet": "5e7a2e14ebe8431d6f2750dcdc96afc9bd6abe6e08440254ec733b26b6873b66",
    "P196.NeutralNineCap.EightBulkTenThirteenTail": "747b3b41552f28fe2e2b0f26bc77dc2b49372b8c0512db04fac4c79f6f802d68",
    "P196.NeutralNineCap.EightBulkTenFifteenTail": "2f629ba2796197ccabdde6ac3d9af0c6c2fc6687d8f18b6b30140d5ab474b649",
    "P196.NeutralNineCap.EightBulkTenTenTail": "239acad84fb2bafe6e0b294486a0e149582dc18e328fe32625895975489a3e3c",
    "P196.NeutralNineCap.EightBulkElevenTenTail": "a69d0e1eb82b9bdfebf7a88ba72d6a606f3e973f492877a7000a97a21c73f7d8",
    "P196.NeutralNineCap.EightBulkZeroOneTenFourTail": "ed3464c18f54f9c63f6a2d3d5525364066be3c98f7d1c002b0a5d7af73f9589e"
}
FIXED_SOURCES = {
    "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors": (
        "2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27",
        "2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999"),
    "P196.NeutralNineCap.EightBulkFifteenTail": (
        "5c89c46aa42ace92e7d1071af1456330a7521bbb1e12953fa510bf4f64884672",
        "299f95a5f1f60d070f170a251c18fd70d3abfe2106db87ad1e1623a09a9dfff7"),
    "P196.NeutralNineCap.EightBulkTenFifteenTail": (
        "ccbcfd33f4d7f8f12cf577140a8cef06156a6cb43ffe95c707631760cfd48628",
        "2f629ba2796197ccabdde6ac3d9af0c6c2fc6687d8f18b6b30140d5ab474b649"),
    "P196.NeutralNineCap.EightBulkTenTenTail": (
        "4c87635ad7612f2f0b5e4de15cdbd486e30a03577995ab3b52b0204fdb4df377",
        "239acad84fb2bafe6e0b294486a0e149582dc18e328fe32625895975489a3e3c"),
    "P196.NeutralNineCap.EightBulkElevenTenTail": (
        "477db70c7126e2f15162be9daa7a9129fdacce3f9b26c0c134847db294bc07e0",
        "a69d0e1eb82b9bdfebf7a88ba72d6a606f3e973f492877a7000a97a21c73f7d8"),
    "P196.NeutralNineCap.EightBulkFifteenPredecessors": (
        "8b2418095cb866b9117f53cd96497ed1092859888077ea10db3aea0ddd69fabc",
        "051f30ff135c339f5018feafa9e42235d8b40f38205d89bc47509027dbbd0970"),
    "P196.NeutralNineCap.EightBulkThirteenPredecessors": (
        "6fccb35723556db217c2872167fe72df596f1f2c544419fb17b3a2383a8da78f",
        "e85d0238e99dd8c8be41b17f9d04036161f24a487a0580dabc8585ade005ce3b"),
    "P196.NeutralNineCap.EightBulkSeventeenPredecessors": (
        "c29b30b61a3324c9ca8b995e1427572feea9ff808ee7c307acb253fa881830db",
        "f6a6af3a237ad3a68a511208c589d11df1a863f05460629e7746e2f8ca6be6aa"),
    "P196.NeutralNineCap.EightBulkTenThirteenTail": (
        "fa3d9d52598f545afb950edb0327c3344688d8c8edc1168439c391b1a1734da1",
        "747b3b41552f28fe2e2b0f26bc77dc2b49372b8c0512db04fac4c79f6f802d68"),
    "P196.NeutralNineCap.EightBulkSeventeenElevenBridge": (
        "a60bd35b99eb04e2020a92aa10ffdc48d571cd03288b4500a46e339a1a557268",
        "55f7e02aa48ee745c4c71f8852f59d4edd1c14d0d722576d9f369c3da244fa38"),
}
RECENT_FIXED_SOURCES = {
    "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors": (
        "2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27",
        "2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999"),
    "P196.NeutralNineCap.EightBulkFifteenTail": (
        "ab8feaa731d88e8c8ca70738c91f6b8437580e755f8b5d0c638cb13daaf28da9",
        "299f95a5f1f60d070f170a251c18fd70d3abfe2106db87ad1e1623a09a9dfff7"),
    "P196.NeutralNineCap.EightBulkFifteenPredecessors": (
        "8b2418095cb866b9117f53cd96497ed1092859888077ea10db3aea0ddd69fabc",
        "051f30ff135c339f5018feafa9e42235d8b40f38205d89bc47509027dbbd0970"),
    "P196.NeutralNineCap.EightBulkThirteenPredecessors": (
        "6fccb35723556db217c2872167fe72df596f1f2c544419fb17b3a2383a8da78f",
        "e85d0238e99dd8c8be41b17f9d04036161f24a487a0580dabc8585ade005ce3b"),
    "P196.NeutralNineCap.EightBulkSeventeenPredecessors": (
        "c29b30b61a3324c9ca8b995e1427572feea9ff808ee7c307acb253fa881830db",
        "f6a6af3a237ad3a68a511208c589d11df1a863f05460629e7746e2f8ca6be6aa"),
    "P196.NeutralNineCap.EightBulkTenThirteenTail": (
        "fa3d9d52598f545afb950edb0327c3344688d8c8edc1168439c391b1a1734da1",
        "747b3b41552f28fe2e2b0f26bc77dc2b49372b8c0512db04fac4c79f6f802d68"),
    "P196.NeutralNineCap.EightBulkTenFifteenTail": (
        "c566664261fea71cea1b600c66b198e940d75edcc63ac941a7012d21feb4c3a3",
        "2f629ba2796197ccabdde6ac3d9af0c6c2fc6687d8f18b6b30140d5ab474b649"),
    "P196.NeutralNineCap.EightBulkSeventeenElevenBridge": (
        "a60bd35b99eb04e2020a92aa10ffdc48d571cd03288b4500a46e339a1a557268",
        "55f7e02aa48ee745c4c71f8852f59d4edd1c14d0d722576d9f369c3da244fa38"),
}


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def atomic(path, value):
    path = Path(path)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    tmp.replace(path)


def import_pinned(label, path, wanted):
    assert sha(path) == wanted
    spec = importlib.util.spec_from_file_location(label, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def safe_path(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p


def imports(data):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", data.decode("utf-8"), re.M)


def link_verified_input(path, original, data, wanted):
    """Link a checked immutable input; never copy or change the original mode."""
    path, original = Path(path), Path(original)
    assert digest(data) == wanted
    assert original.is_file() and not original.is_symlink()
    before = original.stat()
    assert stat.S_ISREG(before.st_mode) and before.st_mode & 0o222 == 0
    assert sha(original) == wanted
    assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    assert before.st_dev == path.parent.stat().st_dev, "Accepted input must support a hardlink"
    os.link(original, path, follow_symlinks=False)
    assert os.path.samefile(original, path)
    assert sha(path) == wanted and path.stat().st_mode & 0o222 == 0
    assert original.stat().st_mode == before.st_mode


def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv) in (2, 3)
    preflight_only = len(sys.argv) == 3
    if preflight_only:
        assert sys.argv[2] == "--preflight-only"
    out = Path(sys.argv[1]).resolve()
    assert not out.exists(), "Never overwrite an earlier attempt"
    assert out.parent.is_dir()
    assert shutil.disk_usage(out.parent).free >= MIN_FREE_BYTES, "Insufficient evidence reserve"
    out.mkdir(parents=True)
    receipt = out / "strict-object-verification.json"
    record = {"status": "preflight_running", "targets": {}, "completed_targets": [],
              "actions": [], "p196_status": "UNDECIDED", "preflight_only": preflight_only,
              "existing_modules_recompiled": False, "existing_modules_replayed": False,
              "census_or_solver_invocations": 0}
    atomic(receipt, record)
    archive = None
    try:
        plan_path = ROOT / "native_plan.json"
        assert sha(plan_path) == os.environ["PINS_SHA256"]
        util = import_pinned("symbolic_unchanged_utility", ROOT / "utility.py", US)
        restorer = import_pinned("symbolic_existing_restorer84", ROOT / "restore84.py", RS)
        parse = restorer.parse_json
        plan = parse(plan_path.read_bytes())
        assert out == Path(plan["declared_output_path"]).resolve()
        assert sha(__file__) == plan["controller_sha256"]
        assert plan["utility_sha256"] == US and plan["restorer_sha256"] == RS
        inherited_path = ROOT / "inherited_attempt08_plan.json"
        assert sha(inherited_path) == IP == plan["inherited_plan_sha256"]
        inherited = parse(inherited_path.read_bytes())
        assert len(inherited["order"]) == 96
        assert plan["target_order"] == list(TARGET_PINS)
        assert len(plan["target_order"]) == len(TARGET_PINS) == len(set(plan["target_order"]))
        assert set(plan["targets"]) == set(plan["target_order"])
        assert len(plan["modules"]) == 270
        assert len(plan["target_order"]) == 15
        assert sum(len(plan["targets"][n]["endpoints"]) for n in plan["target_order"]) == 43
        assert len(plan["hosted14_accepted_prefix"]) == 3
        assert len(plan["hosted15_accepted_prefix"]) == 6
        assert len(plan["hosted16_accepted_prefix"]) == 1
        assert len(plan["hosted17_accepted_prefix"]) == 6
        assert len(plan["hosted18_accepted_prefix"]) == 6
        assert len(plan["audit_completion_accepted_prefix"]) == 1
        assert len(plan["historical_moving_accepted_prefix"]) == 1
        assert plan["min_free_output_bytes"] == MIN_FREE_BYTES
        assert plan["input_materialization_mode"] == "HASH_VERIFIED_READONLY_HARDLINKS"
        reuse_root = Path(plan["accepted_input_reuse_root"])
        assert reuse_root.is_dir()
        moving_reuse_root = Path(plan["historical_moving_input_reuse_root"])
        assert moving_reuse_root.is_dir()
        latest_reuse_root = Path(plan["hosted14_input_reuse_root"])
        assert latest_reuse_root.is_dir()
        recent_reuse_root = Path(plan["hosted15_input_reuse_root"])
        assert recent_reuse_root.is_dir()
        hosted16_reuse_root = Path(plan["hosted16_input_reuse_root"])
        assert hosted16_reuse_root.is_dir()
        hosted17_reuse_root = Path(plan["hosted17_input_reuse_root"])
        assert hosted17_reuse_root.is_dir()
        hosted18_reuse_root = Path(plan["hosted18_input_reuse_root"])
        assert hosted18_reuse_root.is_dir()
        assert len(plan["native_accepted_prefix"]) == 43
        assert len(plan["width7_accepted_prefix"]) == 3
        assert len(plan["base_modules"]) == 116 and len(plan["accepted_prefix"]) == 84
        assert plan["accepted_prefix"] == inherited["required_verified_prefix"]
        assert [x["module"] for x in plan["accepted_prefix"]] == inherited["order"][:84]
        assert set(plan["modules"]) == (set(plan["base_modules"]) |
               {x["module"] for x in plan["accepted_prefix"]} |
               {x["module"] for x in plan["native_accepted_prefix"]} |
               {x["module"] for x in plan["width7_accepted_prefix"]} |
               {x["module"] for x in plan["audit_completion_accepted_prefix"]} |
               {x["module"] for x in plan["historical_moving_accepted_prefix"]} |
               {x["module"] for x in plan["hosted14_accepted_prefix"]} |
               {x["module"] for x in plan["hosted15_accepted_prefix"]} |
               {x["module"] for x in plan["hosted16_accepted_prefix"]} |
               {x["module"] for x in plan["hosted17_accepted_prefix"]} |
               {x["module"] for x in plan["hosted18_accepted_prefix"]})
        assert set(plan["targets"]).isdisjoint(plan["modules"])
        assert plan["new_math_targets"] == plan["target_order"]
        assert len(plan["new_math_targets"]) == len(TARGET_PINS)
        assert plan["restoration_targets"] == [n for n in plan["target_order"]
                                                if n not in plan["new_math_targets"]]
        # Validate the separately completed original object before the native12 layer.
        completion_helper = import_pinned("symbolic_audit_completion_evidence",
                                          ROOT / "audit_completion_supplement.py", AS)
        assert plan["audit_completion_supplement_helper_sha256"] == AS
        completion_pairs, completion_summaries, completion_evidence = completion_helper.load_supplement(
            plan, util, parse)
        assert len(completion_pairs) == 1
        completion_path = Path(plan["audit_completion_supplement"]["path"])
        interrupted_plan = parse(completion_evidence["original_plan"])
        assert digest(completion_evidence["original_plan"]) == plan["interrupted_predecessor_plan_sha256"]
        assert list(interrupted_plan["modules"]) == list(plan["modules"])[:237]
        assert set(interrupted_plan["modules"]) | set(completion_pairs) == set(list(plan["modules"])[:238])
        assert set(interrupted_plan["target_order"][1:]).issubset(set(plan["modules"]) | set(plan["targets"]))
        prefix_helper = import_pinned("symbolic_native01_evidence", ROOT / "native_prefix_evidence.py", NS)
        assert plan["native_prefix_helper_sha256"] == NS
        prefix_paths = [Path(item["path"]) for item in plan["native_prefix_chain"]]
        prefix_pairs, prefix_summaries, prefix_evidence = prefix_helper.load_completed_prefixes(plan, util, parse)
        assert len(prefix_pairs) == 43 and set(prefix_pairs).isdisjoint(completion_pairs)
        prefix_pairs.update(completion_pairs)
        width7_helper = import_pinned("symbolic_width7_evidence", ROOT / "width7_supplement.py", WS)
        assert plan["width7_supplement_helper_sha256"] == WS
        width7_pairs, width7_summaries, width7_evidence = width7_helper.load_supplement(plan, util, parse)
        assert len(width7_pairs) == 3 and set(prefix_pairs).isdisjoint(width7_pairs)
        prefix_pairs.update(width7_pairs)
        width7_path = Path(plan["width7_supplement"]["path"])
        moving_helper = import_pinned("symbolic_historical_moving_evidence",
                                      ROOT / "historical_moving_supplement.py", MS)
        assert plan["historical_moving_supplement_helper_sha256"] == MS
        moving_pairs, moving_summaries, moving_evidence = moving_helper.load_supplement(plan, util, parse)
        assert len(moving_pairs) == 1 and set(prefix_pairs).isdisjoint(moving_pairs)
        prefix_pairs.update(moving_pairs)
        moving_path = Path(plan["historical_moving_supplement"]["path"])
        latest_helper = import_pinned("symbolic_hosted14_evidence", ROOT / "hosted14_supplement.py", H14S)
        assert plan["hosted14_supplement_helper_sha256"] == H14S
        hosted14_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:251]})
        latest_pairs, latest_summaries, latest_evidence = latest_helper.load_supplement(hosted14_view, util, parse)
        assert len(latest_pairs) == 3 and set(prefix_pairs).isdisjoint(latest_pairs)
        prefix_pairs.update(latest_pairs)
        latest_path = Path(plan["hosted14_supplement"]["path"])
        latest_plan = parse(latest_evidence["plan"])
        recent_helper = import_pinned("symbolic_hosted15_evidence", ROOT / "hosted15_supplement.py", H15S)
        assert plan["hosted15_supplement_helper_sha256"] == H15S
        hosted15_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:257]})
        recent_pairs, recent_summaries, recent_evidence = recent_helper.load_supplement(hosted15_view, util, parse)
        assert len(recent_pairs) == 6 and set(prefix_pairs).isdisjoint(recent_pairs)
        prefix_pairs.update(recent_pairs)
        recent_path = Path(plan["hosted15_supplement"]["path"])
        recent_plan = parse(recent_evidence["plan"])
        assert recent_plan["target_order"] == latest_plan["target_order"][3:]
        assert plan["target_order"] == recent_plan["target_order"][19:]
        hosted16_helper = import_pinned("symbolic_hosted16_evidence", ROOT / "hosted16_supplement.py", H16S)
        assert plan["hosted16_supplement_helper_sha256"] == H16S
        hosted16_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:258]})
        hosted16_pairs, hosted16_summaries, hosted16_evidence = hosted16_helper.load_supplement(hosted16_view, util, parse)
        assert len(hosted16_pairs) == 1 and set(prefix_pairs).isdisjoint(hosted16_pairs)
        prefix_pairs.update(hosted16_pairs)
        hosted16_path = Path(plan["hosted16_supplement"]["path"])
        hosted16_plan = parse(hosted16_evidence["plan"])
        assert hosted16_plan["target_order"] == recent_plan["target_order"][6:]
        assert plan["target_order"] == hosted16_plan["target_order"][13:]
        hosted17_helper = import_pinned("symbolic_hosted17_evidence", ROOT / "hosted17_supplement.py", H17S)
        assert plan["hosted17_supplement_helper_sha256"] == H17S
        hosted17_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:264]})
        hosted17_pairs, hosted17_summaries, hosted17_evidence = hosted17_helper.load_supplement(hosted17_view, util, parse)
        assert len(hosted17_pairs) == 6 and set(prefix_pairs).isdisjoint(hosted17_pairs)
        prefix_pairs.update(hosted17_pairs)
        hosted17_path = Path(plan["hosted17_supplement"]["path"])
        hosted17_plan = parse(hosted17_evidence["plan"])
        assert hosted17_plan["target_order"] == hosted16_plan["target_order"][1:]
        assert plan["target_order"] == hosted17_plan["target_order"][12:]
        hosted18_helper = import_pinned("symbolic_hosted18_evidence", ROOT / "hosted18_supplement.py", H18S)
        assert plan["hosted18_supplement_helper_sha256"] == H18S
        hosted18_pairs, hosted18_summaries, hosted18_evidence = hosted18_helper.load_supplement(plan, util, parse)
        assert len(hosted18_pairs) == 6 and set(prefix_pairs).isdisjoint(hosted18_pairs)
        prefix_pairs.update(hosted18_pairs)
        hosted18_path = Path(plan["hosted18_supplement"]["path"])
        hosted18_plan = parse(hosted18_evidence["plan"])
        assert hosted18_plan["target_order"] == hosted17_plan["target_order"][6:]
        assert plan["target_order"] == hosted18_plan["target_order"][6:]
        predecessor_plan = parse(prefix_evidence[-1]["plan"])
        for name, (old_source, new_source) in FIXED_SOURCES.items():
            assert predecessor_plan["targets"][name]["source_sha256"] == old_source
            assert (plan["modules"][name]["source_sha256"] if name in plan["modules"] else TARGET_PINS[name]) == new_source
        archive = restorer.VerifiedArtifact(plan["artifact"]["path"])
        for key, value in restorer.SEED.items():
            assert plan["artifact"][key] == value
        base_bytes = archive.read("base-pins.json")
        assert digest(base_bytes) == BP
        base = parse(base_bytes)
        assert base["payload_sha256"] == BZ and len(base["modules"]) == 116
        assert set(plan["base_modules"]) == set(base["modules"])
        old_plan = parse(archive.read("source_pins.json"))
        master = parse(archive.read("strict-object-verification.json"))
        for key in ("compiler_sha256", "checker_sha256", "checker_commit",
                    "base_pins_sha256", "base_zip_sha256"):
            assert master[key] == plan[key]
        payload = out / "payload"
        payload.mkdir()
        for name, binding in plan["modules"].items():
            rel = name.replace(".", "/")
            assert binding["source"] == "sources/" + rel + ".lean"
            assert binding["object"] == "lib/" + rel + ".olean"
            assert all(d in plan["modules"] for d in binding["imports"] if d.startswith("P196."))
            if name in base["modules"]:
                original = base["modules"][name]
                for key in ("source_sha256", "object_sha256", "imports"):
                    assert binding[key] == original[key]
            for key in ("source", "object"):
                data = prefix_pairs[name][key] if name in prefix_pairs else archive.read("payload/" + binding[key])
                assert digest(data) == binding[key + "_sha256"]
                path = payload / binding[key]
                assert not path.exists()
                path.parent.mkdir(parents=True, exist_ok=True)
                input_root = hosted18_reuse_root if name in hosted18_pairs else (hosted17_reuse_root if name in hosted17_pairs else (hosted16_reuse_root if name in hosted16_pairs else (recent_reuse_root if name in recent_pairs else (latest_reuse_root if name in latest_pairs else (moving_reuse_root if name in moving_pairs else reuse_root)))))
                link_verified_input(path, input_root / binding[key], data,
                                    binding[key + "_sha256"])
                if key == "source":
                    assert imports(data) == binding["imports"]
        restored_plan = copy.deepcopy(old_plan)
        restored_plan["required_verified_prefix"] = plan["accepted_prefix"]
        for item in plan["accepted_prefix"]:
            name = item["module"]
            restored_plan["modules"][name]["public_source_path"] = (
                "payload/" + restored_plan["modules"][name]["source"])
            binding = plan["modules"][name]
            assert binding["imports"] == restored_plan["modules"][name]["imports"]
            assert binding["source_sha256"] == item["source_sha256"]
            assert binding["object_sha256"] == item["object_sha256"]
        validated = restorer.prepare_bundles(archive, restored_plan, out, util)
        assert len(validated) == 84
        record["validated_prefix"] = [dict(x["binding"], evidence=x["origin"]) for x in validated]
        evidence_dir = out / "evidence"
        evidence_dir.mkdir()
        for filename, data in (("actual07-master.json", archive.read("strict-object-verification.json")),
                               ("actual07-plan.json", archive.read("source_pins.json")),
                               ("base-pins.json", base_bytes),
                               ("inherited-attempt08-plan.json", inherited_path.read_bytes())):
            (evidence_dir / filename).write_bytes(data)
        for layer, original in enumerate(prefix_evidence):
            for kind in ("master", "plan"):
                (evidence_dir / ("native-prefix-" + str(layer + 1) + "-" + kind + ".json")).write_bytes(original[kind])
        for kind in ("master", "plan", "packet"):
            (evidence_dir / ("width7-supplement-" + kind + ".json")).write_bytes(width7_evidence[kind])
        for kind in ("original_master", "original_plan", "completion", "packet"):
            (evidence_dir / ("audit-completion-" + kind + ".json")).write_bytes(completion_evidence[kind])
        for kind in ("packet", "receipt", "review", "compile_log", "replay_log"):
            (evidence_dir / ("historical-moving-" + kind + ".json")).write_bytes(moving_evidence[kind])
        for kind in ("packet", "plan", "master", "primary_review", "secondary_review"):
            (evidence_dir / ("hosted14-supplement-" + kind + ".json")).write_bytes(latest_evidence[kind])
        for kind in ("packet", "plan", "master", "primary_review", "secondary_review"):
            (evidence_dir / ("hosted15-supplement-" + kind + ".json")).write_bytes(recent_evidence[kind])
        for kind in ("packet", "plan", "master", "primary_review", "secondary_review"):
            (evidence_dir / ("hosted16-supplement-" + kind + ".json")).write_bytes(hosted16_evidence[kind])
        for kind in ("packet", "plan", "master", "primary_review", "secondary_review"):
            (evidence_dir / ("hosted17-supplement-" + kind + ".json")).write_bytes(hosted17_evidence[kind])
        for kind in ("packet", "plan", "master", "primary_review", "secondary_review"):
            (evidence_dir / ("hosted18-supplement-" + kind + ".json")).write_bytes(hosted18_evidence[kind])
        (out / "native_plan.json").write_bytes(plan_path.read_bytes())
        target_sources = {}
        for index, name in enumerate(plan["target_order"]):
            binding = plan["targets"][name]
            assert binding["source_sha256"] == TARGET_PINS[name]
            if name in interrupted_plan["targets"]:
                old_pending = interrupted_plan["targets"][name]
                for key in ("source", "object", "imports", "endpoints", "role"):
                    assert binding[key] == old_pending[key]
                if name not in FIXED_SOURCES:
                    assert binding["source_sha256"] == old_pending["source_sha256"]
            if name in predecessor_plan["targets"]:
                original = predecessor_plan["targets"][name]
                for key in ("source", "object", "imports", "endpoints", "role"):
                    assert binding[key] == original[key]
                if name in FIXED_SOURCES:
                    old_source, new_source = FIXED_SOURCES[name]
                    assert original["source_sha256"] == old_source
                    assert binding["source_sha256"] == new_source
                else:
                    assert binding["source_sha256"] == original["source_sha256"]
            latest_original = latest_plan["targets"][name]
            for key in ("source", "object", "imports", "endpoints", "role"):
                assert binding[key] == latest_original[key]
            if name in FIXED_SOURCES:
                old_source, new_source = FIXED_SOURCES[name]
                assert latest_original["source_sha256"] == old_source
                assert binding["source_sha256"] == new_source
            else:
                assert binding["source_sha256"] == latest_original["source_sha256"]
            recent_original = recent_plan["targets"][name]
            for key in ("source", "object", "imports", "endpoints", "role"):
                assert binding[key] == recent_original[key]
            if name in RECENT_FIXED_SOURCES:
                before, after = RECENT_FIXED_SOURCES[name]
                assert recent_original["source_sha256"] == before and binding["source_sha256"] == after
            else:
                assert binding["source_sha256"] == recent_original["source_sha256"]
            hosted16_original = hosted16_plan["targets"][name]
            for key in ("source", "object", "imports", "endpoints", "role"):
                assert binding[key] == hosted16_original[key]
            if name == "P196.NeutralNineCap.EightBulkFifteenTail":
                assert hosted16_original["source_sha256"] == "ab8feaa731d88e8c8ca70738c91f6b8437580e755f8b5d0c638cb13daaf28da9"
                assert binding["source_sha256"] == "299f95a5f1f60d070f170a251c18fd70d3abfe2106db87ad1e1623a09a9dfff7"
            elif name == "P196.NeutralNineCap.EightBulkSeventeenElevenBridge":
                assert hosted16_original["source_sha256"] == "a60bd35b99eb04e2020a92aa10ffdc48d571cd03288b4500a46e339a1a557268"
                assert binding["source_sha256"] == "55f7e02aa48ee745c4c71f8852f59d4edd1c14d0d722576d9f369c3da244fa38"
            elif name == "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors":
                assert hosted16_original["source_sha256"] == "2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27"
                assert binding["source_sha256"] == "2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999"
            else:
                assert binding["source_sha256"] == hosted16_original["source_sha256"]
            hosted17_original = hosted17_plan["targets"][name]
            for key in ("source", "object", "imports", "endpoints", "role"):
                assert binding[key] == hosted17_original[key]
            if name == "P196.NeutralNineCap.EightBulkSeventeenElevenBridge":
                assert hosted17_original["source_sha256"] == "a60bd35b99eb04e2020a92aa10ffdc48d571cd03288b4500a46e339a1a557268"
                assert binding["source_sha256"] == "55f7e02aa48ee745c4c71f8852f59d4edd1c14d0d722576d9f369c3da244fa38"
            elif name == "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors":
                assert hosted17_original["source_sha256"] == "2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27"
                assert binding["source_sha256"] == "2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999"
            else:
                assert binding["source_sha256"] == hosted17_original["source_sha256"]
            hosted18_original = hosted18_plan["targets"][name]
            for key in ("source", "object", "imports", "endpoints", "role"):
                assert binding[key] == hosted18_original[key]
            if name == "P196.NeutralNineCap.EightBulkSeventeenRefinedPredecessors":
                assert hosted18_original["source_sha256"] == "2f0b3372cd5353b483c250f20cb177b56f745a3dee5b0d0107aa0b74efe78f27"
                assert binding["source_sha256"] == "2c5fc22b12bd19eb9175f8047c019b53b7edd3099c8851e24775b3ae81b0f999"
            else:
                assert binding["source_sha256"] == hosted18_original["source_sha256"]
            rel = name.replace(".", "/")
            assert binding["source"] == "sources/" + rel + ".lean"
            assert binding["object"] == "lib/" + rel + ".olean"
            assert binding["control_source"] == "targets/" + rel + ".lean"
            assert all(d in plan["modules"] or d in plan["target_order"][:index]
                       for d in binding["imports"] if d.startswith("P196."))
            source = ROOT / safe_path(binding["control_source"])
            data = source.read_bytes()
            assert digest(data) == binding["source_sha256"]
            assert imports(data) == binding["imports"]
            assert not re.search(r"\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s",
                                 data.decode("utf-8"), re.M)
            target_source = payload / binding["source"]
            assert not target_source.exists() and not (payload / binding["object"]).exists()
            target_source.parent.mkdir(parents=True, exist_ok=True)
            target_source.write_bytes(data)
            target_source.chmod(0o444)
            target_sources[name] = source
        compiler, checker = Path(plan["compiler_path"]), Path(plan["checker_path"])
        assert sha(compiler) == CS and sha(checker) == KS
        assert plan["compiler_sha256"] == CS and plan["checker_sha256"] == KS
        assert len(os.sched_getaffinity(0)) == 1, "Launch with a single allowed CPU"
        env = dict(os.environ, LEAN_PATH=str(payload / "lib"), LEAN_NUM_THREADS="1",
                   LEAN_SYSROOT=str(compiler.parent.parent))
        generated = {}
        def check_inputs():
            assert shutil.disk_usage(out).free >= MIN_FREE_BYTES, "Insufficient evidence reserve"
            assert sha(plan_path) == os.environ["PINS_SHA256"]
            assert sha(__file__) == plan["controller_sha256"]
            assert sha(ROOT / "utility.py") == US and sha(ROOT / "restore84.py") == RS
            assert sha(inherited_path) == IP
            assert sha(ROOT / "native_prefix_evidence.py") == NS
            assert sha(ROOT / "width7_supplement.py") == WS
            assert sha(ROOT / "audit_completion_supplement.py") == AS
            assert sha(completion_path) == plan["audit_completion_supplement"]["sha256"]
            assert sha(ROOT / "historical_moving_supplement.py") == MS
            assert sha(moving_path) == plan["historical_moving_supplement"]["sha256"]
            assert sha(ROOT / "hosted14_supplement.py") == H14S
            assert sha(latest_path) == plan["hosted14_supplement"]["sha256"]
            assert sha(ROOT / "hosted15_supplement.py") == H15S
            assert sha(recent_path) == plan["hosted15_supplement"]["sha256"]
            for label in ("primary", "secondary"):
                review = plan["hosted15_supplement"][label + "_review"]
                assert sha(ROOT / safe_path(review["control_path"])) == review["sha256"]
            assert sha(ROOT / "hosted16_supplement.py") == H16S
            assert sha(hosted16_path) == plan["hosted16_supplement"]["sha256"]
            for label in ("primary", "secondary"):
                review = plan["hosted16_supplement"][label + "_review"]
                assert sha(ROOT / safe_path(review["control_path"])) == review["sha256"]
            assert sha(ROOT / "hosted17_supplement.py") == H17S
            assert sha(hosted17_path) == plan["hosted17_supplement"]["sha256"]
            for label in ("primary", "secondary"):
                review = plan["hosted17_supplement"][label + "_review"]
                assert sha(ROOT / safe_path(review["control_path"])) == review["sha256"]
            assert sha(ROOT / "hosted18_supplement.py") == H18S
            assert sha(hosted18_path) == plan["hosted18_supplement"]["sha256"]
            for label in ("primary", "secondary"):
                review = plan["hosted18_supplement"][label + "_review"]
                assert sha(ROOT / safe_path(review["control_path"])) == review["sha256"]
            assert sha(width7_path) == plan["width7_supplement"]["sha256"]
            assert all(sha(path) == item["sha256"] for path, item in zip(prefix_paths, plan["native_prefix_chain"]))
            assert sha(compiler) == CS and sha(checker) == KS
            for name, binding in plan["modules"].items():
                assert sha(payload / binding["source"]) == binding["source_sha256"]
                assert sha(payload / binding["object"]) == binding["object_sha256"]
                for key in ("source", "object"):
                    linked = payload / binding[key]
                    input_root = hosted18_reuse_root if name in hosted18_pairs else (hosted17_reuse_root if name in hosted17_pairs else (hosted16_reuse_root if name in hosted16_pairs else (recent_reuse_root if name in recent_pairs else (latest_reuse_root if name in latest_pairs else (moving_reuse_root if name in moving_pairs else reuse_root)))))
                    original = input_root / binding[key]
                    assert os.path.samefile(linked, original)
                    assert linked.stat().st_mode & 0o222 == 0
                    assert not original.is_symlink()
            for name, binding in plan["targets"].items():
                assert sha(target_sources[name]) == binding["source_sha256"]
                assert sha(payload / binding["source"]) == binding["source_sha256"]
                obj = payload / binding["object"]
                if name in generated:
                    assert sha(obj) == generated[name]
                else:
                    assert not obj.exists()
            expected = {x["object"] for x in plan["modules"].values()}
            expected.update(plan["targets"][n]["object"] for n in generated)
            actual = {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")}
            assert actual == expected
        check_inputs()
        record.update(source_plan_sha256=sha(plan_path), controller_sha256=plan["controller_sha256"],
                      utility_sha256=US, restorer_sha256=RS, inherited_plan_sha256=IP,
                      compiler_sha256=CS, checker_sha256=KS, checker_commit=plan["checker_commit"],
                      base_pins_sha256=BP, base_zip_sha256=BZ,
                      exact_existing_pair_count=270, restored_prefix_count=84,
                      input_materialization_mode=plan["input_materialization_mode"],
                      accepted_input_reuse_root=str(reuse_root),
                      min_free_output_bytes=MIN_FREE_BYTES,
                      audit_completion_restored_pair_count=1,
                      audit_completion_validation=completion_summaries,
                      audit_completion_supplement_sha256=completion_evidence["increment_sha256"],
                      audit_completion_supplement_helper_sha256=AS,
                      historical_moving_restored_pair_count=1,
                      historical_moving_validation=moving_summaries,
                      historical_moving_supplement_sha256=moving_evidence["increment_sha256"],
                      historical_moving_supplement_helper_sha256=MS,
                      historical_moving_input_reuse_root=str(moving_reuse_root),
                      hosted14_restored_pair_count=3,
                      hosted14_validation=latest_summaries,
                      hosted14_supplement_sha256=latest_evidence["increment_sha256"],
                      hosted14_supplement_helper_sha256=H14S,
                      hosted14_input_reuse_root=str(latest_reuse_root),
                      hosted15_restored_pair_count=6,
                      hosted15_validation=recent_summaries,
                      hosted15_supplement_sha256=recent_evidence["increment_sha256"],
                      hosted15_supplement_helper_sha256=H15S,
                      hosted15_input_reuse_root=str(recent_reuse_root),
                      hosted16_restored_pair_count=1,
                      hosted16_validation=hosted16_summaries,
                      hosted16_supplement_sha256=hosted16_evidence["increment_sha256"],
                      hosted16_supplement_helper_sha256=H16S,
                      hosted16_input_reuse_root=str(hosted16_reuse_root),
                      hosted17_restored_pair_count=6,
                      hosted17_validation=hosted17_summaries,
                      hosted17_supplement_sha256=hosted17_evidence["increment_sha256"],
                      hosted17_supplement_helper_sha256=H17S,
                      hosted17_input_reuse_root=str(hosted17_reuse_root),
                      hosted18_restored_pair_count=6,
                      hosted18_validation=hosted18_summaries,
                      hosted18_supplement_sha256=hosted18_evidence["increment_sha256"],
                      hosted18_full_increment_sha256=hosted18_evidence["full_increment_sha256"],
                      hosted18_supplement_helper_sha256=H18S,
                      hosted18_input_reuse_root=str(hosted18_reuse_root),
                      native_restored_prefix_count=43, native_prefix_validation=prefix_summaries,
                      width7_restored_pair_count=3, width7_prefix_validation=width7_summaries,
                      width7_supplement_sha256=width7_evidence["increment_sha256"],
                      width7_supplement_helper_sha256=WS,
                      native_prefix_increment_sha256s=[x["increment_sha256"] for x in prefix_evidence],
                      native_prefix_helper_sha256=NS,
                      target_order=plan["target_order"], new_math_targets=plan["new_math_targets"],
                      restoration_targets=plan["restoration_targets"],
                      all_preflight_inputs_verified=True,
                      preflight_cpu_affinity=list(os.sched_getaffinity(0)))
        if preflight_only:
            record["status"] = "preflight_pass_no_compiler"
            return
        record["status"] = "pending_symbolic_strict_gate_running"
        atomic(receipt, record)
        c = {"modules": plan["modules"], "targets": plan["targets"], "target_order": plan["target_order"]}
        util.run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)
        check_inputs()
        assert record["completed_targets"] == plan["target_order"]
        assert all(record["targets"][n]["status"] == "passed" for n in plan["target_order"])
        record.update(status="passed", all_input_bytes_unchanged=True,
                      strict_objects_and_replayed_objects_identical=True)
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        if archive is not None:
            archive.close()
        atomic(receipt, record)
        atomic(out / "artifact_files.json",
               {p.relative_to(out).as_posix(): sha(p) for p in out.rglob("*") if p.is_file()})


if __name__ == "__main__":
    main()

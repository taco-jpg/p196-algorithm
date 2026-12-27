function(old){
 const changes=[];let current=old;
 function replace(label,before,after){const at=current.indexOf(before);if(at<0||current.indexOf(before,at+before.length)>=0)throw Error("Nonunique region "+label);changes.push({label,start_utf16:at,old_text:before,new_text:after});current=current.slice(0,at)+after+current.slice(at+before.length);}
 const anchor='RECEIPT_SCHEMA = "e8-native-after-scalar-moving622-receipt-v1"\n';
 const constants=`HISTORICAL_AFTER622_FILENAME = "intake_after_scalar_moving622_c458_history.py"
HISTORICAL_AFTER622_SHA = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
HISTORICAL_AFTER622_BYTES = 78898
HISTORICAL_PARENT_PROFILES = {
    "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09": {
        "profile": "ACTUAL_CROPCLOCK623",
        "source_plan_bytes": 3671,
        "intake_receipt_sha256": "2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",
        "intake_receipt_bytes": 588971,
        "modules_sha256": "958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",
        "modules_bytes": 1815228,
        "pairs": 623,
        "accepted_target_count": 1,
    },
    "c9785612d80ef3d79a7870ee2203a186a32989ab493089bb5c0fbcbf1e2c405b": {
        "profile": "ACTUAL_NATIVE9_DERIVED625",
        "source_plan_bytes": 4509,
        "intake_receipt_sha256": "9f12640b7c5c30ef17fae1bc04b510996a74821f8c1e27b54a39221620eea9b3",
        "intake_receipt_bytes": 594938,
        "modules_sha256": "68150b4ffec4dc88801d12bec4c9ceacdac337f396634e3dbe6f9961b20b36c3",
        "modules_bytes": 1821505,
        "pairs": 625,
        "accepted_target_count": 3,
    },
}
`;
 replace("add exact historical helper and two parent profiles",anchor,anchor+constants);
 const recoveryAnchor='    repo = Path.cwd().resolve()\n    helper_path = file_at(repo, old_plan["intake_path"])\n';
 const dispatch=`    if old_plan["intake_path"] == SELF_PATH and old_plan["intake_sha256"] == HISTORICAL_AFTER622_SHA:
        helper = historical_after622_helper()
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == INTAKE_STATUS
        assert result["receipt"]["schema"] == RECEIPT_SCHEMA
        return result
`;
 replace("dispatch immutable historical c458 through separately pinned alias",recoveryAnchor,dispatch+recoveryAnchor);
 const helperAnchor='def continued_ancestry(parent, depth):\n';
 const helper=`def historical_after622_helper():
    """Load only the unchanged historical controller beside this selected controller."""
    path = Path(__file__).resolve().with_name(HISTORICAL_AFTER622_FILENAME)
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == HISTORICAL_AFTER622_BYTES
    assert sha(path) == HISTORICAL_AFTER622_SHA
    spec = importlib.util.spec_from_file_location("exact_after622_c458_history", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    assert helper.SELF_PATH == SELF_PATH
    assert helper.UTILITY_SHA == UTILITY_SHA and helper.MAX_CHAIN_DEPTH == MAX_CHAIN_DEPTH
    assert helper.RECEIPT_SCHEMA == RECEIPT_SCHEMA and helper.INTAKE_STATUS == INTAKE_STATUS
    return helper


`;
 replace("add exact historical loader",helperAnchor,helper+helperAnchor);
 const contextAnchor='def _validated_parent_context(directory, old_plan, util, depth, expected_snapshot):\n';
 const profile=`def _parent_reuse_profile(root, old_plan, result, depth):
    """A local reuse contract for fixed622 or either exact admitted c458 parent."""
    if old_plan["intake_path"] == SIBLING_INTAKE_PATH:
        assert old_plan["intake_sha256"] == SIBLING_INTAKE_SHA
        assert result["receipt"]["status"] == SIBLING_STATUS
        assert result["forest_ancestry"] == FOREST
        assert len(result["modules"]) == result["receipt"]["pairs"] == 622
        path = file_at(Path.cwd().resolve(), SIBLING_INTAKE_PATH)
        return {"profile": "FIXED_SCALAR_MOVING622", "helper_path": str(path),
                "helper_sha256": SIBLING_INTAKE_SHA}
    if old_plan["intake_path"] != SELF_PATH or old_plan["intake_sha256"] != HISTORICAL_AFTER622_SHA:
        return None
    source_plan_sha = sha(root / "source_pins.json")
    profile = HISTORICAL_PARENT_PROFILES.get(source_plan_sha)
    if profile is None:
        return None
    historical = historical_after622_helper()
    for name, digest, length in (
        ("source_pins.json", source_plan_sha, profile["source_plan_bytes"]),
        ("intake_receipt.json", profile["intake_receipt_sha256"], profile["intake_receipt_bytes"]),
        ("modules.json", profile["modules_sha256"], profile["modules_bytes"]),
    ):
        path = root / name
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == length and sha(path) == digest
    assert read_json(root / "source_pins.json") == old_plan
    assert read_json(root / "intake_receipt.json") == result["receipt"]
    assert read_json(root / "modules.json") == result["modules"]
    receipt = result["receipt"]
    assert receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS
    assert receipt["artifact"] == old_plan["transport_artifact"]
    assert receipt["source_plan_sha256"] == source_plan_sha
    assert receipt["modules_sha256"] == profile["modules_sha256"]
    assert len(result["modules"]) == receipt["pairs"] == profile["pairs"]
    assert old_plan["transport_artifact"]["accepted_pair_count"] == profile["pairs"]
    assert receipt["accepted_target_count"] == profile["accepted_target_count"]
    assert receipt["reused_existing_pair_count"] == 622
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert result["forest_ancestry"] == receipt["ancestry"]
    assert receipt["ancestry"]["forest"] == FOREST
    assert receipt["ancestry"]["serial_native_edges"] == 1
    continued_ancestry(result, depth)
    return {"profile": profile["profile"], "helper_path": str(Path(historical.__file__).resolve()),
            "helper_sha256": HISTORICAL_AFTER622_SHA, "source_plan_sha256": source_plan_sha,
            "source_plan_bytes": profile["source_plan_bytes"],
            "intake_receipt_sha256": profile["intake_receipt_sha256"],
            "intake_receipt_bytes": profile["intake_receipt_bytes"],
            "modules_sha256": profile["modules_sha256"], "modules_bytes": profile["modules_bytes"],
            "pairs": profile["pairs"]}


`;
 replace("add guarded profile selection",contextAnchor,profile+contextAnchor);
 function functionText(source,name){const start=source.indexOf("def "+name+"(");const next=source.indexOf("\ndef ",start+1);return source.slice(start,next<0?source.length:next+1);}
 const oldContext=functionText(current,"_validated_parent_context");
 const newContext=`def _validated_parent_context(directory, old_plan, util, depth, expected_snapshot):
    """One fresh full validation; reuse stays local to this exact admitted parent clone."""
    result = parent_recovered(directory, old_plan, util, depth)
    if old_plan["intake_path"] not in (SIBLING_INTAKE_PATH, SELF_PATH):
        return None
    helper = sibling_storage_helper()
    root = helper.canonical_root(directory)
    profile = _parent_reuse_profile(root, old_plan, result, depth)
    if profile is None:
        return None
    assert helper.tree_snapshot(root) == expected_snapshot
    assert Path(result["payload"]) == root / "payload"
    assert Path(result["receipt_path"]) == root / "intake_receipt.json"
    utility_path = Path(util.__file__).resolve()
    assert sha(utility_path) == UTILITY_SHA
    return {
        "marker": _PARENT_REUSE_MARKER, "root": str(root), "depth": depth,
        "plan_json": json.dumps(old_plan, sort_keys=True),
        "snapshot_json": json.dumps(expected_snapshot, sort_keys=True),
        "utility_path": str(utility_path), "utility_module": util,
        "result": result, "result_identity": _parent_result_identity(result),
        "parent_profile": profile,
    }


`;
 replace("retain fresh recovery and enable exact parent context",oldContext,newContext);
 const oldReuse=functionText(current,"_parent_result_or_recover");
 const newReuse=`def _parent_result_or_recover(directory, old_plan, util, depth, validated_parent):
    """Changed root, plan, files, helper, utility or result invalidates local reuse."""
    if validated_parent is None:
        return parent_recovered(directory, old_plan, util, depth)
    context = validated_parent
    assert set(context) == {
        "marker", "root", "depth", "plan_json", "snapshot_json",
        "utility_path", "utility_module", "result", "result_identity", "parent_profile",
    }
    assert context["marker"] is _PARENT_REUSE_MARKER
    helper = sibling_storage_helper()
    root = helper.canonical_root(directory)
    assert type(depth) is int and type(context["depth"]) is int
    assert str(root) == context["root"] and depth == context["depth"]
    assert json.dumps(old_plan, sort_keys=True) == context["plan_json"]
    assert util is context["utility_module"]
    assert str(Path(util.__file__).resolve()) == context["utility_path"]
    assert sha(Path(util.__file__).resolve()) == UTILITY_SHA
    assert json.dumps(helper.tree_snapshot(root), sort_keys=True) == context["snapshot_json"]
    result = context["result"]
    assert _parent_result_identity(result) == context["result_identity"]
    assert Path(result["payload"]) == root / "payload"
    assert Path(result["receipt_path"]) == root / "intake_receipt.json"
    assert read_json(root / "source_pins.json") == old_plan
    assert read_json(root / "intake_receipt.json") == result["receipt"]
    assert read_json(root / "modules.json") == result["modules"]
    profile = _parent_reuse_profile(root, old_plan, result, depth)
    assert profile is not None and profile == context["parent_profile"]
    return result


`;
 replace("retain every local identity guard and bind current parent profile",oldReuse,newReuse);
 return {text:current,changes};
}
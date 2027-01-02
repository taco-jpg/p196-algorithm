#!/usr/bin/env python3
"""Publish only a successful public maintenance tree, without updating a ref.

The existing public driver still performs every generator and validator.
This module binds its complete local output and reuses only the reviewed
Git transport's Network and Publisher.blob. It never acquires artifacts,
executes an archive, restores a private snapshot, or grants native acceptance.
"""
from __future__ import annotations
import argparse, base64, datetime, hashlib, importlib.util, json, os, re, resource, shutil, signal, sys, time, traceback
from pathlib import Path

SCHEMA = "p196.public-maintenance-output-publisher.v1"
REPOSITORY = "taco-jpg/p196-algorithm"
MANIFEST = "docs/history/physical_migration.json"
BLOB_CAP = 100663296
OUTPUT_TOTAL = 2147483648
MAX_PATHS = 146904
MAX_DIRECTORIES = 200000
MAX_CHANGED_DIRECTORIES = 64
WIRE_CAP = 150994944
TREE_WIRE_CAP = 67108864
REPORT_CAP = 8388608
STREAM_CAP = 67108864
CATALOG = ["docs/catalog/files.csv","docs/catalog/sources.json","docs/catalog/projects.json","docs/catalog/archives.csv.gz","docs/catalog/duplicates.json","docs/catalog/summary.json","docs/catalog/audits.json","docs/catalog/endpoints.csv","docs/RESEARCH_INDEX.md","docs/DRAFT_INDEX.md","docs/FORMALIZATION_BACKLOG.md","docs/FILE_INDEX.md","docs/ARCHIVE_CONTENTS.md","docs/COMPUTATION_INDEX.md"]
CHECKPOINTS = ["docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv"]
STAGES = ["owned-manifest-binding-cases","derive-complete-public-preservation-map","check-initial-physical-preservation","check-initial-baseline-accounting","capture-sweep-1-catalog","generate-sweep-1-catalog","bind-sweep-1-catalog","capture-sweep-1-references","generate-sweep-1-references","bind-sweep-1-references","capture-sweep-1-checkpoints","generate-sweep-1-checkpoints","bind-sweep-1-checkpoints","capture-sweep-2-catalog","generate-sweep-2-catalog","bind-sweep-2-catalog","capture-sweep-2-references","generate-sweep-2-references","bind-sweep-2-references","capture-sweep-2-checkpoints","generate-sweep-2-checkpoints","bind-sweep-2-checkpoints","capture-sweep-3-catalog","generate-sweep-3-catalog","bind-sweep-3-catalog","capture-sweep-3-references","generate-sweep-3-references","bind-sweep-3-references","capture-sweep-3-checkpoints","generate-sweep-3-checkpoints","bind-sweep-3-checkpoints","require-stable-complete-generated-sweep","final-check-physical-preservation","final-check-baseline-accounting","final-check-references","final-check-checkpoints","final-check-catalog","final-check-physical-layout","final-check-documentation-language"]
RUNTIME_PIN = {"bytes":23330,"sha256":"e7a102b55584d757827d0fbc6dce49d3340a94f6d8f456fa61e9c1e59ce15517","git_blob":"0b77d79c464f2f2cbd13db85ceb8bf11071d03a6"}
TRANSPORT_PIN = {"bytes":64425,"sha256":"18d470a58343a481da8f606ae6ecbd8a0143b10b147ee72d89d2132f1a238ea4","git_blob":"fc5995d9729a6db9b03b21f13b82a9de4bd0c77a"}
MAINTENANCE_LIMITS = {"cpu_seconds":1200,"wall_seconds":1800,"address_space_bytes":8589934592,"stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":67108864}
DRIVER_PIN = {"bytes":13808,"sha256":"2cbf75604c543a06567a47b1c710695e0ec4145fd29a222362cdf5057f2b291f","git_blob":"d453f18fbad5710fafe7f0251812d5bf065d0162"}
CASE_NAMES = ["test01_exact_output_authorities_and_twenty_paths","test02_duplicate_or_extra_output_refuses","test03_raw_cap_and_boolean_cap_refuse","test04_complete_inventory_and_git_order","test05_incomplete_duplicate_or_unsafe_inventory_refuses","test06_complete_tree_forward_and_inverse","test07_unselected_change_deletion_or_mode_refuses","test08_exact_config_derived_forty_eight_phases","test09_changed_stage_domain_refuses","test10_successful_full_evidence_and_output_pins","test11_failed_or_missing_phase_refuses_before_publication","test12_boolean_exit_or_incomplete_cleanup_refuses","test13_changed_stream_or_phase_body_refuses","test14_missing_or_changed_output_snapshot_refuses","test15_unstable_sweep_or_changed_validator_refuses","test16_changed_tree_or_source_identity_refuses","test17_unbound_expired_or_ref_authority_refuses","test18_complete_current_case_domain_is_required","test19_zero_original_endpoints_and_one_shot_git","test20_large_blob_framing_and_exact_readback","test21_complete_immediate_tree_provider_refuses_corruption","test22_exact_detached_publication_and_unchanged_parent","test23_wrong_blob_tree_commit_readbacks_refuse","test24_failed_post_is_consumed_without_retry","test25_complete_small_json_proof_forward_inverse","test26_complete_typed_multipart_unicode_proof","test27_missing_wrong_offset_mode_or_part_refuses","test28_all_ten_original_proof_stages_are_bound","test29_wrong_splice_or_false_whole_identity_refuses","test30_unrecorded_parts_or_false_evidence_totals_refuse","test31_real_fresh_checkout_preserves_private_index","test32_real_fresh_checkout_wrong_tree_refuses","test33_canonical_encoding_keeps_twenty_outputs_and_one_named_retirement","test34_wrong_old_pin_second_deletion_or_old_path_reappearance_refuses","test35_canonical_profile_retains_all_thirty_nine_and_forty_eight_phases","test36_first_and_later_source_pairs_bind_complete_original_and_current_bytes","test37_complete_canonical_evidence_requires_all_three_source_inverses","test38_missing_original_or_false_consecutive_prior_is_refused","test39_binary_proof_rejects_typed_identity_offset_and_changed_middle","test40_complete_binding_json_multipart_has_its_own_exact_role","test41_encoding_does_not_grant_authority_or_raise_physical_caps","test42_detached_tree_writes_one_named_deletion_and_full_blob_readbacks","test43_current_gzip_and_decoded_identity_are_both_required","test44_canonical_selection_never_admits_an_unselected_frozen_change"]

def bootstrap_pin(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def component(name, expected):
    path = Path(__file__).resolve().with_name(name)
    raw = path.read_bytes()
    if bootstrap_pin(raw) != expected:
        raise ValueError("EXACT_LITERAL_COMPONENT_" + name)
    spec = importlib.util.spec_from_file_location("public_output_" + name.replace(".", "_"), path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

C = component("recover_public_inspection.py", TRANSPORT_PIN)
S = component("catalog_source_payload.py", {"bytes":6597,"sha256":"a156b05eaaa7a0003168a4b36e543895ab013d9c742de7adc228104f553c2550","git_blob":"338d71721058b3dbe1e14b8094afd42cbf9e864b"})
CURRENT_CATALOG = [S.SOURCE_PATH if p == S.LEGACY_PATH else p for p in CATALOG]
R = component("process_runtime.py", RUNTIME_PIN)
need, pin, encoded, parsed = C.need, C.identity, C.encoded, C.parsed

def same(a, b):
    return encoded(a) == encoded(b)

def selected_paths(config):
    need(config.get("schema") == SCHEMA + ".configuration"
         and config.get("repository") == REPOSITORY, "EXACT_PUBLIC_OUTPUT_CONFIG")
    domains = config["generated_domains"]
    canonical = "catalog_source_encoding" in config
    if canonical:
        S.selected_transition(config["catalog_source_encoding"])
    need(set(domains) == {"catalog","references","checkpoints"}
         and domains["catalog"] == (CURRENT_CATALOG if canonical else CATALOG)
         and domains["checkpoints"] == CHECKPOINTS,
         "LITERAL_CATALOG_AND_CHECKPOINT_AUTHORITIES")
    refs = domains["references"]
    need(type(refs) is list and len(refs) == 3 and refs == sorted(refs), "THREE_RESOLVED_REFERENCE_OUTPUTS")
    paths = sorted([p for family in domains.values() for p in family])
    need(len(paths) == 19 and len(set(paths + [MANIFEST])) == 20, "EXACT_TWENTY_PUBLIC_OUTPUTS")
    for path in paths + [MANIFEST]:
        R.safe_relative(path)
        need(len(path.encode("utf-8")) <= 1024 and len(path.split("/")) <= 16
             and not path.startswith((".git/", ".github/", "lean/", "tools/")), "OUTPUT_PATH_SCOPE")
    need(config["manifest_bytes"] == BLOB_CAP and type(config["manifest_bytes"]) is int
         and config["ref_writes"] == 0 and type(config["ref_writes"]) is int
         and config["original_endpoint_requests"] == 0
         and type(config["original_endpoint_requests"]) is int
         and config["native_acceptance"] is False
         and config["current_owner"] is None and config["production_INPUT"] is None,
         "UNCHANGED_CAP_AND_PUBLIC_ONLY_SCOPE")
    return paths + [MANIFEST]

def inventory(raw):
    need(type(raw) is bytes and len(raw) <= STREAM_CAP, "FINITE_COMPLETE_INVENTORY")
    fields = raw.split(b"\0")
    need(fields.pop() == b"" and len(fields) <= MAX_PATHS, "NUL_TERMINATED_INVENTORY")
    out = {}
    for field in fields:
        header, name = field.split(b"\t", 1)
        match = re.fullmatch(rb"(100644|100755|120000|160000) (blob|commit) ([0-9a-f]{40})", header)
        need(match is not None, "EXACT_TYPED_INVENTORY_ROW")
        mode, kind, sha = (x.decode("ascii") for x in match.groups())
        need((mode == "160000") == (kind == "commit"), "INVENTORY_MODE_TYPE")
        path = name.decode("utf-8", errors="strict")
        R.safe_relative(path)
        need(path not in out and path.split("/")[0] != ".git"
             and len(name) <= 4096 and len(path.split("/")) <= 64
             and all(len(x.encode("utf-8")) <= 255 for x in path.split("/")), "UNIQUE_TRACKED_PATH")
        out[path] = {"mode":mode,"type":kind,"sha":sha}
    return out

def hierarchy(leaves):
    dirs = {"":{}}
    for path, row in leaves.items():
        parts = path.split("/")
        for i in range(len(parts)-1):
            parent, name = "/".join(parts[:i]), parts[i]
            child = "/".join(parts[:i+1])
            prior = dirs.setdefault(parent, {}).get(name)
            need(prior is None or prior == {"directory":child}, "NO_FILE_DIRECTORY_COLLISION")
            dirs[parent][name] = {"directory":child}
            dirs.setdefault(child, {})
        parent, name = "/".join(parts[:-1]), parts[-1]
        need(name not in dirs[parent], "UNIQUE_DIRECTORY_ENTRY")
        dirs[parent][name] = dict(row)
    need(len(dirs) <= MAX_DIRECTORIES, "FINITE_DIRECTORY_DOMAIN")
    result = {}
    for path in sorted(dirs, key=lambda x:(-x.count("/"), -len(x))):
        entries = []
        for name, row in dirs[path].items():
            item = ({"mode":"040000","type":"tree","sha":result[row["directory"]]["sha"]}
                    if "directory" in row else dict(row))
            item["path"] = name
            entries.append(item)
        entries.sort(key=lambda x:(x["path"]+("/" if x["type"] == "tree" else "")).encode("utf-8"))
        body = b"".join((x["mode"].lstrip("0")+" "+x["path"]).encode("utf-8")
                        + b"\0" + bytes.fromhex(x["sha"]) for x in entries)
        sha = hashlib.sha1(b"tree "+str(len(body)).encode()+b"\0"+body).hexdigest()
        result[path] = {"sha":sha,"entries":entries}
    return {"root":result[""]["sha"],"directories":result}

def complete_delta(before, after, paths, transition=None):
    canonical = transition is not None
    if canonical:
        S.selected_transition(transition)
        need(S.SOURCE_PATH in paths and S.LEGACY_PATH not in after,
             "EXACT_CANONICAL_SOURCE_CATALOG_ENDPOINT")
        if S.LEGACY_PATH in before:
            need(S.SOURCE_PATH not in before and S.SOURCE_PATH in after
                 and before[S.LEGACY_PATH] == {"mode":"100644","type":"blob","sha":transition["prior"]["git_blob"]},
                 "EXACT_ORIGINAL_SOURCE_CATALOG_DELETION")
        need(set(before) - set(after) <= {S.LEGACY_PATH}, "ONLY_NAMED_GENERATED_PATH_RETIREMENT")
    else:
        need(set(before) <= set(after), "NO_DELETION")
    changes = []
    for path in sorted(set(before) | set(after)):
        old, new = before.get(path), after.get(path)
        if same(old, new):
            continue
        if new is None:
            need(canonical and path == S.LEGACY_PATH and old["mode"] == "100644"
                 and old["type"] == "blob", "ONLY_EXACT_GENERATED_SOURCE_DELETION")
            changes.append({"path":path, "kind":"D", "old_mode":old["mode"], "new_mode":"000000",
                            "old_blob":old["sha"], "new_blob":"0"*40})
            continue
        need(path in paths and new["type"] == "blob" and new["mode"] == "100644",
             "ONLY_SELECTED_GENERATED_OR_MAP_CHANGE")
        need(old is None or old["type"] == "blob" and old["mode"] == "100644",
             "NO_EXISTING_TYPE_OR_MODE_CHANGE")
        changes.append({"path":path, "kind":"A" if old is None else "M",
                        "old_mode":"000000" if old is None else old["mode"],
                        "new_mode":new["mode"],
                        "old_blob":"0"*40 if old is None else old["sha"],
                        "new_blob":new["sha"]})
    need(len(changes) <= 20 + int(canonical and S.LEGACY_PATH in before),
         "TWENTY_FINAL_OUTPUTS_PLUS_EXACT_RETIRED_SOURCE_PATH")
    inverse = dict(after)
    for row in changes:
        path = row["path"]
        if path in before:
            inverse[path] = before[path]
        else:
            del inverse[path]
    need(same(inverse, before), "WHOLE_TYPED_LEAF_INVERSE")
    return changes

def phase_domain(config, repo, controls, evidence, python, git):
    commands = config["commands"]
    need(type(commands) is list and len(commands) == 39
         and [x["stage"] for x in commands] == STAGES, "EXACT_THIRTY_NINE_SELECTED_STAGES")
    canonical = "catalog_source_encoding" in config
    if canonical:
        S.selected_transition(config["catalog_source_encoding"])
    need(config["declared_obsolete_generated_paths"] == ([S.LEGACY_PATH] if canonical else [])
         and config["mode"] == "final-maintenance"
         and config["remote_writes"] is False
         and config["reviewed_manifest_transformation"] is True, "EXACT_FINAL_MAINTENANCE_SCOPE")
    rows = [
        ("selected-head", [git,"rev-parse","HEAD"]),
        ("selected-tree", [git,"rev-parse","HEAD^{tree}"]),
        ("initial-clean", [git,"status","--porcelain=v1","-z","--untracked-files=all"]),
        ("before-tree-inventory", [git,"ls-tree","-r","-z","--full-tree","HEAD"])]
    for command in commands:
        argv = list(command["argv"])
        need(argv and argv[0] in ("python3","git"), "ORIGINAL_PUBLIC_COMMAND_EXECUTABLE")
        argv[0] = python if argv[0] == "python3" else git
        argv = [x.replace("<external-evidence>", str(evidence))
                  .replace("<public-controls>", str(controls)) for x in argv]
        need(not any("<external-" in x or "<public-" in x for x in argv), "COMPLETE_ARGUMENT_BINDING")
        rows.append((command["stage"], argv))
    rows += [
        ("after-private-index", [git,"read-tree",config["target"]["commit"]]),
        ("after-stage-working-copy", [git,"add","-A","--","."]),
        ("after-write-tree", [git,"write-tree"]),
        ("after-exact-diff", [git,"diff-tree","--no-commit-id","--no-abbrev","--no-renames","--raw","-r","-z",
                              config["target"]["commit"], None]),
        ("after-tree-inventory", [git,"ls-tree","-r","-z","--full-tree",None])]
    return [("%03d-%s"%(i+1,name), argv) for i,(name,argv) in enumerate(rows)]

def proof_json(folder, records, name="map-forward-inverse.json"):
    need(name in {"map-forward-inverse.json", "binding.json"}, "EXACT_PROOF_ROLE")
    need(name in records, "COMPLETE_ORIGINAL_MAP_PROOF_RECORD")
    raw = R.read_beneath(str(folder),name,BLOB_CAP,True)
    need(pin(raw) == records[name]["identity"], "EXACT_PHYSICAL_PROOF_RECEIPT")
    value = parsed(raw)
    if value.get("schema") != "p196.public-manifest-binding-cli.v1.multipart-json":
        need("schema" not in value, "NO_UNKNOWN_PROOF_TRANSPORT")
        return value,{"physical_index":pin(raw),"logical_proof":pin(raw),"parts":[]}
    need(set(value) == {"schema","original_name","encoding","whole","parts","part_byte_limit",
                       "complete_byte_inverse","qualification"}
         and value["original_name"] == name and value["encoding"] == "utf-8"
         and value["complete_byte_inverse"] is True, "EXACT_TYPED_MULTIPART_PROOF")
    whole = R.valid_pin(value["whole"])
    limit = value["part_byte_limit"]
    need(type(limit) is int and limit == min(4194304,BLOB_CAP)
         and BLOB_CAP < whole["bytes"] <= OUTPUT_TOTAL, "EXACT_LOGICAL_PROOF_AND_PART_BOUNDS")
    parts = value["parts"]
    need(type(parts) is list and len(parts) == (whole["bytes"]+limit-1)//limit
         and len(parts) <= (OUTPUT_TOTAL+limit-1)//limit, "COMPLETE_PART_DOMAIN")
    offset, chunks = 0, []
    h = hashlib.sha256()
    g = hashlib.sha1(b"blob "+str(whole["bytes"]).encode()+b"\0")
    selected = set()
    for number,row in enumerate(parts):
        expected_name = name+".parts/%04d.bin"%number
        need(set(row) == {"file","offset","identity","mode"} and row["file"] == expected_name
             and type(row["offset"]) is int and row["offset"] == offset and row["mode"] == "100644",
             "EXACT_ORDERED_PART_SELECTOR")
        p = R.valid_pin(row["identity"])
        need(p["bytes"] == min(limit,whole["bytes"]-offset) and expected_name in records
             and records[expected_name] == {"file":expected_name,"identity":p,"mode":"100644"},
             "EXACT_PART_RESULT_RECORD")
        body = R.read_beneath(str(folder),expected_name,limit,True)
        need(pin(body) == p, "WHOLE_CURRENT_PART_IDENTITY")
        chunks.append(body);offset += len(body);h.update(body);g.update(body);selected.add(expected_name)
    need({n for n in records if n.startswith(name+".parts/")} == selected,
         "NO_OMITTED_OR_EXTRANEOUS_RECORDED_PROOF_PART")
    actual_names = {name+".parts/"+p.name for p in (folder/(name+".parts")).iterdir()}
    need(actual_names == selected, "COMPLETE_ACTUAL_PART_DIRECTORY")
    actual = {"bytes":offset,"sha256":h.hexdigest(),"git_blob":g.hexdigest()}
    need(actual == whole, "WHOLE_MULTIPART_BYTE_INVERSE")
    logical = b"".join(chunks)
    chunks.clear()
    need(pin(logical) == whole, "WHOLE_REASSEMBLED_PROOF")
    result = parsed(logical)
    return result,{"physical_index":pin(raw),"logical_proof":whole,"parts":parts}

def verify_splices(source, target, rows):
    need(type(rows) is list and len(rows) <= 200000, "FINITE_COMPLETE_SPLICE_DOMAIN")
    cursor = current = measured = 0
    for row in rows:
        at = row["offset"]
        need(type(at) is int and cursor <= at <= len(source)
             and type(row["before"]) is str and type(row["after"]) is str, "EXACT_SPLICE_TYPES_ORDER")
        before,after = row["before"].encode("utf-8"),row["after"].encode("utf-8")
        measured += len(before)+len(after)
        need(measured <= 2*BLOB_CAP and source[at:at+len(before)] == before,
             "EXACT_WHOLE_SPLICE_PREIMAGE")
        width = at-cursor
        need(target[current:current+width] == source[cursor:at], "ALL_UNSELECTED_BYTES_LITERAL")
        current += width
        need(target[current:current+len(after)] == after, "EXACT_WHOLE_SPLICE_AFTERIMAGE")
        current += len(after);cursor = at+len(before)
        need(cursor <= len(source) and current <= len(target), "SPLICE_WHOLE_BOUNDS")
    need(target[current:] == source[cursor:], "COMPLETE_WHOLE_SPLICE_SUFFIX")

def original_terminal_join(evidence, phase, raw, operation):
    path = "phases/"+phase["label"]+".stdout"
    body = R.read_beneath(str(evidence),path,STREAM_CAP,True)
    need(pin(body) == phase["streams"]["stdout"]["identity"], "UNCHANGED_ORIGINAL_CLI_STDOUT")
    lines = [x for x in body.splitlines() if x.strip()]
    need(lines, "COMPLETE_ORIGINAL_CLI_TERMINAL")
    terminal = parsed(lines[-1])
    need(terminal["schema"] == "p196.public-manifest-binding-cli.v1.terminal"
         and terminal["operation"] == operation and terminal["status"] == "PASS"
         and terminal["result"] == pin(raw) and terminal["map_written"] is True
         and terminal["native_acceptance"] is False, "ACTUAL_ORIGINAL_RESULT_TERMINAL_JOIN")



def verify_binary_pair(before, after, patch):
    try:
        need(set(patch) == {"method","offset","unchanged_suffix_bytes","old_middle_base64",
                            "new_middle_base64","before","after","forward_exact","inverse_exact"}
             and patch["method"] == "exact-binary-prefix-middle-suffix"
             and R.valid_pin(patch["before"]) == pin(before)
             and R.valid_pin(patch["after"]) == pin(after)
             and patch["forward_exact"] is True and patch["inverse_exact"] is True,
             "EXACT_COMPLETE_BINARY_PAIR")
    except R.Refusal as error:
        raise C.Refuse(str(error)) from error
    offset, suffix = patch["offset"], patch["unchanged_suffix_bytes"]
    need(type(offset) is int and type(suffix) is int and 0 <= offset <= min(len(before),len(after))
         and 0 <= suffix <= min(len(before),len(after))-offset, "EXACT_BINARY_PAIR_BOUNDS")
    fields = []
    for key in ("old_middle_base64","new_middle_base64"):
        value = patch[key]
        need(type(value) is str and len(value) <= 4*((BLOB_CAP+2)//3), "BOUNDED_COMPLETE_BINARY_MIDDLE")
        fields.append(base64.b64decode(value,validate=True))
    old_end = len(before)-suffix if suffix else len(before)
    new_end = len(after)-suffix if suffix else len(after)
    need(before[:offset] == after[:offset] and before[offset:old_end] == fields[0]
         and after[offset:new_end] == fields[1] and before[old_end:] == after[new_end:],
         "EVERY_BINARY_FORWARD_AND_INVERSE_BYTE")


def source_catalog_proof(folder, records, binding, transition, previous, previous_path):
    S.selected_transition(transition)
    pair = binding["source_catalog_pair"]
    need(set(pair) == {"selection","original_path","previous_path","current_path","relocating",
                       "original","prior","current","decoded"}
         and same(pair["selection"],transition)
         and pair["original_path"] == S.LEGACY_PATH and pair["current_path"] == S.SOURCE_PATH
         and pair["previous_path"] == previous_path
         and type(pair["relocating"]) is bool
         and pair["relocating"] is (previous_path == S.LEGACY_PATH),
         "EXACT_SOURCE_CATALOG_OWNER_AND_ENCODING_PAIR")
    need(previous_path in {S.LEGACY_PATH,S.SOURCE_PATH}
         and pair["original"] == transition["original"] and pair["prior"] == previous
         and binding["before_output_pins"][S.SOURCE_PATH] == {"identity":pair["prior"],"mode":"100644"}
         and binding["after_output_pins"][S.SOURCE_PATH] == {"identity":pair["current"],"mode":"100644"},
         "EXACT_SOURCE_CATALOG_ORIGINAL_AND_CONSECUTIVE_OUTPUTS")
    bodies = {}
    for role,name in (("original","source-catalog/original.json"),
                      ("prior","source-catalog/prior.bin"),
                      ("current","bound-generated/"+S.SOURCE_PATH)):
        need(name in records and records[name] == {"file":name,"identity":pair[role],"mode":"100644"},
             "COMPLETE_ORIGINAL_SOURCE_CATALOG_BODY_ROLE")
        body = R.read_beneath(str(folder),name,BLOB_CAP,True)
        need(pin(body) == R.valid_pin(pair[role]), "WHOLE_SOURCE_CATALOG_BODY")
        bodies[role] = body
    need(same(pair["decoded"],S.source_catalog_receipt(bodies["current"])),
         "COMPLETE_PUBLISHED_GZIP_DECODED_BYTE_IDENTITY")
    if pair["relocating"]:
        need(pair["prior"] == transition["prior"] and bodies["prior"] == bodies["original"],
             "LITERAL_FIRST_ENCODING_PREIMAGE")
    else:
        S.source_catalog_receipt(bodies["prior"])
    matches = [x for x in binding["payload_patches"] if x["path"] == S.SOURCE_PATH]
    if bodies["prior"] == bodies["current"]:
        need(matches == [], "UNCHANGED_CATALOG_HAS_NO_FABRICATED_PATCH")
    else:
        need(len(matches) == 1, "ONE_COMPLETE_SOURCE_CATALOG_PATCH")
        patch = matches[0]
        fields = {"path","original_path","original_to_current","prior_to_current",
                  "restoration_contract","whole_forward_inverse"}
        need(set(patch) == fields | ({"path_transition"} if pair["relocating"] else set())
             and patch["original_path"] == S.LEGACY_PATH
             and patch["whole_forward_inverse"] is True,
             "EXACT_SOURCE_CATALOG_PATCH_DOMAIN")
        verify_binary_pair(bodies["original"],bodies["current"],patch["original_to_current"])
        verify_binary_pair(bodies["prior"],bodies["current"],patch["prior_to_current"])
        if pair["relocating"]:
            expected = {"old_path":S.LEGACY_PATH,"new_path":S.SOURCE_PATH,
                        "before":pair["prior"],"after":pair["current"],"selection":transition,
                        "decoded":pair["decoded"],"original_owner_preserved":True}
            need(same(patch["path_transition"],expected), "EXACT_NAMED_PATH_TRANSITION_INVERSE")
    return pair["current"]


def proof_chain(maintenance, evidence, first, final, phases, domains, source_start=None, source_final=None,
                source_start_path=None):
    receipts = []
    previous = first
    source_previous, source_count = source_start, 0
    source_previous_path = source_start_path
    canonical = "catalog_source_encoding" in maintenance
    total = 0
    selected = [(i,x) for i,x in enumerate(maintenance["commands"])
                if x["stage"] == "derive-complete-public-preservation-map" or x["stage"].startswith("bind-sweep-")]
    need(len(selected) == 10, "ONE_DERIVE_AND_NINE_COMPLETE_FAMILY_BINDINGS")
    for number,(command_index,command) in enumerate(selected):
        argv = command["argv"]
        need(argv.count("--output") == 1, "EXACT_PROOF_EVIDENCE_ARGUMENT")
        relative = argv[argv.index("--output")+1]
        prefix = "<external-evidence>/"
        need(relative.startswith(prefix), "ORIGINAL_EXTERNAL_PROOF_ROOT")
        relative = relative[len(prefix):];R.safe_relative(relative)
        folder = evidence/relative
        raw = R.read_beneath(str(evidence),relative+"/result.json",REPORT_CAP,True)
        result = parsed(raw)
        original_terminal_join(evidence,phases[4+command_index],raw,"derive" if number == 0 else "bind")
        need(result["plan"] == maintenance["control_pins"]["public_binding_plan.json"]
             and same(result["generated_domains"],domains), "EXACT_CURRENT_PLAN_AND_GENERATED_DOMAINS")
        need(result["schema"] == "p196.public-manifest-binding-cli.v1.result" and result["status"] == "PASS"
             and result["operation"] == ("derive" if number == 0 else "bind")
             and same(result["target"],maintenance["target"]) and result["map_written"] is True
             and result["native_acceptance"] is False and type(result["remote_writes"]) is int
             and result["remote_writes"] == 0 and type(result["private_operations"]) is int
             and result["private_operations"] == 0, "EXACT_SUCCESSFUL_ORIGINAL_PROOF_STAGE")
        rows = result["evidence_records"]
        need(type(rows) is list and len(rows) <= 100000, "COMPLETE_PHASE_EVIDENCE_DOMAIN")
        records, count = {}, 0
        for row in rows:
            need(set(row) == {"file","identity","mode"} and row["mode"] == "100644",
                 "EXACT_ORIGINAL_PHASE_EVIDENCE_RECORD")
            name = row["file"];R.safe_relative(name)
            need(name not in records, "UNIQUE_PHASE_EVIDENCE_PATH")
            p = R.valid_pin(row["identity"])
            need(p["bytes"] <= BLOB_CAP and R.file_pin(str(folder/name),BLOB_CAP,True) == p,
                 "EVERY_COMPLETE_ORIGINAL_PHASE_EVIDENCE_BODY")
            need(os.stat(folder/name,follow_symlinks=False).st_mode & 0o111 == 0, "NONEXECUTABLE_PHASE_EVIDENCE")
            records[name] = row;count += p["bytes"]
        need(type(result["complete_evidence_bytes_before_result"]) is int
             and count == result["complete_evidence_bytes_before_result"] and count <= OUTPUT_TOTAL,
             "EXACT_WHOLE_PHASE_EVIDENCE_BYTE_COUNT")
        total += count;need(total <= 10*OUTPUT_TOTAL, "DERIVED_TEN_PHASE_PROOF_BYTE_BOUND")
        need("before-map.json" in records and "after-map.json" in records, "WHOLE_MAP_PAIR_PRESENT")
        before = R.read_beneath(str(folder),"before-map.json",BLOB_CAP,True)
        after = R.read_beneath(str(folder),"after-map.json",BLOB_CAP,True)
        bp,ap = pin(before),pin(after)
        need(bp == records["before-map.json"]["identity"] == result["before_manifest"] == previous
             and ap == records["after-map.json"]["identity"] == result["after_manifest"],
             "COMPLETE_CONSECUTIVE_MANIFEST_BYTE_CHAIN")
        proof,receipt = proof_json(folder,records)
        need(proof["before"] == bp and proof["after"] == ap
             and type(proof["maximum_manifest_bytes"]) is int and proof["maximum_manifest_bytes"] == BLOB_CAP
             and proof["all_other_bytes_literal"] is True and proof["whole_inverse_exact"] is True,
             "EXACT_LOGICAL_PROOF_AND_UNCHANGED_MANIFEST_CAP")
        verify_splices(before,after,proof["forward"])
        verify_splices(after,before,proof["inverse"])
        validator = result["public_validator"]
        need(validator["scope"] == "unchanged public physical_migration.validate"
             and validator["map"] == ap and validator["passed"] is True
             and validator["errors"] == [] and validator["native_acceptance"] is False,
             "ORIGINAL_PUBLIC_VALIDATOR_FOR_EACH_EXACT_STAGE")
        if number:
            need(result["family"] == command["stage"].split("-")[-1], "EXACT_GENERATED_FAMILY_ORDER")
        if canonical and number:
            binding, binding_transport = proof_json(folder, records, "binding.json")
            need(binding["family"] == result["family"]
                 and same(binding["before_output_pins"], result["before_outputs"])
                 and same(binding["after_output_pins"], result["after_outputs"]),
                 "COMPLETE_GENERATED_BINDING_LOGICAL_PROOF")
            if result["family"] == "catalog":
                source_previous = source_catalog_proof(
                    folder, records, binding, maintenance["catalog_source_encoding"], source_previous,
                    source_previous_path)
                source_previous_path = S.SOURCE_PATH
                source_count += 1
        receipts.append({"stage":command["stage"],"directory":relative,"result":pin(raw),
                         "before":bp,"after":ap,"transport":receipt,
                         "complete_evidence_files":len(records),"complete_evidence_bytes":count,
                         "whole_forward_inverse":True})
        previous = ap
    need(previous == final, "EXACT_FINAL_PUBLISHED_MAP_PROOF_ENDPOINT")
    if canonical:
        need(source_count == 3 and source_previous == source_final,
             "THREE_COMPLETE_SOURCE_CATALOG_INVERSES_TO_PUBLISHED_BYTES")
    return {"records":receipts,"complete_phase_evidence_bytes":total,"stage_count":len(receipts)}

def validate_evidence(config, maintenance_raw, state_raw, repo, controls, evidence, python, git):
    paths = selected_paths(config)
    need(pin(maintenance_raw) == R.valid_pin(config["maintenance_configuration"]),
         "EXACT_SELECTED_MAINTENANCE_CONFIGURATION")
    maintenance, state = parsed(maintenance_raw), parsed(state_raw)
    need(same(maintenance["target"], config["target"])
         and same(maintenance["source_pins"], config["source_pins"])
         and same(maintenance["control_pins"], config["control_pins"]), "EXACT_REVIEWED_CURRENT_BINDINGS")
    need(state["schema"] == "p196.public.repository-maintenance.v1"
         and state["status"] == "PASS_SELECTED_PUBLIC_COMMANDS"
         and state["mode"] == "final-maintenance" and state["failures"] == []
         and state["configuration"] == pin(maintenance_raw) and same(state["target"], config["target"])
         and state["runtime"] == RUNTIME_PIN and state["driver"] == DRIVER_PIN,
         "SUCCESSFUL_CURRENT_PUBLIC_MAINTENANCE_ONLY")
    need(state["native_acceptance"] is None and state["main_publication"] is False
         and all(type(state[k]) is int and state[k] == 0
                 for k in ("direct_native_commands","private_operations","remote_writes")),
         "NO_NATIVE_PRIVATE_OR_PRIOR_PUBLICATION_CREDIT")
    expected = phase_domain(maintenance, repo, controls, evidence, python, git)
    need(len(state["commands"]) == len(expected), "COMPLETE_DERIVED_PHASE_DOMAIN")
    consumed = 0
    streams = {}
    for phase,(label,argv) in zip(state["commands"], expected):
        argv = [state["checked_tree"] if x is None else x for x in argv]
        need(phase["label"] == label and phase["argv"] == argv and phase["cwd"] == str(repo)
             and phase["scope"] == "ordinary-public-repository-maintenance"
             and phase["status"] == "PASS" and type(phase["exit_code"]) is int and phase["exit_code"] == 0
             and phase["failure"] is None and phase["overflow"] is False
             and phase["stream_complete"] is True and same(phase["limits"],MAINTENANCE_LIMITS)
             and phase["cleanup"]["complete"] is True
             and phase["cleanup"]["survivors"] == [] and phase["cleanup"]["errors"] == [],
             "SUCCESSFUL_COMPLETE_OWNED_PHASE_"+label)
        saved = parsed(R.read_beneath(str(evidence), "phases/"+label+".result.json", REPORT_CAP, True))
        saved["scope"] = "ordinary-public-repository-maintenance"
        need(same(saved, phase), "LITERAL_ORIGINAL_PHASE_RECORD_"+label)
        current = {}
        for key in ("stdout","stderr"):
            relative = "phases/"+label+"."+key
            item = phase["streams"][key]
            need(item["path"] == str(evidence/relative), "EXACT_OWNED_STREAM_PATH")
            raw = R.read_beneath(str(evidence), relative, STREAM_CAP, True)
            need(pin(raw) == R.valid_pin(item["identity"]), "COMPLETE_ORIGINAL_STREAM")
            consumed += len(raw); current[key] = raw
        need(sum(len(x) for x in current.values()) == phase["captured_bytes"]
             and type(phase["captured_bytes"]) is int
             and phase["captured_bytes"] <= STREAM_CAP, "EXACT_COMPLETE_STREAM_LENGTH")
        need(consumed <= OUTPUT_TOTAL, "FINITE_COMPLETE_PHASE_EVIDENCE")
        if label.endswith("-before-tree-inventory") or label.endswith("-after-tree-inventory"):
            streams[label.split("-",1)[1]] = current["stdout"]
    before_raw, after_raw = streams["before-tree-inventory"], streams["after-tree-inventory"]
    need(pin(before_raw) == state["before_inventory"] and pin(after_raw) == state["after_inventory"],
         "EXACT_COMPLETE_TREE_INVENTORIES")
    before, after = inventory(before_raw), inventory(after_raw)
    need(type(config["target_files"]) is int and len(before) == config["target_files"], "EXACT_PARENT_FILE_COUNT")
    before_h, after_h = hierarchy(before), hierarchy(after)
    need(before_h["root"] == config["target"]["tree"] and after_h["root"] == state["checked_tree"],
         "COMPLETE_ACTUAL_TREE_ROOTS")
    transition = config.get("catalog_source_encoding")
    need(same(transition, maintenance.get("catalog_source_encoding")), "SAME_SELECTED_CATALOG_ENCODING")
    changes = complete_delta(before, after, paths, transition)
    need(same(changes, state["changed_paths"]), "EXACT_DRIVER_CHANGE_ACCOUNTING")
    domains = config["generated_domains"]
    needed_sources = {"catalog_authority":"research_catalog.OUTPUTS","catalog":domains["catalog"],
                      "reference_authority":"reference_audit_support.OUTPUTS","references":domains["references"],
                      "checkpoint_authority":"unchanged audit_checkpoints.py write branch","checkpoints":domains["checkpoints"]}
    need(same(state["generated_sources"], needed_sources), "LITERAL_ORIGINAL_OUTPUT_AUTHORITIES")
    for relative, expected_pin in config["source_pins"].items():
        need(R.file_pin(str(repo/relative), BLOB_CAP) == R.valid_pin(expected_pin), "UNCHANGED_PUBLIC_SOURCE")
    for relative, expected_pin in config["control_pins"].items():
        need(R.file_pin(str(controls/relative), BLOB_CAP) == R.valid_pin(expected_pin), "EXACT_CURRENT_PUBLIC_CONTROL")
    total = 0
    output_rows = []
    snapshot_paths = paths + ([S.LEGACY_PATH] if transition is not None else [])
    source_start = source_final = None
    source_start_path = None
    for side, leaves in (("before",before),("after",after)):
        rows = state[side+"_generated"]
        need([x["path"] for x in rows] == snapshot_paths, "COMPLETE_ORDERED_OUTPUT_SNAPSHOT")
        for row in rows:
            path = row["path"]
            exists = path in leaves
            need(type(row["present"]) is bool and row["present"] == exists, "ACTUAL_OUTPUT_PRESENCE")
            if not exists:
                need((side == "before" or transition is not None and path == S.LEGACY_PATH)
                     and set(row) == {"path","present"}, "EXPLICIT_PRIOR_OR_RETIRED_OUTPUT_ABSENCE")
                continue
            need(row["evidence_path"] == side+"/"+path and leaves[path]["type"] == "blob"
                 and leaves[path]["mode"] == "100644", "EXACT_OUTPUT_SNAPSHOT_PATH_MODE")
            expected_pin = R.valid_pin(row["identity"])
            need(expected_pin["bytes"] <= BLOB_CAP and expected_pin["git_blob"] == leaves[path]["sha"],
                 "UNCHANGED_RAW_BLOB_CAP_AND_TYPED_IDENTITY")
            body = R.read_beneath(str(evidence), row["evidence_path"], BLOB_CAP, True)
            need(pin(body) == expected_pin, "WHOLE_OUTPUT_SNAPSHOT_BODY")
            total += len(body); need(total <= OUTPUT_TOTAL, "COMPLETE_BEFORE_AFTER_BODY_BOUND")
            if transition is not None and path in (S.LEGACY_PATH, S.SOURCE_PATH):
                if path == S.LEGACY_PATH:
                    need(side == "before" and expected_pin == transition["prior"],
                         "COMPLETE_ORIGINAL_SOURCE_CATALOG_CUSTODY")
                    source_start = expected_pin
                    source_start_path = S.LEGACY_PATH
                else:
                    S.source_catalog_receipt(body)
                    if side == "before":
                        source_start = expected_pin
                        source_start_path = S.SOURCE_PATH
                    else:
                        source_final = expected_pin
            if side == "after":
                need(R.file_pin(str(repo/path), BLOB_CAP) == expected_pin, "CURRENT_OUTPUT_BYTE_EQUALITY")
                output_rows.append({"path":path,"identity":expected_pin,"evidence_path":row["evidence_path"]})
    need(len(output_rows) == 20 and state["complete_copied_body_bytes"] == total
         and type(state["complete_copied_body_bytes"]) is int, "COMPLETE_TWENTY_OUTPUT_BODIES")
    stable_raw = R.read_beneath(str(evidence), "final-consistency/result.json", REPORT_CAP, True)
    stable = parsed(stable_raw)
    final_index = next(i for i,x in enumerate(maintenance["commands"]) if x["stage"] == "require-stable-complete-generated-sweep")
    original_terminal_join(evidence,state["commands"][4+final_index],stable_raw,"consistent")
    need(stable["plan"] == maintenance["control_pins"]["public_binding_plan.json"], "EXACT_FINAL_CURRENT_PLAN")
    manifest_pin = next(x["identity"] for x in output_rows if x["path"] == MANIFEST)
    need(stable["schema"] == "p196.public-manifest-binding-cli.v1.result"
         and stable["operation"] == "consistent" and stable["status"] == "PASS"
         and same(stable["target"], config["target"]) and stable["map_written"] is True
         and stable["manifest_unchanged"] is True and stable["all_generated_families_stable"] is True
         and stable["before_manifest"] == manifest_pin and stable["after_manifest"] == manifest_pin
         and same(stable["generated_domains"], domains)
         and stable["native_acceptance"] is False and stable["private_operations"] == 0
         and type(stable["private_operations"]) is int and stable["remote_writes"] == 0
         and type(stable["remote_writes"]) is int, "COMPLETE_CURRENT_STABLE_GENERATOR_SWEEP")
    v = stable["public_validator"]
    need(v["scope"] == "unchanged public physical_migration.validate" and v["map"] == manifest_pin
         and v["passed"] is True and v["errors"] == [] and v["native_acceptance"] is False,
         "UNCHANGED_PUBLIC_VALIDATOR_ACCEPTED_EXACT_MAP")
    first_map = next(x["identity"] for x in state["before_generated"] if x["path"] == MANIFEST)
    proofs = proof_chain(maintenance,evidence,first_map,manifest_pin,state["commands"],domains,
                         source_start,source_final,source_start_path)
    changed_dirs = [path for path,item in after_h["directories"].items()
                    if path not in before_h["directories"] or item["sha"] != before_h["directories"][path]["sha"]]
    need(len(changed_dirs) <= MAX_CHANGED_DIRECTORIES, "FINITE_CHANGED_DIRECTORY_DOMAIN")
    return {"configuration":pin(maintenance_raw),"result":pin(state_raw),"stable_result":pin(stable_raw),
            "before_inventory":pin(before_raw),"after_inventory":pin(after_raw),
            "before_tree":before_h["root"],"after_tree":after_h["root"],
            "before_files":len(before),"after_files":len(after),"changes":changes,
            "outputs":output_rows,"checked_phases":len(expected),"selected_commands":len(maintenance["commands"]),
            "complete_before_after_bytes":total,"complete_stream_bytes":consumed,"complete_map_proofs":proofs,
            "changed_directories":sorted(changed_dirs),"before_root":before_h["directories"][""],"after_hierarchy":after_h}

def fresh_checkout(repo, config, plan, output):
    git = shutil.which("git"); need(git is not None, "GIT_AVAILABLE")
    R.enable_subreaper()
    folder = output/"fresh-checkout"
    folder.mkdir(mode=0o700)
    temporary = output/"temporary"
    temporary.mkdir(mode=0o700)
    env = {"PATH":os.environ.get("PATH","/usr/bin:/bin"),"LANG":"C.UTF-8","LC_ALL":"C.UTF-8",
           "TMPDIR":str(temporary),"PYTHONDONTWRITEBYTECODE":"1","PYTHONNOUSERSITE":"1",
           "GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null",
           "GIT_NO_REPLACE_OBJECTS":"1","GIT_OPTIONAL_LOCKS":"0","GIT_NO_LAZY_FETCH":"1",
           "GIT_INDEX_FILE":str(output/"private-after.index")}
    limits = {"cpu_seconds":1200,"wall_seconds":180,"address_space_bytes":8589934592,
              "stack_bytes":67108864,"affinity_count":1,"stream_bytes_combined":STREAM_CAP,
              "object_bytes":BLOB_CAP,
              "cleanup_seconds":5,"max_descendants":128,"max_tracked_processes":1024,"max_proc_entries":65536}
    deadline = time.monotonic()+600
    commands = [["rev-parse","HEAD"],["read-tree",config["target"]["commit"]],["add","-A","--","."],["write-tree"]]
    results = []
    for i,argv in enumerate(commands):
        phase = R.run_process("fresh-%d"%i,[git]+argv,repo,env,folder,limits,min(os.sched_getaffinity(0)),deadline)
        need(phase["status"] == "PASS" and phase["cleanup"]["complete"], "FRESH_CHECKOUT_PROCESS")
        raw = R.read_path(phase["streams"]["stdout"]["path"], STREAM_CAP, True)
        if i == 0:
            need(raw.decode("ascii").strip() == config["target"]["commit"], "STILL_SELECTED_PUBLIC_HEAD")
        if i == 3:
            need(raw.decode("ascii").strip() == plan["after_tree"], "STILL_EXACT_VALIDATED_WORKING_TREE")
        results.append(phase)
    return results

def control_scope(raw, expected, config_raw, files, now, env, event):
    need(pin(raw) == R.valid_pin(expected), "WHOLE_GENUINE_ROOT_CONTROL")
    x, config = parsed(raw), parsed(config_raw)
    need(x["schema"] == SCHEMA+".Root-INPUT"
         and x["status"] == "ROOT_AUTHORIZED_SINGLE_VALIDATED_PUBLIC_OUTPUT_PUBLICATION"
         and x["configuration"] == pin(config_raw) and same(x["files"], files)
         and x["current_owner"] is None and x["production_INPUT"] is None
         and x["native_acceptance"] is False, "EXACT_GENUINE_PUBLIC_INPUT")
    need(x["original_endpoint_requests"] == 0 and type(x["original_endpoint_requests"]) is int
         and x["automatic_retry"] is False, "NO_ORIGINAL_OR_RETRY_AUTHORIZATION")
    begin,end = C.timestamp(x["not_before"]),C.timestamp(x["expires"])
    need(begin <= now < end and 0 < end-begin <= 28800, "FINITE_CURRENT_PUBLIC_AUTHORIZATION")
    p = x["publication"]
    need(p["mode"] == "CREATE_DETACHED_VALIDATED_PUBLIC_OUTPUTS"
         and type(p["ref_writes"]) is int and p["ref_writes"] == 0
         and p["ordered_parents"] == [config["target"]], "EXACT_PHYSICAL_PARENT_NO_REF")
    a = p["author"]
    need(set(a) == {"name","email","date"} and re.fullmatch(r"[A-Za-z0-9 ._-]{1,100}",a["name"])
         and re.fullmatch(r"[A-Za-z0-9._+-]{1,80}@[A-Za-z0-9.-]{1,100}",a["email"]), "EXACT_COMMIT_AUTHOR")
    C.timestamp(a["date"])
    need(type(p["message"]) is str and 1 <= len(p["message"]) <= 1000
         and p["message"].isascii() and "\0" not in p["message"], "FINITE_COMMIT_MESSAGE")
    need(x["activation"]["ref"] == "refs/heads/organization/synthetic-migration-fixtures-01"
         and x["activation"]["workflow_path"] == ".github/workflows/verify-public-p196-reconcile.yml"
         and x["activation"]["workflow_name"] == "Reconcile complete public P196 migration metadata"
         and x["activation"]["job"] == "reconcile", "EXACT_EXISTING_PUBLIC_MAINTENANCE_EVENT")
    context_config = {"repository":REPOSITORY,"repository_id":1417407400,"repository_owner_id":173271134,
                      "original":{"head":config["target"]["commit"],"run_id":0}}
    context = C.event_scope(x,context_config,env,event)
    return x,context

def cases_scope(raw, files, context):
    x = parsed(raw)
    need(x["schema"] == SCHEMA+".owned-cases" and x["status"] == "PASS"
         and same(x["source_files"],files) and same(x["producer"],context),
         "CURRENT_SAME_JOB_PUBLISHER_CASES")
    for key,value in (("expected",len(CASE_NAMES)),("run",len(CASE_NAMES)),("failed",0),("skipped",0),
                      ("network_requests",0)):
        need(type(x[key]) is int and x[key] == value, "EXACT_OWNED_CASE_COUNTS")
    need(x["cases"] == [{"name":name,"status":"PASS"} for name in CASE_NAMES], "EXACT_CURRENT_CASE_DOMAIN")
    return pin(raw)

def network_config(config):
    # The inherited artifact selector is unreachable: all three request counts
    # are zero, and this publisher never calls Network.archive or artifact_scope.
    limits = {"wall_seconds":1800,"request_seconds":90,"post_spacing_milliseconds":1250,
              "request_body_bytes":WIRE_CAP,"metadata_bytes":REPORT_CAP,"api_response_bytes":WIRE_CAP,
              "received_bytes":4294967296,"sent_bytes":4294967296,
              "requests":111,"parent_commit":1,"parent_tree":1,
              "blob_posts":21,"blob_gets":21,"tree_posts":1,"tree_gets":64,"commit_posts":1,"commit_gets":1,
              "artifact_metadata":0,"original_zip":0,"storage":0,"blob_bytes":BLOB_CAP}
    return {"limits":limits,"custody_parent":config["target"],"original":{"artifact_id":0}}

def provider_tree(value, expected, sha):
    need(value.get("sha") == sha and value.get("truncated") is False, "COMPLETE_ACTUAL_TREE_PROVIDER")
    rows = value["tree"]
    actual = sorted((x["path"],x["mode"],x["type"],x["sha"]) for x in rows)
    wanted = sorted((x["path"],x["mode"],x["type"],x["sha"]) for x in expected["entries"])
    need(actual == wanted and len(actual) == len(set(x[0] for x in actual)), "EXACT_ALL_IMMEDIATE_TREE_ENTRIES")

def publish(n, config, control, plan, evidence, output):
    parent = config["target"]
    value,raw = n.json("parent_commit",parent["commit"],"GET",C.API+"/git/commits/"+parent["commit"])
    need(value["sha"] == parent["commit"] and value["tree"]["sha"] == parent["tree"], "EXACT_EXISTING_PARENT")
    C.fresh(output/"parent-commit.json",raw)
    value,raw = n.json("parent_tree",parent["tree"],"GET",C.API+"/git/trees/"+parent["tree"],cap=TREE_WIRE_CAP)
    provider_tree(value,plan["before_root"],parent["tree"])
    C.fresh(output/"parent-root.json",raw)
    transport = C.Publisher(n)
    bodies = {x["path"]:x for x in plan["outputs"]}
    elements = []
    for change in plan["changes"]:
        if change["kind"] == "D":
            need(change["path"] == S.LEGACY_PATH
                 and "catalog_source_encoding" in config, "ONLY_VALIDATED_SOURCE_PATH_DELETION")
            elements.append({"path":change["path"],"mode":"100644","type":"blob","sha":None})
            continue
        item = bodies[change["path"]]
        body = R.read_beneath(str(evidence),item["evidence_path"],BLOB_CAP,True)
        need(pin(body) == item["identity"] and item["identity"]["git_blob"] == change["new_blob"],
             "EXACT_VALIDATED_BYTES_BEFORE_PUBLICATION")
        published = transport.blob(body)
        need(published == item["identity"], "ACTUAL_WHOLE_OUTPUT_READBACK")
        elements.append({"path":change["path"],"mode":"100644","type":"blob","sha":published["git_blob"]})
    tree = plan["after_tree"]
    need(elements, "NONEMPTY_VALIDATED_OUTPUT_CHANGE")
    value,raw = n.json("tree_posts",tree,"POST",C.API+"/git/trees",
                       {"base_tree":parent["tree"],"tree":elements},201)
    need(value["sha"] == tree, "CREATED_EXACT_VALIDATED_TREE")
    C.fresh(output/"tree-creation.json",raw)
    providers = {}
    for i,path in enumerate(plan["changed_directories"]):
        expected = plan["after_hierarchy"]["directories"][path]
        if expected["sha"] not in providers:
            value,raw = n.json("tree_gets",expected["sha"],"GET",C.API+"/git/trees/"+expected["sha"],cap=TREE_WIRE_CAP)
            providers[expected["sha"]] = (value,raw)
        value,raw = providers[expected["sha"]]
        provider_tree(value,expected,expected["sha"])
        C.fresh(output/("actual-directory-%03d.json"%i),raw)
    p = control["publication"]
    body = {"tree":tree,"parents":[parent["commit"]],"message":p["message"],"author":p["author"],"committer":p["author"]}
    value,raw = n.json("commit_posts","validated-public-outputs","POST",C.API+"/git/commits",body,201)
    commit = value.get("sha")
    need(type(commit) is str and re.fullmatch(r"[0-9a-f]{40}",commit), "CREATED_DETACHED_COMMIT")
    value,raw = n.json("commit_gets",commit,"GET",C.API+"/git/commits/"+commit)
    need(value["sha"] == commit and value["tree"]["sha"] == tree
         and [x["sha"] for x in value["parents"]] == [parent["commit"]]
         and value["message"] == p["message"] and same(value["author"],p["author"])
         and same(value["committer"],p["author"]), "COMPLETE_DETACHED_COMMIT_READBACK")
    C.fresh(output/"actual-commit.json",raw)
    return {"commit":commit,"tree":tree,"ordered_parents":[parent["commit"]],"ref_updates":0,
            "changed_files":len(elements),"whole_changed_blob_readbacks":len(transport.blobs)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config",required=True,type=Path)
    parser.add_argument("--maintenance-config",required=True,type=Path)
    parser.add_argument("--root-input",required=True,type=Path)
    parser.add_argument("--root-input-pin",required=True)
    parser.add_argument("--cases",required=True,type=Path)
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--evidence",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    repo, evidence = args.repo.resolve(strict=True), args.evidence.resolve(strict=True)
    controls = args.maintenance_config.resolve(strict=True).parent
    need(not evidence.is_relative_to(repo), "EXTERNAL_ORIGINAL_MAINTENANCE_EVIDENCE")
    output = args.out.absolute()
    need(not output.exists() and not output.is_relative_to(repo) and not output.is_relative_to(evidence),
         "NEW_SEPARATE_PUBLICATION_EVIDENCE")
    output.mkdir(mode=0o700,parents=True)
    state = {"schema":SCHEMA+".result","status":"INCOMPLETE","candidate":None,"ref_updates":0,
             "original_endpoint_requests":0,"native_acceptance":False,"private_operations":0}
    n = None
    try:
        resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
        resource.setrlimit(resource.RLIMIT_FSIZE,(4294967296,4294967296))
        resource.setrlimit(resource.RLIMIT_CPU,(1800,1800))
        def expire(signum,frame):
            raise ValueError("FINITE_PUBLICATION_WALL")
        signal.signal(signal.SIGALRM,expire); signal.alarm(2400)
        config_raw = R.read_path(str(args.config.resolve()),REPORT_CAP,True)
        config = parsed(config_raw); selected_paths(config)
        files = {name:R.file_pin(str(Path(__file__).resolve().with_name(name)),REPORT_CAP,True)
                 for name in ("publish_public_outputs.py","test_public_outputs.py","recover_public_inspection.py","process_runtime.py","catalog_source_payload.py")}
        need(files["recover_public_inspection.py"] == TRANSPORT_PIN and files["process_runtime.py"] == RUNTIME_PIN,
             "WHOLE_LITERAL_COMPONENT_READBACK")
        control_raw = R.read_path(str(args.root_input.resolve()),REPORT_CAP,True)
        event = parsed(R.read_path(str(Path(os.environ["GITHUB_EVENT_PATH"]).resolve()),REPORT_CAP,True))
        control,context = control_scope(control_raw,parsed(args.root_input_pin.encode()),
                                        config_raw,files,time.time(),dict(os.environ),event)
        state["control"] = pin(control_raw); state["producer"] = context
        state["cases"] = cases_scope(R.read_path(str(args.cases.resolve()),REPORT_CAP,True),files,context)
        maintenance_raw = R.read_path(str(args.maintenance_config.resolve()),REPORT_CAP,True)
        state_raw = R.read_beneath(str(evidence),"result.json",REPORT_CAP,True)
        plan = validate_evidence(config,maintenance_raw,state_raw,repo,controls,evidence,
                                 str(Path(sys.executable).resolve(strict=True)),shutil.which("git"))
        state["validated_output_plan"] = {k:v for k,v in plan.items() if k != "after_hierarchy"}
        C.fresh(output/"validated-output-plan.json",encoded(state["validated_output_plan"]))
        state["fresh_checkout"] = fresh_checkout(repo,config,plan,output)
        # Recheck the current time after the complete data and working-tree proof.
        need(time.time() < C.timestamp(control["expires"]), "AUTHORIZATION_STILL_CURRENT")
        n = C.Network(network_config(config),os.environ["GITHUB_TOKEN"],output)
        n.deadline = min(n.deadline, time.monotonic()+C.timestamp(control["expires"])-time.time())
        state["candidate"] = publish(n,config,control,plan,evidence,output)
        state["status"] = "PASS_DETACHED_VALIDATED_PUBLIC_OUTPUTS"
    except BaseException as error:
        state["status"] = "FAILED"
        state["error_type"] = type(error).__name__
        state["error"] = C.safe_error(error)
        C.fresh(output/"publisher-exception.txt",traceback.format_exc().encode("utf-8"))
    finally:
        signal.alarm(0)
        state["network_counts"] = {} if n is None else n.counts
        state["network_sent_bytes"] = 0 if n is None else n.sent
        state["network_received_bytes"] = 0 if n is None else n.received
        identity = C.fresh(output/"publication-result.json",encoded(state))
        print("P196_PUBLIC_OUTPUT_PUBLICATION "+json.dumps(
            {"status":state["status"],"candidate":state["candidate"],"result":identity,
             "ref_updates":0,"native_acceptance":False},sort_keys=True),flush=True)
    return 0 if state["status"] == "PASS_DETACHED_VALIDATED_PUBLIC_OUTPUTS" else 1

if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Measure exact selected gzip catalog bytes without installing generated outputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import stat
import sys
import traceback
import types
import zlib

CATALOG_PIN = {"bytes":115181,"sha256":"c0d19f5645455925cd83218f98fb07322741a3a52563fedfb1d4f534f9e9ecc2","git_blob":"e31dd41bf4c1494160bc0026d93903312b3f9348"}
CODEC_PIN = {"bytes":6597,"sha256":"a156b05eaaa7a0003168a4b36e543895ab013d9c742de7adc228104f553c2550","git_blob":"338d71721058b3dbe1e14b8094afd42cbf9e864b"}
PLAN_PIN = {"bytes":77186,"sha256":"dd8d0df324074ddc95b99c2c7ec60fc0d5d73ffaf0282a6d9fb47bc8c7be9439","git_blob":"aa52da1e3ead6726a2c171fff52e176f1778462b"}
TARGET = {"commit":"d2119203194a237c10f1724863e71158197a86fa","tree":"a2ec8e651b89974e9f75f4aaa3d4c5824a56fba8"}
ORIGIN_REQUEST_PIN = {"bytes":33070,"sha256":"a282fe24eb2c729d79364a1b6416cf3732be991e94c6c7bdb7a6fef8d026d90a","git_blob":"cc5391bfa4dbee6cbbdc9c89c54d27b09ef94c39"}
BLOB_CAP = 100663296
MEASUREMENT_TOTAL_CAP = 2147483648
REPORT_CAP = 1048576
BLOCK = 65536
MAP_PATH = "docs/history/physical_migration.json"
OLD_SOURCE = "docs/catalog/sources.json"
NEW_SOURCE = "docs/catalog/sources.json.gz"
CLI_SCHEMA = "p196.public-manifest-binding-cli.v1"
CATALOG_DOMAIN = tuple(["docs/catalog/files.csv","docs/catalog/sources.json.gz","docs/catalog/projects.json","docs/catalog/archives.csv.gz","docs/catalog/duplicates.json","docs/catalog/summary.json","docs/catalog/audits.json","docs/catalog/endpoints.csv","docs/RESEARCH_INDEX.md","docs/DRAFT_INDEX.md","docs/FORMALIZATION_BACKLOG.md","docs/FILE_INDEX.md","docs/ARCHIVE_CONTENTS.md","docs/COMPUTATION_INDEX.md"])
REFERENCES = ("docs/audit/reference_audit.json", "docs/audit/external_links.tsv", "docs/audit/checkpoint_inventory.tsv")
CHECKPOINTS = ("docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv")
ORDER = (
    "docs/catalog/files.csv", "docs/catalog/sources.json.gz",
    "docs/catalog/projects.json", "docs/catalog/endpoints.csv",
    "docs/catalog/audits.json", "docs/catalog/archives.csv.gz",
    "docs/catalog/duplicates.json", "docs/catalog/summary.json",
    "docs/RESEARCH_INDEX.md", "docs/DRAFT_INDEX.md",
    "docs/FORMALIZATION_BACKLOG.md", "docs/FILE_INDEX.md",
    "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
)


def need(ok, message):
    if not ok:
        raise ValueError(message)


def pin(raw):
    need(type(raw) is bytes, "Exact bytes")
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def file_pin(root, relative, expected=None):
    path = root
    for part in Path(relative).parts[:-1]:
        path = path / part
        need(stat.S_ISDIR(path.lstat().st_mode), "No symlink parent")
    path = root / relative
    before = path.lstat()
    size = before.st_size if expected is None else expected["bytes"]
    need(stat.S_ISREG(before.st_mode) and before.st_size == size
         and type(size) is int and 0 <= size <= BLOB_CAP,
         "Exact bounded regular input")
    sha256 = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    count = 0
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        opened = os.fstat(stream.fileno())
        while True:
            block = stream.read(BLOCK)
            if not block:
                break
            count += len(block)
            need(count <= size, "Complete input size bound")
            sha256.update(block)
            git.update(block)
        after = os.fstat(stream.fileno())
    closed = path.lstat()
    stable = lambda value: (value.st_dev, value.st_ino, value.st_mode, value.st_size,
                             value.st_mtime_ns, value.st_ctime_ns)
    need(stable(before) == stable(opened) == stable(after) == stable(closed),
         "Whole input unchanged during read")
    actual = {"bytes":count, "sha256":sha256.hexdigest(), "git_blob":git.hexdigest()}
    need(count == size and (expected is None or actual == expected), "Whole exact input identity")
    return actual


def gzip_inverse(raw, compressed):
    need(type(raw) is bytes and type(compressed) is bytes
         and len(raw) <= MEASUREMENT_TOTAL_CAP
         and len(compressed) <= MEASUREMENT_TOTAL_CAP, "Bounded measured gzip")
    decoder = zlib.decompressobj(31)
    position = 0
    def accept(decoded):
        nonlocal position
        need(position + len(decoded) <= len(raw), "Decoded size bound")
        need(memoryview(raw)[position:position + len(decoded)] == decoded, "Every decoded byte equals original")
        position += len(decoded)
    for offset in range(0, len(compressed), BLOCK):
        pending = compressed[offset:offset + BLOCK]
        while pending:
            before = len(pending)
            decoded = decoder.decompress(pending, BLOCK)
            pending = decoder.unconsumed_tail
            need(decoded or len(pending) < before, "Decoder makes bounded progress")
            accept(decoded)
            need(not decoder.unused_data, "No trailing gzip member or bytes")
    while True:
        decoded = decoder.decompress(b"", BLOCK)
        if not decoded:
            break
        accept(decoded)
    need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
         and position == len(raw), "Complete single-member byte inverse")
    return {"complete_byte_inverse":True, "decoded_bytes":position}


def emit(path, record):
    raw = (json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
    need(len(raw) <= REPORT_CAP, "Complete report bound")
    with path.open("xb") as stream:
        need(stream.write(raw) == len(raw), "Complete report write")
        stream.flush()
        os.fsync(stream.fileno())
    expected = pin(raw)
    file_pin(path.parent, path.name, expected)
    return expected


def model_checks(compress):
    rows = []
    examples = [b"", b"x", b"abc" * 227, bytes(range(256)) * 1024]
    for index, raw in enumerate(examples):
        compressed = compress(raw)
        need(gzip_inverse(raw, compressed)["decoded_bytes"] == len(raw), "Positive exact inverse")
        rows.append({"id":"positive-" + str(index), "status":"PASS", "input":pin(raw)})
    raw = examples[-1]
    compressed = compress(raw)
    corrupt = compressed[:-1] + bytes([compressed[-1] ^ 1])
    for index, bad in enumerate((compressed[:-1], compressed + b"x", compressed + compressed, corrupt)):
        try:
            gzip_inverse(raw, bad)
        except (ValueError, zlib.error):
            rows.append({"id":"refusal-" + str(index), "status":"PASS", "input":pin(bad)})
        else:
            raise ValueError("Corrupt or trailing gzip accepted")
    need(len(rows) == 8, "Exact eight bounded inverse models")
    return rows


def exact(left, right):
    return json.dumps(left, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(
        right, sort_keys=True, separators=(",", ":"), allow_nan=False)


def read_record(root, relative, expected=None):
    actual = file_pin(root, relative, expected)
    raw = (root / relative).read_bytes()
    need(pin(raw) == actual, "Whole selected JSON bytes")
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key refused")
            result[key] = value
        return result
    def nonfinite(value):
        raise ValueError("Nonfinite JSON number refused: " + value)
    value = json.loads(raw.decode("utf-8", errors="strict"),
                       object_pairs_hook=pairs, parse_constant=nonfinite)
    need(type(value) is dict, "Complete JSON object")
    file_pin(root, relative, actual)
    return raw, value, actual


def validate_chain(plan, derive, capture, captured, identities, manifest):
    need(exact(plan.get("target"), TARGET)
         and plan.get("schema") == CLI_SCHEMA + ".plan"
         and exact(plan.get("limits"), {"manifest_bytes":BLOB_CAP, "tracked_paths":120000,
                                        "evidence_bytes":MEASUREMENT_TOTAL_CAP}),
         "Exact current target and unchanged plan bounds")
    context = plan["context"]
    profile = {"schema":"p196.public-manifest.exact54-origins.v1", "request_count":54,
               "request_identity":ORIGIN_REQUEST_PIN}
    requests = context["post_baseline_origins"]
    request_raw = json.dumps(requests, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                             allow_nan=False).encode("utf-8")
    need(exact(context["post_baseline_origin_profile"], profile)
         and len(requests) == 54 and pin(request_raw) == ORIGIN_REQUEST_PIN,
         "Complete current54 ordered original-role requests")
    for result, operation, written in ((derive, "derive", True), (captured, "capture", False)):
        actual = [result.get("schema"), result.get("status"), result.get("operation"),
                  result.get("target"), result.get("plan"), result.get("map_written"),
                  result.get("native_acceptance"), result.get("remote_writes"),
                  result.get("private_operations"), result.get("after_manifest")]
        expected = [CLI_SCHEMA + ".result", "PASS", operation, TARGET,
                    identities["plan"], written, False, 0, 0, manifest]
        need(exact(actual, expected), "Exact successful same-job " + operation + " record")
    need(exact(derive["before_manifest"], context["map_before"])
         and type(derive["current_files"]) is int and derive["current_files"] == 116379,
         "Whole target inventory and original map binding")
    validator = {"scope":"unchanged public physical_migration.validate",
                 "map":manifest, "errors":[], "passed":True, "native_acceptance":False}
    need(exact(derive["public_validator"], validator), "Complete unchanged public-validator success")
    need(exact(captured["before_manifest"], manifest)
         and exact(captured["previous_result"], identities["derive"])
         and captured["captured_family"] == "catalog"
         and exact(captured["capture"], {"file":"capture.json", "identity":identities["capture"], "mode":"100644"}),
         "Capture result binds exact complete capture and preceding derive")
    need(capture.get("schema") == CLI_SCHEMA + ".capture"
         and capture.get("family") == "catalog" and exact(capture.get("target"), TARGET)
         and exact(capture.get("plan"), plan)
         and exact(capture.get("prior_result"), identities["derive"])
         and capture.get("map_written") is False and capture.get("native_acceptance") is False,
         "Complete current plan and preceding result inside capture")
    need(exact(capture["before_manifest"],
               {"file":"before-map.json", "identity":manifest, "mode":"100644"}),
         "Captured whole current map")
    domains = {"catalog":list(CATALOG_DOMAIN), "references":sorted(REFERENCES),
               "checkpoints":list(CHECKPOINTS)}
    need(exact(derive["generated_domains"], domains)
         and exact(capture["generated_domains"], domains)
         and exact(captured["expected_outputs"], list(CATALOG_DOMAIN)),
         "All exact generated families and catalog order")
    names = list(CATALOG_DOMAIN) + list(REFERENCES) + list(CHECKPOINTS)
    need(len(names) == len(set(names)) == 19, "Nineteen distinct generated outputs")
    physical = {name:(OLD_SOURCE if name == NEW_SOURCE else name) for name in names}
    need(exact(capture["physical_input_paths"], physical)
         and set(capture["all_output_pins"]) == set(names)
         and set(capture["before_outputs"]) == set(CATALOG_DOMAIN),
         "Exact first-sweep legacy-to-gzip physical preimages")
    for name, value in capture["all_output_pins"].items():
        need(set(value) == {"identity", "mode"} and value["mode"] == "100644",
             "Whole regular captured output: " + name)
        item = value["identity"]
        need(set(item) == {"bytes", "sha256", "git_blob"} and type(item["bytes"]) is int
             and 0 <= item["bytes"] <= BLOB_CAP
             and type(item["sha256"]) is str and len(item["sha256"]) == 64
             and type(item["git_blob"]) is str and len(item["git_blob"]) == 40
             and set(item["sha256"] + item["git_blob"]) <= set("0123456789abcdef"),
             "Typed bounded captured identity")
        if name in CATALOG_DOMAIN:
            need(exact(capture["before_outputs"][name],
                       {"file":"before/" + name, "identity":item, "mode":"100644"}),
                 "Every captured catalog beforeimage")
    need(exact(capture["all_output_pins"][NEW_SOURCE]["identity"],
               context["catalog_source_encoding"]["prior"]),
         "Literal original source-catalog preimage")
    return physical


def capture_state(repo, capture, physical):
    need(not (repo / NEW_SOURCE).exists() and not (repo / NEW_SOURCE).is_symlink(),
         "Current gzip output is absent before generation")
    rows = {}
    for name, path in physical.items():
        expected = capture["all_output_pins"][name]
        actual = file_pin(repo, path, expected["identity"])
        need(not ((repo / path).lstat().st_mode & stat.S_IXUSR), "Captured output mode100644")
        rows[name] = {"physical_path":path, "mode":"100644", "identity":actual}
    return rows


def chain_models(plan, derive, capture, captured, identities, manifest):
    validate_chain(plan, derive, capture, captured, identities, manifest)
    rows = [{"id":"current-same-job-chain", "status":"PASS"}]
    examples = (
        ("wrong-derive-target", lambda d, c, r: d["target"].update(tree="0" * 40)),
        ("failed-public-validator", lambda d, c, r: d["public_validator"].update(passed=False)),
        ("wrong-capture-bytes", lambda d, c, r: r["capture"]["identity"].update(sha256="0" * 64)),
        ("wrong-source-preimage-path", lambda d, c, r: c["physical_input_paths"].update({NEW_SOURCE:NEW_SOURCE})),
        ("wrong-catalog-beforeimage", lambda d, c, r: c["before_outputs"][NEW_SOURCE]["identity"].update(git_blob="0" * 40)),
    )
    for label, mutate in examples:
        d, c, r = json.loads(json.dumps([derive, capture, captured], allow_nan=False))
        mutate(d, c, r)
        try:
            validate_chain(plan, d, c, r, identities, manifest)
        except ValueError:
            rows.append({"id":label, "status":"PASS"})
        else:
            raise ValueError("Invalid same-job chain accepted: " + label)
    need(len(rows) == 6, "Exact six selected-chain models")
    return rows



def project_inventory(raw):
    need(type(raw) is bytes and len(raw) <= BLOB_CAP and raw.endswith(b"\0"),
         "Complete bounded size-bearing Git inventory")
    fields = raw[:-1].split(b"\0")
    need(0 < len(fields) <= 120000, "Unchanged current tracked-path bound")
    seen = set()
    projected = bytearray()
    for field in fields:
        header, name = field.split(b"\t", 1)
        parts = header.split()
        need(len(parts) == 4, "Exact size-bearing Git header")
        mode, kind, blob, size = parts
        path = name.decode("utf-8", errors="strict")
        need(mode in (b"100644", b"100755") and kind == b"blob"
             and len(blob) == 40 and set(blob) <= set(b"0123456789abcdef")
             and size.isdigit() and path and path not in seen,
             "Exact unique typed Git leaf")
        seen.add(path)
        projected.extend(b" ".join((mode, kind, blob)) + b"\t" + name + b"\0")
    need(len(projected) <= len(raw), "Removing only the Git size column")
    return bytes(projected), len(fields)


def inventory_models():
    a, b = b"a" * 40, b"b" * 40
    raw = b"100644 blob " + a + b"      3\tplain.txt\0"
    raw += b"100755 blob " + b + b"     17\tdocs/\xe4\xb8\xad.json\0"
    expected = b"100644 blob " + a + b"\tplain.txt\0"
    expected += b"100755 blob " + b + b"\tdocs/\xe4\xb8\xad.json\0"
    projected, count = project_inventory(raw)
    need(projected == expected and count == 2, "Exact independently written size-free inventory")
    rows = [{"id":"exact-inventory-byte-projection", "status":"PASS"}]
    for label, bad in (("inventory-missing-nul", raw[:-1]),
                       ("inventory-duplicate-path", raw + raw.split(b"\0",1)[0] + b"\0"),
                       ("inventory-noninteger-size", raw.replace(b"      3\t", b"    3.0\t", 1))):
        try:
            project_inventory(bad)
        except ValueError:
            rows.append({"id":label, "status":"PASS"})
        else:
            raise ValueError("Malformed inventory accepted: " + label)
    return rows


def measure_inventory(root, derive):
    path = "derive/trees/target.ls-tree"
    identity = file_pin(root, path)
    selected = [row for row in derive["evidence_records"] if row.get("file") == "trees/target.ls-tree"]
    need(exact(selected, [{"file":"trees/target.ls-tree", "identity":identity, "mode":"100644"}]),
         "Derive receipt binds the complete original target inventory")
    raw = (root / path).read_bytes()
    need(pin(raw) == identity, "Whole retained target inventory")
    projected, count = project_inventory(raw)
    need(count == derive["current_files"] == 116379, "Actual current typed-leaf count")
    file_pin(root, path, identity)
    return {"target":TARGET, "typed_leaf_count":count,
            "raw_ls_tree_with_sizes":identity,
            "raw_ls_tree_command":["git","ls-tree","-r","-z","-l","--full-tree",TARGET["commit"]],
            "raw_with_sizes_retained_path":path,
            "publisher_inventory_no_sizes":pin(projected),
            "publisher_inventory_stream_cap":67108864,
            "publisher_inventory_within_stream_cap":len(projected) <= 67108864,
            "projected_bytes_separately_written":False,
            "qualification":"Exact size-free byte projection of the preserved target inventory. The final workflow separately matches it against the public driver's actual size-free before_inventory. This is the selected source snapshot, not a generated final output tree."}


def render_with_receipt(C, S, observation):
    original = C.source_catalog_receipt
    need(original is S.source_catalog_receipt, "Literal imported codec receipt")
    calls = []
    def observe(compressed, raw=None):
        need(type(compressed) is bytes and type(raw) is bytes and not calls,
             "Exactly one source-catalog complete-renderer comparison")
        attempt = {"physical":pin(compressed), "logical":pin(raw), "verified":False}
        calls.append(attempt)
        observation["source_catalog_attempt"] = attempt
        receipt = original(compressed, raw)
        need(receipt["renderer_bytes_compared"] is True and receipt["complete_byte_inverse"] is True
             and exact(receipt["physical"], attempt["physical"])
             and exact(receipt["logical"], attempt["logical"])
             and receipt["physical_byte_limit"] == BLOB_CAP
             and receipt["decoded_byte_limit"] == MEASUREMENT_TOTAL_CAP,
             "Literal codec verifies every original renderer byte within unchanged limits")
        attempt["verified"] = True
        observation["source_catalog_roundtrip"] = receipt
        return receipt
    C.source_catalog_receipt = observe
    try:
        outputs, summary = C.render()
    finally:
        C.source_catalog_receipt = original
    need(C.source_catalog_receipt is original and len(calls) == 1
         and calls[0]["verified"] is True and type(outputs.get(NEW_SOURCE)) is bytes
         and pin(outputs[NEW_SOURCE]) == calls[0]["physical"],
         "Restored generator observer and exact returned compressed payload")
    return outputs, summary


def observer_models(C, S):
    raw = b'{"owned":"small exact renderer fixture"}\n'
    compressed = C.deterministic_gzip(raw)
    fake = types.SimpleNamespace(source_catalog_receipt=S.source_catalog_receipt)
    def render():
        fake.source_catalog_receipt(compressed, raw)
        return {NEW_SOURCE:compressed}, {}
    fake.render = render
    observed = {}
    outputs, summary = render_with_receipt(fake, S, observed)
    need(outputs == {NEW_SOURCE:compressed} and summary == {}
         and observed["source_catalog_roundtrip"]["renderer_bytes_compared"] is True,
         "Observer returns literal renderer output")
    class OwnedFailure(Exception):
        pass
    def fail():
        fake.source_catalog_receipt(compressed, raw)
        raise OwnedFailure("owned renderer failure")
    fake.render = fail
    try:
        render_with_receipt(fake, S, {})
    except OwnedFailure:
        need(fake.source_catalog_receipt is S.source_catalog_receipt,
             "Original receipt restored after renderer failure")
    else:
        raise ValueError("Owned renderer exception was hidden")
    return [{"id":"literal-renderer-observation", "status":"PASS"},
            {"id":"renderer-failure-restores-function", "status":"PASS"}]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repo = Path.cwd().resolve(strict=True)
    output = args.output.parent.resolve(strict=True) / args.output.name
    need(output.name not in ("", ".", "..") and not output.exists()
         and not output.is_symlink() and not output.is_relative_to(repo),
         "New report outside repository")
    record = {"schema":"p196.public-catalog.exact-gzip-output-measurement.v1",
              "status":"INCOMPLETE", "target":TARGET, "catalog":CATALOG_PIN,
              "codec":CODEC_PIN, "plan":PLAN_PIN, "blob_cap":BLOB_CAP,
              "measurement_total_cap":MEASUREMENT_TOTAL_CAP, "render_completed":False,
              "outputs":[], "generated_outputs_installed":False,
              "native_acceptance":False, "current_origin_authority":None,
              "publication_authority":None, "ref_writes":0,
              "original_endpoint_requests":0, "error":None}
    try:
        need(resource.getrlimit(resource.RLIMIT_FSIZE) == (BLOB_CAP, BLOB_CAP),
             "Unchanged96MiB per-file process limit")
        need(resource.getrlimit(resource.RLIMIT_AS) == (8589934592,8589934592)
             and resource.getrlimit(resource.RLIMIT_CPU) == (1200,1200)
             and resource.getrlimit(resource.RLIMIT_STACK) == (67108864,67108864),
             "Unchanged memory CPU and stack guards")
        need(type(PLAN_PIN) is dict, "Complete current54 plan selected before execution")
        selected_plan = args.plan.resolve(strict=True)
        _, plan, plan_identity = read_record(selected_plan.parent, selected_plan.name, PLAN_PIN)
        root = output.parent
        _, derive, derive_identity = read_record(root, "derive/result.json")
        _, capture, capture_identity = read_record(root, "sweep-1-catalog-capture/capture.json")
        _, captured, captured_identity = read_record(root, "sweep-1-catalog-capture/result.json")
        identities = {"plan":plan_identity, "derive":derive_identity,
                      "capture":capture_identity, "capture_result":captured_identity}
        manifest = file_pin(repo, MAP_PATH)
        physical = validate_chain(plan, derive, capture, captured, identities, manifest)
        record.update(input_manifest=manifest, same_job_inputs=identities,
                      input_current_files=derive["current_files"],
                      complete_public_validator_pass=True,
                      inventory_measurement=measure_inventory(root, derive))
        file_pin(repo, "tools/research_catalog.py", CATALOG_PIN)
        file_pin(repo, "tools/catalog_source_payload.py", CODEC_PIN)
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(repo / "tools"))
        import research_catalog as C
        import catalog_source_payload as S
        S.selected_transition(plan["context"]["catalog_source_encoding"])
        need(C.ROOT.resolve(strict=True) == repo and tuple(C.OUTPUTS) == CATALOG_DOMAIN
             and len(C.OUTPUTS) == 14, "Exact maintained catalog output domain")
        record["owned_models"] = (model_checks(C.deterministic_gzip)
                                  + chain_models(plan, derive, capture, captured, identities, manifest)
                                  + observer_models(C, S)
                                  + inventory_models())
        need(len(record["owned_models"]) == 20, "Exact twenty bounded measurement models")
        before_generated = capture_state(repo, capture, physical)
        record["before_generated"] = before_generated
        outputs, summary = render_with_receipt(C, S, record)
        record["render_completed"] = True
        need(tuple(outputs) == ORDER, "Exact actual generator write order")
        total = 0
        for name, content in outputs.items():
            need(type(content) in (str, bytes), "Exact generated payload type")
            payload = content.encode("utf-8") if type(content) is str else content
            total += len(payload)
            need(total <= MEASUREMENT_TOTAL_CAP, "Finite aggregate measurement bytes")
            row = {"path":name, "identity":pin(payload),
                   "within_unchanged_blob_cap":len(payload) <= BLOB_CAP,
                   "computed_output_identity_only":True}
            record["outputs"].append(row)
            print("P196_CATALOG_OUTPUT_SIZE " + json.dumps(row, sort_keys=True, separators=(",", ":")), flush=True)
        oversized = [row["path"] for row in record["outputs"] if not row["within_unchanged_blob_cap"]]
        record.update(output_count=len(outputs), physical_total_bytes=total,
                      first_oversized_in_write_order=oversized[0] if oversized else None,
                      oversized_outputs=oversized,
                      source_logical_json_bytes=record["source_catalog_roundtrip"]["logical"]["bytes"],
                      source_physical_gzip_bytes=record["source_catalog_roundtrip"]["physical"]["bytes"])
        file_pin(repo, "tools/research_catalog.py", CATALOG_PIN)
        file_pin(repo, "tools/catalog_source_payload.py", CODEC_PIN)
        file_pin(repo, MAP_PATH, manifest)
        file_pin(root, "derive/trees/target.ls-tree", record["inventory_measurement"]["raw_ls_tree_with_sizes"])
        file_pin(selected_plan.parent, selected_plan.name, plan_identity)
        for path, identity in (("derive/result.json",derive_identity),
                               ("sweep-1-catalog-capture/capture.json",capture_identity),
                               ("sweep-1-catalog-capture/result.json",captured_identity)):
            file_pin(root, path, identity)
        after_generated = capture_state(repo, capture, physical)
        need(exact(after_generated, before_generated), "Every captured generated file remains byte-identical")
        record["after_generated"] = after_generated
        record.update(status="PASS_MEASUREMENT_ONLY", all_outputs_fit_unchanged_cap=not oversized,
                      summary_identity=pin(C.json_text(summary, compact=True).encode("utf-8")),
                      unchanged_catalog_codec_plan_and_manifest=True,
                      unchanged_generated_outputs=True,
                      qualification="Complete current measurement and renderer-byte inverse only; generated outputs are not installed or published, and all39 final maintenance gates remain separate.")
    except BaseException as error:
        record.update(status="FAILED_MEASUREMENT", error={"type":type(error).__name__, "message":str(error),
                                                        "traceback":traceback.format_exc()})
        raise
    finally:
        receipt = emit(output, record)
        print("P196_CATALOG_GZIP_MEASUREMENT " + json.dumps(
            {"report":receipt, **record}, sort_keys=True, separators=(",", ":"), allow_nan=False), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

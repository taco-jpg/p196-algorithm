#!/usr/bin/env python3
"""Partition the exact failed Depth4 literal into 22 constructor-subtree modules and an original-name facade.
Never invoke Lean, a checker, a graph query, or a data producer.
Without --execute, print the contract and perform no reads or writes.
"""
from pathlib import Path, PurePosixPath
from dataclasses import dataclass
import argparse, datetime, hashlib, json, os, re, resource, signal, stat, sys
sys.dont_write_bytecode = True
MODULE = "P196.NeutralNineCap.RankDataRecovered.Depth4"
SOURCE_SHA = "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a"
SOURCE_BYTES = 2360740
CONTROLLER_SHA = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CHECKER_TREE = "2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"
PRODUCER_SHA = "4745656a701453b2f137d69e1e0cb538318c4c7cd1caa9d20c7b8d1f797562b2"
RECOVERY_FILES_SHA = "1e9399b74894f91f51fa95674b8948d85c8bccab0f8827c15c9313fd1dcfb420"
LITERAL = "EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL"
REL_SOURCE = "payload/sources/" + MODULE.replace(".", "/") + ".lean"
REL_OBJECT = "payload/lib/" + MODULE.replace(".", "/") + ".olean"
NATIVE_LIMITS = {
    "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
    "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
    "native_attempt_is_fresh": True,
}
SPEC_SHA = "111c1e3a81531affa6e9f0ce6148ccc9fff8bd0520b2b4aecc83b714105db40f"
SPEC_BYTES = 12103
MANIFEST_SHA = "c1faa0e4db3cc30610ef12356cc772049af81db7480224e348167a1b891aed7e"
MASTER_SHA = "c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a"
TARGET_SHA = "db0d4e2cd8e1499e32713320d998834b5a4f989f88ae5f57cac42980682604dc"
CHUNK_NAMESPACE = "NeutralNineCap.RankDataRecovered.Depth4LiteralChunks"
BASE_IMPORT = b"import P196.PackedRankData\n"
REFERENCE = re.compile(rb"_root_\.NeutralNineCap\.RankDataRecovered\.Depth4LiteralChunks\.(?:Rank|Keep|Kept)[0-9]{3}\.pages\b")
MAX_INPUT = 64 * 1024**2

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            value.update(block)
    return value.hexdigest()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def pin(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value),
            "Expected an explicit full SHA256 pin")
    return value

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse_json(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")

def relative(name):
    require(isinstance(name, str), "Non-string member")
    path = PurePosixPath(name)
    require(name and not path.is_absolute() and path.as_posix() == name
            and all(x not in ("", ".", "..") for x in path.parts)
            and "\\" not in name and "\x00" not in name, "Unsafe member")
    return path

def member(root, name):
    path = Path(root).joinpath(*relative(name).parts)
    current = path
    while current != Path(root):
        require(not current.is_symlink(), "Symlink input member")
        current = current.parent
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode),
            "Missing regular evidence member: " + name)
    return path

def regular_bytes(path, maximum=MAX_INPUT):
    path = Path(path)
    require(path.is_file() and not path.is_symlink()
            and stat.S_ISREG(path.stat().st_mode), "Expected regular file")
    require(path.stat().st_size <= maximum, "Evidence size bound")
    raw = path.read_bytes()
    require(len(raw) == path.stat().st_size, "Input changed while read")
    return raw

def evidence(gate, manifest, frozen, name):
    path = member(gate, name)
    raw = regular_bytes(path)
    require(name in manifest and digest(raw) == manifest[name],
            "Evidence manifest mismatch: " + name)
    frozen[name] = raw
    return raw

def closed_failure(gate, expected_manifest, expected_master, expected_target):
    """A still-running, passed, or replay-only failed target is ineligible."""
    gate = Path(gate).resolve(strict=True)
    require(gate.is_dir(), "Gate directory required")
    frozen = {}
    manifest_raw = regular_bytes(member(gate, "artifact_files.json"))
    require(digest(manifest_raw) == pin(expected_manifest), "Final gate manifest pin")
    manifest = parse_json(manifest_raw)
    require(isinstance(manifest, dict), "Gate manifest object required")
    for name, value in manifest.items():
        relative(name); pin(value)
    require("artifact_files.json" not in manifest, "Unexpected recursive gate manifest")
    frozen["artifact_files.json"] = manifest_raw
    master_raw = evidence(gate, manifest, frozen, "execution.json")
    require(digest(master_raw) == pin(expected_master), "Original terminal master pin")
    master = parse_json(master_raw)
    require(master.get("schema") == "e8-native-prefix-certificate-gate-v1"
            and master.get("execution_mode") == "native", "Original native gate schema")
    require(master.get("status") == "failed" and master.get("proof_gate_status") == "failed",
            "An actual terminal failed proof gate is mandatory")
    require("artifact_manifest_error" not in master, "Incomplete terminal inventory")
    require(not any(k in master for k in ("workflow_run", "workflow_attempt", "GITHUB_SHA")),
            "Native evidence cannot use hosted execution identities")
    for field in ("existing_pairs_compilation", "existing_pairs_replay",
                  "graph_query_invoked", "normalization_export_invoked"):
        require(master.get(field) is False, "Unexpected execution scope: " + field)
    plan_raw = evidence(gate, manifest, frozen, "source_pins.json")
    plan = parse_json(plan_raw)
    require(digest(plan_raw) == master["source_plan_sha256"], "Original plan binding")
    require(plan["limits"] == NATIVE_LIMITS and plan["execution_mode"] == "native",
            "Original proof limits and mode")
    require(plan["runner_sha256"] == CONTROLLER_SHA
            and plan["utility_sha256"] == UTILITY_SHA, "Original controller and utility")
    require(digest(evidence(gate, manifest, frozen, "gate_controller.py")) == CONTROLLER_SHA,
            "Controller bytes")
    require(digest(evidence(gate, manifest, frozen, "gate_utility.py")) == UTILITY_SHA,
            "Utility bytes")
    context_raw = evidence(gate, manifest, frozen, "native_context.json")
    context = parse_json(context_raw)
    require(digest(context_raw) == master["native_context_sha256"]
            and context == master["native_context"], "Original native context")
    require(context["schema"] == "e8-native-proof-context-v1"
            and context["execution_mode"] == "native"
            and context["controller_sha256"] == CONTROLLER_SHA, "Native context format")
    for field in ("source_commit", "source_tree", "native_run_id", "source_plan_sha256"):
        require(context[field] == master[field], "Context identity: " + field)
    require(re.fullmatch(r"[0-9a-f]{40}", master["source_commit"])
            and re.fullmatch(r"[0-9a-f]{40}", master["source_tree"]), "Git identities")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", master["native_run_id"]),
            "Native run identity")
    runtime = plan["runtime"]
    for field, expected in (("compiler_sha256", COMPILER_SHA),
                            ("checker_sha256", CHECKER_SHA),
                            ("checker_commit", CHECKER_COMMIT)):
        require(master[field] == runtime[field] == expected, "Original runtime pin")
    require(master["checker_tree"] == CHECKER_TREE, "Checker source tree")
    order = plan["target_order"]
    require(isinstance(order, list) and len(order) == len(set(order))
            and set(order) == set(plan["modules"]) and MODULE in order, "Original target order")
    index = order.index(MODULE)
    require(master["new_source_bindings"] == plan["modules"], "Original source bindings")
    item = plan["modules"][MODULE]
    require(item["sha256"] == SOURCE_SHA and item["bytes"] == SOURCE_BYTES,
            "Exact original literal source identity")
    require(item["classification"] == LITERAL and item["definition_only"] is True
            and item["new_mathematical_credit"] is False and item["endpoints"] == [],
            "Original literal zero-credit classification")
    require(item["imports"] == ["P196.PackedRankData"], "Unchanged literal imports")
    require(item["literal_evidence"] == {
        "producer_sha256": PRODUCER_SHA, "recovery_files_sha256": RECOVERY_FILES_SHA,
        "source_sha256": SOURCE_SHA, "mathematical_endpoint_count": 0,
    }, "Original saved-literal provenance")
    require(master["completed_targets"] == order[:index]
            and set(master["targets"]) == set(order[:index+1])
            and master["blocked_targets"] == order[index+1:], "Terminal target frontier")
    for prior in order[:index]:
        require(master["targets"][prior]["status"] == "passed", "Prior target frontier")
    name = "target-" + str(index) + ".json"
    target_raw = evidence(gate, manifest, frozen, name)
    require(digest(target_raw) == pin(expected_target), "Original failed target receipt pin")
    target = parse_json(target_raw)
    require(target == master["targets"][MODULE], "Target/master equality")
    require(target["module"] == MODULE and target["source_sha256"] == SOURCE_SHA
            and target["endpoints"] == [], "Target source identity")
    require(target["status"] == "failed" and target["stage"] == "strict_compile",
            "Only a terminal original strict-build failure enables this repair")
    require(isinstance(target.get("completed_utc"), str) and target["completed_utc"],
            "Missing terminal target timestamp")
    datetime.datetime.fromisoformat(target["completed_utc"])
    require("replay" not in target and "endpoint_audit" not in target,
            "Do not replace a compiled object awaiting only replay or audit")
    require(MODULE not in master["completed_targets"], "Never replace an accepted source")
    action = target["build"]
    require(action["status"] == "failed" and type(action["exit_code"]) is int
            and action["exit_code"] != 0, "Actual nonzero completed build outcome")
    require(type(action["wall_timeout"]) is bool, "Original timeout observation required")
    require(sum(a == action for a in master["actions"]) == 1, "Original build action")
    action_name = "strict-build-" + str(index)
    require(action["name"] == action_name, "Original build index")
    require(parse_json(evidence(gate, manifest, frozen, action_name + ".json")) == action,
            "Original build action receipt")
    log_raw = evidence(gate, manifest, frozen, action_name + ".log")
    require(digest(log_raw) == action["log_sha256"]
            and Path(action["log"]).name == action_name + ".log", "Original failure log")
    require(action["command"][1:] == ["-j1", "-DwarningAsError=true", "-o",
                                      target["object"], target["source"]],
            "Original strict compile command")
    require(action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
            and action["address_space_limit_bytes"] == 8*1024**3
            and action["LEAN_NUM_THREADS"] == "1"
            and len(action["cpu_affinity"]) == 1, "Original proof resource limits")
    source = evidence(gate, manifest, frozen, REL_SOURCE)
    require(digest(source) == SOURCE_SHA and len(source) == SOURCE_BYTES,
            "Original complete source bytes")
    prior_object = None
    object_path = gate.joinpath(*PurePosixPath(REL_OBJECT).parts)
    if os.path.lexists(object_path):
        object_path = member(gate, REL_OBJECT)
        object_sha = sha(object_path)
        require(manifest.get(REL_OBJECT) == object_sha == target.get("object_sha256"),
                "Preserve any failed, unaccepted object exactly")
        prior_object = {"path": str(object_path), "sha256": object_sha,
                        "bytes": object_path.stat().st_size, "accepted": False}
    else:
        require(REL_OBJECT not in manifest and "object_sha256" not in target,
                "Missing recorded failed object")
    return {
        "gate": gate, "manifest": manifest, "frozen": frozen, "source": source,
        "master": master, "plan": plan, "target": target, "index": index,
        "prior_unaccepted_object": prior_object,
        "observation": {
            "master_sha256": digest(master_raw), "target_receipt_sha256": digest(target_raw),
            "gate_manifest_sha256": digest(manifest_raw), "source_plan_sha256": digest(plan_raw),
            "native_context_sha256": digest(context_raw), "native_run_id": master["native_run_id"],
            "source_commit": master["source_commit"], "source_tree": master["source_tree"],
            "failed_stage": "strict_compile", "exit_code": action["exit_code"],
            "wall_timeout": action["wall_timeout"], "log_sha256": action["log_sha256"],
            "failure_cause": "NOT_INFERRED_FROM_EXIT_CODE",
            "accepted_source_replaced": False,
        },
    }

@dataclass
class Node:
    start: int
    end: int
    leaves: int
    height: int
    tag: bytes
    key: bytes
    first_key: bytes
    last_key: bytes
    left: object = None
    right: object = None

def parse_pages(raw):
    """Parse only constructor syntax; every numeric token stays a byte string."""
    tokens = []
    position = 0
    for match in re.finditer(rb"\(|\)|\.split|\.leaf|[0-9]+", raw):
        require(raw[position:match.start()].strip() == b"", "Unexpected Pages token")
        tokens.append((match.group(), match.start(), match.end()))
        position = match.end()
    require(raw[position:].strip() == b"", "Unexpected Pages suffix")
    cursor = 0
    def take():
        nonlocal cursor
        require(cursor < len(tokens), "Truncated Pages expression")
        value = tokens[cursor]
        cursor += 1
        return value
    def parse(depth):
        require(depth <= 64, "Unexpected Pages depth")
        opening = take(); require(opening[0] == b"(", "Expected constructor opening")
        tag = take()[0]; require(tag in (b".leaf", b".split"), "Expected Pages constructor")
        key = take()[0]; require(key.isdigit(), "Expected unchanged numeric token")
        if tag == b".leaf":
            value = take()[0]; require(value.isdigit(), "Expected unchanged packed token")
            closing = take(); require(closing[0] == b")", "Expected leaf closing")
            return Node(opening[1], closing[2], 1, 1, tag, key, key, key)
        left, right = parse(depth+1), parse(depth+1)
        closing = take(); require(closing[0] == b")", "Expected split closing")
        return Node(opening[1], closing[2], left.leaves+right.leaves,
                    1+max(left.height,right.height), tag, key,
                    left.first_key, right.last_key, left, right)
    result = parse(1)
    require(cursor == len(tokens), "Unexpected trailing expression")
    return result

def declaration_bytes(raw, name):
    pattern = rb"(?m)^def " + re.escape(name.encode("ascii")) + rb"\b"
    found = list(re.finditer(pattern, raw))
    require(len(found) == 1, "Unique unchanged declaration: " + name)
    start = found[0].start()
    nxt = re.search(rb"(?m)^(?:private )?(?:def|abbrev|theorem)\b", raw[found[0].end():])
    end = found[0].end()+nxt.start() if nxt else len(raw)
    return raw[start:end], start, end

def page_region(raw, name):
    endings = {"rankPages": b"\ndef rawRank ", "keepPages": b"\ndef keptPages ",
               "keptPages": b"\ndef kept "}
    require(name in endings, "Only the three fixed original Pages declarations")
    marker = b"def " + name.encode("ascii") + b" : Pages :="
    require(raw.count(marker) == 1 and raw.count(endings[name]) == 1,
            "Unique original Pages declaration boundaries")
    declaration = raw.index(marker)
    content_start = declaration + len(marker)
    return declaration, content_start, raw.index(endings[name], content_start)


def constructor_line(expression):
    """Use the exact diagnostic line convention, including its two leading spaces."""
    require(expression.startswith(b"\n  (") and expression.endswith(b")\n")
            and expression.count(b"\n") == 2, "Pinned original constructor-line whitespace")
    line = expression[1:-1]
    require(line.isascii(), "Original constructor line is ASCII")
    return line, 1


def load_specification(path, expected_sha):
    raw = regular_bytes(path)
    require(pin(expected_sha) == SPEC_SHA and digest(raw) == SPEC_SHA
            and len(raw) == SPEC_BYTES, "Fixed independently reviewable partition specification")
    spec = parse_json(raw)
    require(spec["schema"] == "e8-depth4-exact-constructor-partition-spec-v1"
            and spec["status"] == "SOURCE_PARTITION_IMPLEMENTATION_INPUT_NOT_A_PROOF_PLAN",
            "Source-only specification schema")
    require(spec["module"] == MODULE and spec["original_source"]["sha256"] == SOURCE_SHA
            and spec["original_source"]["bytes"] == SOURCE_BYTES,
            "Original source identity in specification")
    require(spec["constructor_threshold"] == 1024 and spec["chunk_module_count"] == 22
            and spec["literal_module_count"] == 23 and spec["facade_module_count"] == 1
            and spec["mathematical_endpoint_count"] == 0, "Fixed zero-credit module counts")
    require(spec["term_order"] == ["rankPages", "keepPages", "keptPages"], "Fixed term order")
    require([t["name"] for t in spec["terms"]] == spec["term_order"]
            and [t["helper_label"] for t in spec["terms"]] == ["Rank", "Keep", "Kept"]
            and [t["chunk_count"] for t in spec["terms"]] == [16, 4, 2], "Fixed 16/4/2 partition")
    require(spec["original_accepted_depth2_must_not_be_changed"] is True
            and spec["producer_or_predicate_evaluation_required"] is False,
            "No accepted Depth2 or finite evaluation")
    failure = spec["original_terminal_failure"]
    require(failure["manifest"]["sha256"] == MANIFEST_SHA
            and failure["master"]["sha256"] == MASTER_SHA
            and failure["target_receipt"]["sha256"] == TARGET_SHA
            and failure["stage"] == "strict_compile" and failure["exit_code"] == -9,
            "Actual original failed attempt, never a hypothetical result")
    return spec, raw


def chunk_descriptors(spec):
    rows = []
    for term in spec["terms"]:
        require(len(term["chunks"]) == term["chunk_count"], "Fixed chunk inventory")
        for number, observed in enumerate(term["chunks"]):
            require(observed["ordinal"] == number, "Ordered original subtree records")
            label = term["helper_label"] + format(number, "03d")
            namespace = CHUNK_NAMESPACE + "." + label
            rows.append({"term": term["name"], "ordinal": number,
                         "module": "P196." + namespace, "namespace": namespace,
                         "reference": "_root_." + namespace + ".pages",
                         "observed": observed})
    require(len(rows) == 22 and len({r["module"] for r in rows}) == 22,
            "Exact unique helper modules")
    return rows


def chunk_header(row):
    return ("import P196.PackedRankData\n\n"
            "/-! Exact constructor subtree of the original failed Depth4 literal. Definition only. -/\n"
            "namespace " + row["namespace"] + "\n"
            "open P196.PackedRankData\n"
            "set_option autoImplicit false\n"
            "set_option Elab.async false\n"
            "set_option maxRecDepth 10000\n\n"
            "def pages : Pages :=\n  ").encode("ascii")


def chunk_footer(row):
    return ("\n\nend " + row["namespace"] + "\n").encode("ascii")


def chunk_path(row):
    return "source/" + row["module"].replace(".", "/") + ".lean"


def facade_imports(rows):
    return b"".join(("import " + row["module"] + "\n").encode("ascii") for row in rows)


def inverse_partition(sources, spec):
    """Read actual emitted modules, then expand only their exact qualified references."""
    rows = chunk_descriptors(spec)
    facade_path = "source/" + MODULE.replace(".", "/") + ".lean"
    require(set(sources) == {facade_path, *(chunk_path(r) for r in rows)},
            "Exactly 22 chunk files and the original-name facade")
    bodies = {}
    for row in rows:
        raw = sources[chunk_path(row)]
        header, footer = chunk_header(row), chunk_footer(row)
        require(raw.startswith(header) and raw.endswith(footer)
                and len(raw) > len(header) + len(footer), "Exact transparent helper template")
        body = raw[len(header):-len(footer)]
        node = parse_pages(body)
        require(node.start == 0 and node.end == len(body), "Only one exact constructor subtree")
        observation = row["observed"]
        require(len(body) == observation["term_bytes"]
                and digest(body) == observation["term_sha256"]
                and node.leaves == observation["leaf_count"]
                and node.leaves - 1 == observation["split_count"]
                and node.leaves <= 1024, "Actual helper body matches the original subtree")
        bodies[row["reference"].encode("ascii")] = body
    facade = sources[facade_path]
    imports = facade_imports(rows)
    require(facade.startswith(BASE_IMPORT + imports), "Exact ordered imported chunk block")
    require(facade.count(imports) == 1, "One new import block")
    restored = BASE_IMPORT + facade[len(BASE_IMPORT)+len(imports):]
    all_references = REFERENCE.findall(restored)
    expected = [r["reference"].encode("ascii") for r in rows]
    require(all_references == expected and len(set(all_references)) == 22,
            "One ordered use per helper, no unrelated uses")
    for term in reversed(spec["terms"]):
        _, begin, end = page_region(restored, term["name"])
        expression = restored[begin:end]
        wanted = [r["reference"].encode("ascii") for r in rows if r["term"] == term["name"]]
        require(REFERENCE.findall(expression) == wanted, "Helpers confined to their original term")
        expanded = REFERENCE.sub(lambda match: bodies[match.group()], expression)
        root = parse_pages(expanded)
        line, line_start = constructor_line(expanded)
        require(digest(line) == term["term_sha256"] and len(line) == term["term_bytes"]
                and root.start == line_start+2 and root.end == line_start+len(line),
                "Exact expanded original indented constructor line")
        restored = restored[:begin] + expanded + restored[end:]
    require(not REFERENCE.search(restored), "No helper reference remains after expansion")
    require(len(restored) == SOURCE_BYTES and digest(restored) == SOURCE_SHA,
            "Complete inverse is the exact original source")
    return restored


def split_source(original, spec):
    require(len(original) == SOURCE_BYTES and digest(original) == SOURCE_SHA,
            "Only the exact failed Depth4 source")
    require(original.startswith(BASE_IMPORT) and CHUNK_NAMESPACE.encode("ascii") not in original,
            "Original imports and fresh helper namespace")
    rows = chunk_descriptors(spec)
    sources, replacements, bindings, terms = {}, [], [], []
    for term in spec["terms"]:
        name = term["name"]
        declaration, begin, end = page_region(original, name)
        expression = original[begin:end]
        require(expression.isascii(), "Constructor expression offsets are ASCII byte offsets")
        root = parse_pages(expression)
        body, line_start = constructor_line(expression)
        require(root.start == line_start+2 and root.end == line_start+len(body),
                "Original constructor root within its indented line")
        require((root.leaves, root.leaves-1, root.height, len(body), digest(body)) ==
                (term["constructor_leaves"], term["constructor_splits"],
                 term["max_constructor_depth"], term["term_bytes"], term["term_sha256"]),
                "Exact observed original constructor tree: " + name)
        pieces = []
        def collect(node):
            if node.leaves <= 1024:
                pieces.append(node)
            else:
                require(node.tag == b".split", "A large node must be an original split")
                collect(node.left)
                collect(node.right)
        collect(root)
        selected = [row for row in rows if row["term"] == name]
        require(len(pieces) == len(selected) == term["chunk_count"]
                and sum(n.leaves for n in pieces) == root.leaves, "Complete disjoint subtree partition")
        cursor, parts = 0, []
        for node, row in zip(pieces, selected):
            observed = row["observed"]
            raw = expression[node.start:node.end]
            require((node.start-line_start, node.end-line_start, node.leaves,
                     node.leaves-1, len(raw), digest(raw)) ==
                    (observed["start_char"], observed["end_char"], observed["leaf_count"],
                     observed["split_count"], observed["term_bytes"], observed["term_sha256"]),
                    "Chosen subtree equals the independently inventoried original slice")
            require(cursor <= node.start < node.end <= len(expression), "Ordered disjoint source slices")
            ref = row["reference"].encode("ascii")
            parts.extend((expression[cursor:node.start], ref))
            cursor = node.end
            header, footer = chunk_header(row), chunk_footer(row)
            path = chunk_path(row)
            require(path not in sources, "No generated module collision")
            sources[path] = header + raw + footer
            bindings.append({
                "module": row["module"], "namespace": row["namespace"],
                "declaration": row["namespace"] + ".pages", "source_path": path,
                "term": name, "ordinal": row["ordinal"],
                "original_byte_start": begin+node.start, "original_byte_end": begin+node.end,
                "original_term_relative_start": node.start-line_start,
                "original_term_relative_end": node.end-line_start,
                "subtree_sha256": digest(raw), "subtree_bytes": len(raw),
                "constructor_leaves": node.leaves, "constructor_splits": node.leaves-1,
                "helper_body_start": len(header), "helper_body_end": len(header)+len(raw),
                "source_sha256": digest(sources[path]), "source_bytes": len(sources[path]),
                "facade_reference": row["reference"], "transparent": True,
                "public_for_cross_module_use": True, "mathematical_endpoint_count": 0,
            })
        parts.append(expression[cursor:])
        replacement = b"".join(parts)
        require(replacement.count(b".split") == term["remaining_root_splits"],
                "Original upper constructor skeleton retained")
        replacements.append((begin, end, replacement))
        terms.append({"name": name, "declaration_start": declaration,
                      "original_expression_start": begin, "original_expression_end": end,
                      "original_constructor_line_start": begin+line_start,
                      "original_constructor_line_end": begin+line_start+len(body),
                      "original_term_sha256": digest(body), "original_term_bytes": len(body),
                      "chunk_count": len(pieces), "remaining_original_splits": term["remaining_root_splits"]})
    facade = original
    for begin, end, replacement in reversed(replacements):
        facade = facade[:begin] + replacement + facade[end:]
    facade = BASE_IMPORT + facade_imports(rows) + facade[len(BASE_IMPORT):]
    facade_path = "source/" + MODULE.replace(".", "/") + ".lean"
    sources[facade_path] = facade
    for binding in bindings:
        ref = binding["facade_reference"].encode("ascii")
        require(facade.count(ref) == 1, "Single final facade reference")
        begin = facade.index(ref)
        binding["facade_reference_start"] = begin
        binding["facade_reference_end"] = begin + len(ref)
    unchanged = []
    for name in ("n", "k", "rawRank", "rawOut", "kept", "candidateLookup"):
        original_decl, original_start, original_end = declaration_bytes(original, name)
        facade_decl, facade_start, facade_end = declaration_bytes(facade, name)
        require(original_decl == facade_decl, "Byte-identical public accessor: " + name)
        unchanged.append({"name": name, "sha256": digest(original_decl), "bytes": len(original_decl),
                          "original_start": original_start, "original_end": original_end,
                          "facade_start": facade_start, "facade_end": facade_end})
    original_names = re.findall(rb"(?m)^def ([A-Za-z0-9_]+)\b", original)
    require(re.findall(rb"(?m)^def ([A-Za-z0-9_]+)\b", facade) == original_names
            and original_names == [b"n", b"k", b"rankPages", b"rawRank", b"rawOut",
                                   b"keepPages", b"keptPages", b"kept", b"candidateLookup"],
            "No dropped, duplicated, or added original public declarations")
    require(all(b"#print" not in raw and b"axiom " not in raw and b"sorry" not in raw
                and b"opaque " not in raw for raw in sources.values()), "Definition-only transparent sources")
    require(inverse_partition(sources, spec) == original, "Independent full-byte inverse")
    return sources, {
        "schema": "e8-depth4-constructor-partition-bindings-v1",
        "status": "SOURCE_PARTITION_NOT_ALLOWLISTED_KERNEL_NOT_RUN",
        "original_source": {"module": MODULE, "sha256": SOURCE_SHA, "bytes": SOURCE_BYTES},
        "facade": {"module": MODULE, "path": facade_path, "sha256": digest(facade), "bytes": len(facade)},
        "subtrees": bindings, "terms": terms, "unchanged_public_declarations": unchanged,
        "term_offset_basis": "Original ASCII constructor line including its two leading spaces",
        "chunk_count": 22, "literal_module_count": 23, "mathematical_endpoint_count": 0,
        "inverse_byte_identical": True, "numeric_tokens_decoded_or_reencoded": False,
        "constructor_order_pivots_and_leaf_values_changed": False,
        "new_public_helper_visibility": "Transparent public definitions are required across module boundaries.",
        "original_options_namespace_and_public_accessor_text_preserved": True,
    }


def preserve_dependencies(state, spec):
    metadata, copied = [], {}
    expected_modules = ["P196.PackedRankData",
                        "P196.NeutralNineCap.RetainedTreeRecovered.Depth4",
                        "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"]
    require(len(spec["unchanged_dependencies"]) == 3, "Exact dependency inventory")
    for module, item in zip(expected_modules, spec["unchanged_dependencies"]):
        name = "payload/sources/" + module.replace(".", "/") + ".lean"
        raw = evidence(state["gate"], state["manifest"], state["frozen"], name)
        require(digest(raw) == item["sha256"] and len(raw) == item["bytes"],
                "Unchanged dependent source identity")
        imports = [line[7:].decode("ascii") for line in raw.splitlines() if line.startswith(b"import ")]
        require(imports == item["imports"], "Unchanged dependency imports")
        if module != "P196.PackedRankData":
            require(module in state["master"]["blocked_targets"]
                    and module not in state["master"]["targets"], "Original dependent remained unstarted")
            original_binding = state["plan"]["modules"][module]
            require(original_binding["sha256"] == item["sha256"]
                    and original_binding["bytes"] == item["bytes"], "Original planned dependent binding")
        path = "unchanged_dependencies/source/" + module.replace(".", "/") + ".lean"
        copied[path] = raw
        metadata.append({"module": module, "path": path, "sha256": digest(raw), "bytes": len(raw),
                         "imports": imports, "original_printed_endpoints": item["printed_endpoints"],
                         "byte_identical_to_original_gate": True,
                         "original_status": "INHERITED_SOURCE_ONLY_REFERENCE" if module == "P196.PackedRankData" else "BLOCKED_NOT_RUN"})
    return metadata, copied


def check_frozen(state):
    gate = state["gate"]
    for name, raw in state["frozen"].items():
        require(regular_bytes(member(gate, name)) == raw, "Evidence changed during transformation")
    prior = state["prior_unaccepted_object"]
    if prior is not None:
        path = member(gate, REL_OBJECT)
        require(path.stat().st_size == prior["bytes"] and sha(path) == prior["sha256"],
                "Unaccepted old object changed")
    else:
        require(not os.path.lexists(gate.joinpath(*PurePosixPath(REL_OBJECT).parts)),
                "An original object appeared during transformation")

def new_output(path, gate):
    path = Path(path)
    require(path.is_absolute() and path.name not in ("", ".", ".."), "Absolute new output path")
    require(not os.path.lexists(path), "Never overwrite any previous output")
    parent = path.parent.resolve(strict=True)
    require(parent.is_dir() and parent == path.parent, "Existing canonical output parent")
    resolved = parent / path.name
    require(resolved != gate and gate not in resolved.parents, "Output cannot enter old gate")
    for ancestor in (parent, *parent.parents):
        require(not os.path.lexists(ancestor / ".git"), "Output must be outside every Git checkout")
    resolved.mkdir(mode=0o700)
    return resolved

def write_new(root, name, raw):
    path = root.joinpath(*relative(name).parts)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    require(path.read_bytes() == raw, "Output readback failed")
    path.chmod(0o444)

def limits():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_CPU, (300, 300))
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
    def expired(signum, frame):
        raise TimeoutError("Literal factoring wall bound exceeded")
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(360)
    return {"cpu_affinity": [cpu], "cpu_seconds": 300, "wall_seconds": 360,
            "address_space_bytes": 8*1024**3}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--execute", action="store_true")
    parser.add_argument("--gate")
    parser.add_argument("--gate-manifest-sha256")
    parser.add_argument("--master-sha256")
    parser.add_argument("--target-receipt-sha256")
    parser.add_argument("--tool-sha256")
    parser.add_argument("--specification")
    parser.add_argument("--specification-sha256")
    parser.add_argument("--output")
    args = parser.parse_args()
    if not args.execute:
        print(json.dumps({
            "status": "SOURCE_ONLY_CONTRACT_NO_TRANSFORMATION",
            "required_original_module": MODULE, "required_original_sha256": SOURCE_SHA,
            "required_terminal_stage": "Original target99 failed strict_compile, nonzero exit",
            "fixed_partition": {"rankPages": 16, "keepPages": 4, "keptPages": 2},
            "literal_modules": 23, "mathematical_endpoints": 0,
            "writes": 0, "compiler_checker_query_or_producer_calls": 0,
        }, sort_keys=True))
        return
    for name in ("gate", "gate_manifest_sha256", "master_sha256", "target_receipt_sha256",
                 "tool_sha256", "specification", "specification_sha256", "output"):
        require(getattr(args, name), "Missing execute argument: " + name)
    require(sha(__file__) == pin(args.tool_sha256), "Reviewed transformer source pin")
    require((pin(args.gate_manifest_sha256), pin(args.master_sha256), pin(args.target_receipt_sha256)) ==
            (MANIFEST_SHA, MASTER_SHA, TARGET_SHA), "Only the actual frozen failed attempt")
    resource_record = limits()
    out = None
    try:
        spec, spec_raw = load_specification(args.specification, args.specification_sha256)
        state = closed_failure(args.gate, args.gate_manifest_sha256,
                               args.master_sha256, args.target_receipt_sha256)
        require(state["index"] == 99 and state["target"]["build"]["exit_code"] == -9,
                "Original failed target index and observed result")
        require(state["gate"] == Path(spec["original_terminal_failure"]["gate"]).resolve(strict=True),
                "Original gate locator in fixed specification")
        diagnosis_raw = regular_bytes(spec["diagnosis"]["path"])
        require(digest(diagnosis_raw) == spec["diagnosis"]["sha256"]
                and len(diagnosis_raw) == spec["diagnosis"]["bytes"], "Original syntax diagnosis bytes")
        sources, bindings = split_source(state["source"], spec)
        dependencies, dependency_sources = preserve_dependencies(state, spec)
        rows = chunk_descriptors(spec)
        fresh_modules = {row["module"] for row in rows}
        require(not fresh_modules.intersection(state["plan"]["modules"]), "Helpers were not original targets")
        for row in rows:
            require("payload/lib/" + row["module"].replace(".", "/") + ".olean" not in state["manifest"]
                    and "payload/sources/" + row["module"].replace(".", "/") + ".lean" not in state["manifest"],
                    "No inherited or original helper module is overwritten")
        check_frozen(state)
        tool_raw = regular_bytes(__file__)
        require(digest(tool_raw) == args.tool_sha256, "Transformer changed")
        bindings["transformer_sha256"] = args.tool_sha256
        bindings["specification_sha256"] = SPEC_SHA
        bindings["terminal_failure"] = state["observation"]
        bindings["unchanged_dependencies"] = dependencies
        binding_raw = json_bytes(bindings)
        receipt = {
            "schema": "e8-depth4-constructor-partition-receipt-v1",
            "status": "SOURCE_PARTITION_COMPLETE_KERNEL_NOT_RUN",
            "created_utc": stamp(), "module": MODULE,
            "transformer_sha256": args.tool_sha256, "specification_sha256": SPEC_SHA,
            "original_source": bindings["original_source"], "facade": bindings["facade"],
            "subtree_bindings_sha256": digest(binding_raw),
            "chunk_count": 22, "literal_module_count": 23, "mathematical_endpoint_count": 0,
            "terminal_original_failure": state["observation"],
            "original_gate_directory": str(state["gate"]),
            "prior_unaccepted_object": state["prior_unaccepted_object"],
            "inverse_original_sha256": SOURCE_SHA, "inverse_byte_identical": True,
            "numeric_tokens_decoded_or_reencoded": False,
            "unchanged_public_declarations": bindings["unchanged_public_declarations"],
            "unchanged_dependencies": dependencies,
            "resource_limits": resource_record,
            "compiler_calls": 0, "checker_calls": 0, "query_calls": 0, "producer_calls": 0,
            "original_gate_source_and_evidence_unchanged": True,
            "controls_modified": False, "new_mathematical_acceptance": False,
            "resource_improvement_demonstrated": False,
            "scope": "Exact constructor slices in transparent imported definitions. New source identities; no kernel acceptance or failure-cause inference.",
        }
        receipt_raw = json_bytes(receipt)
        order = [row["module"] for row in rows] + [MODULE]
        module_records = {}
        for module in order:
            path = "source/" + module.replace(".", "/") + ".lean"
            raw = sources[path]
            module_records[module] = {
                "path": path, "sha256": digest(raw), "bytes": len(raw),
                "imports": (["P196.PackedRankData"] + [row["module"] for row in rows]
                           if module == MODULE else ["P196.PackedRankData"]),
                "classification": LITERAL, "definition_only": True,
                "endpoints": [], "new_mathematical_credit": False,
                "status": "NOT_ALLOWLISTED_NOT_COMPILED_NOT_REPLAYED",
                "role": "ORIGINAL_NAME_FACADE" if module == MODULE else "EXACT_ORIGINAL_CONSTRUCTOR_SUBTREE",
                "original_literal_evidence": {
                    "producer_sha256": PRODUCER_SHA, "recovery_files_sha256": RECOVERY_FILES_SHA,
                    "source_sha256": SOURCE_SHA, "mathematical_endpoint_count": 0,
                },
                "literal_partition_evidence": {
                    "original_source_sha256": SOURCE_SHA, "new_source_sha256": digest(raw),
                    "transformer_sha256": args.tool_sha256,
                    "partition_receipt_sha256": digest(receipt_raw),
                    "subtree_bindings_sha256": digest(binding_raw),
                    "specification_sha256": SPEC_SHA, "inverse_byte_identical": True,
                },
            }
        candidate = {
            "schema": "e8-depth4-partitioned-literal-candidates-v1",
            "status": "NOT_A_PROOF_PLAN_NOT_ALLOWLISTED_KERNEL_NOT_RUN",
            "literal_module_order": order, "modules": module_records,
            "literal_module_count": 23, "mathematical_endpoint_count": 0,
            "unchanged_dependent_module_order": [d["module"] for d in dependencies[1:]],
            "unchanged_dependencies": dependencies,
            "activation_requirement": "Independently review exact new identities and partition evidence, then bind a separate versioned gate/intake/packer whitelist. Original b9fc and b00 remain unchanged and cannot admit these new literals. Never relabel partitioned bytes as original producer output.",
        }
        outputs = dict(sources)
        outputs.update(dependency_sources)
        outputs.update({
            "original/Depth4.lean": state["source"],
            "subtree_bindings.json": binding_raw,
            "transformation_receipt.json": receipt_raw,
            "candidate_modules.json": json_bytes(candidate),
            "partition_specification.json": spec_raw,
            "references/SOURCE_AND_FAILURE_CHECKS.json": diagnosis_raw,
            "transformer/split_depth4_literal.py": tool_raw,
        })
        copied = {}
        for name, raw in state["frozen"].items():
            destination = "original/Depth4.lean" if name == REL_SOURCE else "history/gate/" + name
            if name != REL_SOURCE:
                outputs[destination] = raw
            copied[name] = {"output": destination, "sha256": digest(raw), "bytes": len(raw)}
        outputs["history/SELECTED_EVIDENCE.json"] = json_bytes({
            "status": "EXACT_SELECTED_TERMINAL_FAILURE_EVIDENCE",
            "members": copied, "full_original_gate_manifest_included": True,
            "inherited_import_objects_copied": False, "prior_passed_target_proofs_repeated": False,
            "original_gate_directory": str(state["gate"]),
            "prior_unaccepted_object_copied": False,
            "prior_unaccepted_object_binding": state["prior_unaccepted_object"],
        })
        check_frozen(state)
        require(regular_bytes(args.specification) == spec_raw
                and regular_bytes(spec["diagnosis"]["path"]) == diagnosis_raw, "External evidence changed")
        out = new_output(args.output, state["gate"])
        for name, raw in outputs.items():
            write_new(out, name, raw)
        actual_sources = {name: regular_bytes(out / name) for name in sources}
        require(inverse_partition(actual_sources, spec) == state["source"], "Written cross-file inverse differs")
        check_frozen(state)
        require(sha(__file__) == args.tool_sha256
                and regular_bytes(args.specification) == spec_raw
                and regular_bytes(spec["diagnosis"]["path"]) == diagnosis_raw,
                "Transformer or external evidence changed before completion")
        inventory = {
            "schema": "e8-depth4-partitioned-literal-files-v1",
            "status": "SOURCE_PARTITION_COMPLETE_KERNEL_NOT_RUN",
            "files_excluding_this_manifest": {
                name: {"bytes": len(raw), "sha256": digest(raw)} for name, raw in sorted(outputs.items())},
            "source_readback_and_full_inverse": "PASS",
            "compiler_checker_query_or_producer_calls": 0,
        }
        write_new(out, "FILES.json", json_bytes(inventory))
        print(json.dumps({
            "status": receipt["status"], "output": str(out),
            "facade_sha256": bindings["facade"]["sha256"],
            "facade_bytes": bindings["facade"]["bytes"],
            "literal_module_count": 23, "mathematical_endpoint_count": 0,
            "subtree_bindings_sha256": digest(binding_raw),
            "transformation_receipt_sha256": digest(receipt_raw),
            "candidate_modules_sha256": digest(outputs["candidate_modules.json"]),
            "files_sha256": sha(out / "FILES.json"), "kernel_status": "NOT_RUN",
        }, sort_keys=True))
    except BaseException as error:
        failure = {"status": "FAILED_PRESERVED_NO_KERNEL_GATE", "error": repr(error),
                   "created_utc": stamp(), "output": str(out) if out is not None else None,
                   "compiler_checker_query_or_producer_calls": 0}
        if out is not None:
            try:
                write_new(out, "FAILURE.json", json_bytes(failure))
            except BaseException:
                pass
        print(json.dumps(failure, sort_keys=True), file=sys.stderr)
        raise
    finally:
        signal.alarm(0)


if __name__ == "__main__":
    main()


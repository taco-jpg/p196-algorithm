#!/usr/bin/env python3
"""Assemble passed interval endpoints; never evaluate a certificate predicate."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, sys
sys.dont_write_bytecode = True

INTAKE_SHA = "b42ccff9cbb2b3fc2463314415a07d2138947e0c499bfa3d3e12c6772931277e"
NATIVE_INTAKE_SHA = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
FANIN_INTAKE_SHA = "1ecad6b7d83448c5185b0948ba10ea759337789564cb248c7948e63ccecb14fb"
NATIVE_GATE_SHA = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
NATIVE_BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
PACKED = "P196.PackedRankData"
PACKED_SOURCE_SHA = "90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9"
PACKED_OBJECT_SHA = "b83bc2a8386f952de1dc70bce3248a0cef0bbb59d2ef5dffe270205b23b02a30"
D2 = "P196.NeutralNineCap.EightBulkDepthTwoProduction"
CHAIN = "P196.NeutralNineCap.EightBulkDepthChainProduction"
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
SPLIT_SOURCE_SHA256 = {
    CHAIN + ".Depth3": "8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4",
    CHAIN + ".Depth4": "100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7",
    CHAIN + ".Depth5": "61c0a05358d261ea09aee1d74cc0aa5ada3e34de18de4b424883e31f258bedc2",
    CHAIN + ".Depth6": "e5d56f84778fe356e9e0a074064d9a1cfc389f3dde8028dfd9446efa5160b735",
    CHAIN + ".Depth7": "be60857a793ff9b3b56d9d45c8b9db45e91b156286540a4417164398152e42d5",
}
PROFILES = {
    "depth2_source": (D2, D2[5:] + ".sourceCheck", 219488, False),
    "depth2_retained": (D2, D2[5:] + ".retainedCheck", 4156, False),
    **{f"depth{d}_source": (CHAIN + f".Depth{d}", CHAIN[5:] + f".sourceCheck{d}", n, True)
       for d, n in ((3,78964),(4,237443),(5,382470),(6,701955),(7,771457))}
}
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
HEX = re.compile(r"[0-9a-f]{64}")
PIN_CACHE, JSON_CACHE = {}, {}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def nat(value):
    need(type(value) is int and value >= 0, "Expected a natural number")
    return value

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object)

def identifier(value):
    need(isinstance(value, str) and IDENT.fullmatch(value), "Invalid Lean identifier")
    return value

def relative(value):
    need(isinstance(value, str), "Expected a relative path")
    p = PurePosixPath(value)
    need(value == p.as_posix() and not p.is_absolute() and p.parts
         and all(x not in ("", ".", "..") for x in p.parts)
         and "\\" not in value, "Unsafe relative path")
    return p

def path_at(root, value):
    p = relative(value)
    current = root
    for part in p.parts:
        current = current / part
        need(not current.is_symlink(), "Symlink in evidence path")
    need(current.is_file(), "Missing evidence file")
    return current

def pinned(root, record, observed):
    need(set(record) == {"path", "sha256", "bytes"}, "Invalid file pin")
    need(HEX.fullmatch(record["sha256"]) is not None, "Invalid SHA256")
    size = nat(record["bytes"])
    p = path_at(root, record["path"])
    key = (str(p), record["sha256"], size)
    old = observed.setdefault(str(p), (record["sha256"], size))
    need(old == (record["sha256"], size), "Conflicting file pins")
    if key not in PIN_CACHE:
        raw = p.read_bytes()
        need(len(raw) == size and digest(raw) == record["sha256"], "File pin mismatch")
        PIN_CACHE[key] = raw
    return PIN_CACHE[key]

def pinned_json(root, record, observed):
    raw = pinned(root,record,observed)
    key = record["sha256"]
    if key not in JSON_CACHE:
        JSON_CACHE[key] = parse(raw)
    return JSON_CACHE[key]

def pair_binding(module, modules):
    need(module in modules, "Module absent from validated accepted intake")
    b = modules[module]
    need(HEX.fullmatch(b["source_sha256"]) and HEX.fullmatch(b["object_sha256"]),
         "Invalid accepted pair")
    return b

def dependency_closure(module, modules):
    done, pending = set(), [module]
    while pending:
        name = pending.pop()
        if name in done:
            continue
        b = pair_binding(name, modules)
        done.add(name)
        pending.extend(x for x in b["imports"] if x.startswith("P196."))
    return done

def bind_pair(payload, module, modules, observed):
    b = pair_binding(module, modules)
    for role, hashkey in (("source","source_sha256"),("object","object_sha256")):
        p = path_at(payload, b[role])
        raw = p.read_bytes()
        need(digest(raw) == b[hashkey], "Accepted source/object bytes changed")
        observed[str(p)] = (b[hashkey], len(raw))
    return b

def accepted_receipt(root, leaf, modules, observed, intake_sha):
    name, endpoint = identifier(leaf["module"]), identifier(leaf["endpoint"])
    need(name.startswith("P196.") and endpoint.startswith(name[5:] + "."),
         "Endpoint is outside its module namespace")
    b = pair_binding(name, modules)
    need(leaf["source_sha256"] == b["source_sha256"]
         and leaf["object_sha256"] == b["object_sha256"], "Leaf pair mismatch")
    provenance = b["provenance"]
    kind = provenance["kind"]
    need(provenance["definition_only"] is False, "Definition-only leaf")
    need(kind == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_6501_BATCH"
         or (kind == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH"
             and intake_sha in (NATIVE_INTAKE_SHA, FANIN_INTAKE_SHA)), "Unsupported leaf provenance")
    need(leaf["receipt"]["sha256"] == provenance["target_receipt_sha256"]
         and leaf["master"]["sha256"] == provenance["master_sha256"],
         "Leaf receipt/master differs from authoritative intake provenance")
    r = pinned_json(root, leaf["receipt"], observed)
    master = pinned_json(root, leaf["master"], observed)
    need(r["endpoints"] == b["endpoints"]
         and master["source_commit"] == provenance["source_commit"]
         and master["status"] in ("passed","failed"), "Original endpoint/master mismatch")
    if kind == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH":
        # The exact b00 recovered API has already checked the real source
        # bundle/tree and all predecessor evidence. Bind the selected leaf
        # again to its authoritative native context and original proof plan.
        need(master["schema"] == "e8-native-prefix-certificate-gate-v1"
             and master["execution_mode"] == "native", "Wrong native master")
        need(not any(key in master for key in ("workflow_run", "workflow_attempt", "GITHUB_SHA")),
             "Native master uses hosted identities")
        context = pinned_json(root, leaf["native_context"], observed)
        source_plan = pinned_json(root, leaf["source_plan"], observed)
        need(leaf["native_context"]["sha256"] == provenance["native_context_sha256"]
             == master["native_context_sha256"], "Native context provenance mismatch")
        need(context == master["native_context"]
             and context["schema"] == "e8-native-proof-context-v1"
             and context["execution_mode"] == "native", "Original native context mismatch")
        for key in ("native_run_id", "source_tree"):
            need(master[key] == context[key] == provenance[key], "Native identity mismatch: " + key)
        need(context["source_commit"] == master["source_commit"] == provenance["source_commit"],
             "Native source commit mismatch")
        need(leaf["source_plan"]["sha256"] == master["source_plan_sha256"]
             == context["source_plan_sha256"], "Original native proof-plan mismatch")
        need(source_plan["execution_mode"] == "native"
             and source_plan["runner_sha256"] == context["controller_sha256"] == NATIVE_GATE_SHA,
             "Unexpected original native controller")
        need(source_plan["modules"] == master["new_source_bindings"]
             and source_plan["modules"][name] == provenance["original_source_binding"],
             "Original native target binding mismatch")
        source_binding = provenance["native_source_binding"]
        need(source_binding["base_commit"] == NATIVE_BASE
             and provenance["native_source_commit_is_not_publication_identity"] is True,
             "Wrong native source provenance")
        for key in ("packet_manifest_sha256", "bundle_sha256", "delta_sha256"):
            need(isinstance(source_binding[key], str) and HEX.fullmatch(source_binding[key]),
                 "Missing checked native source packet identity")
    need(r["module"] == name and r["status"] == "passed" and r["stage"] == "complete",
         "Leaf is not an individually passed target")
    need(master["targets"][name] == r and name in master["completed_targets"],
         "Leaf receipt is not bound by its original execution master")
    need(master["compiler_sha256"] == COMPILER_SHA
         and master["checker_sha256"] == CHECKER_SHA, "Unexpected proof runtime")
    need(r["source_sha256"] == b["source_sha256"]
         and r["object_sha256"] == b["object_sha256"], "Receipt pair mismatch")
    need(endpoint in r["endpoints"] and len(set(r["endpoints"])) == len(r["endpoints"]),
         "Missing or duplicate audited endpoint")
    for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
                 "strict_object_and_replayed_object_identical"):
        need(r[flag] is True, "Changed source/object during acceptance")
    for key in ("build", "replay", "endpoint_audit"):
        step = r[key]
        need(step["status"] == "passed" and type(step["exit_code"]) is int
             and step["exit_code"] == 0 and step["wall_timeout"] is False,
             "Incomplete strict proof stage")
        raw = pinned(root, leaf["logs"][key], observed)
        need(digest(raw) == step["log_sha256"], "Stage log mismatch")
    for key in ("build_axioms", "axioms"):
        need(set(r[key]) == set(r["endpoints"]), "Axiom inventory mismatch")
        for axioms in r[key].values():
            need(isinstance(axioms, list) and set(axioms) <= ALLOWED_AXIOMS,
                 "Unaccepted endpoint axiom")
    need(r["build_axioms"] == r["axioms"], "Build/imported audit disagreement")
    # The existing intake has validated the original gate, commands, receipts,
    # imports and logs. This additionally prevents mixing dependency versions.
    for dep in dependency_closure(name, modules) - {name}:
        current = pair_binding(dep, modules)
        historical = master["verified_import_bindings"].get(dep)
        if historical is None:
            need(dep in r["completed_predecessors"], "Missing original predecessor")
            historical = master["targets"][dep]
            need(historical["status"] == "passed"
                 and dep in master["completed_targets"], "Unaccepted predecessor")
            need(r["predecessor_objects"][dep] == historical["object_sha256"],
                 "Predecessor object mismatch")
        need(historical["source_sha256"] == current["source_sha256"]
             and historical["object_sha256"] == current["object_sha256"],
             "Leaf was checked against a different dependency")
    return r

def render_unit(namespace, inputs, profile, final):
    """Render at most16 certificate imports; evaluate no certificate predicate."""
    production, predicate, total, conditional = profile
    namespace = identifier(namespace)
    need(1 <= len(inputs) <= 16, "Grouped unit exceeds16 certificate inputs")
    imports = sorted({PACKED, production} | {x["module"] for x in inputs})
    binder = f" (hI : {PARAMETER})" if conditional else ""
    argument = " hI" if conditional else ""
    predicate_expr = f"({predicate} hI)" if conditional else predicate
    lines = ["import " + x for x in imports] + [
        "", "/-! Assembly of imported interval endpoints.",
        "No finite predicate is evaluated in this module.",
        "Generated predecessors require their own successful strict gates. -/",
        "namespace " + namespace, "", "open P196.PackedRankData", "",
        "set_option autoImplicit false", "set_option Elab.async false",
        "set_option maxRecDepth 1000", ""
    ]
    nodes, joins = [], []
    for number, item in enumerate(inputs):
        name = f"leaf_{number:06d}"
        start, count = item["start"], item["count"]
        need(count > 0, "Empty grouped input")
        lines += [
            f"private theorem {name}{binder} :",
            f"    ValidRange {predicate_expr} {start} {count} :=",
            f"  {item['endpoint']}{argument}", ""
        ]
        nodes.append((name, start, count, item["join_depth"], 0))

    def combine(lo, hi):
        if hi-lo == 1:
            return nodes[lo]
        mid = (lo+hi)//2
        left, right = combine(lo, mid), combine(mid, hi)
        lname, start, lcount, ld, ll = left
        rname, rstart, rcount, rd, rl = right
        need(rstart == start+lcount, "Internal interval arithmetic mismatch")
        name = f"join_{lo:06d}_{hi:06d}"
        lines.extend([
            f"private theorem {name}{binder} :",
            f"    ValidRange {predicate_expr} {start} {lcount+rcount} :=",
            f"  ValidRange.join {predicate_expr} {start} {lcount} {rcount}",
            f"    ({lname}{argument}) ({rname}{argument})", ""
        ])
        joins.append({"name": namespace+"."+name, "start": start,
                      "count": lcount+rcount,
                      "left": namespace+"."+lname, "right": namespace+"."+rname})
        return name, start, lcount+rcount, max(ld, rd)+1, max(ll, rl)+1

    name, start, count, depth, local_depth = combine(0, len(nodes))
    if final:
        need((start, count) == (0, total), "Assembly is not the complete domain")
        # These public statements are exactly the frozen renderer statements.
        lines += [
            f"theorem full_range{binder} : ValidRange {predicate_expr} 0 {total} :=",
            f"  {name}{argument}", "",
            f"theorem full_fin{binder} :",
            f"    \u2200 i : Fin {total}, {predicate_expr} i.val=true :=",
            f"  ValidRange.fin {predicate_expr} (full_range{argument})", "",
            "#print axioms full_range", "#print axioms full_fin",
            "end " + namespace, ""
        ]
        endpoints = [namespace+".full_range", namespace+".full_fin"]
    else:
        lines += [
            f"theorem valid{binder} : ValidRange {predicate_expr} {start} {count} :=",
            f"  {name}{argument}", "",
            "#print axioms valid", "end " + namespace, ""
        ]
        endpoints = [namespace+".valid"]
    raw = "\n".join(lines).encode("utf-8")
    module = "P196."+namespace
    return {
        "module": module, "namespace": namespace, "final": final,
        "source": {"path": module.replace(".", "/")+".lean",
                   "bytes": len(raw), "sha256": digest(raw)},
        "endpoints": endpoints, "imports": imports,
        "certificate_inputs": [dict(x) for x in inputs],
        "start": start, "count": count, "join_depth": depth,
        "local_join_depth": local_depth, "joins": joins,
        "first_leaf": inputs[0]["first_leaf"],
        "last_leaf_exclusive": inputs[-1]["last_leaf_exclusive"],
        "status": "SOURCE_READY_NOT_COMPILED",
        "content": raw
    }


def render_grouped(manifest, profile):
    """Preserve the original ordered coverage with a16-way source-only DAG."""
    namespace = identifier(manifest["namespace"])
    leaves = manifest["leaves"]
    nodes = [{
        "module": x["module"], "endpoint": x["endpoint"],
        "start": x["start"], "count": x["count"], "join_depth": 0,
        "first_leaf": i, "last_leaf_exclusive": i+1,
        "origin": "ACCEPTED_INPUT_LEAF",
        "source_sha256": x["source_sha256"],
        "object_sha256": x["object_sha256"]
    } for i, x in enumerate(leaves)]
    units, level = [], 0
    while len(nodes) > 16:
        following = []
        for ordinal, offset in enumerate(range(0, len(nodes), 16)):
            block = nodes[offset:offset+16]
            if len(block) == 1:
                # Reuse a singleton directly; do not emit a redundant alias module.
                following.extend(block)
                continue
            group_namespace = namespace+f".Grouped.L{level:03d}G{ordinal:06d}"
            unit = render_unit(group_namespace, block, profile, False)
            units.append(unit)
            following.append({
                "module": unit["module"], "endpoint": unit["endpoints"][0],
                "start": unit["start"], "count": unit["count"],
                "join_depth": unit["join_depth"],
                "first_leaf": unit["first_leaf"],
                "last_leaf_exclusive": unit["last_leaf_exclusive"],
                "origin": "GENERATED_PREDECESSOR_PENDING_STRICT_GATE",
                "source_sha256": unit["source"]["sha256"],
                "object_sha256": None,
                "requires_prior_full_gate": True
            })
        need(len(following) < len(nodes), "Grouped render failed to decrease")
        nodes, level = following, level+1
    units.append(render_unit(namespace, nodes, profile, True))
    names = [u["module"] for u in units]
    need(len(names) == len(set(names)), "Duplicate generated module")
    known = set()
    for unit in units:
        for item in unit["certificate_inputs"]:
            if item["origin"] == "GENERATED_PREDECESSOR_PENDING_STRICT_GATE":
                need(item["module"] in known, "Non-topological generated import")
        known.add(unit["module"])
    joins = [j for u in units for j in u["joins"]]
    need(len(joins) == len(leaves)-1, "Grouped join count changed")
    need(all(u["local_join_depth"] <= 4 for u in units),
         "Grouped local proof depth exceeds4")
    return {"units": units, "joins": joins, "final": units[-1],
            "generation_order": names, "max_certificate_inputs": 16}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--evidence-root", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    need(not sys.flags.optimize, "Python optimization is not permitted")
    root = Path(args.evidence_root).resolve()
    repo = Path.cwd().resolve()
    manifest_path = Path(args.manifest).resolve()
    raw = manifest_path.read_bytes()
    need(HEX.fullmatch(args.manifest_sha256) and digest(raw) == args.manifest_sha256,
         "Input manifest pin mismatch")
    manifest = parse(raw)
    need(manifest["schema"] == "e8-validrange-passed-leaves-v1", "Unexpected schema")
    need(manifest["profile"] in PROFILES, "Unsupported production predicate")
    profile = PROFILES[manifest["profile"]]
    production, predicate, total, conditional = profile
    need(manifest["predicate"] == predicate and manifest["total"] == total,
         "Predicate/domain mismatch")
    need(manifest["parameter"] == (PARAMETER if conditional else None),
         "Proof-parameter mismatch")
    namespace = identifier(manifest["namespace"])
    need(namespace.startswith("NeutralNineCap.RangeAssemblies."), "Wrong output namespace")
    observed = {str(manifest_path):(digest(raw),len(raw))}
    accepted = manifest["accepted"]
    helper_raw = pinned(repo, accepted["helper"], observed)
    intake_sha = digest(helper_raw)
    need(intake_sha in (INTAKE_SHA, NATIVE_INTAKE_SHA, FANIN_INTAKE_SHA), "Unreviewed intake helper")
    helper_path = path_at(repo, accepted["helper"]["path"])
    spec = importlib.util.spec_from_file_location("accepted_range_input_intake", helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    directory = root
    for part in relative(accepted["directory"]).parts:
        directory = directory / part
        need(directory.is_dir() and not directory.is_symlink(), "Missing or linked accepted intake")
    plan_path = directory / "source_pins.json"
    plan_raw = plan_path.read_bytes()
    need(digest(plan_raw) == accepted["source_plan_sha256"], "Intake plan mismatch")
    input_plan = parse(plan_raw)
    need(input_plan["intake_sha256"] == intake_sha
         and input_plan["intake_path"] == accepted["helper"]["path"],
         "Wrong original intake helper")
    need(input_plan["utility_sha256"] == UTILITY_SHA, "Unreviewed utility")
    util = helper.utility(repo,input_plan)
    imported = helper.recovered(directory,input_plan,util)
    modules, payload = imported["modules"], Path(imported["payload"])
    need("P196." + namespace not in modules, "Output module is already accepted")
    need(digest(Path(imported["receipt_path"]).read_bytes()) == accepted["receipt_sha256"]
         and digest((directory/"modules.json").read_bytes()) == accepted["modules_sha256"],
         "Accepted intake receipt/map mismatch")
    need(len(modules) == nat(accepted["pairs"]), "Accepted pair count mismatch")
    for p in (plan_path, Path(imported["receipt_path"]), directory/"modules.json"):
        body = p.read_bytes(); observed[str(p)] = (digest(body),len(body))
    packed = pair_binding(PACKED,modules)
    need(packed["source_sha256"] == PACKED_SOURCE_SHA
         and packed["object_sha256"] == PACKED_OBJECT_SHA, "PackedRankData changed")
    current = pair_binding(production,modules)
    need(current["source_sha256"] == manifest["predicate_source_sha256"]
         and current["object_sha256"] == manifest["predicate_object_sha256"],
         "Production predicate pair mismatch")
    if conditional:
        need(current["source_sha256"] == SPLIT_SOURCE_SHA256[production],
             "Depth split source differs from the reviewed profile")
    leaves = manifest["leaves"]
    need(isinstance(leaves,list) and 1 <= len(leaves) <= total, "Invalid leaf count")
    cursor, seen, required = 0,set(),dependency_closure(production,modules)|{PACKED}
    for leaf in leaves:
        start,count = nat(leaf["start"]),nat(leaf["count"])
        need(count > 0 and start == cursor and start+count <= total,
             "Gap, overlap, reordered interval, or out-of-domain interval")
        need(leaf["predicate"] == predicate and leaf["parameter"] == manifest["parameter"],
             "Mixed predicates or proof parameters")
        need(leaf["endpoint"] not in seen, "Reused endpoint in a distinct interval")
        seen.add(leaf["endpoint"])
        accepted_receipt(root,leaf,modules,observed,intake_sha)
        required |= dependency_closure(leaf["module"],modules)
        cursor += count
    need(cursor == total, "Incomplete domain coverage")
    for name in sorted(required):
        bind_pair(payload,name,modules,observed)
    program = render_grouped(manifest,profile)
    for unit in program["units"]:
        need(unit["module"] not in modules, "Generated module is already accepted")
    for name,(expected,size) in observed.items():
        body = Path(name).read_bytes()
        need(len(body) == size and digest(body) == expected, "Input changed during assembly")
    out = Path(args.out).absolute()
    need(not os.path.lexists(out), "Refuse to overwrite an existing attempt")
    out.mkdir(parents=True)
    outputs = {}
    for unit in program["units"]:
        target = out / unit["source"]["path"]
        target.parent.mkdir(parents=True,exist_ok=True)
        with target.open("xb") as stream:
            stream.write(unit["content"])
        outputs[unit["module"]] = target
    final = program["final"]
    report = {
        "schema":"e8-validrange-grouped-assembly-source-v1",
        "status":"SOURCE_READY_NOT_COMPILED",
        "generator_sha256":digest(Path(__file__).read_bytes()),
        "input_manifest_sha256":digest(raw),
        "accepted_intake_helper_sha256":intake_sha,
        "profile":manifest["profile"],"predicate":predicate,"parameter":manifest["parameter"],
        "total":total,"leaf_count":len(leaves),"join_count":len(program["joins"]),
        "join_tree":program["joins"],"assembly_depth_bound":final["join_depth"],
        "source":final["source"],
        "endpoints":[namespace+".full_range",namespace+".full_fin"],
        "max_certificate_imports_per_module":16,
        "support_imports":[PACKED,production],
        "max_total_imports_per_module":max(len(u["imports"]) for u in program["units"]),
        "max_local_join_depth":max(u["local_join_depth"] for u in program["units"]),
        "target_order":program["generation_order"],
        "generated_modules":{
            u["module"]:{k:v for k,v in u.items() if k != "content"}
            for u in program["units"]},
        "required_pairs":{name:{"source_sha256":modules[name]["source_sha256"],
                                "object_sha256":modules[name]["object_sha256"]}
                          for name in sorted(required)},
        "exact_input_files":{name:{"sha256":pin[0],"bytes":pin[1]}
                             for name,pin in sorted(observed.items())},
        "predicate_evaluations":0,"compiler_invocations":0,"checker_invocations":0,
        "graph_queries":0,
        "scope":"Only imported interval endpoints plus ValidRange.join/fin are emitted. "
                "Accepted leaves are reused. Generated summary modules are NOT accepted here: "
                "each requires strict build, same-object replay and endpoint audit before "
                "a later generated module imports it. Follow target_order with the normal "
                "gate. Every generated source, including the unchanged public full_range "
                "and full_fin statements, remains SOURCE_READY_NOT_COMPILED. "
                "No finite predicate is evaluated or re-evaluated by this generator."
    }
    receipt = (json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    with (out/"assembly_manifest.json").open("xb") as stream:
        stream.write(receipt)
    for unit in program["units"]:
        need(outputs[unit["module"]].read_bytes() == unit["content"],
             "Output readback mismatch")
    print(json.dumps({"status":report["status"],
                      "source_sha256":final["source"]["sha256"],
                      "manifest_sha256":digest(receipt),"leaves":len(leaves),
                      "generated_modules":len(program["units"]),
                      "max_certificate_imports":16}))

if __name__ == "__main__":
    main()

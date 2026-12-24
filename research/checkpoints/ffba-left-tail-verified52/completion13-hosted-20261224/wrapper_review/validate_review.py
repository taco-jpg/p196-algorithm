#!/usr/bin/env python3
"""Independent local source/control validation; no accepted intake or proof execution."""
import ast, copy, hashlib, importlib.util, json, os, pathlib, re, subprocess, sys, textwrap
sys.dont_write_bytecode = True
ROOT = pathlib.Path(sys.argv[1]).resolve()
OUT = pathlib.Path(sys.argv[2]).resolve()
EXPECTED = json.loads(pathlib.Path(sys.argv[3]).read_bytes())
PREFIX = pathlib.Path("research/checkpoints/ffba-left-tail-verified52")
PACKET = ROOT/PREFIX/"completion13-hosted-20261224"
SOURCE = ROOT/PREFIX/"completion13-source-20261224"
INTAKE = ROOT/PREFIX/"accepted284-intake-controls-20261224"
sha = lambda raw: hashlib.sha256(raw).hexdigest()
calls = {"forbidden_subprocess_or_network": 0, "forbidden_intake_or_proof": 0}
def blocked(*args, **kwargs):
    calls["forbidden_intake_or_proof"] += 1
    raise AssertionError("Independent review forbids intake/proof/process execution")
def audit(event, args):
    if event in {"subprocess.Popen", "os.system", "os.posix_spawn", "os.spawn", "socket.__new__", "socket.connect"}:
        calls["forbidden_subprocess_or_network"] += 1
        raise AssertionError("Forbidden runtime action: "+event)
sys.addaudithook(audit)
for name in ["Popen", "run", "call", "check_call", "check_output"]:
    setattr(subprocess, name, blocked)
os.system = blocked
def frozen(path, expected):
    raw = path.read_bytes()
    assert sha(raw) == expected, str(path)
    return raw
def all_inputs():
    for row in EXPECTED["files"]:
        raw = frozen(ROOT/row["path"], row["sha256"])
        assert len(raw) == row["utf8_bytes"], row["path"]
        blob = hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        assert blob == row["git_blob_sha"], row["path"]
def functions(raw):
    tree = ast.parse(raw)
    return {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
def main():
    assert len(EXPECTED["files"]) == len({r["path"] for r in EXPECTED["files"]}) == 149
    all_inputs()
    control = json.loads((PACKET/"control_manifest.json").read_bytes())
    assert len(control["files"]) == 146
    parsed = []
    for row in control["files"]:
        raw = frozen(ROOT/row["path"], row["sha256"])
        assert len(raw) == row["bytes"]
        if row["path"].endswith(".py"):
            ast.parse(raw); parsed.append(row["path"])
    baseline = frozen(PACKET/"baseline_completion10_runner.py", "083da66e278e808c3bc3f73755a490408441f330a51f18ed33eeef2f2bccdad7")
    raw = frozen(PACKET/"completion13_runner.py", "f664c639f425d97457f018170acaa4de89ee6f1e1152b20b872f8079170e2b45")
    old, new = functions(baseline), functions(raw)
    assert set(old) == set(new)
    identical = []
    for name in ("gate_targets", "read_plan", "main"):
        assert ast.dump(old[name], include_attributes=False) == ast.dump(new[name], include_attributes=False), name
        assert ast.get_source_segment(baseline.decode(), old[name]) == ast.get_source_segment(raw.decode(), new[name]), name
        identical.append(name)
    spec = importlib.util.spec_from_file_location("independent_completion13", PACKET/"completion13_runner.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.prepare = module.read_plan = module.gate_targets = blocked
    module.intake_adapter.prepare = module.intake_adapter.read_intake = blocked
    source_review, intake_review = module.reviews()
    target = json.loads((SOURCE/"manifest.json").read_bytes())
    registry = json.loads((SOURCE/"registry.json").read_bytes())
    core = json.loads((INTAKE/"accepted284_core.json").read_bytes())
    accepted = core["pairs"]
    rows = module.target_rows(target, registry, accepted)
    assert len(rows) == 13 and sum(len(r["endpoints"]) for r in rows) == 24
    assert len(accepted) == 284
    assert {r["module"] for r in rows}.isdisjoint({r["module"] for r in accepted})
    assert target["targets"] == module.REVIEWED_TARGET_ROWS
    projection = [{**{k:r[k] for k in ("module","source_sha256","source_utf8_bytes","imports","endpoints")},
                   "scope":r["provenance"]["scope"]} for r in rows]
    assert source_review["source_bindings"] == projection
    assert module.PRIOR_GATE_SHA == "59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d"
    assert module.intake_adapter.PARSER_RELATIVE == "prior278/prior270/prior255/lean_source.py"
    assert module.intake_adapter.ARTIFACT_ID == 17798558060
    assert module.intake_adapter.ARTIFACT_BYTES == 129939336
    assert module.intake_adapter.ARTIFACT_SHA == "5e7e308ca0a613b94d9f22b6da7f5ad5b96ce3fab304d276aa014733d7b5303f"
    assert module.LIMITS == {"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200}
    parser = module.load_python(INTAKE/module.intake_adapter.PARSER_RELATIVE,module.PARSER_SHA,"independent_source_parser")
    for row in rows:
        body = frozen(SOURCE/row["source_path"],row["source_sha256"])
        assert len(body) == row["source_utf8_bytes"]
        module.validate_imports(parser,body,row["imports"],new=True)
    plan = module.plan_binding(pathlib.Path("/tmp/independent-static-only-no-created-work"))
    assert plan["core284_sha256"] == "127a57a447e38dfe51aaec10e84a95d04e87ee7f5a56971742b3e72701187417"
    assert plan["completion10_original_bindings_sha256"] == "603e472caee61f82d27a570aa93901473cf31f9db664b0ef629e54262b5816e7"
    assert plan["accepted_to_restore"] == [] and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
    rejected = []
    def rejects(label, manifest=None, reg=None, pairs=None):
        try:
            module.target_rows(manifest if manifest is not None else target,
                               reg if reg is not None else registry,
                               pairs if pairs is not None else accepted)
        except (Exception, SystemExit):
            rejected.append(label)
            return
        raise AssertionError("Altered fixture accepted: "+label)
    bad = copy.deepcopy(target); bad["targets"][0]["provenance"]["scope"] = "altered"
    rejects("altered_provenance",manifest=bad)
    bad = copy.deepcopy(target); bad["targets"][0]["source_sha256"] = "0"*64
    rejects("altered_source_pin",manifest=bad)
    bad = copy.deepcopy(target); bad["targets"][0]["source_path"] += ".other"
    rejects("altered_source_path",manifest=bad)
    bad = copy.deepcopy(target); bad["accepted_direct_dependencies"][0]["object_sha256"] = "0"*64
    rejects("altered_direct_object",manifest=bad)
    bad = copy.deepcopy(registry); bad["Completion13"]["endpoints"] = bad["Completion13"]["endpoints"][:-1]
    rejects("missing_endpoint",reg=bad)
    rejects("missing_accepted_pair",pairs=accepted[:-1])
    binding = json.loads((PACKET/"source_tree_binding.json").read_bytes())
    assert binding["status"] == "ALL72_EXACT_REMOTE_READBACKS_PASS"
    assert len(binding["actual_tree_file_readbacks"]) == 72
    for row in binding["actual_tree_file_readbacks"]:
        raw = frozen(ROOT/row["path"],row["source_sha256"])
        assert len(raw) == row["utf8_bytes"] and row["exact"] is True
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha"]
    workflow = (ROOT/".github/workflows/ffba-completion13.yml").read_text()
    blocks = []
    for match in re.finditer(r"(?m)^([ ]+)python3 - <<'PY'\n",workflow):
        end = workflow.find("\n"+match.group(1)+"PY",match.end())
        assert end >= 0
        body = textwrap.dedent(workflow[match.end():end])
        ast.parse(body); blocks.append(body)
    assert len(blocks) == 5
    assert workflow.index("Validate the exact source and controller interfaces before intake") < workflow.index("Download the original partially successful completion10 artifact")
    assert "continue-on-error" not in workflow and workflow.count("        if: always()\n") == 2
    assert 'set -euo pipefail\n          python3 "$P196_PACKET/validate_static.py"' in workflow
    assert "static_review_validation.json" in blocks[-1] and "static_review_validation.log" in blocks[-1]
    assert "BEGIN_FULL_RECEIPT " in blocks[-1] and "END_FULL_RECEIPT " in blocks[-1]
    yaml_parsed = False
    try:
        import yaml
    except ImportError:
        pass
    else:
        wf = yaml.safe_load(workflow)
        assert wf["on"] == {"push":{"branches":["research/ffba-completion13-20261224"]}}
        assert wf["permissions"] == {"contents":"read","actions":"read"}
        assert wf["concurrency"] == {"group":"ffba-completion13","cancel-in-progress":False}
        job = wf["jobs"]["reuse-and-check"]
        assert job["timeout-minutes"] == 360 and job["env"]["LEAN_NUM_THREADS"] == "1"
        steps = job["steps"]
        assert steps[0]["with"]["persist-credentials"] is False
        assert steps[2]["timeout-minutes"] == 5
        assert steps[7]["timeout-minutes"] == 330
        assert steps[-2]["if"] == steps[-1]["if"] == "always()"
        assert steps[-1]["uses"] == "actions/upload-artifact@v4"
        assert steps[-1]["with"]["if-no-files-found"] == "error" and steps[-1]["with"]["retention-days"] == 90
        yaml_parsed = True
    all_inputs()
    assert not any(calls.values())
    return {"schema":"p196-completion13-independent-local-static-validation/v1",
            "status":"PASS_LOCAL_PYTHON_AST_DATA_API_AND_INPUT_BINDINGS_ONLY",
            "execution_kind":"INDEPENDENT_LOCAL_NATIVE_STATIC_REVIEW",
            "candidate_commit":EXPECTED["candidate_commit"],"all_actual_tree_files":149,"required_inputs":146,
            "source_files":72,"intake_files":67,"accepted_pairs":284,"new_modules":13,"endpoints":24,
            "python_files_parsed":len(parsed),"parsed_python_paths":parsed,
            "unchanged_function_text_and_ast":identical,
            "gate_targets_ast_sha256":sha(ast.dump(new["gate_targets"],include_attributes=False).encode()),
            "read_plan_ast_sha256":sha(ast.dump(new["read_plan"],include_attributes=False).encode()),
            "general_yaml_parser_executed":yaml_parsed,"embedded_python_blocks_parsed":5,
            "source_imports_checked_with_approved_parser":13,"negative_fixtures_rejected":rejected,
            "full_target_rows_and_aggregate_projection_match":True,"input_hashes_unchanged_after_validation":True,
            "calls":calls,"only_reviews_target_rows_plan_binding_import_checks_called":True,
            "original_hosted_validator_executed":False,"actual_hosted_validation_executed":False,
            "client_earlier_native_unavailable_record_left_unchanged":True,
            "compiler_calls":0,"checker_calls":0,"artifact_downloads":0,"prepare_calls":0,
            "read_intake_calls":0,"numeric_queries":0,"source_edits":0,"ref_updates":0,
            "independent_validator_sha256":sha(pathlib.Path(__file__).read_bytes()),"p196_decided":False}
try:
    report = main()
except BaseException as exc:
    report = {"schema":"p196-completion13-independent-local-static-validation/v1",
              "status":"FAILED_NOT_ACCEPTED","execution_kind":"INDEPENDENT_LOCAL_NATIVE_STATIC_REVIEW",
              "error_class":type(exc).__name__,"error":str(exc),"calls":calls}
    OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(json.dumps(report),flush=True)
    raise
OUT.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print(json.dumps(report),flush=True)

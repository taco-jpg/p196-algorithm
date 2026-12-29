#!/usr/bin/env python3
"""Publish one original-object display receipt; never dispatch a proof gate."""
from pathlib import Path
import ast,hashlib,json,os

def preserve_display():
    root=Path(os.environ["P196_ROOT"])
    assert root==Path("/tmp/p196-root190-assemblydisplay")
    plan_raw=(root/"controls/plan.json").read_bytes()
    assert hashlib.sha256(plan_raw).hexdigest()==os.environ["P196_PLAN_SHA256"]=="c162da5fce7fe447c6863dbab08d67318f6dad3f65a1124210b5d958c8e3c737"
    plan=json.loads(plan_raw)
    assert plan["execution_mode"]=="ORIGINAL_ASSEMBLY_SAME_OBJECT_IMPORT_ONLY"
    assert list(plan["groups"])==["assemblydisplay"] and len(plan["groups"]["assemblydisplay"])==1
    assert os.environ["GITHUB_REPOSITORY"]==plan["repository"]=="taco-jpg/p196-algorithm"
    assert os.environ["GITHUB_REF"]=="refs/heads/"+plan["branch"]
    assert os.environ["GITHUB_RUN_ATTEMPT"]=="1" and os.environ["GITHUB_RUN_ID"].isdigit()
    spec=plan["display_audit"]
    controller_raw=(root/"controls/controller.py").read_bytes()
    assert len(controller_raw)==30173
    assert hashlib.sha256(controller_raw).hexdigest()==plan["controller"]["sha256"]=="dac835eea0671e3175847eb2be9495b6f44b27861373911794cdad6c3554e9d9"
    controller=controller_raw.decode("utf-8")
    marker="parser=argparse.ArgumentParser()"
    assert controller.count(marker)==1
    prefix=controller.split(marker)[0]
    namespace={"__name__":"p196_import_display_publication","__file__":str(root/"controls/controller.py")}
    exec(compile(prefix,"exact-controller08-publication-helpers","exec"),namespace)
    namespace.update(ROOT=root,PLAN_RAW=plan_raw,PLAN=plan,GROUP="assemblydisplay")
    parsed=ast.parse(controller)
    selected=("publish","common_paths","all_diagnostics","publish_or_retain")
    for name in selected:
        found=[n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name==name]
        assert len(found)==1
        exec(compile(ast.Module(body=found,type_ignores=[]),"exact-controller08-"+name,"exec"),namespace)
    assert not any(name in namespace for name in ("prepare","run","cleanup_module"))
    result_path=root/"evidence/AssemblyProofDisplay/importonly01/RESULT.json"
    result=None
    if result_path.exists():
        result=json.loads(result_path.read_text())
        assert result["schema"]=="p196.original-assembly.proof-display-import.v1"
        assert result["module"]==spec["module"] and result["endpoint"]==spec["endpoint"]
        assert result["original_source"]==spec["original_source"] and result["original_object"]==spec["original_object"]
        assert result["plan_sha256"]==os.environ["P196_PLAN_SHA256"]
        assert result["audit_source"]==spec["source_pin"]
        assert result["accepted_provider_recompilations"]==result["Assembly_recompilations"]==result["official_kernel_replays"]==0
        assert result["new_mathematical_endpoints"]==result["new_finite_index_credit"]==0
        assert result["status"] in ("STARTED_DISPLAY_ONLY","PASS_SAME_ORIGINAL_OBJECT_EXPANDED_IMPORTED_TYPE","DISPLAY_AUDIT_FAILED_NO_MATHEMATICAL_RECLASSIFICATION")
        if result["status"]=="PASS_SAME_ORIGINAL_OBJECT_EXPANDED_IMPORTED_TYPE":
            assert len(result["stages"])==1 and result["stages"][0]["stage"]=="expanded-imported-type"
            assert result["stages"][0]["status"]=="PASS" and result["stages"][0]["exit_code"]==0
            assert result["checks"] and all(v is True for v in result["checks"].values())
            assert " ".join(result["complete_imported_type"].split())==" ".join(spec["expected_expanded_type"].split())
    outcomes={}
    for name in ("CONTROL","PREPARE","DISPLAY"):
        value=os.environ.get("P196_"+name+"_OUTCOME","")
        assert value in ("success","failure","cancelled","skipped")
        outcomes[name.lower()]=value
    status=result["status"] if result is not None else "NO_IMPORT_DISPLAY_RESULT_NO_MATHEMATICAL_RECLASSIFICATION"
    terminal={
        "schema":"p196.original-assembly.import-display-terminal.v1",
        "status":status,"group":"assemblydisplay","action_outcomes":outcomes,
        "original_source":spec["original_source"],"original_object":spec["original_object"],
        "prior_native_outcome":"ORIGINAL_STRICT_SAME_OBJECT_REPLAY_AXIOMS_VERIFIED",
        "original_native_audit":spec["original_native_audit"],
        "display_result_relative":None if result is None else result_path.relative_to(root).as_posix(),
        "new_mathematical_endpoints":0,"new_finite_index_credit":0,
        "accepted_provider_recompilations":0,"Assembly_recompilations":0,"official_kernel_replays":0,
        "P196":"UNRESOLVED"
    }
    namespace["save"](root/"DISPLAY_TERMINAL.json",terminal)
    rows=[]
    if result is not None:
        rows=[{"module":spec["module"],"source_pin":spec["original_source"],"endpoints":[],
               "display_endpoint":spec["endpoint"],"status":status,"new_mathematical_endpoints":0,
               "original_object":spec["original_object"]}]
    summary={"group":"assemblydisplay","complete":True,"results":rows,"display_status":status,
             "interpretation":"Display-only verification of one existing object; zero new theorem or finite-range credit.",
             "old_compile":0,"old_replay":0,"new_mathematical_endpoints":0,"new_finite_index_credit":0}
    namespace["save"](root/"SUMMARY.json",summary)
    paths=namespace["all_diagnostics"]()
    paths.extend(root/name for name in ("DISPLAY_TERMINAL.json","RESTORE_PLAN.json","BOOTSTRAP_START.json","BOOTSTRAP_FAILURE.json","controls/assembly_display.py"))
    paths=[p for p in paths if p.is_file()]
    assert all(p.suffix not in (".olean",".ilean") for p in paths)
    if not namespace["publish_or_retain"]("display-terminal",paths,summary,set()):
        raise SystemExit(1)

if __name__=="__main__":
    preserve_display()

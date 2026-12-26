#!/usr/bin/env python3
"""Execute six-controller data checks and guarded negative fixtures; never native."""
import argparse,ast,copy,json,platform,sys
from pathlib import Path
from retry_common import dump,load_module,pin,require,shape,spans,tree
FOUNDATION="P196.Foundations.LychrelDigitSums"
def main():
    p=argparse.ArgumentParser();p.add_argument("--build",type=Path,required=True);p.add_argument("--output",type=Path,required=True)
    a=p.parse_args();root=a.build.absolute();out=a.output.absolute();require(not out.exists(),"Fresh test output");out.mkdir(parents=True)
    raw=(root/"READY_PROPOSAL.json").read_bytes();proposal=json.loads(raw)
    files={n:v["content"].encode() for n,v in proposal["files"].items()}
    positives=[];negative=[]
    def check(ok,name):
        require(ok,name);positives.append({"name":name,"passed":True})
    for n,body in files.items():
        check(pin(body)==shape(proposal["files"][n]),"Whole current payload pin: "+n)
        check((root/"payload"/n).read_bytes()==body,"Actual local whole readback: "+n)
    check(tree(proposal["files"])["sha"]==proposal["payload_tree"],"Whole exact payload Git tree")
    manifest=json.loads(files["payload_manifest.json"])
    check(set(files)==set(manifest["files"])|{"payload_manifest.json"},"Strict payload membership")
    for n,desc in manifest["files"].items():check({k:pin(files[n])[k] for k in ("bytes","sha256")}==desc,"Manifest body: "+n)
    spec=json.loads(files["input.json"]);old=json.loads(files["ACCEPTED_IMPORTS.json"]);source_spec=json.loads(files["SOURCE_AUTHORITIES.json"])
    engine=load_module("successor_gate.py",files["successor_gate.py"]);policy=load_module("lean_source.py",files["lean_source.py"])
    source=load_module("source_authority_binding.py",files["source_authority_binding.py"])
    accepted=load_module("accepted_six_contexts.py",files["accepted_six_contexts.py"])
    prior=load_module("accepted_generic_contexts.py",files["accepted_generic_contexts.py"])
    base=load_module("accepted_context_binding.py",files["accepted_context_binding.py"])
    e17=load_module("e17_context_binding.py",files["e17_context_binding.py"])
    first=load_module("first_exit_context_binding.py",files["first_exit_context_binding.py"])
    driver=load_module("paired_terminal_gate.py",files["paired_terminal_gate.py"])
    model_module=load_module("preparation_model.py",(root/"preparation_model.py").read_bytes())
    old_sources=json.loads((root/"OLD_SOURCE_TEXTS.json").read_bytes())
    model=model_module.make_model(files,old_sources)
    check(model["control_pin"]==proposal["prepared_control"],"Actual current source/data validators reproduce exact control")
    check(model["control_raw"].encode()==files["PREPARED_CONTROL.json"],"Whole prepared-control bytes reproduce")
    check(len(driver.MODULES)==6 and driver.COUNTS==[2,3,2,3,2,3],"Exact six/full15 order")
    check(len(driver.OLD_MODULES)==5 and first.FIRST in driver.OLD_MODULES and prior.E17 not in driver.OLD_MODULES,"Exact semantic old5 and E17 exclusion")
    check(len(model["import_closure"])==11,"Exact literal project closure")
    for name in driver.OLD_MODULES:
        check(pin(old_sources[name].encode())==shape(old["materials"][name]["material"][".lean"]),"Actual accepted source bytes: "+name)
    check(sum(n.endswith(".olean") for n in model["prepared_files"])==5,"Five old objects only in descriptor inventory")
    check(sum(n.endswith(".trace") for n in model["prepared_files"])==1,"Only accepted Foundation trace selected")
    check(all(not n.endswith((".olean",".trace")) for n in model["prepared_text"]),"No binary or trace bodies synthesized")
    check(model["execution"]=={"native":0,"old_binary_reads":0,"provider_original":0,"refs":0},"Explicit data-only model scope")
    check(engine.NATIVE_PROCESSES==0,"No native process in real data validation")
    delta=json.loads(files["CONTROLLER_DELTA.json"])
    for name,recipe in delta["recipes"].items():
        before=files["history/generic3-r1/"+name].decode();after=files[name].decode();current=before
        check(pin(before.encode())==recipe["original"],"Inverse original pin: "+name)
        for e in reversed(recipe["edits"]):
            i=e["original_offset"];check(current[i:i+len(e["before"])]==e["before"],"Forward exact span: "+name)
            current=current[:i]+e["after"]+current[i+len(e["before"]):]
        check(current==after,"Whole forward derivation: "+name)
        for e in reversed(recipe["edits"]):
            i=e["current_offset"];check(current[i:i+len(e["after"])]==e["after"],"Inverse exact span: "+name)
            current=current[:i]+e["before"]+current[i+len(e["after"]):]
        check(current==before,"Whole inverse derivation: "+name)
    for item in delta["unchanged_function_spans"]:
        check(pin(spans(files[item["file"]])[item["function"]])==item["pin"],"Unchanged executable span: "+item["file"]+"/"+item["function"])
    check(delta["native_block"]["bytes"]==686 and delta["run_stage"]["bytes"]==2118,"Exact retained native/runtime blocks")
    check(delta["fixed_native_limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"lean_jobs":1},"All native caps unchanged")
    for name in ("accepted_six_contexts.py","first_exit_context_binding.py"):
        parsed=ast.parse(files[name].decode())
        imports=[alias.name for n in parsed.body if isinstance(n,ast.Import) for alias in n.names]
        check(imports==["hashlib","json"],"New adapter is data-only standard-library code: "+name)
        check(not any(isinstance(n,ast.ImportFrom) for n in ast.walk(parsed)),"No hidden module import: "+name)
    exporter=load_module("export_console_evidence.py",files["export_console_evidence.py"])
    check(len(exporter.ALLOWLIST)==108 and len({p for p,_ in exporter.ALLOWLIST})==108,"Complete distinct six-target original evidence allowlist")
    check(not any("PairedFirstExit.olean" in p for p,_ in exporter.ALLOWLIST),"Accepted FirstExit object not exported again")
    check(sum(p.endswith(".olean") for p,_ in exporter.ALLOWLIST)==6,"Only six new objects in exporter")
    check(exporter.MAX_TOTAL_RAW_BYTES==24*1024*1024 and exporter.MAX_CONSOLE_BYTES==36*1024*1024,"Exporter output caps retained")
    workflow=proposal["workflow"]["content"]
    check(workflow==files["workflow.template.yml"].decode().replace("__PAYLOAD_MANIFEST_SHA256__",proposal["manifest"]["sha256"]).replace("__PREPARED_CONTROL_SHA256__",proposal["prepared_control"]["sha256"]),"Exact rendered installed-workflow body")
    check("timeout-minutes: 360" in workflow and "shell: bash" in workflow and "cancel-in-progress: false" in workflow,"Bounded isolated hosted job")
    check("17786433755/zip" in workflow and "contents: read" in workflow and "actions: read" in workflow,"Exact runtime artifact and read-only workflow permissions")
    for row in spec["modules"]:
        check(driver.expected_audit(row).encode()==files[row["audit_path"]],"Full intended audit rendering: "+row["module"])
    def reject(name,callback):
        try:callback()
        except Exception as e:
            negative.append({"name":name,"rejected":True,"exception_type":type(e).__name__,"message":str(e)});return
        raise AssertionError("Negative case accepted: "+name)
    def source_test(mutator):
        ss=copy.deepcopy(source_spec);ff=dict(files);rows=copy.deepcopy(spec["modules"]);orig=copy.deepcopy(spec["source_origins"])
        mutator(ss,ff,rows,orig)
        return source.validate_sources(ss,ff,rows,orig,engine,policy)
    reject("Changed source byte",lambda:source_test(lambda ss,ff,rows,orig:ff.__setitem__(ss["modules"][0]["source_file"],ff[ss["modules"][0]["source_file"]]+b"\n")))
    reject("Changed full audit byte",lambda:source_test(lambda ss,ff,rows,orig:ff.__setitem__(ss["modules"][1]["audit_file"],ff[ss["modules"][1]["audit_file"]]+b"\n")))
    reject("Dropped full endpoint",lambda:source_test(lambda ss,ff,rows,orig:rows[0]["endpoints"].pop()))
    reject("Reordered current targets",lambda:source_test(lambda ss,ff,rows,orig:rows.reverse()))
    reject("Changed source authority",lambda:source_test(lambda ss,ff,rows,orig:orig[rows[0]["module"]].__setitem__("review_blob","0"*40)))
    reject("Missing independent report",lambda:source_test(lambda ss,ff,rows,orig:ff.pop(ss["modules"][2]["reviews"][0]["file"])))
    reject("Changed original ENDPOINTS",lambda:source_test(lambda ss,ff,rows,orig:ff.__setitem__(ss["modules"][3]["metadata_file"],b"{}\n")))
    reject("Lost complete type example",lambda:source_test(lambda ss,ff,rows,orig:rows[5]["type_examples"].pop()))
    reject("Unexpected source-origin commit",lambda:source_test(lambda ss,ff,rows,orig:rows[0].__setitem__("original_source_commit","0"*40)))
    def context_test(mutator):
        ospec=copy.deepcopy(old);evidence={p:files[p] for p in accepted.required_files(old)}
        mutator(ospec,evidence)
        return accepted.validate_contexts(ospec,evidence,engine,base,e17,prior,first)
    reject("Reintroduce E17 semantic import",lambda:context_test(lambda o,e:o["semantic_order"].__setitem__(-1,prior.E17)))
    reject("Unadmitted FirstExit source pin",lambda:context_test(lambda o,e:o["dependencies"][first.FIRST].__setitem__("source_sha256","0"*64)))
    reject("Wrong FirstExit original batch index",lambda:context_test(lambda o,e:o["dependencies"][first.FIRST].__setitem__("original_batch_index",1)))
    reject("Old native execution requested",lambda:context_test(lambda o,e:o["scope"].__setitem__("current_native_processes",1)))
    reject("Missing original Root context",lambda:context_test(lambda o,e:e.pop("FIRST_EXIT_ORIGINAL_CONTEXT.json")))
    reject("Truncated original accepted context",lambda:context_test(lambda o,e:e.__setitem__("FIRST_EXIT_ORIGINAL_CONTEXT.json",e["FIRST_EXIT_ORIGINAL_CONTEXT.json"][:-1])))
    reject("Changed existing accepted supplier",lambda:context_test(lambda o,e:o["materials"][accepted.FOUR]["material"][".olean"].__setitem__("sha256","0"*64)))
    reject("Missing original five-import provenance",lambda:context_test(lambda o,e:e.pop("PRIOR_ACCEPTED_IMPORTS.json")))
    production_pin=accepted.pin
    fixtures={n:{s:{"descriptor_only_fixture":shape(d)} for s,d in old["materials"][n]["material"].items()} for n in old["semantic_order"]}
    reject("Production copy rejects descriptor-only binary fixtures",lambda:accepted.make_copy_receipt(old,model["accepted_context_validation"],fixtures))
    check(accepted.pin is production_pin,"Production actual-byte copy validator unchanged after fixtures")
    reject("Admitted source changed",lambda:model_module.make_model(files,dict(old_sources,**{first.FIRST:old_sources[first.FIRST]+"\n"})))
    reject("Source policy rejects sorry",lambda:engine.validate_source(b"import P196.Foundations.LychrelDigitSums\n theorem bad : True := by sorry\n",policy,[FOUNDATION]))
    reject("Source policy rejects axiom",lambda:engine.validate_source(b"import P196.Foundations.LychrelDigitSums\n axiom bad : True\n",policy,[FOUNDATION]))
    check(engine.NATIVE_PROCESSES==0,"All rejected data fixtures executed zero native")
    result={"schema":"p196-six-boundary-author-data-validation-v1","status":"PASS_REAL_PYTHON_DATA_CHECKS_AND_REJECTIONS",
      "check_count":len(positives),"checks":positives,"rejection_count":len(negative),"rejection_cases":negative,
      "proposal":pin(raw),"payload_tree":proposal["payload_tree"],"control":model["control_pin"],
      "python_version":platform.python_version(),"native_processes":0,"old_binary_reads":0,
      "provider_original_requests":0,"ref_actions":0,
      "qualification":"Actual source/context validators and exact serialization executed. Descriptor-only old binary/trace fixtures are not a positive actual-copy claim; the unmodified production byte guard rejects those fixtures."}
    (out/"AUTHOR_DATA_VALIDATION.json").write_bytes(dump(result))
    print(json.dumps({k:v for k,v in result.items() if k not in ("checks","rejection_cases")},sort_keys=True))
if __name__=="__main__":main()


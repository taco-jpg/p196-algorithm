#!/usr/bin/env python3
"""Construct an inactive local suffix13 gate; no native, provider, or ref calls."""
from __future__ import annotations
import argparse, ast, copy, hashlib, importlib.util, json, os, re, shutil, sys
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
MODULE = "P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour"
SCOPE = dict(new_modules=13, full_endpoints=14, new_native_stages=39,
             old_modules=64, old_selected_files=133, old_native_stages=0, project_closure=77)
CHECKS = []
def check(value, name):
    if not value: raise AssertionError(name)
    CHECKS.append({"name": name, "passed": True})
def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def core(row): return {k:row[k] for k in ("bytes","sha256","git_blob")}
def dumps(x): return (json.dumps(x,indent=2,ensure_ascii=False)+"\n").encode()
def load(path): return json.loads(Path(path).read_bytes())
def module_load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
def entry(raw):
    if isinstance(raw,bytes): raw=raw.decode()
    return dict(pin(raw),content=raw)
def ordered(rows): return {k:rows[k] for k in sorted(rows,key=lambda x:tuple(PurePosixPath(x).parts))}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original-root",type=Path,required=True)
    parser.add_argument("--bindings",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    root=args.original_root.absolute(); baseline=root/"packet"; out=args.output.absolute()
    check(not out.exists(),"Fresh author output required")
    pending=load(HERE/"AUTHOR_INPUTS_PENDING.json"); bindings=load(args.bindings)
    check(str(root)==pending["original_root"],"Exact original local custody root")
    omraw=(baseline/"payload_manifest.json").read_bytes(); ocraw=(baseline/"control.json").read_bytes()
    check(pin(omraw)==pending["baseline_payload_manifest"],"Actual original strict manifest exact")
    check(pin(ocraw)==pending["baseline_control"],"Actual original control exact")
    om=json.loads(omraw);oc=json.loads(ocraw)
    check(oc["scope"]==pending["baseline_scope"],"Original15/full17/old62 context")
    texts={};refs={};originals={}
    for name,expected in om["files"].items():
        path=baseline/name
        if path.suffix in {".olean",".trace"}: refs[name]={"pin":core(expected),"local_path":str(path)}
        else:
            raw=path.read_bytes();check(pin(raw)==core(expected),"Baseline text exact: "+name)
            texts[name]=raw.decode();originals[name]=raw.decode()
    base=module_load("suffix13_baseline_binding",baseline/"frozen_input_binding.py")
    check(base.SCOPE==pending["baseline_scope"],"Baseline binding scope exact")
    plan=load(baseline/"provenance/NEW20_FULL22_PLAN.json")
    origin=load(baseline/"provenance/BUNDLE_ORIGIN.json");new_order=plan["new_order"]
    check(new_order[7]==MODULE and len(new_order)==20,"Original target ordering preserved")
    second={}
    for module,desc in pending["first2_completed_original_descriptors"].items():
        second[module]={k:v for k,v in desc.items() if not k.startswith("local_")}
        for field,suffix in [("source",".lean"),("object",".olean")]:
            path=Path(desc["local_"+field+"_path"]);expected=desc[field]
            check(base.file_pin(path)==expected,"Actual completed-prefix bytes: "+module+suffix)
            name="work/"+module.replace(".","/")+suffix
            check(name not in texts and name not in refs,"Copied-prefix path distinct: "+name)
            if suffix==".lean": texts[name]=path.read_text()
            else: refs[name]={"pin":expected,"local_path":str(path)}
    check(list(second)==new_order[5:7],"Exactly original first2 descriptors")
    def record(key):
        desc=bindings[key];raw=Path(desc["local_path"]).read_bytes()
        check(pin(raw)==core(desc),"External binding exact: "+key)
        return entry(raw)
    admission=record("root_prefix2_admission");peer=record("prefix2_review")
    rp=record("r4_packet");rr=record("r4_review");rd=json.loads(rp["content"])
    check(rp["git_blob"]=="bb51b0dff472e7d3a11ba922a3c83312cca0221a","Exact observed R4 packet")
    new_source=rd["files"]["ElevenSixFourteenAfterFirstFour.r4.lean.txt"]["content"]
    check(pin(new_source)==rd["source"],"R4 body exact current source pin")
    check(re.fullmatch(r"[0-9a-f]{40}",bindings["r4_source_owner"]["ref"]) is not None,"Current R4 owner commit required")
    check(bindings["r4_source_owner"]=={'ref':'4094f6c2623dc1d5c943d5ca208f7392b38e0473','path':'research/Direct196Nongrowth/ElevenSixFourteenAfterFirstFour/observed_r4/ElevenSixFourteenAfterFirstFour.r4.lean.txt'},"Actual published current R4 owner path")
    for key in ("prefix2_admission_fields","prefix2_review_fields","r4_review_fields"):
        check(isinstance(bindings[key],list) and len(bindings[key])>=4,"Substantive record predicates: "+key)
    wanted=["run/control.json","run/result.json","run/progress.json",
            "packet/evidence/OLD62_COPY_RECEIPT.json","packet/evidence/FROZEN_INPUT_VALIDATION.json"]
    for index,module in enumerate(new_order[5:8]):
        directory=root/"run/modules"/(f"{index:02d}-"+module.rsplit(".",1)[1])
        wanted.extend(p.relative_to(root).as_posix() for p in sorted(directory.rglob("*"))
                      if p.is_file() and p.suffix not in {".olean",".trace"})
        wanted.append("run/work/"+module.replace(".","/")+".lean")
    originals2={name:entry((root/name).read_bytes()) for name in dict.fromkeys(wanted)}
    prefix={"schema":"p196-accepted-hosted-prefix2-copy-input-v1","status":"ROOT_ADMITTED_HOSTED_PREFIX2",
            "root_admission_required_before_freeze":False,
            "root_admission":{"pin":core(admission),"content":admission["content"]},
            "independent_original_review":{"pin":core(peer),"content":peer["content"]},
            "custody":bindings["prefix2_custody"],"modules":second,"completed_order":list(second),
            "remaining_order":new_order[7:],"original_full20_order":new_order,"original_suffix15_order":new_order[5:],
            "original_old62_order":oc["old_order"],"original_control":pin(ocraw),"original_scope":oc["scope"],
            "original_identity":{"candidate":"9a5bda4786b43e8c1039bbf00fc08e0b31931afb","run":"52005758547","attempt":1,"aggregate_status":"FAILED"},
            "files":originals2,"old_native_by_this_adapter":0,"new_admission_by_adapter":False}
    prefixraw=dumps(prefix);texts["provenance/ACCEPTED_HOSTED_PREFIX2.json"]=prefixraw.decode()
    repair={"schema":"p196-authenticated-observed-source-repair-r4-v1","status":"INDEPENDENTLY_REVIEWED_SOURCE_REPAIR_NATIVE_PENDING",
            "packet":{"pin":core(rp),"content":rp["content"]},
            "independent_review":{"pin":core(rr),"content":rr["content"]},
            "current_source_origin":bindings["r4_source_owner"],"native_processes":0}
    repairraw=dumps(repair);texts["provenance/SOURCE_REPAIR_R4.json"]=repairraw.decode()
    history_names=["frozen_input_binding.py","prepare_actual_paired.py","actual_paired_gate.py",
                   "archive_inventory.py","save_job_outcomes.py","workflow.template.yml",
                   "provenance/NEW20_FULL22_PLAN.json","provenance/BUNDLE_ORIGIN.json",
                   "targets/ElevenSixFourteenAfterFirstFour/source.lean.txt"]
    history={"history/hosted_suffix15/"+name:pin(originals[name]) for name in history_names}
    for name in history_names: texts["history/hosted_suffix15/"+name]=originals[name]
    texts["history/hosted_suffix15/payload_manifest.json"]=omraw.decode()
    history["history/hosted_suffix15/payload_manifest.json"]=pin(omraw)
    del texts["workflow.template.yml"]
    platform={"schema":"p196-root-owned-local-suffix13-platform-v1","execution_environment":"ROOT_OWNED_LOCAL",
              "scope":SCOPE,"runtime_paths":pending["runtime_paths"],"runtime_pins":pending["runtime_actual_pins"],
              "activation_required":"p196-root-local-suffix13-activation-v1","activation_authority":"Root129",
              "native_by_author":0,"provider_original_acquisitions_by_controller":0,"fake_hosted_identity_forbidden":True}
    texts["LOCAL_PLATFORM.json"]=dumps(platform).decode()
    source_map=copy.deepcopy(base.CURRENT_SOURCE_BINDINGS)
    source_map[MODULE]["prior_r3_current"]=copy.deepcopy(source_map[MODULE]["current"])
    source_map[MODULE]["current"]={**pin(new_source),**bindings["r4_source_owner"]}
    source_map[MODULE]["r4_observed_repair"]={"packet":core(rp),"review":core(rr)}
    old_source=originals["targets/ElevenSixFourteenAfterFirstFour/source.lean.txt"]
    check(old_source.replace("  have hPrev : z-1=j := by dsimp [z]; omega\n",
                             "  have hPrev : z-1=j := by dsimp [z]\n",1)==new_source,"Only exact seven-byte observed source correction")
    texts["targets/ElevenSixFourteenAfterFirstFour/source.lean.txt"]=new_source
    plan["modules"][7]["source"]=source_map[MODULE]["current"]
    plan["modules"][7]["selected_source_authority"]=bindings["r4_source_owner"]
    plan["modules"][7]["native_status"]="R4_SOURCE_REVIEWED_NATIVE_PENDING"
    plan["source_revision"]["source_bindings"]=source_map
    plan["source_revision"]["r4_observed_repair"]={"packet":core(rp),"review":core(rr),
                  "owner":bindings["r4_source_owner"],"original_hosted_suffix15_control":pin(ocraw)}
    planraw=dumps(plan);texts["provenance/NEW20_FULL22_PLAN.json"]=planraw.decode()
    origin["new_plan"]=pin(planraw);origin["source_revision"]["source_bindings"]=source_map
    origin["source_revision"]["r4_observed_repair"]=plan["source_revision"]["r4_observed_repair"]
    origin["files"]["targets/ElevenSixFourteenAfterFirstFour/source.lean.txt"]=pin(new_source)
    origin["current_suffix_scope"]=SCOPE;origin["accepted_hosted_prefix2"]=pin(prefixraw)
    texts["provenance/BUNDLE_ORIGIN.json"]=dumps(origin).decode()
    recipes=[]
    def change(path,before,after,label):
        s=texts[path];check(s.count(before)==1,"Unique inverse span: "+label)
        offset=s.index(before);texts[path]=s[:offset]+after+s[offset+len(before):]
        recipes.append(dict(path=path,label=label,character_offset=offset,before=before,after=after))
    def function(path,name,transform,label):
        s=texts[path];node=next(n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef) and n.name==name)
        old=ast.get_source_segment(s,node);change(path,old,transform(old),label)
    def replace_const(path,name,value):
        s=texts[path];node=next(n for n in ast.parse(s).body if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None)==name)
        change(path,ast.get_source_segment(s,node),name+" = "+repr(value),"Pinned data literal "+name)
    path="frozen_input_binding.py"
    for name,value in [("BRANCH",None),("PLAN_PIN",pin(planraw)),("CURRENT_SOURCE_BINDINGS",source_map),("SCOPE",SCOPE)]:
        replace_const(path,name,value)
    constants={"SECOND_PREFIX_MODULES":second,"SECOND_PREFIX_PIN":pin(prefixraw),
               "ROOT_PREFIX2_ADMISSION_PIN":core(admission),"PREFIX2_REVIEW_PIN":core(peer),
               "PREFIX2_ADMISSION_FIELDS":bindings["prefix2_admission_fields"],"PREFIX2_REVIEW_FIELDS":bindings["prefix2_review_fields"],
               "ORIGINAL_SUFFIX15_CONTROL_PIN":pin(ocraw),"ORIGINAL_SUFFIX15_SCOPE":oc["scope"],
               "SOURCE_REPAIR_BINDING_PIN":pin(repairraw),"SOURCE_REPAIR_PACKET_PIN":core(rp),
               "SOURCE_REPAIR_REVIEW_PIN":core(rr),"SOURCE_REPAIR_REVIEW_FIELDS":bindings["r4_review_fields"],"HISTORY_FILES":history}
    extra="\n".join(name+" = "+repr(value) for name,value in constants.items())+"\nALL_PREFIX_MODULES = {**PREFIX_MODULES, **SECOND_PREFIX_MODULES}\n"
    change(path,"DOCUMENTS = {",extra+"DOCUMENTS = {\n    \"ACCEPTED_HOSTED_PREFIX2.json\": SECOND_PREFIX_PIN,\n    \"SOURCE_REPAIR_R4.json\": SOURCE_REPAIR_BINDING_PIN,","Authenticated new prefix and R4 authority literals")
    frag=(HERE/"prefix_validation.pyfrag").read_text().replace('pin(before.encode()) == binding["prior_r3_current"]','pin(before.encode()) == core_pin(binding["prior_r3_current"])')
    change(path,"def selected_files(old):",frag+"\n\ndef selected_files(old):","Exact original-prefix2 and observed-source validators")
    function(path,"read_context",lambda s:s.replace("    return data","    validate_hosted_prefix2(data)\n    validate_observed_source_repair(data)\n    return data"),"Bind genuine prefix2 and R4 before preparation")
    function(path,"selected_files",lambda s:s.replace("PREFIX_MODULES","ALL_PREFIX_MODULES").replace("len(result) == 129","len(result) == 133").replace("old62/129","old64/133"),"Copy exact old64/133 with no trace inference")
    function(path,"required_payload_files",lambda s:s.replace('{"history/physical_four_gate.py", "workflow.template.yml"}', '{"history/physical_four_gate.py", "LOCAL_PLATFORM.json"} | set(HISTORY_FILES)').replace("len(names) == 207","len(names) == 223").replace("suffix15 payload","local suffix13 payload"),"Distinct local strict membership and full old history")
    def text_transform(s):
        s=s.replace('        else:\n            require(not (root / ("work/" + module.replace(".", "/") + ".olean")).exists(), "New suffix object already exists")',
        '        elif index < 7:\n            require(module in SECOND_PREFIX_MODULES and core_pin(row["source"]) == SECOND_PREFIX_MODULES[module]["source"], "New accepted prefix2 source differs")\n            for field, suffix in [("source", ".lean"), ("object", ".olean")]:\n                require(file_pin(root / ("work/" + module.replace(".", "/") + suffix)) == SECOND_PREFIX_MODULES[module][field], "Actual accepted prefix2 bytes differ")\n        else:\n            require(not (root / ("work/" + module.replace(".", "/") + ".olean")).exists(), "New suffix object already exists")')
        s=s.replace("original_rows[5:]","original_rows[7:]").replace('len(rows) == 15 and sum(row["full_endpoint_count"] for row in rows) == 17','len(rows) == 13 and sum(row["full_endpoint_count"] for row in rows) == 14').replace("remaining15/full17","remaining13/full14")
        s=s.replace('validation["new_order"] = new_order[5:]','validation["new_order"] = new_order[7:]').replace('old_order + new_order[:5]','old_order + new_order[:7]')
        s=s.replace('validation["source_policy_checked_new_modules"] = 15','validation["source_policy_checked_new_modules"] = 13').replace('validation["old_source_bodies_checked"] = 62','validation["old_source_bodies_checked"] = 64')
        s=s.replace('    return rows, selected, validation','    validation["accepted_hosted_prefix2"] = SECOND_PREFIX_PIN\n    validation["root_prefix2_admission"] = ROOT_PREFIX2_ADMISSION_PIN\n    validation["original_suffix15_context"] = ORIGINAL_SUFFIX15_CONTROL_PIN\n    return rows, selected, validation')
        return s
    function(path,"validate_texts",text_transform,"Full20 validation with current13/full14 projection")
    function(path,"expected_copy_receipt",lambda s:s.replace("old62-copy","old64-copy").replace("list(PREFIX_MODULES)","list(ALL_PREFIX_MODULES)").replace('"selected_files": 129','"accepted_prefix2": SECOND_PREFIX_PIN, "root_prefix2_admission": ROOT_PREFIX2_ADMISSION_PIN,\n            "selected_files": 133'),"Actual copied64 receipt with two distinct admissions")
    def model_transform(s):
        s=s.replace("OLD62_COPY_RECEIPT","OLD64_COPY_RECEIPT").replace("for module, record in PREFIX_MODULES.items():","for module, record in ALL_PREFIX_MODULES.items():")
        s=s.replace('"original_record_in": "provenance/ACCEPTED_LOCAL_PREFIX5.json", "original_record_key": module,\n            "root_admission": ROOT_PREFIX_ADMISSION_PIN,','"original_record_in": "provenance/ACCEPTED_LOCAL_PREFIX5.json" if module in PREFIX_MODULES else "provenance/ACCEPTED_HOSTED_PREFIX2.json", "original_record_key": module,\n            "root_admission": ROOT_PREFIX_ADMISSION_PIN if module in PREFIX_MODULES else ROOT_PREFIX2_ADMISSION_PIN,')
        s=s.replace('len(dependencies) == 62','len(dependencies) == 64').replace('copied old62','copied old64').replace('p196-actual20-suffix15-full17-control-v1','p196-actual20-local-suffix13-full14-control-v1')
        s=s.replace('"scope": SCOPE, "source_plan": PLAN_PIN','"execution_environment": "ROOT_OWNED_LOCAL", "scope": SCOPE, "source_plan": PLAN_PIN')
        s=s.replace('"root_input_checks": CHECKS_PIN,','"accepted_hosted_prefix2": SECOND_PREFIX_PIN, "root_prefix2_admission": ROOT_PREFIX2_ADMISSION_PIN,\n               "original_suffix15_control": ORIGINAL_SUFFIX15_CONTROL_PIN, "root_input_checks": CHECKS_PIN,')
        s=s.replace('list(PREFIX_MODULES)', 'list(ALL_PREFIX_MODULES)').replace('"preferred": "ONE_ZIP_ARTIFACT"','"preferred": "ROOT_PRESERVED_LOCAL_ARCHIVE"')
        s=s.replace('Compile/replay/full-audit only the remaining fifteen original targets. Copy original old57 plus Root-admitted first5: old62/129 files, native0. Preserve original20/full22 context. No whole196 claim.','Compile/replay/full-audit only remaining13/full14. Copy old57 plus separately Root-admitted first5 and first2: old64/133 files, native0. Preserve full20/full22 and hosted15/full17 context. Explicit local activation; no fabricated provider identity or whole196 claim.')
        return s
    function(path,"prepare_model",model_transform,"Current13/full14 control and both admitted-prefix contexts")
    path="prepare_actual_paired.py"
    change(path,'"""Data-only preparation of frozen actual20/old57. No downloads or native calls."""','"""Data-only local suffix13 preparation; copy admitted old64, no native calls."""',"Local preparer description")
    function(path,"prepare",lambda s:s.replace("OLD62_COPY_RECEIPT","OLD64_COPY_RECEIPT").replace("ACTUAL20_SUFFIX15","ACTUAL20_LOCAL_SUFFIX13").replace('"actual_selected_old_files_hashed_and_copied": 129, "old_modules": 62','"actual_selected_old_files_hashed_and_copied": 133, "old_modules": 64'),"Current actual copy/preparation receipt")
    path="actual_paired_gate.py"
    change(path,'"""Compile only the hosted suffix15; copy admitted old62 without old native execution."""','"""Root-only LOCAL suffix13; copy admitted old64 without old native execution."""',"Distinct local gate description")
    change(path,"def main():",(HERE/"local_identity.pyfrag").read_text()+"\n\ndef main():","Explicit Root local activation validator")
    def driver_transform(s):
        s=s.replace('mode.add_argument("--execute-hosted", action="store_true")','mode.add_argument("--execute-local", action="store_true")\n    parser.add_argument("--root-activation", type=Path)\n    parser.add_argument("--expected-root-activation")\n    parser.add_argument("--source-commit")')
        s=s.replace("OLD62_COPY_RECEIPT","OLD64_COPY_RECEIPT").replace("p196-actual20-suffix15-full17-control-v1","p196-actual20-local-suffix13-full14-control-v1")
        s=s.replace("new15/full17/old62/closure77","new13/full14/old64/closure77")
        s=s.replace('len(MODULES) == 15 and len(endpoints) == len(set(endpoints)) == 17','len(MODULES) == 13 and len(endpoints) == len(set(endpoints)) == 14')
        s=s.replace('All original old57 plus Root-admitted first5 are copied; earlier suffix targets are reused only after their own three successful stages.','All old57 plus Root-admitted first5 and first2 are copied; earlier current suffix targets are reused only after their own three successful stages.').replace('] * 15','] * 13')
        start=s.index('        h.require(args.execute_hosted,')
        end=s.index('        h.validate_runtime(args, control)',start)
        replacement='''        h.require(args.execute_local, "Explicit Root-owned local execution required")
        activation_raw, activation = validate_root_local_activation(args, packet, output, control)
        h.install(output / "ROOT_LOCAL_ACTIVATION.json", activation_raw)
        snapshots[str(output / "ROOT_LOCAL_ACTIVATION.json")] = args.expected_root_activation
        args.compiler = Path(COMPILER_PATH)
        args.checker = Path(CHECKER_PATH)
        args.runtime_receipt = Path(RECEIPT_PATH)
'''
        replacement=replacement.replace('COMPILER_PATH',repr(pending['runtime_paths']['compiler'])).replace('CHECKER_PATH',repr(pending['runtime_paths']['checker'])).replace('RECEIPT_PATH',repr(pending['runtime_paths']['export_receipt']))
        s=s[:start]+replacement+s[end:]
        s=s.replace('os.environ["GITHUB_SHA"]','args.source_commit').replace('"ROOT_OWNED_GITHUB_ACTIONS"','"ROOT_OWNED_LOCAL"')
        s=s.replace('os.environ["GITHUB_RUN_ID"]','None').replace('os.environ["GITHUB_RUN_ATTEMPT"]','None')
        s=s.replace('"workflow_branch": BRANCH,','"workflow_branch": None, "root_local_activation_sha256": args.expected_root_activation,')
        s=s.replace('h.NATIVE_PROCESSES == 45','h.NATIVE_PROCESSES == 39').replace('Exactly forty-five new native proof stages required','Exactly thirty-nine new native proof stages required')
        s=s.replace('FIFTEEN_MODULES_SEVENTEEN_ENDPOINTS_PASS','THIRTEEN_MODULES_FOURTEEN_ENDPOINTS_PASS').replace('"native_processes": 45','"native_processes": 39')
        s=s.replace('Root-exclusive ONE_ZIP_ARTIFACT intake; controller provider-original acquisitions0','Root-preserved complete LOCAL originals; controller provider-original acquisitions0')
        return s
    function(path,"main",driver_transform,"Local identity/runtime and current13 scope; native block unchanged")
    path="archive_inventory.py"
    change(path,'one future ZIP intake','a Root-preserved local archive',"Local preservation description")
    function(path,"inventory",lambda s:s.replace('binding.PREFIX_MODULES','binding.ALL_PREFIX_MODULES').replace('Direct original directories inside actions/upload-artifact ZIP; no inner ZIP required','Complete local original directories; Root preserves the full archive separately'),"Actual13 evidence projection and admitted7 prefix")
    path="save_job_outcomes.py"
    new_outcome=(HERE/"local_outcomes.pyfrag").read_text()
    change(path,texts[path],new_outcome,"Distinct local outcome record; original hosted collector retained")
    # Every executable transform is reversible before any preparation is run.
    for name in sorted({x['path'] for x in recipes}):
        restored=texts[name]
        for edit in reversed([x for x in recipes if x['path']==name]):
            p=edit['character_offset'];check(restored[p:p+len(edit['after'])]==edit['after'],"Inverse current span: "+edit['label'])
            restored=restored[:p]+edit['before']+restored[p+len(edit['after']):]
        check(restored==originals[name],"Complete executable inverse: "+name)
    for name in base.HELPERS:
        check(texts[name]==originals[name],"Whole immutable helper exact: "+name)
    for name,raw in texts.items():
        if name.endswith('.py') and not name.startswith('history/'):
            ast.parse(raw,filename=name);check(True,"Python AST syntax: "+name)
    def native_block(s):
        a=s.index('            records.append(h.run_stage("compile",')
        b=s.index('            axioms = ',a)
        return s[a:b]
    check(native_block(texts['actual_paired_gate.py'])==native_block(originals['actual_paired_gate.py']),"Compile/same-object/replay/audit native block byte-identical")
    check(len(native_block(texts['actual_paired_gate.py']).encode())==686,"Original native block686")
    helper_ast=ast.parse(texts['successor_gate.py'])
    runstage=ast.get_source_segment(texts['successor_gate.py'],next(n for n in helper_ast.body if isinstance(n,ast.FunctionDef) and n.name=='run_stage'))
    check(len((runstage+'\n').encode())==2118,"Whole original run_stage2118 including terminal LF")
    for row in plan['modules']:
        stem='targets/'+row['module'].rsplit('.',1)[1]+'/'
        for name in ['ImportedAudit.lean.txt','ENDPOINTS.json']:
            check(texts[stem+name]==originals[stem+name],"All original full audit/metadata exact: "+stem+name)
        if row['module']!=MODULE: check(texts[stem+'source.lean.txt']==originals[stem+'source.lean.txt'],"Other original source unchanged: "+row['module'])
    # Materialize only exact local accepted references; never synthesize object bytes.
    out.mkdir(parents=True);payload=out/'payload';payload.mkdir()
    for name,raw in texts.items():
        p=payload/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw.encode())
    for name,ref in refs.items():
        src=Path(ref['local_path']);check(base.file_pin(src)==ref['pin'],"Accepted actual binary/trace pin: "+name)
        dst=payload/name;dst.parent.mkdir(parents=True,exist_ok=True)
        try: os.link(src,dst)
        except OSError: shutil.copyfile(src,dst)
        check(base.file_pin(dst)==ref['pin'],"Copied actual binary/trace readback: "+name)
    manifest=dict(om,scope=SCOPE,files=ordered({**{k:pin(v) for k,v in texts.items()},**{k:v['pin'] for k,v in refs.items()}}),
                  review_metadata_policy='Independent review and publication metadata stay outside exact strict payload',
                  copy_policy='Copy admitted old64 as133 selected files; original57/119 plus admitted5/10 and2/4; old native0',
                  original_zip_policy='Root preserves complete local originals, including exact failures and partial prefixes')
    mraw=dumps(manifest);(payload/'payload_manifest.json').write_bytes(mraw)
    (out/'FINAL_BINDINGS.json').write_bytes(dumps(bindings));(out/'RECIPES.json').write_bytes(dumps(recipes))
    shutil.copyfile(__file__,out/'construct_suffix13.py')
    for name in ['prefix_validation.pyfrag','local_identity.pyfrag','local_outcomes.pyfrag','AUTHOR_INPUTS_PENDING.json']:
        shutil.copyfile(HERE/name,out/name)
    cur=module_load('frozen_input_binding',payload/'frozen_input_binding.py');sys.modules['frozen_input_binding']=cur
    context=cur.read_context(payload); rows,selected,validation=cur.validate_texts(payload,context)
    check(cur.members(payload)==cur.required_payload_files(context)|{'payload_manifest.json'},"Exact local strict payload members")
    check(len(rows)==13 and sum(x['full_endpoint_count'] for x in rows)==14,"Current13 full14 projection")
    check(len(selected)==133 and len(cur.ALL_PREFIX_MODULES)==7,"Old64 actual133 selection")
    actual_copy=cur.actual_copy_receipt(payload,context,selected)
    control,generated=cur.prepare_model(payload,manifest,mraw,context,rows,selected,validation)
    check(generated['evidence/OLD64_COPY_RECEIPT.json']==dumps(actual_copy),"Expected and actual copied-byte receipt agree")
    craw=dumps(control);(out/'EXPECTED_CONTROL.json').write_bytes(craw)
    prep=module_load('suffix13_current_preparer',payload/'prepare_actual_paired.py')
    prep_result=prep.prepare(payload,out/'prepared',pin(mraw)['sha256'],pin(craw)['sha256'])
    check(prep_result['native_processes']==0 and (out/'prepared/control.json').read_bytes()==craw,"Actual Python data preparer reproduces whole control")
    (out/'PREPARE_RESULT.json').write_bytes(dumps(prep_result))
    # Further data-only checks and the external proposal are finalized below.
    import contextlib, io, tempfile, types
    gate=module_load('suffix13_local_gate',payload/'actual_paired_gate.py')
    saved_argv=sys.argv[:]; capture=io.StringIO()
    try:
        sys.argv=[str(payload/'actual_paired_gate.py'),'--packet',str(out/'prepared'),
                  '--expected-control',pin(craw)['sha256'],'--output',str(out/'preflight'),'--prepare-only']
        with contextlib.redirect_stdout(capture): rc=gate.main()
    finally: sys.argv=saved_argv
    preflight=load(out/'preflight/result.json')
    check(rc==0 and preflight['status']=='PREPARED_ONLY' and preflight['native_processes']==0
          and preflight['accepted_modules']==[],"Actual gate prepare-only path; no acceptance/native")
    check(not list((out/'preflight').glob('modules/*')), "Preparation launched no module stages")
    rejection=[]
    def reject(name,call):
        try: call()
        except Exception as exc:
            rejection.append({'name':name,'rejected':True,'exception_type':type(exc).__name__,'message':str(exc)})
        else: raise AssertionError('Negative validation unexpectedly passed: '+name)
    altered=copy.deepcopy(context);altered['ACCEPTED_HOSTED_PREFIX2.json']['root_admission_required_before_freeze']=True
    reject('Pending Root prefix2 admission',lambda:cur.validate_hosted_prefix2(altered))
    altered2=copy.deepcopy(context);altered2['ACCEPTED_HOSTED_PREFIX2.json']['modules'][MODULE]={}
    reject('Failed third module cannot enter admitted prefix',lambda:cur.validate_hosted_prefix2(altered2))
    altered3=copy.deepcopy(context);altered3['SOURCE_REPAIR_R4.json']['current_source_origin']['ref']='0'*40
    reject('Wrong current repaired-source owner',lambda:cur.validate_observed_source_repair(altered3))
    altered4=copy.deepcopy(context);altered4['SOURCE_REPAIR_R4.json']['independent_review']['content']+=' '
    reject('Altered independent R4 review bytes',lambda:cur.validate_observed_source_repair(altered4))
    badmanifest=copy.deepcopy(manifest);badmanifest['scope']['new_modules']=15
    reject('Old15 scope cannot replace current13',lambda:cur.prepare_model(payload,badmanifest,dumps(badmanifest),context,rows,selected,validation))
    badselected=copy.deepcopy(selected);one=next(k for k in selected if k.endswith('.olean'))
    badselected[one]['sha256']='0'*64
    reject('Actual old object bytes must match selected pin',lambda:cur.actual_copy_receipt(payload,context,badselected))
    emptyargs=types.SimpleNamespace(root_activation=None,expected_root_activation=None,source_commit=None)
    reject('Execution without explicit Root activation',lambda:gate.validate_root_local_activation(emptyargs,out/'prepared',out/'never-executed',control))
    for name,value in pending['runtime_actual_pins'].items():
        path=Path(pending['runtime_paths'][name if name not in ('export_receipt',) else 'export_receipt'])
        check(base.file_pin(path)==value,'Current immutable runtime byte pin: '+name)
    # No runtime program is invoked; validate_runtime hashes the exact existing files.
    helper=module_load('suffix13_exact_runtime_helper',payload/'successor_gate.py')
    runtime_args=types.SimpleNamespace(compiler=Path(pending['runtime_paths']['compiler']),
               checker=Path(pending['runtime_paths']['checker']),runtime_receipt=Path(pending['runtime_paths']['export_receipt']))
    helper.validate_runtime(runtime_args,control)
    check(helper.NATIVE_PROCESSES==0,'Actual unchanged runtime validator is data-only')
    check(all(getattr(v,'NATIVE_PROCESSES',0)==0 for k,v in list(sys.modules.items())
              if 'actual20' in k or 'suffix13' in k),'No native process in imported helper modules')
    check(control['limits']==oc['limits'] and control['runtime']==oc['runtime'], 'Exact original8GiB/1200s/j1 runtime/caps')
    check(control['old_order']==oc['old_order']+new_order[5:7] and control['new_order']==new_order[7:], 'Old64/new13 disjoint exact ordering')
    check(not set(control['new_order'])&set(control['old_order']) and len(control['dependencies'])==64,'No admitted supplier in current native targets')
    findings=[
      'Distinct LOCAL suffix13/full14/max39 gate; no native execution by author.',
      'Both admitted prefixes remain separately bound to genuine Root decisions and complete original evidence.',
      'Original hosted15 aggregate failure/native7 and failed-third source/error remain preserved.',
      'Current old64 consists of original57 plus accepted5 and accepted2; all133 selected files hashed and copied.',
      'Nonselection of extra traces makes no claim of historical trace absence.',
      'The only new Lean source delta removes seven redundant tactic bytes in AfterFirstFour.',
      'All original20 source context, full22 audits, literal metadata and earlier revision authorities remain validated.',
      'Current source origin uses the actual published R4 commit; historical metadata is not relabelled.',
      'Whole successor helper, source policy, native686 block and run_stage2118 remain exact.',
      'Local activation requires explicit Root authority, actual source commit, exact paths/control/manifest/runtime and fresh output.',
      'GitHub run/attempt/branch are null on this distinct local path; no fabricated hosted identity.',
      'Archive inventory projects current13 modules and retains original20/full22 context; failures and partial objects remain present.',
      'Actual Python preparation and prepare-only driver reproduced the complete current control with no kernel/compiler/checker process.',
      'Runtime36 compiler/checker/receipt/manifest are existing actual exact bytes; no acquisition or rebuild.',
      'Independent review and final Root activation remain outside the strict payload and separate from author checks.'
    ]
    report={'schema':'p196-local-suffix13-author-data-review-v1','status':'PASS_DATA_ONLY_INACTIVE',
            'checks':CHECKS,'check_count':len(CHECKS),'rejection_cases':rejection,'rejection_case_count':len(rejection),
            'findings':findings,'finding_count':len(findings),'scope':SCOPE,
            'payload_members':len(manifest['files'])+1,'prepared_members':len(control['files'])+1,
            'control':pin(craw),'payload_manifest':pin(mraw),'root_prefix2_admission':core(admission),
            'r4_packet':core(rp),'r4_review':core(rr),'actual_old_binary_bytes_hashed':True,
            'new_native_processes':0,'old_native_processes':0,'provider_original_requests':0,'ref_actions':0}
    (out/'AUTHOR_CHECKS.json').write_bytes(dumps(report))
    files={**{k:entry(v) for k,v in texts.items()},**{k:{**v['pin'],'reference':{'local_path':v['local_path'],
           'original_custody':bindings['prefix2_custody'] if k in ['work/'+m.replace('.','/')+'.olean' for m in second]
                              else {'candidate':'9a5bda4786b43e8c1039bbf00fc08e0b31931afb','original_root':str(root),'original_path':'packet/'+k}}}
          for k,v in refs.items()},'payload_manifest.json':entry(mraw)}
    # Git tree identity is computed from standard typed tree objects, not created here.
    def tree_hash(entries):
        folders={};leaves=[]
        for path,d in entries.items():
            head,sep,tail=path.partition('/')
            if sep: folders.setdefault(head,{})[tail]=d
            else: leaves.append((head,'100644',d['git_blob']))
        leaves += [(name,'40000',tree_hash(children)) for name,children in folders.items()]
        leaves.sort(key=lambda t:(t[0]+('/' if t[1]=='40000' else '')).encode())
        raw=b''.join(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha) for name,mode,sha in leaves)
        return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    tree=tree_hash(files)
    proposal={'schema':'p196-local-suffix13-controller-proposal-v1','status':'FROZEN_INACTIVE_PENDING_INDEPENDENT_REVIEW',
              'scope':SCOPE,'baseline':{'candidate':'9a5bda4786b43e8c1039bbf00fc08e0b31931afb','manifest':pin(omraw),'control':pin(ocraw)},
              'root_prefix2_admission':core(admission),'prefix2_review':core(peer),'prefix2_custody':bindings['prefix2_custody'],
              'r4_source_owner':bindings['r4_source_owner'],'r4_source':pin(new_source),'r4_packet':core(rp),'r4_review':core(rr),
              'payload_files':len(files),'payload_tree_computed':tree,'files':files,'recipes':recipes,
              'prepared_control':entry(craw),'author_report':entry(dumps(report)),'local_only':True,
              'native_execution':0,'provider_original_requests':0,'ref_actions':0,
              'activation_gate':'Root only, after independent review; no activation record is fabricated here'}
    praw=dumps(proposal);(out/'PROPOSAL.json').write_bytes(praw)
    repro={'schema':'p196-local-suffix13-author-reproduction-v1','proposal':pin(praw),'payload_tree_computed':tree,
           'builder':pin(Path(__file__).read_bytes()),'bindings':pin(dumps(bindings)),
           'baseline_original_root':str(root),'baseline_manifest':pin(omraw),'baseline_control':pin(ocraw),
           'author_report':pin(dumps(report)),'prepared_control':pin(craw),'native_processes':0,
           'command':['python3','construct_suffix13.py','--original-root',str(root),'--bindings','FINAL_BINDINGS.json','--output','FRESH_DIRECTORY'],
           'qualification':'Actual133 copied bytes and runtime files were hashed locally. No native proof process or provider request was used.'}
    (out/'REPRODUCTION.json').write_bytes(dumps(repro))
    print(json.dumps({'status':report['status'],'checks':len(CHECKS),'rejections':len(rejection),'findings':len(findings),
                     'proposal':pin(praw),'payload_tree':tree,'payload_files':len(files),'control':pin(craw)},sort_keys=True))
    return 0

if __name__=='__main__': sys.exit(main())

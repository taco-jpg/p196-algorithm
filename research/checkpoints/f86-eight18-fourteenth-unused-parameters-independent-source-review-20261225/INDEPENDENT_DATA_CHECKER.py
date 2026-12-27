"""Independent, standard-library DATA verification; no Lean/project execution."""
import hashlib,json,pathlib,re,runpy,sys
CANDIDATE="68734c56359dfce5433e1661fba8cf7e5e65661b"
ROOT="research/checkpoints/f86-eight18-fourteenth-unused-parameters-source-20261225"
TREE="0d8fa635b4d9389e334fbe9c9b2fab569d5da526"
PACKET="248e5e221c6397287688bcf35e1aeba42f209fcd"
FAILURE="70ef7e33308f10886980d5b094d423002b5f6c9e"
PRIOR="4c4e9d8ac0ec8852a2d350f1abe45b4b59a00306"
PRIOR_ROOT="research/checkpoints/f86-eight18-fourteenth-equalities-independent-source-review-20261225"
NAME="OuterElevenTenEightEighteenFourteenthSupport"
MODULE="P196.Actual196NongrowthAdjacency."+NAME
ENDPOINT=MODULE+".actual196_0001000_ten_eight_eighteen_fourteenth_support"
ADMISSION="80cb2942d676005f5e678a35b413d922b9d90b7a"
OPS=[("raw_first_fourteen_scalar","hr","_hr",19985,507,33),
     ("raw_second_fourteen_scalar","hu","_hu",22785,572,5),
     ("eighteen_after_eight","hc","_hc",26360,659,32),
     ("third_u15_nine_scalar","hp","_hp",28993,726,5),
     ("third_u15_nine_scalar","hP","_hP",29008,726,19)]
def fp(b):
    if isinstance(b,str):b=b.encode("utf-8")
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),
      git_blob_sha1=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),mode="100644")
def serial(x):return (json.dumps(x,indent=2,ensure_ascii=False)+"\n").encode()
def tree_hash(files):
    dirs={}
    for path,sha in files.items():
        d=dirs
        parts=path.split("/")
        for n in parts[:-1]:d=d.setdefault(n,{})
        d[parts[-1]]=sha
    def h(d):
        rows=[]
        for n,v in d.items():
            isdir=isinstance(v,dict);sha=h(v) if isdir else v
            rows.append((n+("/" if isdir else ""),(("40000" if isdir else "100644")+" "+n).encode()+b"\0"+bytes.fromhex(sha)))
        raw=b"".join(v for _,v in sorted(rows))
        return hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    return h(dirs)
def declarations(s):
    ms=list(re.finditer(r"^(?:private )?(?:theorem|lemma|def|abbrev|structure) ([A-Za-z_][A-Za-z0-9_']*)",s,re.M))
    return [(m.group(1),s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)]) for i,m in enumerate(ms)]
def top_binders(s):
    out=[];depth=0;start=None
    for i,c in enumerate(s):
        if c=="(":
            if depth==0:start=i
            depth+=1
        elif c==")":
            depth-=1
            if depth==0:out.append(s[start+1:i])
    if depth:raise ValueError("unbalanced telescope")
    return out
def verify(base):
    base=pathlib.Path(base);checks=[]
    def ck(n,c,detail=None):
        checks.append(dict(name=n,passed=bool(c),detail=detail))
        if not c:raise ValueError("Independent DATA assertion: "+n)
    def b(n):return (base/n).read_bytes()
    def t(n):return b(n).decode("utf-8")
    def j(n):return json.loads(b(n))
    bindings=j("INPUT_BINDINGS.json")
    ck("input_count",bindings["input_count"]==len(bindings["files"])==20)
    ck("unique_input_paths",len({r["file"] for r in bindings["files"]})==20)
    for r in bindings["files"]:
        ck("whole_input:"+r["file"],fp(b(r["file"]))=={k:r[k] for k in fp(b"")},r["sha256"])
    prefix="inputs/current/"
    prior="inputs/prior_review/"
    evidence=j("inputs/CURRENT_GIT_EVIDENCE.json")
    raw=evidence["candidate_commit"];actual=evidence["candidate_packet_tree"]
    ck("raw_candidate_commit",raw["sha"]==CANDIDATE)
    ck("raw_candidate_tree",raw["tree"]["sha"]==TREE)
    ck("raw_sole_actual_failure_parent",[r["sha"] for r in raw["parents"]]==[FAILURE])
    ck("actual_packet_tree",actual["sha"]==PACKET and actual["truncated"] is False)
    leaves={r["path"]:r for r in actual["tree"] if r["type"]=="blob"}
    ck("exact_twelve_actual_leaves",len(leaves)==12)
    current={r["file"][len(prefix):]:r for r in bindings["files"] if r["file"].startswith(prefix)}
    ck("whole_current_paths_equal_actual",set(current)==set(leaves))
    for n,r in current.items():
        a=leaves[n]
        ck("actual_regular_blob:"+n,a["mode"]=="100644" and a["sha"]==r["git_blob_sha1"] and a["size"]==r["bytes"])
    ck("reconstructed_current_subtree",tree_hash({n:r["git_blob_sha1"] for n,r in current.items()})==PACKET)
    changes=evidence["candidate_changes"]
    ck("actual_exact_current_additions",changes["sha"]==CANDIDATE and len(changes["files"])==12 and all(x["status"]=="added" and x["filename"]==ROOT+"/"+x["filename"].removeprefix(ROOT+"/") and x["filename"].removeprefix(ROOT+"/") in leaves and x["sha"]==leaves[x["filename"].removeprefix(ROOT+"/")]["sha"] for x in changes["files"]))
    pr=j(prior+"INDEPENDENT_SOURCE_REVIEW.json")
    pc=evidence["prior_review_changes"]
    ck("genuine_prior_review_attachment",pc["sha"]==PRIOR and [x["sha"] for x in pc["parents"]]==[pr["candidate"]["commit"]])
    pcm={x["filename"]:x for x in pc["files"]}
    for r in bindings["files"]:
        if r["file"].startswith(prior):
            n=r["file"][len(prior):]
            ck("genuine_prior_actual_blob:"+n,pcm[PRIOR_ROOT+"/"+n]["sha"]==r["git_blob_sha1"])
    old=t(prefix+"prior/FailedSource.lean.txt");new=t(prefix+NAME+".lean.txt");audit=t(prefix+"FullTypeAudit.lean.txt")
    ck("current_source_exact",fp(new)["bytes"]==77780 and fp(new)["sha256"]=="22877a0c76c987ad380f5ec53f6231640312e53ff5552376200f1764d6f89a14")
    ck("old_failed_source_exact",fp(old)["bytes"]==77775 and fp(old)["sha256"]=="d5ed2580d0b82318811dcabe5a0dabbc65529d5103263541a77dc2244a3f7c11")
    ck("full_audit_exact",fp(audit)["bytes"]==8441 and fp(audit)["sha256"]=="fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9")
    ck("prior_review_covers_exact_failed_source",pr["schema"]==1 and pr["status"]=="PASS_UNCOMPILED" and pr["source"]["sha256"]==fp(old)["sha256"] and pr["source"]["git_blob_sha1"]==fp(old)["git_blob_sha1"] and pr["audit"]["sha256"]==fp(audit)["sha256"])
    ops=j(prefix+"REPAIR_OPERATIONS.json");s=old
    ck("five_exact_operation_records",ops["operations"]==[dict(theorem=a,old=o,new=n,offset=i) for a,o,n,i,_,_ in OPS] and ops["whole_inverse"] is True)
    for k,(theorem,o,n,i,line,col) in enumerate(OPS):
        ck("forward_old_token:"+str(k),s[i:i+len(o)]==o)
        start=s.rfind("private theorem "+theorem,0,i)
        ck("private_header_position:"+str(k),start>=0 and s.rfind(":=",0,i)<start)
        oldpos=i-k
        ck("original_diagnostic_position:"+str(k),old.count("\n",0,oldpos)+1==line and oldpos-old.rfind("\n",0,oldpos)-1==col)
        s=s[:i]+n+s[i+len(o):]
    ck("whole_forward_exact",s==new)
    for k,(theorem,o,n,i,line,col) in reversed(list(enumerate(OPS))):
        ck("inverse_new_token:"+str(k),s[i:i+len(n)]==n)
        s=s[:i]+o+s[i+len(n):]
    ck("whole_inverse_exact",s==old)
    ck("five_underscore_bytes_only",len(new.encode())-len(old.encode())==5)
    before=declarations(old);after=declarations(new)
    ck("all_77_declaration_names",len(before)==len(after)==77 and [n for n,_ in before]==[n for n,_ in after])
    changed={r[0] for r in OPS}
    for (n,a),(m,z) in zip(before,after):
        if n not in changed:ck("unchanged_complete_declaration:"+n,a==z)
        else:
            ah,ab=a.split(":=",1);zh,zb=z.split(":=",1)
            ck("unchanged_proof_body:"+n,ab==zb)
            for _,o,k,_,_,_ in [r for r in OPS if r[0]==n]:
                ah=re.sub(r"(?<=[ (])"+re.escape(o)+r"(?=\s*:)",k,ah,count=1)
            ck("exact_private_header_alpha_rename:"+n,ah==zh)
    marker="theorem "+ENDPOINT.rsplit(".",1)[1]
    ck("entire_public_suffix_identical",old[old.index(marker):]==new[new.index(marker):])
    source_type=new.split(marker,1)[1].split(" := by",1)[0]
    literal_type=audit.split("\nexample",1)[1].split(" :=",1)[0]
    ck("complete_current_source_type",source_type==pr["complete_source_type"] and source_type.startswith("\n"))
    ck("complete_current_literal_audit_type",literal_type==pr["complete_literal_audit_type"] and literal_type.startswith("\n"))
    telescope=source_type.split(" :\n",1)[0]
    ck("exact_original_telescope",telescope==pr["public_telescope"]==literal_type.split(" :\n",1)[0])
    bs=top_binders(telescope)
    ck("seventeen_original_binders",len(bs)==17)
    ck("fourteen_original_premises",len([x for x in bs if x.split(":",1)[0].strip().startswith("h")])==14)
    antecedent="columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"
    ck("five_original_conclusion_implications",source_type.split(" :\n",1)[1].lstrip().startswith(antecedent))
    ck("literal_example_calls_full_endpoint",audit.count("\nexample")==1 and "= @"+ENDPOINT not in audit and "exact "+ENDPOINT in audit)
    ck("exact_axiom_audit_name",re.findall(r"^#print axioms (.+)$",audit,re.M)==[ENDPOINT])
    control_lines=lambda s:re.findall(r"^(?:import|open|set_option|namespace|end) .+$",s,re.M)
    ck("imports_options_namespace_unchanged",control_lines(old)==control_lines(new))
    ck("no_source_escape",re.search(r"\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|unsafe|run_tac|implemented_by)\b|^axiom\b",new,re.M) is None)
    ck("no_warning_policy_relaxation","linter.unusedVariables false" not in new and "warningAsError false" not in new)

    run=j(prefix+"prior/OriginalRun.json");log=t(prefix+"prior/OriginalCompileFailure.log")
    ck("original_failed_status",run["status"]=="failed")
    ck("only_one_compile_attempt",run["native_processes_started"]==run["native_launch_attempts"]==len(run["stages"])==1)
    ck("no_admitted_original_target",run["targets"]==[])
    st=run["stages"][0]
    ck("actual_compile_exit_one",st["module"]==MODULE and st["stage"]=="compile" and st["returncode"]==1 and st["status"]=="failed")
    ck("full_original_log_hash",st["log_sha256"]==fp(log)["sha256"])
    diagnostics=re.findall(r"\.lean:(\d+):(\d+): error: unused variable `([A-Za-z0-9_]+)`",log)
    ck("all_five_exact_unused_diagnostics",diagnostics==[(str(line),str(col),o) for _,o,_,_,line,col in OPS] and log.count(": error:")==5)
    ck("no_original_sorry_axiom","sorryAx" not in log)
    ck("original_strict_warning_flag","-DwarningAsError=true" in st["command"])
    ck("no_old_proof_reruns_in_original",run["old_source_compilations"]==0 and run["old_replays"]==0)
    ck("failed_original_51_postcheck",st["postcheck"]["status"]=="passed" and st["postcheck"]["accepted_import_count"]==51 and st["postcheck"]["new_object_hashes"]=={})
    ck("failed_original_5151_runtime_postcheck",st["postcheck"]["runtime"]["status"]=="passed" and st["postcheck"]["runtime"]["actual_entries"]==5151)
    fm=evidence["original_failure_changes"]
    ck("original_custody_identity",fm["sha"]==FAILURE)
    blobs={x["sha"] for x in fm["files"]}
    for n in ["prior/FailedSource.lean.txt","prior/OriginalCompileFailure.log","prior/OriginalRun.json","FullTypeAudit.lean.txt"]:
        ck("original_custody_exact_blob:"+n,fp(b(prefix+n))["git_blob_sha1"] in blobs)
    scope=j(prefix+"SOURCE_REPAIR_SCOPE.json")
    ck("exact_failed_run_identity",scope["original_head"]=="95bcbef832f8d75b6e41ce50956346c382ade14a" and scope["original_run"]==52038092833 and scope["original_job"]==160900192386 and scope["original_attempt"]==1)
    ck("repair_no_premise_or_policy_change",scope["assumptions_removed"]==scope["mathematical_proof_body_changes"]==scope["resource_or_import_changes"]==0 and scope["public_type_changed"] is False and scope["warning_policy_changed"] is False)
    ck("candidate_stays_uncompiled",scope["status"]=="SOURCE_ONLY_UNCOMPILED" and scope["native_execution"]==0 and scope["native_acceptance"] is None)
    declared=j(prefix+"BODY_BINDINGS.json")["files"]
    ck("candidate_author_binding_count",len(declared)==10)
    for n,pin in declared.items():ck("candidate_author_byte_binding:"+n,fp(b(prefix+n))==pin)
    res=j(prior+"CURRENT_DEPENDENCY_RESOLUTION.json")
    adm=j(prior+"inputs/GENUINE_PREFIX_NATIVE_ADMISSION.json")
    manifest=j(prior+"inputs/ACCEPTED_INPUTS49.json")
    oldgraph=j(prior+"inputs/PRIOR_EXACT_SOURCE_CLOSURE.json")
    boundary=pr["current_accepted_boundary"]
    ck("genuine_current_boundary_identity",boundary["commit"]==ADMISSION and boundary["sha256"]=="3a335e83200fe47c60101f9b57fd002da42e9d5cba265079b4c8160bb7021b85" and boundary["bytes"]==87852)
    ck("genuine_current_boundary_whole_bytes",all(boundary[k]==fp(b(prior+"inputs/GENUINE_PREFIX_NATIVE_ADMISSION.json"))[k] for k in ["bytes","sha256","git_blob_sha1","mode"]))
    ck("only_prior_two_native_admitted",adm["status"]=="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION" and adm["accepted_modules"]==adm["accepted_endpoints"]==2 and adm["accepted_inputs_before"]==49 and adm["branch_closure_count_after"]==51)
    ck("current_resolution_exact_admission",res["genuine_prefix_admission"]==boundary and res["accepted_prefix_targets"]==adm["targets"])
    ck("current_resolution_restore_only",res["accepted_inputs_before"]==49 and res["accepted_inputs_now"]==51 and res["restore_only"] is True and res["new_target_native_acceptance"] is False and res["new_target_object"] is None)
    ck("prior_review_same_current_scope",pr["current_source_scope"]==dict(accepted_inputs=51,pending_inputs=0,new_modules=1,endpoints=1,prospective_native_stages=3))
    ck("actual_original_49_records",len(manifest["imports"])==49 and len({x["module"] for x in manifest["imports"]})==49)
    graph=res["exact_closure"]["graph"]
    ck("whole_graph_topology_unchanged",graph==oldgraph["graph"])
    ck("current_52_nodes",len(graph)==52)
    project=sum(dep.startswith("P196.") for deps in graph.values() for dep in deps)
    standard=sum(not dep.startswith("P196.") for deps in graph.values() for dep in deps)
    ck("exact_88_project_five_standard_edges",project==88 and standard==5)
    accepted_modules=set()
    for row in manifest["imports"]:
        module=row["module"];accepted_modules.add(module)
        ck("accepted49_graph:"+module,row["imports"]==graph[module])
        for kind in ["source","object"]:
            desc=row[kind]
            ck("accepted49_provider_pin:"+module+":"+kind,isinstance(desc,dict) and desc["bytes"]>0 and bool(re.fullmatch("[a-f0-9]{64}",desc["sha256"])))
        ck("accepted49_original_authority:"+module,isinstance(row["original_acceptance"],dict) and len(row["original_acceptance"])>0)
    for target in adm["targets"]:
        module=target["module"];accepted_modules.add(module)
        ck("accepted_prefix_exact_graph:"+module,target["source_imports"]==graph[module])
        ck("accepted_prefix_full_contract:"+module,target["original_binders"]==17 and target["original_premises"]==14 and target["conclusion_implications"]==5 and target["additional_public_premises"]==0)
        ck("accepted_prefix_three_stages:"+module,[x["stage"] for x in target["stages"]]==["compile","official_replay","imported_audit"] and all(x["returncode"]==0 and x["status"]=="passed" for x in target["stages"]))
        ck("accepted_prefix_object_provider:"+module,target["object"]["bytes"]>0 and re.fullmatch("[a-f0-9]{40}",target["object"]["git_blob_sha1"]) is not None)
    ck("exact_current51_and_new_one_partition",len(accepted_modules)==51 and MODULE not in accepted_modules and accepted_modules|{MODULE}==set(graph))
    ck("current_import_matches_graph",re.findall(r"^import (.+)$",new,re.M)==graph[MODULE])
    ck("literal_audit_imports_current_module",re.findall(r"^import (.+)$",audit,re.M)==[MODULE])
    seen=set();active=set()
    def visit(n):
        if n in active:raise ValueError("source graph cycle")
        if n in seen:return
        active.add(n)
        for d in graph[n]:
            if d.startswith("P196."):
                if d not in graph:raise ValueError("unbound project edge")
                visit(d)
        active.remove(n);seen.add(n)
    visit(MODULE)
    ck("all52_nodes_reachable_and_acyclic",seen==set(graph))
    author_ns=runpy.run_path(str(base/prefix/"VERIFY_REPAIR_DATA.py"),run_name="data_reproduction")
    author=author_ns["verify"](base/prefix)
    ck("all_44_author_records_reproduced",author["check_count"]==44 and author["failed"]==0 and serial(author)==b(prefix+"AUTHOR_DATA_CHECKS.json"))
    ck("source_and_audit_pins_after_data",fp(b(prefix+NAME+".lean.txt"))==fp(new) and fp(b(prefix+"FullTypeAudit.lean.txt"))==fp(audit))
    return dict(schema=1,status="PASS_FOURTEENTH_FIVE_PRIVATE_PARAMETER_SOURCE_DATA_UNCOMPILED",
      candidate_commit=CANDIDATE,check_count=len(checks),failed=0,checks=checks,
      author_check_count=44,author_report=fp(serial(author)),
      source=fp(new),audit=fp(audit),original_binders=17,original_premises=14,
      conclusion_implications=5,exact_closure=pr["exact_closure"],
      project_execution=dict(lean=0,native=0,controller=0,project_helper=0,model=0,original_endpoint=0,ref=0),
      qualification="Static exact-byte/data review; no Lean elaboration or native acceptance. Prior whole mathematical review is composed with the five name-only current edits; original failure remains failed.")
if __name__=="__main__":
    report=verify(sys.argv[1]);out=pathlib.Path(sys.argv[2]);out.write_bytes(serial(report))
    print(json.dumps(dict(status=report["status"],checks=report["check_count"],failed=report["failed"],report=fp(out.read_bytes()))))

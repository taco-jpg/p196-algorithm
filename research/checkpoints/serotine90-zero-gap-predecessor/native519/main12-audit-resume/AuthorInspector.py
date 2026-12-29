import ast,hashlib,json,pathlib
P=pathlib.Path
ROOT=P("/workspace/scratch/0650993c5835")
plan=P("/workspace/scratch/0650993c5835/.native-route-artifacts/Main12AuditResumePlan-1798551868251.txt");wrapper=P("/workspace/scratch/0650993c5835/.native-route-artifacts/Main12AuditResumeWrapper-1798551870063.txt")
baseline=P("/workspace/scratch/0650993c5835/.native-route-artifacts/FourNamespaceWrapper-1798550442023.txt");patchfile=P("/workspace/scratch/0650993c5835/.native-route-artifacts/Main12AuditResumePatches-1798551871621.txt")
def ident(p):
 b=P(p).read_bytes();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def same(a,b):return all(a[k]==b[k] for k in ("bytes","sha256","git_blob"))
checks=[];details={}
def check(n,v):checks.append({"name":n,"pass":bool(v)})
s=json.loads(plan.read_text());w=wrapper.read_text();b=baseline.read_text();patches=json.loads(patchfile.read_text())
tree=ast.parse(w);check("python_syntax_only_no_execution",True)
expected=next(n.value for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="EXPECTED_PLAN" for t in n.targets))
check("embedded_plan_identity",same(ast.literal_eval(expected),ident(plan)))
p=b
for patch in patches["patches"]:
 if p.count(patch["from"])!=1:raise RuntimeError("Nonunique patch "+patch["name"])
 p=p.replace(patch["from"],patch["to"],1)
check("exact_eleven_patch_replay",p==w and len(patches["patches"])==11)
check("complete_runtime_subprocess_usage_finally_suffix_literal",w[w.index(" env={"):]==b[b.index(" env={"):])
check("one_subprocess_no_compile_or_checker_run",w.count("subprocess.Popen(")==1 and "source_compile_invocations\":0" in w and "official_replay_invocations\":0" in w)
check("same_limits_and_audit_flags", 'resource.setrlimit(resource.RLIMIT_CPU,(180,180))' in w and 'resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))' in w and 'child.wait(timeout=210)' in w and 'flags=["--trust=0","-j1","-DElab.async=false","-DwarningAsError=true"]' in w)
r=json.loads(P(s["original_result"]["path"]).read_text());m=json.loads(P(s["original_plan"]["path"]).read_text())
check("original_result_cli_written_plan_all_pinned",all(same(ident(s[k]["path"]),s[k]["identity"]) for k in ("original_result","original_plan","original_written_plan")) and r["plan"]==s["original_plan"]["identity"] and json.loads(P(s["original_written_plan"]["path"]).read_text())==m)
check("only_actual_compile_replay_retained",r["status"]=="FAILED_OR_INTERRUPTED" and [z["stage"] for z in r["stages"]]==["compile","official-replay","imported-full-audit"] and all(z["returncode"]==0 and not z.get("timeout") for z in r["stages"][:2]) and r["stages"][2]["returncode"]==1 and not r["stages"][2].get("timeout"))
check("all_original_logs_authenticate",all(same(ident(z["log"]["path"]),z["log"]["identity"]) for z in r["stages"]))
old=P(r["audit"]["path"]).read_text();new=P(s["audit"]["path"]).read_text()
check("only_selected_17_byte_namespace_insertion",new==old.replace("open Agent124.FastPred\n","open Agent124.FastPred\nopen SevenColumn\n") and len(new.encode())-len(old.encode())==17)
check("full_audit_contract_proof_axioms_literal",new[new.index("example "):]==old[old.index("example "):])
check("source_object_nonempty_exact",all(r[k]==s[k] and r[k]["identity"]["bytes"]>0 and same(ident(r[k]["path"]),r[k]["identity"]) for k in ("source","object")))
check("exact_original_namespace_failure",P(r["stages"][2]["log"]["path"]).read_text().count(s["failure_guard"]["diagnostic"])==1)
check("all_audit_source_driver_files_pinned",all(same(ident(v["path"]),v["identity"]) for v in (s["audit"],s["original_audit"],s["baseline_driver"],s["baseline_audit_wrapper"])))
check("same_original_cwd_and_selected_command",s["exact_cwd"]==r["stages"][2]["cwd"] and s["exact_original_audit_command"]==r["stages"][2]["command"] and s["exact_audit_command"]==r["stages"][2]["command"][:-1]+[s["audit"]["path"]])
ctx=json.loads(P(m["context_receipt"]).read_text());check("original_context_pin",same(ident(m["context_receipt"]),m["context_pin"]))
files=[]
for p in ctx["providers"]:
 for member in p["members"].values():files.append((member["context_path"],member["identity"]))
check("216_all_context_members_owned_and_authenticated",len(ctx["providers"])==216 and all(P(p).resolve(strict=True).is_relative_to(ROOT) and same(ident(p),oid) for p,oid in files))
check("41_original_prior_selections_ordered_unchanged",len(s["accepted_provider_receipts"])==41 and [{k:p[k] for k in ("module","lib_path","receipt_path")} for p in s["accepted_provider_receipts"]]==m["accepted_new_modules"])
receipt_checks=[];expected={p["module"]:p["members"]["object"]["identity"] for p in ctx["providers"]}
for prior in s["accepted_provider_receipts"]:
 rr=json.loads(P(prior["receipt_path"]).read_text())
 receipt_checks.append(same(ident(prior["receipt_path"]),prior["receipt_identity"]) and rr["status"]=="PASS" and rr["module"]==prior["module"] and [a["stage"] for a in rr["stages"]]==["compile","official-replay","imported-full-audit"] and all(a["returncode"]==0 and not a.get("timeout") for a in rr["stages"]) and all(same(ident(rr[k]["path"]),rr[k]["identity"]) for k in ("source","object","audit")))
 if prior["module"] in expected:raise RuntimeError("duplicate provider")
 expected[prior["module"]]=rr["object"]["identity"]
check("41_complete_receipts_source_object_audit_authenticate",all(receipt_checks))
expected[s["module"]]=s["object"]["identity"]
lib=P(s["original_lib"]);actual={str(q.relative_to(lib).with_suffix("")).replace("/","." ) for q in lib.rglob("*.olean")}
check("258_exact_existing_overlay_objects_no_restoration_or_copy",len(expected)==258 and actual==set(expected) and all(same(ident(lib.joinpath(*module.split(".")).with_suffix(".olean")),oid) for module,oid in expected.items()))
check("original_runtime_authenticated",same(ident(P(m["lean_root"])/"bin/lean"),m["runtime"]["lean"]) and same(ident(m["checker"]),m["runtime"]["checker"]))
check("main14_excluded_no_compile_gate_invented","main14" not in s["module"].lower() and s["compile_invocations"]==0 and s["official_replay_invocations"]==0 and s["new_audit_stages"]==1)
details={"context_providers":len(ctx["providers"]),"context_member_count":len(files),"prior_receipts":len(receipt_checks),"overlay_objects":len(expected),"original_object":s["object"],"original_successful_stages":r["stages"][:2],"selected_audit":s["audit"]}
report={"schema":"p196.main12-audit-only-author-first.v1","checks":checks,"passed":sum(c["pass"] for c in checks),"total":len(checks),"details":details,"python_ast_only":True,"lean_parser_calls":0,"native_calls":0,"controller_executions":0,"automatic_retry":False,"main14_scope":None}
print(json.dumps(report,indent=2,sort_keys=True))

const validateReview = function(input,H){
 const records=[];const check=(id,ok)=>{records.push({id,passed:!!ok});if(!ok)throw Error(id);};
 const s=input.current.text,old=input.original,bindings=JSON.parse(input.bindings),context=JSON.parse(input.context),index=JSON.parse(input.index),runner=input.runner,wf=input.workflow;
 const manifest=input.projections.find(r=>r.name==="manifest.json"),registry=input.projections.find(r=>r.name==="registry.json");
 const mr=manifest.data,reg=registry.data.Completion38;
 check("current source pin",H.sha256(s)==="ac6cec4aab74ac5a7a0726b8672dc352e09b769da220257a2d0abe8f9e5aa3fa"&&H.utf8(s).length===36836);
 check("preserved predecessor pin",H.sha256(old)==="3739258a5b8d13cc7136f3f26acfdd9292d8bda81d52106298515b8076a93989");
 const guards=s.split("\n").filter(x=>x.includes(".anchor")&&x.trim().startsWith("require("));
 check("only two path guards",guards.length===2);
 let inverse=s;for(const line of guards)inverse=inverse.replace(line+"\n","");
 check("exact predecessor recovered",inverse===old);
 check("file guard rejects parent aliases",guards.some(x=>x.includes('p.anchor=="/" and ".." not in p.parts')));
 check("receipt guard rejects parent aliases",guards.some(x=>x.includes('receipts.anchor=="/" and ".." not in receipts.parts')));
 check("symlink guard retained",s.includes('for q in [p,*p.parents]: require(not q.is_symlink()')&&s.includes('for q in [receipts,*receipts.parents]: require(not q.is_symlink()'));
 check("fresh disjoint output retained",s.includes('require(not output.exists(),"Fresh output directory required")')&&s.includes('output!=source and output not in source.parents and source not in output.parents'));
 check("binding digest literal",H.sha256(input.bindings)==="07e93ae3874859e38a1457ed92da81ca7b8d07a58c99323abf94cc0b6f9ce99c"&&s.includes('BINDINGS_SHA="'+H.sha256(input.bindings)+'"'));
 check("exact actual context pin",H.sha256(input.context)==="3bbdb0ebe3702015f367a206515a1524acfe4640df4481549b31e03e65e2c826");
 check("exact actual index pin",H.sha256(input.index)===context.receipt_index_sha256&&context.receipt_index_sha256==="425eca98f612e95aa85fee0567b443e4e4ef26fc0eb3a5f8c8985f63e3a6a2e9");
 check("current runner pin",H.sha256(runner)===bindings.pins["published_controls/completion38_runner.py"]);
 check("current workflow pin",H.sha256(wf)===bindings.pins["workflow.yml.txt"]);
 check("native source manifest complete-byte pin",manifest.sha256===bindings.pins["published_sources/manifest.json"]);
 check("native registry complete-byte pin",registry.sha256===bindings.pins["published_sources/registry.json"]);
 check("fixed source scope",mr.accepted_count===509&&mr.new_module_count===41&&mr.endpoint_audit_count===97&&mr.targets.length===41);
 check("unchanged accepted core identity",mr.accepted509_core_sha256===bindings.pins["published_intake/accepted509_core.json"]);
 const literal=runner.match(/^REVIEWED_TARGET_ROWS = json\.loads\((.*)\)$/m);
 check("runner full target literal is present",!!literal);
 const rt=JSON.parse(JSON.parse(literal[1]));
 check("runner full rows equal current manifest",JSON.stringify(rt)===JSON.stringify(mr.targets));
 const endpoints=mr.targets.flatMap(r=>r.endpoints),names=mr.targets.map(r=>r.module);
 check("registry module order",JSON.stringify(reg.modules)===JSON.stringify(names));
 check("registry endpoint order",JSON.stringify(reg.endpoints)===JSON.stringify(endpoints));
 check("ninety-seven unique endpoint names",endpoints.length===97&&new Set(endpoints).size===97);
 const oldcore=JSON.parse(input.core);
 check("inherited exact509 core",H.sha256(input.core)===bindings.pins["published_intake/accepted509_core.json"]&&oldcore.pairs.length===509);
 const have=new Set(oldcore.pairs.map(r=>r.module));
 for(const row of mr.targets){
  check("selected module/path "+row.module,/^P196(?:\.[A-Za-z0-9_]+)+$/.test(row.module)&&row.target_source_path===row.module.replaceAll(".","/")+".lean");
  check("selected source metadata "+row.module,/^[0-9a-f]{64}$/.test(row.source_sha256)&&Number.isInteger(row.source_utf8_bytes)&&row.source_utf8_bytes>0&&!!row.provenance.kind);
  check("selected endpoint ownership "+row.module,row.endpoints.every(e=>reg.endpoint_modules[e]===row.module));
  check("selected topo/disjoint "+row.module,!have.has(row.module)&&row.imports.every(d=>!d.startsWith("P196.")||have.has(d)));
  have.add(row.module);
 }
 for(const [key,pinPath] of Object.entries({
 INTAKE_ADAPTER_SHA:"published_intake/intake_reuse509.py",INTAKE_REVIEW_SHA:"published_controls/intake_independent_review.json",
 SOURCE_REVIEW_SHA:"published_controls/source_interface_review.json",MANIFEST_SHA:"published_sources/manifest.json",
 REGISTRY_SHA:"published_sources/registry.json",SOURCE_TREE_BINDING_SHA:"published_controls/source_tree_binding.json",
 CUSTODY_ANNEX_SHA:"published_controls/original37_gate_custody_annex.json"})){
  check("runner/binding literal "+key,runner.includes(key+' = "'+bindings.pins[pinPath]+'"'));
 }
 check("workflow control pin",wf.includes('hashlib.sha256(raw).hexdigest()=="'+bindings.pins["published_controls/control_manifest.json"]+'"'));
 check("workflow original work name",wf.includes('p196_exact509_completion38'));
 check("fixed original attempt identity",context.run.id===bindings.run_id&&context.run.run_attempt===1&&context.run.head_sha===bindings.head_sha&&context.run.head_branch===bindings.branch);
 check("terminal job context",context.run.status==="completed"&&context.job.status==="completed"&&context.job.run_id===bindings.run_id&&context.job.id===160260892811);
 check("artifact context identity",context.artifact.workflow_run.id===bindings.run_id&&context.artifact.workflow_run.head_sha===bindings.head_sha&&context.artifact.name===bindings.artifact_name&&context.artifact.size_in_bytes===200608910);
 check("frame context identity",index.run_id===bindings.run_id&&index.job_id===context.job.id&&index.head_sha===bindings.head_sha&&index.original_job_log_sha256===context.original_job_log_sha256);
 check("complete indexed receipt names unique",index.frames.length===13&&new Set(index.frames.map(r=>r.name)).size===13);
 for(const row of input.projections.filter(r=>r.name.startsWith("new_proof_gate/")||r.name.startsWith("restored_original509/"))){
  const fr=index.frames.find(x=>x.name===row.name);check("retained context/frame metadata pin "+row.name,!!fr&&fr.sha256===row.sha256&&fr.bytes===row.bytes);
 }
 const intake=input.projections.find(r=>r.name==="new_proof_gate/intake.json").data;
 check("observed intake schema matches source",s.includes('i["schema"]=="'+intake.schema+'"')&&s.includes('i["status"]=="'+intake.status+'"'));
 const prep=input.projections.find(r=>r.name==="new_proof_gate/prepare_status.json").data;
 check("observed prepare fields match current runner",prep.exact_reused_pairs===509&&prep.new_modules===41&&prep.new_endpoints===97&&prep.intake_receipt_sha256===context.original_records.intake_sha256&&prep.plan_sha256===context.original_records.plan_sha256);
 const recovery=input.projections.find(r=>r.name==="restored_original509/recovery_receipt.json").data;
 check("restoration remains separate historical custody",recovery.accepted_source_compilations===3&&recovery.official_replays===0&&recovery.new_acceptances===0&&recovery.original_acceptance_revalidated_by_this_run===false);
 const snippets={
 "full manifest and plan row equality":'p["new_targets"]==targets and p["accepted"]==old',
 "accepted core projection exact":'project(old)==core["pairs"]',
 "passed target requires compile and replay":'[x["name"] for x in built["steps"]]==["compile","official_kernel_replay"]',
 "passed target source immutability":'built["source_unchanged"] is True',
 "passed target successful exits":'all(x["exit_code"]==0 for x in built["steps"])',
 "compile and imported audit equality":'observed==record["imported_endpoint_axioms"]==compile_axioms',
 "allowed axiom whitelist":'all(set(values)<=ALLOWED_AXIOMS for values in observed.values())',
 "passed object hash check":'pin=z.verify(obj,record["object_sha256"])',
 "only verified pass extends core":'accepted.append(accepted_row);new.append(accepted_row);have.add(name)',
 "actual dependency availability":'missing=[d for d in row["imports"] if d.startswith("P196.") and d not in have]',
 "failed active object excluded":'a.check("failed object excluded from active closure "+name,not z.has(obj))',
 "blocked no receipt or object":'"builder_receipt" not in record and not attempts and not z.has(obj)',
 "partial objects explicitly unaccepted":'outcome["partial_unaccepted_object"]={"member":obj,**pin,"accepted":False}',
 "quarantine explicitly unaccepted":'q["accepted"] is False',
 "all active objects accounted":'actual_objects==verified_objects|partial',
 "ordered inherited prefix retained":'accepted[:509]==old',
 "terminal aggregate agrees with original outcomes":'g["new_objects_checked"]==len(new)',
 "whole gate not inferred from individual passes":'(g["status"]=="PASSED")== (len(new)==41 and audits==97)',
 "frame set equals actual preserved ZIP set":'set(names)==expected',
 "stdout bytes equal ZIP bytes":'z.read(row["name"],row["sha256"])==raw',
 "single ZIP open call":'self.z=zipfile.ZipFile(path)',
 "whole archive hash required":'file_hash(archive)==c["artifact"]["sha256"]',
 "archive mutation check":'"original archive not mutated during validation"',
 "read and member budgets":'self.streamed<=self.bounds["max_streamed_bytes"]',
 "safe ZIP names":'safe_name(name);mode=x.external_attr>>16',
 "duplicate JSON rejection":'require(key not in out,"Duplicate JSON key: "+key)',
 "failure explicitly nonauthorizing":'"status":"FAILED_NO_ACCEPTANCE_AUTHORIZATION"',
 "PASS marker last":'a.flush_checks();a.report("review.json",result)',
 "new pass count derived":'"individual_passes":len(new)',
 "external context digest required":'raw=local_bytes(context_path,args.context_sha256)'
 };
 for(const [id,token]of Object.entries(snippets))check("source boundary: "+id,s.includes(token));
 check("source has no proof/network execution API",!/\bsubprocess\b|\bimportlib\b|\brequests\b|\burllib\b|\bexec\(|\beval\(|\bos\.system\b/.test(s));
 check("only one ZIP constructor",(s.match(/zipfile\.ZipFile\(/g)||[]).length===1);
 check("no fixed new pass count",[509,41,97].every(n=>bindings.counts[n]===undefined)&&!s.includes('"new_passes":5')&&!s.includes("len(new)==5"));
 return {schema:"p196-original38-acceptance-static-peer-data-validation/v1",status:"PASS",checks:records.length,records,execution_context:"CLOUD_V8_TEXT_AND_ALREADY_RETAINED_METADATA",candidate_imports:0,candidate_executions:0,archive_opens:0,compiler_calls:0,checker_calls:0,intake_calls:0,object_reads:0,acceptance_assessments:0};
};

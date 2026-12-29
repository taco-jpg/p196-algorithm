"use strict";
function verify(I,H,serde){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const canon=v=>JSON.stringify(v,(k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(n=>[n,x[n]])):x);
 const eq=(a,b)=>canon(a)===canon(b),J=JSON.parse,pin=(s,p)=>!!p&&eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const F=I.files,Rf=I.refs,E=I.metadata,R=J(Rf.result_origin.text),C=J(F["cases/run-52441050620/CASE.json"]),P=J(F["RECEIVE_PLAN.json"]),K=J(F["binding/REVIEW_CONTRACT.json"]),D=J(F["CONTROL_DELTA.json"]),S=J(F["STAGE_RECORD_BINDINGS.json"]),U=J(Rf.provider_union_origin.text),B=J(F["binding/ACTUAL_SOURCE_BINDING.json"]),IA=J(F["INPUT_AUTHORITY.json"]);
 ck("actual source commit tree parent",E.source.sha==="75e37b6784e695cd69ce05f8ddab8aca065ae58a"&&E.source.tree.sha==="f6936157d1d27503f2495e8b7a652920844f1f65"&&eq(E.source.parents.map(x=>x.sha),["398f739b0b65b4af42f54106b61d5cf44548b8f5"]));
 ck("actual documentary child",E.binding.sha==="e7b6ecd9d38192648f817e12af6d9ad095edd2b0"&&eq(E.binding.parents.map(x=>x.sha),[E.source.sha])&&K.reviewed_source_commit===E.source.sha);
 ck("actual binding identity",B.source_commit===E.source.sha&&B.source_tree===E.source.tree.sha&&B.preparation_subtree===E.coreTree.sha&&B.core_file_count===28&&B.source_parent===E.source.parents[0].sha);
 for(const[p,s]of Object.entries(F)){const x=E.leaves[p],h=H(s);ck("whole current leaf "+p,!!x&&x.sha===h.git_blob&&x.size===h.bytes);}
 for(const[id,r]of Object.entries(Rf)){ck("whole referenced text "+id,pin(r.text,r.pin)&&r.actual_sha===r.pin.git_blob&&typeof r.origin.commit==="string"&&typeof r.origin.path==="string");}
 ck("28 current core bindings",B.files.length===28&&B.files.every(x=>pin(F[x.path],x)));
 const manifest=J(F["CORE_MANIFEST.json"]);ck("27 nonrecursive manifest entries",manifest.files.length===27&&manifest.files.every(x=>pin(F[x.path],x)));
 function frames(label,before,after,fs){
  let s=before;const steps=[];
  for(const f of fs){const pieces=s.split(f.before);ck(label+" exact count "+f.id,pieces.length-1===f.count);let q=pieces[0],positions=[];for(const part of pieces.slice(1)){positions.push(q.length);q+=f.after+part;}steps.push({f,positions});s=q;}
  ck(label+" full forward",s===after);
  for(const {f,positions} of steps.reverse()){ck(label+" inverse spans "+f.id,positions.every(p=>s.slice(p,p+f.after.length)===f.after));for(const p of [...positions].reverse())s=s.slice(0,p)+f.before+s.slice(p+f.after.length);}
  ck(label+" full inverse",s===before);
 }
 frames("receiver",Rf["baseline/receive_originals.py"].text,F["receive_originals.py"],D.receiver.frames);
 frames("workflow",Rf["baseline/workflow_candidate.yml.txt"].text,F["workflow_candidate.yml.txt"],D.workflow.frames);
 const CD=J(F["CASE_CONSTRUCTION_DELTA.json"]);
 frames("ordinary metadata constructor",Rf["baseline/construction/build_case.cjs"].text,F["construction/build_case.cjs"],CD.frames);
 ck("11 receiver2 workflow9 constructor frames",D.receiver.frames.length===11&&D.workflow.frames.length===2&&CD.frames.length===9);
 function blocks(s){const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length)]));}
 const a=blocks(F["receive_originals.py"]),b=blocks(Rf["baseline/receive_originals.py"].text);
 ck("25 callable bodies21 literal",Object.keys(a).length===25&&eq(Object.keys(a).filter(n=>a[n]===b[n]),D.callable_comparison.literal_names)&&D.callable_comparison.literal_names.length===21);
 ck("four bounded changed callable bodies",eq(Object.keys(a).filter(n=>a[n]!==b[n]),["review_gate","publish_group","publish_batch","main"]));
 for(const x of D.callable_comparison.full_body_pins)ck("full callable pins "+x.name,pin(a[x.name],x.after)&&pin(b[x.name],x.before)&&x.literal===(a[x.name]===b[x.name]));
 for(const name of ["validate_originals.py","NativeGate.stage.py.txt","construction/serialization.cjs"])ck("literal reviewed mechanism "+name,F[name]===Rf["baseline/"+name].text);
 ck("stage literal in executed controller",Rf.current_controller_origin.text.includes(F["NativeGate.stage.py.txt"]));
 const prior=J(Rf["baseline-control"].text);ck("accepted current R187 source control reused",prior.status==="PASS"&&prior.source_commit==="74d78da0ea4ef1f75e10a612f5e28f09805f3634"&&prior.checks_failed===0&&prior.checks_passed===338);
 ck("saved408/0 partial result",R.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&R.transcript_valid===true&&R.checks_passed===408&&R.checks_failed===0&&R.accepted_module_count===3&&R.accepted_endpoint_count===5);
 ck("exact actual native identity",eq(R.identity,{head:"1c2bb6e67900dda03562770d2e782f2e372e751b",run_id:52441050620,job_id:162223920662,run_attempt:1}));
 ck("full failure partition preserved",C.original_conclusion==="failure"&&C.full_cohort_acceptance_present===false&&eq(C.original_partition,R.partition)&&R.partition.failed.length===1&&R.partition.unattempted.length===2&&R.native_stage_count===10);
 ck("three verified accepted only",C.providers.length===3&&eq(C.providers.map(x=>x.module),R.verified_accepted_modules)&&eq(R.verified_accepted_modules,R.partition.accepted)&&C.providers.every((x,i)=>x.original_target_index===i+1));
 ck("full original six target scope literal",F["cases/run-52441050620/ORIGINAL_SCOPE.json"]===Rf.original_scope_origin.text&&eq(C.original_scope,J(Rf.original_scope_origin.text))&&C.original_scope.targets.length===6&&pin(Rf.original_scope_origin.text,C.original_scope_pin));
 ck("full inventory literal",F["FULL_TYPE_INVENTORY.json"]===Rf.full_type_inventory_origin.text);
 ck("one current archive identity",C.original.artifact_id===18111336642&&C.original.run_id===52441050620&&C.original.job_id===162223920662&&C.original.run_attempt===1&&C.original.head===R.identity.head&&C.original.zip_bytes===12002240&&C.original.zip_sha256==="06a6003ad08621ea8346995c3295f4125ac6bf2e0bf82664b8aa4bdfdbf66a27"&&C.original.tar_bytes===12046818&&C.original.tar_sha256==="1f2c49f509fc1cb381b30a84b116094df1c959022e65ad1ebe921bbae506dc17");
 const cat=J(Rf.artifact_metadata_authority.text),ar=(cat.artifacts||cat).find(x=>x.id===18111336642);
 ck("saved original artifact catalog exact",F["ARTIFACT_CATALOG.json"]===Rf.artifact_metadata_authority.text&&ar&&!ar.expired&&ar.size_in_bytes===C.original.zip_bytes&&ar.digest==="sha256:"+C.original.zip_sha256&&ar.workflow_run.head_sha===C.original.head);
 ck("saved receipt request literal",F["RECEIPT_REQUEST.json"]===Rf.receipt_request_authority.text);
 ck("141 retained object context",U.providers.length===141&&C.original_old_module_count===141&&Object.keys(C.expected_old_objects).length===141&&eq(C.expected_old_objects,R.complete_expected_old_objects));
 const available={};for(const p of U.providers){available[p.module]={source:{bytes:p.source.bytes,sha256:p.source.sha256},object:{bytes:p.object.bytes,sha256:p.object.sha256}};ck("retained object "+p.module,eq(available[p.module].object,C.expected_old_objects[p.module]));}
 const selected=serde.stageRecords(Rf.result_origin.text).records.filter(x=>C.providers.some(p=>p.module===x.record.module));
 ck("9 receipts90 original numeric tokens",selected.length===9&&selected.reduce((n,x)=>n+x.numbers.length,0)===90&&S.original_numeric_token_count===90);
 let known=0,direct=0,epCount=0;const names=[];
 for(const [i,p]of C.providers.entries()){
  const short=p.module.split(".").pop(),s=F["cases/run-52441050620/sources/"+short+".lean.txt"],audit=F["cases/run-52441050620/audits/"+short+".lean.txt"],record=R.accepted.find(x=>x.module===p.module);
  ck(short+" exact accepted record",eq(p.accepted_record,record)&&eq(C.original_accepted_records[i],record)&&eq(p.object,record.object)&&p.accepted_key===null);
  ck(short+" exact source audit origin",pin(s,p.source)&&pin(audit,p.audit)&&s===Rf["target"+(i+1)+"/source"].text&&audit===Rf["target"+(i+1)+"/audit"].text);
  ck(short+" complete accepted interface",eq(p.full_type,R.full_type_inventory.modules.find(x=>x.module===p.module))&&eq(p.endpoints,p.full_type.endpoints));
  ck(short+" direct imports",eq(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),p.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
  for(const dep of p.imports){direct++;ck(short+" full direct pair "+dep,eq(p.direct_dependency_pins[dep],available[dep])&&eq(Object.keys(p.direct_dependency_pins[dep]).sort(),["object","source"]));}
  for(const ep of p.endpoints){epCount++;const raw=p.full_type.raw_public_types[ep],name=ep.split(".").pop(),start=s.indexOf("theorem "+name);
   ck("literal public type "+ep,start>=0&&s.slice(start+("theorem "+name).length,s.indexOf(":= by",start))===raw);
   ck("full imported type and callers "+ep,p.full_type.raw_expanded_types[ep]===raw&&audit.includes(raw)&&audit.includes("exact "+ep+" "+p.full_type.argument_order[ep].join(" "))&&p.full_type.argument_order[ep].length===p.full_type.explicit_argument_counts[ep]);
   ck("recorded standard axioms "+ep,record.observed_axioms[ep].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  }
  for(const st of selected.filter(x=>x.record.module===p.module)){
   const receipt=record.stage_receipts.find(x=>x.name===st.name),sp=S.serialized_record_pins.find(x=>x.name===st.name);
   ck("saved complete receipt "+st.name,eq(st.record,p.saved_stage_records.find(x=>x.kind===st.record.kind))&&!Object.hasOwn(st.record,"name")&&st.record.status==="PASS"&&st.record.returncode===0);
   ck("original receipt hash "+st.name,pin(st.serialized,sp)&&H(st.serialized).sha256===receipt.sha256&&receipt.status==="PASS");
   ck("object only receipt dependencies "+st.name,eq(st.record.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available[dep].object]))));
   known+=H(st.serialized).bytes;
  }
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+H(serde.pyDump(record)).bytes;
  names.push(...Object.values(p.member_paths));available[p.module]={source:{bytes:p.source.bytes,sha256:p.source.sha256},object:p.object};
 }
 names.push(...Object.values(C.shared_member_paths));
 ck("four direct pairs five APIs24 selected members",direct===4&&epCount===5&&names.length===24&&new Set(names).size===24);
 ck("third receives first two accepted providers",eq(C.providers[2].imports,C.providers.slice(0,2).map(x=>x.module)));
 ck("exact selected bound",known===7016112&&C.limits.max_selected_total_bytes===known+3*1048576&&C.limits.max_selected_total_bytes===10161840);
 ck("exact transfer and extraction caps",C.limits.max_zip_bytes===12002240&&C.limits.max_tar_gzip_bytes===12046818&&C.limits.max_object_bytes===3504416&&C.limits.max_total_uncompressed_bytes===134217728);
 ck("closed original parser",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1");
 ck("archive remains unrequested0",C.archive_latch.owner==="Root95"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.archive_latch.state==="UNREQUESTED0");
 ck("one group3 modules5 endpoints",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===5&&P.selected_member_count===24&&eq(P.module_order,C.providers.map(x=>x.module)));
 ck("inactive6 activation fields",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 for(const[p,v]of Object.entries(P.input_pins))ck("frozen complete input "+p,pin(F[p],v));
 ck("current program plan workflow pins",pin(F["receive_originals.py"],K.receiver_pin)&&pin(F["validate_originals.py"],K.validator_pin)&&pin(F["workflow_candidate.yml.txt"],K.workflow_pin)&&pin(F["RECEIVE_PLAN.json"],K.prepared_plan_pin));
 const prog=F["receive_originals.py"],wf=F["workflow_candidate.yml.txt"];
 const guards={
 "six activation fields":'changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")',
 "two distinct reviewers":'require(len(reviewers) == 2, "Distinct non-author controls")',
 "current author excluded":'report["reviewer"] != "V1 /root/v1_minimal_review"',
 "latch persisted before transfer":'record_state()\n    archive_path = work / "ORIGINAL_ARTIFACT.zip"',
 "single original transfer":'with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True) as stream:',
 "regular members only":'item.isfile() and not item.issparse() and not item.linkname',
 "additive publication":'require(tree_lookup(base_tree, path, cache) is None, "Receiving publication would overwrite")',
 "restricted writes":'suffix in ("git/blobs", "git/trees", "git/commits")',
 "failure evidence":'STATE["status"] = "FAILED_NO_AUTOMATIC_RETRY"',
 "attempt1":'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'
 };for(const[n,s]of Object.entries(guards))ck("required guard "+n,prog.includes(s));
 ck("one download no native or refs",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0&&prog.split('with api("actions/artifacts/"').length===2);
 ck("push-only preflight and failure upload",wf.includes("  push:\n")&&!wf.includes("workflow_dispatch")&&wf.includes("persist-credentials: false")&&wf.includes("python3 -m py_compile")&&wf.includes("if: always()"));
 ck("original observed accounting separate",IA.external_accounting.original_acquisitions===1&&IA.external_accounting.wrapper_entries===1&&IA.external_accounting.generic_validator_entries===1&&IA.author_accounting_current_receiver_preparation.archive_requests===0);
 ck("future144 only after custody",IA.original_old_module_count===141&&IA.prospective_received_provider_count===144);
 return{schema:"root95-three-accepted-receiver-current-control-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Source-control and saved ordinary metadata only. Literal mechanisms reuse the previously accepted R187 control. No receiver, validator, case constructor, original transcript parser, native process, archive, original endpoint, accepted proof or historical suite was executed."};
}
module.exports={verify};

"use strict";
function verify(input,H,serde){
 const checks=[];const ok=(id,condition,detail)=>checks.push({id,pass:!!condition,...(detail===undefined?{}:{detail})});
 const F=input.files,B=input.baseline,R=input.refs,M=input.metadata;
 const J=n=>JSON.parse(F[n]),P=J("RECEIVE_PLAN.json"),C=J("cases/run-52441050620/CASE.json"),D=J("CONTROL_DELTA.json"),CD=J("CASE_CONSTRUCTION_DELTA.json");
 const I=J("INPUT_AUTHORITY.json"),T=J("FULL_TYPE_INVENTORY.json"),SB=J("STAGE_RECORD_BINDINGS.json"),AB=J("binding/ACTUAL_SOURCE_BINDING.json"),CON=J("binding/REVIEW_CONTRACT.json");
 const result=JSON.parse(R.result),union=JSON.parse(R.union),scope=JSON.parse(R.scope),meta=JSON.parse(R.metadata),inv=JSON.parse(R.invocation);
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pair=p=>({bytes:p.bytes,sha256:p.sha256});
 const moduleNames=["NineFifteenOneTenIncoming","NineSevenTwelveSmallFourthObstruction","NineFifteenOneTenGrowingSelection"].map(x=>"P196.Actual196NongrowthAdjacency."+x);
 const id={head:"1c2bb6e67900dda03562770d2e782f2e372e751b",run_id:52441050620,job_id:162223920662,run_attempt:1};
 for(const e of input.references){const text=e.kind==="current"?F[e.key]:e.kind==="baseline"?B[e.key]:R[e.key];const p=H(text);ok("whole-input:"+e.kind+":"+e.key,eq(p,e.pin)&&p.git_blob===e.actual_blob);}
 for(const[k,name]of [["result","result_origin"],["union","provider_union_origin"],["scope","original_scope_origin"],["controller","current_controller_origin"],["runtimeClosure","current_runtime_closure_origin"],["invocation","invocation_origin"]])ok("current-authority-origin:"+k,eq(H(R[k]),pairPin(I[name])));
 ok("source-commit",M.source.sha==="75e37b6784e695cd69ce05f8ddab8aca065ae58a"&&M.source.tree.sha==="f6936157d1d27503f2495e8b7a652920844f1f65");
 ok("source-parent",eq(M.source.parents.map(x=>x.sha),["398f739b0b65b4af42f54106b61d5cf44548b8f5"]));
 ok("binding-parent",M.binding.sha==="e7b6ecd9d38192648f817e12af6d9ad095edd2b0"&&eq(M.binding.parents.map(x=>x.sha),[M.source.sha]));
 const chain=[["sourceRoot","research","sourceResearch"],["sourceResearch","checkpoints","sourceCheckpoints"],["sourceCheckpoints","serotine95-receive-low-high-return-three-original","coreTree"],["sourceRoot",".github","sourceGithub"],["sourceGithub","workflows","sourceWorkflows"]];
 for(const[a,name,b]of chain){const t=M[a],u=M[b],rows=t.tree.filter(x=>x.path===name);ok("actual-tree-edge:"+a+"/"+name,t.truncated===false&&u.truncated===false&&rows.length===1&&rows[0].type==="tree"&&rows[0].mode==="040000"&&rows[0].sha===u.sha);}
 ok("actual-core-sha",M.coreTree.sha==="cefda4439c3bad94afc18f4d289217530e5cf067");
 const leaves=M.coreTree.tree.filter(x=>x.type==="blob");
 ok("core-count",leaves.length===28&&AB.files.length===28&&AB.core_file_count===28);
 for(const e of AB.files){const leaf=leaves.find(x=>x.path===e.path);ok("source-leaf:"+e.path,leaf&&leaf.mode==="100644"&&leaf.sha===e.git_blob&&leaf.size===e.bytes&&eq(H(F[e.path]),{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob}));}
 for(const e of M.bindingDirectory){const key="binding/"+e.name;ok("binding-leaf:"+e.name,H(F[key]).git_blob===e.sha&&H(F[key]).bytes===e.size);}
 ok("source-binding",AB.source_commit===M.source.sha&&AB.source_tree===M.source.tree.sha&&AB.preparation_subtree===M.coreTree.sha&&AB.author==="V1 /root/v1_minimal_review");
 ok("contract-current",CON.reviewed_source_commit===M.source.sha&&CON.report_schema==="p196-one-bundle-low-high-return-three-receiver-control-review-v1"&&CON.two_distinct_non_author_reviewers_required===true);
 ok("contract-four-pins",eq(H(F["receive_originals.py"]),CON.receiver_pin)&&eq(H(F["validate_originals.py"]),CON.validator_pin)&&eq(H(F["workflow_candidate.yml.txt"]),CON.workflow_pin)&&eq(H(F["RECEIVE_PLAN.json"]),CON.prepared_plan_pin));
 const prior=JSON.parse(B["CONTROL_REVIEW.json"]);
 ok("reuse-completed-control",prior.status==="PASS"&&prior.source_commit==="74d78da0ea4ef1f75e10a612f5e28f09805f3634"&&prior.checks_failed===0&&prior.checks_passed===338);
 for(const [label,file,frames]of [["receiver","receive_originals.py",D.receiver.frames],["workflow","workflow_candidate.yml.txt",D.workflow.frames],["constructor","construction/build_case.cjs",CD.frames]]){
  let value=B[file];
  for(const f of frames){const n=value.split(f.before).length-1;ok("frame-count:"+label+":"+f.id,n===f.count);value=value.split(f.before).join(f.after);}
  ok("complete-forward-delta:"+label,value===F[file]);
  for(const f of frames.slice().reverse())value=value.split(f.after).join(f.before);
  ok("complete-inverse-delta:"+label,value===B[file]);
 }
 ok("delta-sizes",D.receiver.frames.length===11&&D.workflow.frames.length===2&&CD.frames.length===9);
 for(const file of ["validate_originals.py","NativeGate.stage.py.txt","construction/serialization.cjs"])ok("literal:"+file,F[file]===B[file]);
 ok("literal-current-producer",R.controller.includes(F["NativeGate.stage.py.txt"])&&R.controller.includes(SB.original_record_function.text)&&eq(H(SB.original_record_function.text),SB.original_record_function.pin));
 const defs=text=>{const ms=[...text.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length)]));};
 const before=defs(B["receive_originals.py"]),after=defs(F["receive_originals.py"]);
 ok("callable-count",Object.keys(before).length===25&&Object.keys(after).length===25);
 const literal=Object.keys(before).filter(n=>before[n]===after[n]),changed=Object.keys(before).filter(n=>before[n]!==after[n]);
 ok("literal-21",eq(literal,D.callable_comparison.literal_names)&&literal.length===21);
 ok("changed-4",eq(changed,["review_gate","publish_group","publish_batch","main"]));
 for(const row of D.callable_comparison.full_body_pins)ok("callable-pins:"+row.name,eq(H(before[row.name]),row.before)&&eq(H(after[row.name]),row.after)&&(before[row.name]===after[row.name])===row.literal);
 ok("unarmed-plan",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 ok("activation-field-list",eq(D.unchanged_six_activation_fields,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]));
 ok("activation-fields-enforced",F["receive_originals.py"].includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ok("author-excluded",F["receive_originals.py"].includes('report["reviewer"] != "V1 /root/v1_minimal_review"')&&F["receive_originals.py"].includes('require(len(reviewers) == 2'));
 for(const path of P.forbidden_active_workflows)ok("inactive-workflow:"+path,!M.sourceWorkflows.tree.some(x=>".github/workflows/"+x.path===path));
 ok("current-workflow-unarmed",!M.sourceWorkflows.tree.some(x=>".github/workflows/"+x.path===P.workflow_path));
 for(const[k,p]of Object.entries(P.input_pins))ok("current-plan-pin:"+k,eq(H(F[k]),p));
 ok("plan-case",P.cases.length===1&&P.cases[0].case_id==="run-52441050620"&&eq(P.cases[0].pin,H(F[P.cases[0].path])));
 ok("exact-counts",P.group_count===1&&P.selected_module_count===3&&P.selected_member_count===24&&P.full_endpoint_count===5&&C.providers.length===3&&C.selected_member_count===24);
 ok("module-order",eq(P.module_order,moduleNames)&&eq(C.providers.map(x=>x.module),moduleNames)&&eq(result.verified_accepted_modules,moduleNames));
 ok("identity",eq(result.identity,id)&&eq(I.native_identity,{...id,event:"push"})&&eq(inv.identity,id));
 ok("original-run",meta.run.id===id.run_id&&meta.run.head_sha===id.head&&meta.run.run_attempt===1&&meta.run.status==="completed"&&meta.run.conclusion==="failure");
 ok("original-job",meta.job.id===id.job_id&&meta.job.run_id===id.run_id&&meta.job.status==="completed"&&meta.job.conclusion==="failure");
 ok("saved-result-status",result.transcript_valid===true&&result.checks_failed===0&&result.checks_passed===408&&result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
 ok("actual-partial-only",result.accepted_module_count===3&&result.accepted_endpoint_count===5&&result.full_cohort_native_acceptance===false&&C.full_cohort_acceptance_present===false&&C.original_conclusion==="failure");
 ok("exact-six-partition",eq(C.original_partition,result.partition)&&eq(C.original_partition.accepted,moduleNames)&&C.original_partition.failed.length===1&&C.original_partition.unattempted.length===2&&C.original_partition.incomplete_unaccepted.length===0);
 ok("failed-stage-not-selected",result.failed_stages.length===1&&result.stages.length===10&&result.stages[9].name==="04-compile"&&result.stages[9].status==="FAILED"&&SB.unselected_failed_stage==="04-compile");
 ok("original-six-scope",scope.targets.length===6&&eq(C.original_scope,scope)&&F["cases/run-52441050620/ORIGINAL_SCOPE.json"]===R.scope&&eq(C.original_scope_pin,H(R.scope)));
 ok("current-type-inventory",eq(T,result.full_type_inventory)&&T.modules.length===6&&T.new_endpoint_count===15);
 ok("original-source-packet",C.original_source_packet_commit==="3522995eb1e6e83402eb7e692ba7d050cfd4e673");
 ok("old-object-count",union.providers.length===141&&Object.keys(C.expected_old_objects).length===141&&result.retained_provider_count===141&&C.original_old_module_count===141);
 const available={};
 for(const p of union.providers){available[p.module]={source:pair(p.source),object:pair(p.object)};ok("retained-original-object:"+p.module,eq(pair(p.object),C.expected_old_objects[p.module])&&eq(pair(p.object),result.complete_expected_old_objects[p.module]));}
 const ser=serde.stageRecords(R.result),selected=ser.records.filter(x=>moduleNames.includes(x.record.module));
 ok("nine-selected-records",selected.length===9&&selected.every(x=>x.record.status==="PASS")&&selected.reduce((n,x)=>n+x.numbers.length,0)===90&&SB.original_numeric_token_count===90);
 const caseNumeric=serde.parseNumbers(F["cases/run-52441050620/CASE.json"]).numbers;
 const selectedCaseNumeric=caseNumeric.filter(x=>x.path[0]==="providers"&&x.path[2]==="saved_stage_records");
 ok("case-exact-90-number-tokens",selectedCaseNumeric.length===90);
 for(let pi=0;pi<C.providers.length;pi++){const rs=selected.filter(x=>x.record.module===C.providers[pi].module);for(let si=0;si<rs.length;si++){const observed=selectedCaseNumeric.filter(x=>x.path[1]===pi&&x.path[3]===si).map(x=>({path:x.path.slice(4),token:x.token}));const tokenMap=xs=>Object.fromEntries(xs.map(x=>[JSON.stringify(x.path),x.token]));ok("case-number-token-fidelity:"+pi+":"+si,eq(tokenMap(observed),tokenMap(rs[si].numbers)));}}
 const allpaths=Object.values(C.shared_member_paths),fullInterfaces=[];let known=0,edges=0,endpointCount=0;
 for(let i=0;i<C.providers.length;i++){
  const p=C.providers[i],target=scope.targets[i],short=p.module.split(".").pop(),source=F["cases/run-52441050620/sources/"+short+".lean.txt"],audit=F["cases/run-52441050620/audits/"+short+".lean.txt"],ar=result.accepted[i],n=String(i+1).padStart(2,"0");
  ok("provider-order:"+short,p.original_target_index===i+1&&p.module===target.module&&p.module===ar.module);
  ok("full-current-source-audit:"+short,eq(H(source),p.source)&&eq(H(audit),p.audit)&&p.source.sha256===target.source_sha256&&p.audit.sha256===target.audit_sha256);
  ok("accepted-record:"+short,eq(p.accepted_record,ar)&&eq(ar,C.original_accepted_records[i])&&ar.status==="STANDALONE_ACCEPTED_MODULE"&&ar.source_commit===id.head&&ar.original_source_packet_commit===C.original_source_packet_commit&&eq(p.object,ar.object)&&ar.source_sha256===p.source.sha256&&ar.source_bytes===p.source.bytes);
  ok("complete-full-types:"+short,eq(p.full_type,T.modules.find(x=>x.module===p.module))&&eq(p.full_type, result.full_type_inventory.modules.find(x=>x.module===p.module))&&eq(p.endpoints,ar.endpoints));
  const imports=source.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  ok("direct-imports:"+short,eq(imports,p.imports)&&eq(imports,target.imports)&&new Set(imports).size===imports.length&&eq(Object.keys(p.direct_dependency_pins).sort(),imports.slice().sort()));
  for(const dep of imports){edges++;ok("complete-dependency-pair:"+short+":"+dep,!!available[dep]&&eq(p.direct_dependency_pins[dep],available[dep])&&eq(Object.keys(p.direct_dependency_pins[dep]).sort(),["object","source"]));}
  ok("axioms:"+short,eq(Object.keys(ar.observed_axioms).sort(),p.endpoints.slice().sort())&&Object.values(ar.observed_axioms).every(a=>new Set(a).size===a.length&&a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  ok("no-authority-promotion:"+short,p.accepted_key===null&&ar.trace===null&&ar.canonical_replay_key===null&&ar.canonical_verifier_invoked===false&&ar.ledger_written===false&&ar.old_module_builds===0&&ar.old_module_replays===0&&ar.old_mathematical_credit===0);
  for(const ep of p.endpoints){endpointCount++;const ft=p.full_type,raw=ft.raw_public_types[ep],expanded=ft.raw_expanded_types[ep],args=ft.argument_order[ep],name=ep.split(".").pop();
   ok("raw-source-type:"+name,source.includes("theorem "+name+raw+":= by"));
   ok("raw-audit-type:"+name,audit.includes("example"+expanded+":= by"));
   ok("full-public-audit-type:"+name,raw.trim()===ft.full_public_types[ep]&&expanded.trim()===ft.full_expanded_types[ep]&&ft.full_public_types[ep]===ft.full_expanded_types[ep]);
   ok("caller-order:"+name,args.length===ft.explicit_argument_counts[ep]&&audit.includes("exact "+ep+" "+args.join(" "))&&audit.includes("#print axioms "+ep));
   fullInterfaces.push({module:p.module,endpoint:ep,raw_public_type_bytes:H(raw).bytes,raw_expanded_type_bytes:H(expanded).bytes,argument_order:args,explicit_argument_count:args.length});
  }
  const prefix="actual-target-files/"+p.module.replaceAll(".","/");
  const expected={source:prefix+".lean",object:prefix+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/"+n+"-compile.json",replay_receipt:"stages/"+n+"-replay.json",audit_receipt:"stages/"+n+"-audit.json"};
  ok("seven-exact-paths:"+short,eq(p.member_paths,expected));allpaths.push(...Object.values(p.member_paths));
  const records=selected.filter(x=>x.record.module===p.module);ok("three-saved-records:"+short,records.length===3&&eq(records.map(x=>x.record),p.saved_stage_records));
  const objectsBefore=Object.fromEntries(scope.targets.map((t,j)=>[t.module,j<i?C.providers[j].object:null]));const objectsAfter={...objectsBefore,[p.module]:p.object};
  for(let j=0;j<records.length;j++){const st=records[j],rec=st.record,receipt=ar.stage_receipts[j],pin=H(st.serialized),kind=["compile","replay","audit"][j];
   ok("receipt-original-hash:"+st.name,st.name===n+"-"+kind&&pin.sha256===receipt.sha256&&receipt.status==="PASS"&&eq(pin,SB.serialized_record_pins.find(x=>x.name===st.name)&&pairPin(SB.serialized_record_pins.find(x=>x.name===st.name))));
   ok("receipt-identity:"+st.name,rec.module===p.module&&rec.kind===kind&&rec.status==="PASS"&&rec.returncode===0&&rec.failure===null&&rec.warning_seen===false&&rec.timed_out===false&&rec.interrupted===false);
   ok("receipt-context:"+st.name,rec.dependency_context_sha256===C.dependency_context_sha256&&eq(rec.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,available[d].object]))));
   ok("whole-source-maps:"+st.name,eq(rec.source_hashes_before,Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256])))&&eq(rec.source_hashes_after,rec.source_hashes_before));
   ok("same-object-maps:"+st.name,eq(rec.object_hashes_before,kind==="compile"?objectsBefore:objectsAfter)&&eq(rec.object_hashes_after,objectsAfter));
   known+=pin.bytes;
  }
  const acceptedText=serde.pyDump(ar);const ap=SB.serialized_accepted_record_pins.find(x=>x.module===p.module);
  ok("accepted-record-serialization:"+short,!!ap&&eq(H(acceptedText),pairPin(ap)));
  known+=H(acceptedText).bytes+p.source.bytes+p.audit.bytes+p.object.bytes;
  available[p.module]={source:pair(p.source),object:pair(p.object)};
 }
 function pairPin(x){return{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
 ok("four-complete-edges",edges===4);
 ok("five-full-interfaces",endpointCount===5);
 ok("exact-24-member-set",allpaths.length===24&&new Set(allpaths).size===24&&allpaths.every(x=>!x.startsWith("/")&&!x.split("/").some(y=>[".","..",""].includes(y))&&!x.includes("\\")));
 ok("exact-shared-members",eq(C.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 ok("known-selected-bound",known===7016112&&C.limits.max_selected_total_bytes===known+3*1048576&&C.limits.max_selected_total_bytes===10161840);
 ok("maximum-object-bound",C.limits.max_object_bytes===3504416&&C.limits.max_object_bytes===Math.max(...C.providers.map(p=>p.object.bytes)));
 const oldCase=JSON.parse(B["cases/run-52428315379/CASE.json"]);
 for(const k of ["max_metadata_bytes","max_total_uncompressed_bytes","max_tar_members","max_zip_members"])ok("literal-resource-cap:"+k,C.limits[k]===oldCase.limits[k]);
 const art=J("ARTIFACT_METADATA.json"),catalog=J("ARTIFACT_CATALOG.json"),req=J("RECEIPT_REQUEST.json");
 ok("single-selected-artifact",art.id===18111336642&&eq(art,catalog.artifacts.find(x=>x.id===18111336642))&&eq(art,req.outer_artifact)&&eq(art,I.selected_artifact));
 ok("exact-outer-pin",C.original.artifact_id===art.id&&C.original.artifact_name===art.name&&C.original.zip_bytes===12002240&&C.original.zip_sha256==="06a6003ad08621ea8346995c3295f4125ac6bf2e0bf82664b8aa4bdfdbf66a27"&&art.size_in_bytes===C.original.zip_bytes&&art.digest==="sha256:"+C.original.zip_sha256);
 ok("exact-inner-pin",C.original.tar_bytes===12046818&&C.original.tar_sha256==="1f2c49f509fc1cb381b30a84b116094df1c959022e65ad1ebe921bbae506dc17"&&C.original.tar_member===result.original_inner_bundle.member&&C.original.tar_bytes===result.original_inner_bundle.bytes&&C.original.tar_sha256===result.original_inner_bundle.sha256);
 ok("case-original-identity",C.original.run_id===id.run_id&&C.original.job_id===id.job_id&&C.original.run_attempt===1&&C.original.head===id.head&&art.workflow_run.head_sha===id.head);
 ok("closed-original-parser",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1"&&inv.wrapper_invocations===1&&inv.generic_invocations===1&&inv.one_shot_closed===true);
 ok("new-archive-unspent",eq(C.archive_latch.maximum_requests,1)&&C.archive_latch.requests===0&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.owner==="Root95");
 ok("runtime-literal",eq(C.runtime,oldCase.runtime)&&eq(J("RUNTIME_AUTHORITY.json").contents,JSON.parse(R.runtimeClosure)));
 ok("runtime-producer-pins",C.runtime.checker_sha256===result.declared_checker_sha256&&C.runtime.lean_sha256===JSON.parse(R.runtimeClosure).toolchain.lean.sha256);
 ok("output-prefix",C.output_prefix===P.output_prefix+"/run-52441050620"&&P.output_prefix==="research/checkpoints/serotine95-received-low-high-return-three-original");
 ok("runtime-no-new-processes",P.native_processes===0&&P.accepted_proof_replays===0&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 const review=after.review_gate,receive=after.receive,api=after.api;
 ok("persist-before-one-transfer",receive.indexOf('record_state()')<receive.indexOf('with api("actions/artifacts/"')&&receive.includes('"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1'));
 ok("transfer-once",(receive.match(/with api\("actions\/artifacts\//g)||[]).length===1&&!receive.includes("retry("));
 ok("strict-regular-extraction",receive.includes('item.isfile() and not item.issparse() and not item.linkname')&&receive.includes('require(set(members) == set(wanted)')&&receive.includes('original["tar_sha256"]'));
 ok("additive-no-ref",api.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&after.publish_files.includes('tree_lookup(base_tree, path, cache) is None'));
 ok("no-proof-process",!F["receive_originals.py"].includes("subprocess.Popen")&&!F["receive_originals.py"].includes("lean4checker")&&!F["receive_originals.py"].includes("/logs"));
 ok("strict-workflow",F["workflow_candidate.yml.txt"].includes("persist-credentials: false")&&F["workflow_candidate.yml.txt"].includes("timeout-minutes: 12")&&F["workflow_candidate.yml.txt"].includes("ulimit -v 1048576")&&F["workflow_candidate.yml.txt"].includes("ulimit -t 180")&&F["workflow_candidate.yml.txt"].includes("timeout --signal=TERM --kill-after=10s 600")&&!F["workflow_candidate.yml.txt"].includes("workflow_dispatch"));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-r202-recovery-current-source-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,full_interfaces:fullInterfaces,known_selected_bytes:known,selected_pass_receipts:selected.map(x=>({name:x.name,pin:H(x.serialized),original_number_count:x.numbers.length})),operations:{original_endpoint:0,transcript_parser:0,receiver:0,validator:0,case_constructor:0,archive:0,native:0,ref:0}};
}
module.exports={verify};

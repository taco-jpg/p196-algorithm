"use strict";
// Current R198 source/data control only. Never loads or invokes receiver, validator, parser, Lean or an author checker.
function checkControl(input,H,U) {
 const checks=[],check=(name,ok,detail)=>checks.push({name,pass:ok===true,...(detail===undefined?{}:{detail})});
 const eq=(n,a,b)=>check(n,U.equal(a,b)), J=s=>JSON.parse(s),pair=p=>({bytes:p.bytes,sha256:p.sha256});
 const F=input.current,V=input.refs,c=input.identity,B=J(input.binding["binding/ACTUAL_SOURCE_BINDING.json"]),K=J(input.binding["binding/REVIEW_CONTRACT.json"]);
 const C=J(F["cases/run-52428315379/CASE.json"]),P=J(F["RECEIVE_PLAN.json"]),D=J(F["CONTROL_DELTA.json"]),A=J(F["INPUT_AUTHORITY.json"]),S=J(V["original-scope"]),R=J(V.result),T=J(F["FULL_TYPE_INVENTORY.json"]),U139=J(V["runtime/PROVIDER_UNION139.json"]),SB=J(F["STAGE_RECORD_BINDINGS.json"]),Scope=J(F["PREPARATION_SCOPE.json"]),AT=J(F["ARTIFACT_METADATA.json"]),Catalog=J(V["artifact-catalog"]);
 const M=input.metadata,core=J(M.core_commit),bind=J(M.binding_commit),author=J(M.author_commit),final=J(M.author_final_commit),coreTree=J(M.core_tree),finalTree=J(M.author_final_tree);
 eq("actual.core",core.sha,c.core);eq("actual.core-tree",core.tree.sha,c.tree);eq("actual.core-parent",core.parents.map(x=>x.sha),["d4e27c3ec745f4c09cc63de8ed27eed2cd4baa45"]);
 eq("actual.binding-parent",bind.parents.map(x=>x.sha),[c.core]);eq("actual.binding-sha",bind.sha,c.binding);
 eq("actual.author-parent",author.parents.map(x=>x.sha),[c.binding]);eq("actual.author-sha",author.sha,c.author);
 eq("actual.final-parent",final.parents.map(x=>x.sha),[c.author]);eq("actual.final-sha",final.sha,c.final);eq("actual.final-tree",final.tree.sha,c.final_tree);
 eq("actual.core-subtree",coreTree.sha,c.subtree);eq("actual.final-subtree",finalTree.sha,c.final_subtree);
 const finalDirectory=J(M.author_final_directory),finalByPath=Object.fromEntries(finalTree.tree.map(x=>[x.path,x]));
 eq("actual.final-directory-count",finalDirectory.length,20);
 check("actual.final-directory-path-binding",finalDirectory.every(x=>x.path===c.prefix+"/"+x.name&&finalByPath[x.name]?.sha===x.sha&&finalByPath[x.name]?.type===(x.type==="dir"?"tree":"blob")));

 check("actual.nontruncated-trees",coreTree.truncated===false&&finalTree.truncated===false);
 const leaves=coreTree.tree.filter(x=>x.type==="blob"),finalLeaves=Object.fromEntries(finalTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 eq("actual.core-leaf-count",leaves.length,24);eq("actual.complete-core-paths",leaves.map(x=>x.path).sort(),Object.keys(F).sort());
 for(const x of leaves){eq("core.leaf."+x.path,{bytes:x.size,git_blob:x.sha},{bytes:H(F[x.path]).bytes,git_blob:H(F[x.path]).git_blob});check("core.final-literal."+x.path,finalLeaves[x.path]?.sha===x.sha&&finalLeaves[x.path]?.size===x.size);}
 const bt=J(input.binding["binding/ACTUAL_GIT_TREE.json"]);
 eq("binding.path-chain-start",bt.path_chain[0].parent,c.tree);eq("binding.path-chain-end",bt.path_chain.at(-1).sha,c.subtree);
 for(let i=0;i<bt.path_chain.length;i++){const x=bt.path_chain[i],j=J(M["path_tree_"+i]);eq("actual.path-parent."+i,j.sha,x.parent);check("actual.path-edge."+i,j.tree.some(z=>z.path===x.path&&z.type==="tree"&&z.sha===x.sha));if(i)eq("actual.path-continuity."+i,x.parent,bt.path_chain[i-1].sha);}
 const manifest=J(F["CORE_MANIFEST.json"]);eq("manifest.count",manifest.files.length,23);
 for(const x of manifest.files)eq("manifest.pin."+x.path,H(F[x.path]),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 eq("binding.source",B.source_commit,c.core);eq("binding.tree",B.source_tree,c.tree);eq("binding.subtree",B.source_subtree,c.subtree);eq("binding.prefix",B.source_prefix,c.prefix);eq("binding.current-review-source",B.reviewed_source_commit,c.core);
 eq("binding.all24",B.source_files.length,24);
 for(const x of B.source_files){const path=x.path.slice(c.prefix.length+1);check("binding.path."+path,x.path.startsWith(c.prefix+"/")&&typeof F[path]==="string");eq("binding.pin."+path,H(F[path]),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});}
 for(const [path,body] of Object.entries(input.binding))check("binding.final-leaf."+path,finalLeaves[path]?.sha===H(body).git_blob&&finalLeaves[path]?.size===H(body).bytes);
 eq("references.complete-count",input.ref_origins.length,30);eq("references.exact-ids",Object.keys(V).sort(),input.ref_origins.map(x=>x.id).sort());
 for(const x of input.ref_origins){check("reference.origin."+x.id,/^[a-f0-9]{40}$/.test(x.commit)&&typeof x.path==="string"&&!x.path.includes(".."));eq("reference.pin."+x.id,H(V[x.id]),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});}
 eq("baseline.review134-source",J(V["baseline/r134-control"]).source_commit,"ee0e3ae54affaad16999e7042afcc192d054c4d8");
 eq("baseline.reviewroot-source",J(V["baseline/root-control"]).source_commit,"ee0e3ae54affaad16999e7042afcc192d054c4d8");
 check("baseline.two-completed-controls",["baseline/r134-control","baseline/root-control"].every(x=>J(V[x]).status==="PASS"&&J(V[x]).checks_failed===0));
 eq("delta.baseline-source",D.baseline_source,"ee0e3ae54affaad16999e7042afcc192d054c4d8");
 eq("delta.current-prefix",D.current_prefix,c.prefix);
 const frameResults={};
 for(const [role,path] of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
  const d=D[role],before=V["baseline/"+path],after=F[path];
  eq("delta."+role+".before-pin",H(before),d.before_pin);eq("delta."+role+".after-pin",H(after),d.after_pin);
  const f=U.applyFrames(before,d.frames),r=U.applyFrames(after,d.frames,true);
  eq("delta."+role+".forward",f.text,after);eq("delta."+role+".inverse",r.text,before);
  frameResults[role]=f.log;eq("delta."+role+".frame-count",d.frames.length,role==="receiver"?7:2);
 }
 const oldBlocks=U.topDefs(V["baseline/receive_originals.py"]),blocks=U.topDefs(F["receive_originals.py"]);
 eq("callables.names",Object.keys(blocks),Object.keys(oldBlocks));eq("callables.count",Object.keys(blocks).length,25);
 const changed=Object.keys(blocks).filter(k=>blocks[k]!==oldBlocks[k]),literal=Object.keys(blocks).filter(k=>blocks[k]===oldBlocks[k]);
 eq("callables.changed-four",changed,["review_gate","publish_group","publish_batch","main"]);eq("callables.literal21",literal.length,21);
 eq("validator.literal",F["validate_originals.py"],V["baseline/validate_originals.py"]);eq("validator.bytes",H(F["validate_originals.py"]).bytes,14690);
 eq("producer-stage.literal",F["NativeGate.stage.py.txt"],V["baseline/NativeGate.stage.py.txt"]);eq("producer-stage.bytes",H(F["NativeGate.stage.py.txt"]).bytes,5290);
 check("producer-stage.actual-controller-contained",V["runtime/prepare_next_history_gate.py"].includes(F["NativeGate.stage.py.txt"]));
 check("producer-record.actual-controller-contained",V["runtime/prepare_next_history_gate.py"].includes(SB.original_record_function.text));
 eq("producer-record.pin",H(SB.original_record_function.text),SB.original_record_function.pin);
 const CD=J(F["CASE_CONSTRUCTION_DELTA.json"]);let ctor=V["baseline/build_case.cjs"];
 eq("constructor.before-pin",H(ctor),{bytes:CD.baseline.bytes,sha256:CD.baseline.sha256,git_blob:CD.baseline.git_blob});
 for(const f of CD.frames){eq("constructor.forward-position."+f.id,U.occurrences(ctor,f.before),[f.start]);ctor=ctor.split(f.before).join(f.after);}
 eq("constructor.forward-exact",ctor,F["construction/build_case.cjs"]);
 for(const f of [...CD.frames].reverse()){eq("constructor.inverse-count."+f.id,U.occurrences(ctor,f.after).length,1);ctor=ctor.split(f.after).join(f.before);}
 eq("constructor.inverse-exact",ctor,V["baseline/build_case.cjs"]);eq("constructor.frames",CD.frames.length,11);
 check("constructor.not-runtime",!F["workflow_candidate.yml.txt"].includes("build_case")&&!F["receive_originals.py"].includes("build_case"));
 const rx=F["receive_originals.py"],gate=blocks.review_gate;
 check("runtime.exact-original-tuple",rx.includes("ORIGINAL_IDS = ((52428315379, 18105613703),)"));
 check("runtime.no-old-original-tuple",!rx.includes("52415921890")&&!rx.includes("18101220754"));
 check("runtime.exact-prefix",rx.includes('PREFIX = "'+c.prefix+'"'));
 eq("plan.repository",P.repository,"taco-jpg/p196-algorithm");eq("plan.schema",P.schema,"p196-one-bundle-task51-high-family-receiver-plan-v1");
 eq("plan.current-scope",[P.group_count,P.selected_module_count,P.full_endpoint_count,P.selected_member_count],[1,2,4,17]);eq("plan.module-order",P.module_order,C.providers.map(x=>x.module));
 const activation=["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"];
 check("plan.unarmed",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&activation.slice(1).every(k=>P[k]===null));
 check("gate.only-six",gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")')&&gate.includes("if k not in changed"));
 check("gate.actual-current-source",gate.includes('git_show(source, PREFIX + "/" + name) == raw')&&gate.includes('report["source_commit"] == source'));
 check("gate.two-distinct-nonauthors",gate.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&gate.includes('require(len(reviewers) == 2'));
 check("gate.current-report-schema",gate.includes('"p196-one-bundle-task51-high-family-receiver-control-review-v1"'));
 eq("plan.api-write-whitelist",P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]);
 check("plan.one-shot-zero-proofs",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0);
 eq("plan.forbidden-workflows",P.forbidden_active_workflows,K.forbidden_active_workflows);eq("plan.forbidden-count",P.forbidden_active_workflows.length,28);
 for(const [path,pin]of Object.entries(P.input_pins))eq("plan.input."+path,H(F[path]),pin);
 eq("plan.workflow-pin",H(F["workflow_candidate.yml.txt"]),P.workflow_pin);eq("plan.case-pin",P.cases[0].pin,H(F[P.cases[0].path]));
 eq("plan.workflow-path",P.workflow_path,".github/workflows/research-serotine95-receive-task51-high-family.yml");
 check("workflow.current-prefix-all",U.occurrences(F["workflow_candidate.yml.txt"],c.prefix).length===4&&!F["workflow_candidate.yml.txt"].includes("next-two-return-frontier"));
 check("workflow.scoped-resource-limits",F["workflow_candidate.yml.txt"].includes("timeout --signal=TERM --kill-after=10s 600 python3")&&F["workflow_candidate.yml.txt"].includes("ulimit -v 1048576")&&F["workflow_candidate.yml.txt"].includes("timeout-minutes: 12"));
 check("workflow.evidence-preserved",F["workflow_candidate.yml.txt"].includes("if: always()")&&F["workflow_candidate.yml.txt"].includes("include-hidden-files: true")&&F["workflow_candidate.yml.txt"].includes("persist-credentials: false"));
 check("transfer.persist-before-request",blocks.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<blocks.receive.indexOf('with api("actions/artifacts/"')&&blocks.receive.slice(0,blocks.receive.indexOf('with api("actions/artifacts/"')).includes("record_state()"));
 eq("transfer.single-zip-call",U.occurrences(blocks.receive,'with api("actions/artifacts/"').length,1);
 check("transfer.no-retry-state",blocks.main.includes('"FAILED_NO_AUTOMATIC_RETRY"')&&blocks.receive.includes('STATE["original_download_requests"] <= 1'));
 check("transfer.anonymous-signed-redirect",blocks.api.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&blocks.api.includes('parsed.scheme == "https"')&&blocks.api.includes("no retry"));
 check("transfer.strict-extraction",blocks.receive.includes("Only regular nonsparse tar members")&&blocks.receive.includes("Duplicate tar member")&&blocks.receive.includes("Selected aggregate cap")&&blocks.receive.includes("Every exact selected original member required"));
 check("transfer.only-additive-writes",blocks.api.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&!blocks.api.includes('"git/refs"'));
 check("publication.receipt-multipliers",blocks.receive.includes('"original_stage_receipts": 3 * len(verified)')&&blocks.publish_group.includes('"original_stage_receipts": 3 * len(verified)')&&blocks.publish_batch.includes('"original_stage_receipts": 6'));
 check("publication.partial-partition",blocks.publish_group.includes('"original_partition": case["original_partition"]')&&blocks.receive.includes('"original_partition": case["original_partition"]'));
 eq("source-bound-scope",B.scope,{groups:1,providers:2,endpoints:4,selected_members:17,original_stage_receipts:6,historical_context:139,original_target_count:8});
 eq("contract.source",K.reviewed_source_commit,c.core);eq("contract.report-schema",K.report_schema,"p196-one-bundle-task51-high-family-receiver-control-review-v1");eq("contract.author",K.author,"Native117 /root/native117_retry");
 eq("contract.report-directory",K.report_directory,c.prefix+"/control-reviews/");check("contract.two-nonauthors",K.two_distinct_non_author_reviewers_required===true);
 for(const [key,path]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]]){eq("contract."+key,K[key],H(F[path]));eq("binding."+key,B[key],H(F[path]));}
 const NM=J(V["ORIGINAL_METADATA.json"]),PI=J(V["PARSER_INTAKE.json"]);
 eq("native.identity",R.identity,{head:"5ee98d3e782439abac399e43d775e4b6c41ad7b2",run_id:52428315379,job_id:162181232646,run_attempt:1});
 check("native.run-metadata",NM.run.id===R.identity.run_id&&NM.run.head_sha===R.identity.head&&NM.run.run_attempt===1&&NM.run.event==="push"&&NM.run.status==="completed"&&NM.run.conclusion==="failure");
 check("native.job-metadata",NM.job.id===R.identity.job_id&&NM.job.run_id===R.identity.run_id&&NM.job.status==="completed"&&NM.job.conclusion==="failure");
 eq("native.saved-partial-status",R.status,"TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");check("native.partial-not-full",R.transcript_valid===true&&R.partial_acceptance_verified===true&&R.full_cohort_native_acceptance===false&&R.all_selected_modules_admitted===false&&R.original_job_conclusion==="failure");
 eq("native.parser-counts",[R.checks_passed,R.checks_failed,R.native_stage_count,R.accepted_module_count,R.accepted_endpoint_count],[339,0,7,2,4]);
 eq("native.closed-intake",[PI.original_requests,PI.actual_parser_invocations,PI.synthetic_parser_invocations,PI.archive_requests],[1,1,0,0]);eq("native.intake-accepted",PI.accepted_modules,R.verified_accepted_modules);
 eq("case.partial-status",[C.full_cohort_acceptance_present,C.original_conclusion,C.original_old_module_count],[false,"failure",139]);eq("case.partition",C.original_partition,R.partition);
 eq("case.partition-counts",Object.fromEntries(Object.entries(C.original_partition).map(([k,v])=>[k,v.length])),{accepted:2,failed:1,incomplete_unaccepted:0,unattempted:5});
 eq("case.scope-bytes",F["cases/run-52428315379/ORIGINAL_SCOPE.json"],V["original-scope"]);eq("case.scope-object",C.original_scope,S);eq("case.scope-pin",C.original_scope_pin,H(V["original-scope"]));
 eq("case.scope-full-eight",S.targets.length,8);eq("case.scope-source-core",S.source_commit,R.source_core);eq("case.original-core",C.original_source_packet_commit,R.source_core);
 eq("case.accepted-records",C.original_accepted_records,R.accepted);eq("case.provider-order",C.providers.map(p=>p.module),R.verified_accepted_modules);
 eq("case.latch-closed",[C.original_terminal_latch,C.saved_parser_latch],["CLOSED_SPENT1","CLOSED_SPENT1"]);
 eq("case.archive-latch",[C.archive_latch.owner,C.archive_latch.state,C.archive_latch.requests,C.archive_latch.maximum_requests],["Root95","UNREQUESTED0",0,1]);
 eq("scope.prior-archive-latch",Scope.prior_next2_receiving.state,"CLOSED_SPENT1");eq("scope.prior-archive-id",Scope.prior_next2_receiving.archive_id,18101220754);
 check("scope.no-current-custody",Scope.current_receiving_carrier===null&&B.current_received_carrier===null);
 const catRows=Array.isArray(Catalog)?Catalog:(Catalog.artifacts||Catalog.catalog?.artifacts||[]);
 check("artifact.saved-catalog-exact",catRows.some(x=>U.equal(x,AT)));
 eq("artifact.current-id",AT.id,18105613703);eq("artifact.current-name",AT.name,"serotine95-affine-nine-consumers-bundle-52428315379-1");
 check("artifact.run-head",AT.workflow_run.id===R.identity.run_id&&AT.workflow_run.head_sha===R.identity.head&&AT.expired===false);
 eq("artifact.outer-pin",[AT.size_in_bytes,AT.digest],[C.original.zip_bytes,"sha256:"+C.original.zip_sha256]);
 eq("artifact.identity",[C.original.run_id,C.original.job_id,C.original.run_attempt,C.original.head,C.original.artifact_id],[R.identity.run_id,R.identity.job_id,1,R.identity.head,AT.id]);
 eq("artifact.inner-pin",{bytes:C.original.tar_bytes,sha256:C.original.tar_sha256,member:C.original.tar_member,mode:"standalone"},R.original_inner_bundle);
 eq("types.complete-original-inventory",F["FULL_TYPE_INVENTORY.json"],V["runtime/FULL_TYPE_INVENTORY.json"]);eq("types.result-inventory",T,R.full_type_inventory);
 eq("types.original-scope-counts",[T.new_module_count,T.new_endpoint_count],[8,19]);
 const oldObjects=Object.fromEntries(U139.providers.map(p=>[p.module,pair(p.object)])),oldPairs=Object.fromEntries(U139.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 eq("providers139.count",[U139.provider_count,U139.providers.length,U139.order.length],[139,139,139]);
 eq("providers139.object-membership",Object.keys(oldObjects).sort(),Object.keys(C.expected_old_objects).sort());eq("providers139.result-map",R.complete_expected_old_objects,C.expected_old_objects);
 for(const p of U139.providers){eq("providers139.object."+p.module,C.expected_old_objects[p.module],pair(p.object));check("providers139.source-present."+p.module,p.source.bytes>0&&/^[0-9a-f]{64}$/.test(p.source.sha256));}
 eq("authority139.full-object-map",A.expected_old_objects,C.expected_old_objects);eq("authority.selected-accepted",A.accepted_authority,R.accepted_authority);
 const rawR=U.losslessJSON(V.result),selectedStages=rawR.stages.filter(x=>R.verified_accepted_modules.includes(x.module)),selectedNums=selectedStages.reduce((n,s)=>n+U.numericTokens(s).length,0);
 const serializedStages=selectedStages.map(s=>{const a={...s};delete a.name;return {name:s.name,text:U.pythonJSON(a)+"\n",record:U.ordinary(a),numeric_tokens:U.numericTokens(a).length};});
 eq("receipts.selected-six",serializedStages.length,6);eq("receipts.selected-number-tokens",selectedNums,55);
 eq("receipts.bindings-six",SB.bindings.length,6);eq("receipts.declared-number-tokens",SB.original_numeric_token_count,55);
 eq("receipts.names",serializedStages.map(x=>x.name),["01-compile","01-replay","01-audit","02-compile","02-replay","02-audit"]);
 eq("receipts.unselected-failure",R.stages.filter(x=>!R.verified_accepted_modules.includes(x.module)).map(x=>x.name),["03-compile"]);
 eq("receipts.failure-never-selected",SB.unselected_failed_stage,"03-compile");
 const allMembers=Object.values(C.shared_member_paths);let endpointCount=0,directCount=0,known=0;
 for(let i=0;i<C.providers.length;i++){
  const p=C.providers[i],n=String(i+1).padStart(2,"0"),t=S.targets[i],ar=R.accepted[i],authority=R.accepted_authority[i],module=p.module,short=module.split(".").at(-1),source=F["cases/"+C.case_id+"/sources/"+short+".lean.txt"],audit=F["cases/"+C.case_id+"/audits/"+short+".lean.txt"],inv=T.modules.find(x=>x.module===module);
  eq("provider.index."+n,p.original_target_index,i+1);eq("provider.original-target."+n,module,t.module);
  eq("provider.saved-record."+n,p.accepted_record,ar);eq("provider.accepted-authority-record."+n,authority.accepted_record,ar);
  eq("provider.source."+n,H(source),p.source);eq("provider.audit."+n,H(audit),p.audit);
  eq("provider.source-original."+n,source,V["target"+(i+1)+"/source"]);eq("provider.audit-original."+n,audit,V["target"+(i+1)+"/audit"]);
  eq("provider.source-authority."+n,p.source_authority,{commit:t.source_origin_commit,path:t.source_origin_path,...H(source)});
  eq("provider.audit-authority."+n,p.audit_authority,{commit:t.audit_origin_commit,path:t.audit_origin_path,...H(audit)});
  eq("provider.accepted-source."+n,{bytes:ar.source_bytes,sha256:ar.source_sha256},pair(p.source));eq("provider.accepted-object."+n,ar.object,p.object);
  eq("provider.accepted-source-head."+n,ar.source_commit,R.identity.head);eq("provider.accepted-native-core."+n,ar.original_source_packet_commit,R.source_core);
  eq("provider.accepted-endpoints."+n,p.endpoints,ar.endpoints);eq("provider.complete-type-inventory."+n,p.full_type,inv);eq("provider.accepted-type-inventory."+n,authority.full_type_inventory,inv);
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  eq("provider.imports."+n,imports,p.imports);eq("provider.scope-imports."+n,p.imports,t.imports);eq("provider.dep-membership."+n,Object.keys(p.direct_dependency_pins).sort(),imports.slice().sort());
  for(const dep of imports){directCount++;eq("provider.full-dependency."+n+"."+dep,p.direct_dependency_pins[dep],oldPairs[dep]);}
  const examples=U.auditExamples(audit);eq("provider.audit-example-count."+n,examples.length,p.endpoints.length);
  for(let j=0;j<p.endpoints.length;j++){
   const ep=p.endpoints[j],raw=U.rawHeader(source,ep.split(".").at(-1)),order=U.binderNames(raw),ex=examples[j],pub=inv.full_public_types[ep],expanded=inv.full_expanded_types[ep];
   endpointCount++;eq("types.raw-source."+ep,raw,inv.raw_public_types[ep]);eq("types.full-source."+ep,raw.trim(),pub);
   eq("types.raw-audit."+ep,ex.raw,inv.raw_expanded_types[ep]);eq("types.full-audit."+ep,ex.raw.trim(),expanded);
   eq("types.argument-order."+ep,order,inv.argument_order[ep]);eq("types.explicit-count."+ep,order.length,inv.explicit_argument_counts[ep]);
   check("types.exact-audit-caller."+ep,ex.body.endsWith(ep+" "+order.join(" ")));
   eq("types.accepted-axioms."+ep,ar.observed_axioms[ep],[...new Set(ar.observed_axioms[ep])].sort());
   check("types.standard-axioms-only."+ep,ar.observed_axioms[ep].every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
  }
  eq("provider.no-invented-keys."+n,[ar.trace,ar.canonical_replay_key,ar.canonical_verifier_invoked,ar.ledger_written,ar.old_module_builds,ar.old_module_replays,ar.old_mathematical_credit],[null,null,false,false,0,0,0]);
  eq("provider.context."+n,ar.dependency_context_sha256,C.dependency_context_sha256);
  const stem=module.replaceAll(".","/"),paths={accepted_record:"accepted-modules/"+module+".json",audit:"original-target-inputs/"+module+"/audit.lean.txt",audit_receipt:"stages/"+n+"-audit.json",compile_receipt:"stages/"+n+"-compile.json",object:"actual-target-files/"+stem+".olean",replay_receipt:"stages/"+n+"-replay.json",source:"actual-target-files/"+stem+".lean"};
  eq("members.exact-seven."+n,p.member_paths,paths);allMembers.push(...Object.values(paths));
  const sr=serializedStages.filter(x=>x.record.module===module);eq("receipts.saved-complete."+n,p.saved_stage_records,sr.map(x=>x.record));
  const before=Object.fromEntries(S.targets.map((x,j)=>[x.module,j<i?R.accepted.find(a=>a.module===x.module)?.object||null:null])),after={...before,[module]:p.object};
  const objectDeps=Object.fromEntries(Object.entries(p.direct_dependency_pins).map(([m,v])=>[m,v.object]));
  for(let j=0;j<sr.length;j++){
   const st=sr[j],s=st.record,pp=H(st.text),br=SB.serialized_record_pins.find(x=>x.name===st.name),rb=R.stage_record_bindings.find(x=>x.name===st.name);
   eq("receipt.serialized-pin."+st.name,pp,{bytes:br.bytes,sha256:br.sha256,git_blob:br.git_blob});eq("receipt.accepted-hash."+st.name,pp.sha256,ar.stage_receipts[j].sha256);eq("receipt.result-hash."+st.name,pp.sha256,rb.receipt_sha256);
   check("receipt.pass-status."+st.name,s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.interrupted&&!s.warning_seen&&s.failure===null);
   eq("receipt.context."+st.name,s.dependency_context_sha256,C.dependency_context_sha256);eq("receipt.object-only-deps."+st.name,s.direct_dependency_bindings,objectDeps);
   eq("receipt.all-original-source-before."+st.name,s.source_hashes_before,Object.fromEntries(S.targets.map(x=>[x.module,x.source_sha256])));eq("receipt.source-literal."+st.name,s.source_hashes_after,s.source_hashes_before);
   eq("receipt.object-before."+st.name,s.object_hashes_before,j===0?before:after);eq("receipt.object-after."+st.name,s.object_hashes_after,after);
   eq("receipt.address-cap."+st.name,s.address_space_limit_bytes,C.runtime.address_space_limit_bytes);check("receipt.wall-cap."+st.name,s.aggregate_wall_seconds<=C.runtime.max_native_wall_seconds);
   known+=pp.bytes;
  }
  const acceptedText=U.pythonJSON(rawR.accepted[i])+"\n",ap=H(acceptedText),saved=SB.serialized_accepted_record_pins[i];
  eq("receipt.accepted-record-pin."+n,ap,{bytes:saved.bytes,sha256:saved.sha256,git_blob:saved.git_blob});
  known+=ap.bytes+p.source.bytes+p.audit.bytes+p.object.bytes;
 }
 eq("types.four-complete-endpoints",endpointCount,4);eq("providers.three-full-dependencies",directCount,3);
 eq("members.unique-exact17",[allMembers.length,new Set(allMembers).size,C.selected_member_count],[17,17,17]);
 eq("caps.known-selected",known,4195290);eq("caps.selected-total",C.limits.max_selected_total_bytes,known+3*1048576);
 eq("caps.exact-all",C.limits,{max_metadata_bytes:1048576,max_object_bytes:2733016,max_selected_total_bytes:7341018,max_tar_gzip_bytes:10869366,max_tar_members:4096,max_total_uncompressed_bytes:134217728,max_zip_bytes:10833805,max_zip_members:32,max_zip_uncompressed_bytes:10869366});
 const RA=J(F["RUNTIME_AUTHORITY.json"]),CL=J(V["runtime/minimal-dependency-closure.json"]);
 eq("runtime.closure-content",RA.contents,CL);eq("runtime.controller-pin",H(V["runtime/prepare_next_history_gate.py"]),{bytes:RA.current_controller.bytes,sha256:RA.current_controller.sha256,git_blob:RA.current_controller.git_blob});
 eq("runtime.checker-pin",C.runtime.checker_sha256,CL.toolchain.checker.sha256);eq("runtime.lean-pin",C.runtime.lean_sha256,CL.toolchain.lean.sha256);
 eq("runtime.original-caps",[C.runtime.address_space_limit_bytes,C.runtime.max_native_wall_seconds],[8589934592,1200]);
 check("historical.pair-defect-disclosed",A.historical_dependency_pair_correction.includes("rejected")&&A.historical_dependency_pair_correction.includes("object-only")&&A.historical_dependency_pair_correction.includes("full source/object pairs"));
 const AR=J(V["author-report"]),RT=J(V["author-returned"]),OB=J(V["author-observer"]),PR=J(V["author-receipt"]);
 check("author.evidence-held",typeof AR==="object"&&typeof RT==="object"&&typeof OB==="object"&&typeof PR==="object");
 check("author.current-source-unchanged",B.source_commit===c.core&&B.current_receiver_transport_invocations===0&&B.transcript_parser_invocations===0&&B.native_processes===0&&B.owned_ref_mutations===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"serotine134-r198-current-receiver-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,summary:{core_files:24,ordinary_references:30,ordinary_reference_bytes:input.ref_origins.reduce((n,x)=>n+x.bytes,0),current_scope:{groups:1,providers:2,endpoints:4,receipts:6,members:17,historical_context:139},program_frames:frameResults,literal_top_level_functions:literal,changed_top_level_functions:changed,receipt_numeric_tokens:selectedNums,known_selected_bytes:known,source_correction_requested:false,actual_or_synthetic_parser_invocations:0,receiver_invocations:0,native_invocations:0,original_or_archive_requests:0,opaque_body_reads:0,ref_mutations:0,old_author_or_proof_suites_replayed:0}};
}
module.exports={checkControl};

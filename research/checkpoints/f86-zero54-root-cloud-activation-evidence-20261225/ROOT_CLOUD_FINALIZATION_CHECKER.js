
function verifyZero54CloudFinalizationData(input,H) {
 const {packet,reviewPacket,candidateRaw,reviewRaw,reviewDiff,texts,reviewTexts,readbacks,claim}=input;
 const J=n=>JSON.parse(texts[n]),R=n=>JSON.parse(reviewTexts[n]);
 const canonical=x=>JSON.stringify((function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;})(x));
 const eq=(a,b)=>canonical(a)===canonical(b);
 const checks=[];const check=(id,ok)=>checks.push({id,ok:!!ok});
 const m=R("INDEPENDENT_CONTROL_REVIEW.json"),ib=R("INDEPENDENT_BINDINGS.json"),pins=J("gate_pins.json"),req=J("CONTROL_REVIEW_REQUIREMENTS.json");
 const contract=J("FINALIZATION_CONTRACT.json"),g=J("EXACT_SOURCE_CLOSURE.json"),accepted=J("accepted_imports.json");
 const rows=packet.tree.filter(x=>x.type==="blob"),byPath=Object.fromEntries(rows.map(r=>[r.path,r])),bound=Object.fromEntries(ib.whole_current_files.map(r=>[r.path,r]));
 check("exact_candidate_raw",candidateRaw.sha==="32d3baa6371fac1a63bc927b9b5857ba7a3ad14e"&&candidateRaw.tree.sha===m.candidate.tree&&eq(candidateRaw.parents.map(x=>x.sha),["e668545fe63340e83dedea218874307f6891f1a0"]));
 check("exact_review_raw",reviewRaw.sha==="5f9eef0e9a90c7db723860fed935ac90a2defbd4"&&reviewRaw.tree.sha==="f9bda6d076c298b6514ed1f59faff88acf55836f"&&eq(reviewRaw.parents.map(x=>x.sha),[candidateRaw.sha]));
 check("exact_review_delta",reviewDiff.files.length===24&&reviewDiff.files.every(x=>x.status==="added")&&eq(reviewDiff.files.map(x=>x.filename).sort(),readbacks.map(x=>"research/checkpoints/f86-fourteen-four-zero-output-independent-control-review-20261225/"+x.path).sort()));
 check("exact_packet_full_tree",packet.sha==="63e0a5c2e04864f8fad1427039c1fc406573af4e"&&!packet.truncated&&rows.length===3092&&ib.whole_current_files.length===3092&&eq(rows.map(x=>x.path).sort(),Object.keys(bound).sort()));
 check("exact_review_packet",reviewPacket.sha==="ef6017df228f32eb2ebc90ab8648c181d21992f2"&&!reviewPacket.truncated&&reviewPacket.tree.filter(x=>x.type==="blob").length===24);
 function treeHash(children) {
  const chunks=children.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;}).map(r=>{const name=H.utf8((r.type==="tree"?"40000":r.mode)+" "+r.path+"\0"),sha=Uint8Array.from(r.sha.match(/../g).map(x=>parseInt(x,16))),v=new Uint8Array(name.length+20);v.set(name);v.set(sha,name.length);return v;});
  const n=chunks.reduce((s,x)=>s+x.length,0),head=H.utf8("tree "+n+"\0"),all=new Uint8Array(head.length+n);all.set(head);let off=head.length;for(const c of chunks){all.set(c,off);off+=c.length;}return H.sha1(all);
 }
 const dirs={};for(const r of packet.tree){const i=r.path.lastIndexOf("/"),d=i<0?"":r.path.slice(0,i),name=i<0?r.path:r.path.slice(i+1);(dirs[d]??=[]).push({...r,path:name});}
 check("recomputed_packet_root",treeHash(dirs[""])===packet.sha);
 for(const r of packet.tree.filter(x=>x.type==="tree"))check("nested_tree/"+r.path,treeHash(dirs[r.path])===r.sha);
 for(const r of rows){const b=bound[r.path];check("bound_leaf/"+r.path,b&&r.sha===b.git_blob_sha1&&r.size===b.bytes&&r.mode===b.mode&&r.mode==="100644");}
 check("pins_exact_domain",Object.keys(pins.files).length===3091&&eq(Object.keys(pins.files).sort(),rows.map(x=>x.path).filter(x=>x!=="gate_pins.json").sort()));
 for(const [path,sha] of Object.entries(pins.files))check("pin/"+path,bound[path]?.sha256===sha);
 const immutable=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 check("complete_immutable_map",Object.keys(immutable).length===3090&&eq(immutable,m.approved_immutable_input_sha256));
 check("complete_code_map",Object.keys(m.approved_code_sha256).length===7&&eq(m.approved_code_sha256,req.approved_code_sha256));
 for(const [path,sha] of Object.entries(m.approved_code_sha256))check("whole_code/"+path,H.fp(texts[path]).sha256===sha&&pins.files[path]===sha);
 const actualWhole=[];for(const [path,text] of Object.entries(texts)){if(!bound[path])continue;const fp=H.fp(text);check("whole_current/"+path,Object.keys(fp).every(k=>fp[k]===bound[path][k]));actualWhole.push({path,...fp});}
 for(const row of readbacks){const fp=H.fp(reviewTexts[row.path]),tr=reviewPacket.tree.find(x=>x.path===row.path);check("whole_review/"+row.path,Object.keys(fp).every(k=>fp[k]===row[k])&&tr?.sha===fp.git_blob_sha1&&tr.size===fp.bytes&&tr.mode==="100644");}
 check("genuine_inactive_approval",m.status===contract.required_status&&m.approved===true&&m.activation===false&&m.native_acceptance===false&&pins.enabled===false&&m.P196==="UNDECIDED");
 check("exact_scope",eq(m.approved_scope,{accepted_inputs:54,new_modules:1,new_endpoints:1,native_stages:3})&&eq(m.approved_scope,pins.new_scope)&&eq(m.approved_scope,contract.scope)&&eq(m.approved_scope,req.approved_scope));
 check("exact_limits",eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864})&&eq(pins.limits,m.approved_limits));
 check("workflow_approved_whole",H.fp(texts["WORKFLOW.yml"]).sha256===m.approved_workflow_sha256&&pins.files["WORKFLOW.yml"]===m.approved_workflow_sha256);
 check("accepted_handoff_whole",H.fp(texts["ACCEPTED54_HANDOFF.json"]).sha256===m.approved_input_handoff_sha256);
 const snapshots=[m.approved_current_claim_snapshot,req.current_claim,contract.current_claim_snapshot];check("same_original_fence_issuance",snapshots.every(x=>x.taskId===claim.taskId&&x.agentNumber===64&&x.owner==="bowen"&&x.fence===1)&&pins.native_task_fence===1);
 check("actual_live_owned_claim",claim.taskId==="p196-r64-zero-exclusion-output-native-54-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.status==="active");
 check("frozen_expiry_not_live_authority",contract.snapshot_is_not_a_live_lease_claim===true&&contract.claim_recovery_requires_explicit_current_authority_amendment===true&&m.claim_snapshot_is_not_live_authority===true);
 const c=texts["run_gate.py"],old=texts["prior_paired54/run_gate.py"],w=texts["WORKFLOW.yml"],oldw=texts["prior_paired54/WORKFLOW.yml"];
 for(const [name,before,after,count] of [["ZERO_OUTPUT_CONTROLLER_DELTA.json",old,c,9],["ZERO_OUTPUT_WORKFLOW_DELTA.json",oldw,w,5]]) {
  const d=J(name);check("inverse_group_count/"+name,d.groups.length===count);let f=before;for(const z of d.groups){check("forward_occurrences/"+name+"/"+z.label,f.split(z.before).length-1===z.occurrences);f=f.split(z.before).join(z.after);}check("whole_forward/"+name,f===after);let back=after;for(const z of d.groups.slice().reverse()){check("inverse_occurrences/"+name+"/"+z.label,back.split(z.after).length-1===z.occurrences);back=back.split(z.after).join(z.before);}check("whole_inverse/"+name,back===before);
 }
 const cd=J("ZERO_OUTPUT_CONFIG_DELTA.json"),oldpins=J("prior_paired54/gate_pins.json"),before=JSON.parse(JSON.stringify(oldpins)),after=JSON.parse(JSON.stringify(pins));delete before.files;delete after.files;
 check("config_exact10_groups",cd.groups.length===10);for(const z of cd.groups){check("config_before/"+z.key,Object.prototype.hasOwnProperty.call(before,z.key)===z.had_before&&(!z.had_before||eq(before[z.key],z.before)));if(z.had_after)before[z.key]=z.after;else delete before[z.key];}check("whole_non_map_config_delta",eq(before,after));
 const e=ib.execution_binding,extract=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 const unit=extract(c,e.start,e.end),oldunit=extract(old,e.start,e.end);
 check("exact3921_native_unit",unit===oldunit&&H.fp(unit).bytes===3921&&H.fp(unit).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("exact6950_restore_prefix",extract(c,e.restoration_main_prefix_start,e.restoration_main_prefix_end)===extract(old,e.restoration_main_prefix_start,e.restoration_main_prefix_end)&&H.fp(extract(c,e.restoration_main_prefix_start,e.restoration_main_prefix_end)).sha256===e.restoration_main_prefix.sha256);
 check("strict_runtime_preserved",eq(pins.runtime,oldpins.runtime)&&eq(pins.runtime,e.runtime)&&pins.runtime.actual_runtime_entry_count===5151&&pins.runtime.inventory_entry_count===5145&&pins.runtime.inventory_regular_file_count===4672);
 check("runtime_binaries",pins.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&pins.runtime.checker_binary_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&pins.runtime.libleanshared_sha256==="2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d");
 check("mandatory_future_check_retained",contract.future_preflight_required===true&&contract.optional_local_project_preflight_executed===false&&w.includes('"$RUNNER_TEMP/r64-fourteen-four-zero-output-qualification-native" --check'));
 check("workflow_permissions",w.includes("  contents: read\n  actions: read")&&w.includes("persist-credentials: false")&&w.includes("cancel-in-progress: false")&&w.includes("github.run_attempt == 1")&&w.includes("timeout-minutes: 150"));
 check("workflow_route",pins.proposed_branch==="research/f86-fourteen-four-zero-output-qualification-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-fourteen-four-zero-output-qualification-native-20261225.yml"&&w.includes(pins.proposed_branch));
 const t=pins.targets[0],ct=J("contracts/zero_exclusion.json"),src=texts[t.source_file],aud=texts[t.audit_file],sr=J("current_zero_review/INDEPENDENT_SOURCE_REVIEW.json"),ra=J("current_zero_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 check("one_exact_target",pins.targets.length===1&&t.endpoints.length===1&&t.module===m.module&&t.endpoints[0]===m.endpoint&&ct.module===m.module&&ct.endpoint===m.endpoint);
 check("source_and_audit_exact",H.fp(src).bytes===63833&&H.fp(src).sha256===t.source_sha256&&H.fp(src).sha256==="595ce76cd4d098d646451f4d8096a0a442b0f668a2cb38fd4c8a5972d1f76158"&&H.fp(aud).bytes===8429&&H.fp(aud).sha256===t.audit_sha256);
 const short=m.endpoint.split(".").at(-1),marker="theorem "+short,st=src.slice(src.indexOf(marker)+marker.length).split(" := by")[0],at=aud.split("\nexample")[1].split(" :=")[0];
 check("complete_original_public_types",st===ct.literal_type&&st===m.complete_source_type&&st===ra.complete_source_type&&st===sr.complete_source_type&&at===ct.audit_literal_type&&at===m.complete_literal_audit_type&&at===ra.complete_literal_audit_type&&at===sr.complete_literal_audit_type&&st.startsWith("\n")&&at.startsWith("\n"));
 check("full17_14_five_no_new_premises",[ct,m,ra,sr].every(x=>x.original_binders===17&&x.original_premises===14&&x.conclusion_implications===5)&&ct.additional_public_premises===0&&eq(m.additional_public_premises,[])&&eq(ra.additional_public_premises,[])&&sr.new_public_premises===0&&!Object.prototype.hasOwnProperty.call(sr,"additional_public_premises"));
 check("source_only_no_axioms",ra.source_only_uncompiled===true&&ra.native_acceptance===false&&ra.control_approval===false&&!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src));
 check("genuine_source_authority",ra.genuine_source_review.commit==="2f4e8fd40dfe6ec851fd244765ded8f632f932d3"&&ra.source.commit==="a588857fd8c190dd5f9464e3db756a6b802d714b"&&m.current_source_authorities[t.module].root_authentication_commit==="e668545fe63340e83dedea218874307f6891f1a0");
 check("accepted54_manifest",accepted.imports.length===54&&H.fp(texts["accepted_imports.json"]).sha256===pins.closure.sha256&&accepted.old_source_compilations===0&&accepted.old_replays===0&&accepted.canonical_key_updates===0);
 check("accepted_graph_exact",eq(Object.keys(g.accepted_graph).sort(),accepted.imports.map(x=>x.module).sort())&&accepted.imports.every(x=>eq(x.imports,g.accepted_graph[x.module])));
 const graph=g.graph,names=Object.keys(graph),edges=Object.values(graph).flat();check("exact55_91_5_graph",names.length===55&&edges.filter(x=>names.includes(x)).length===91&&edges.filter(x=>!names.includes(x)).length===5&&eq(graph,ib.exact_source_graph.graph)&&eq(graph[t.module],t.source_imports));
 check("FirstDeparture_Fifth_excluded",g.FirstDeparture_dependency===false&&g.FirstDeparture_target===false&&g.Fifth_dependency===false&&g.pending_inputs===0&&g.pending_admission_inputs===0&&names.every(x=>!x.endsWith("FourteenNineFirstDeparture")));
 const rp=R("INDEPENDENT_DATA_CHECKS.json"),ar=R("AUTHOR_DATA_REPRODUCED.json"),sc=R("SCHEMA_CHECKS.json");
 const passed=x=>x.ok===true||x.passed===true;
 check("genuine19550_report_authenticated",rp.check_count===19550&&rp.failed.length===0&&rp.checks.length===19550&&rp.checks.every(passed)&&rp.author_report_byte_exact===true&&rp.current_author_records===18647);
 check("genuine18647_author_report_authenticated",ar.check_count===18647&&ar.checks.length===18647&&ar.checks.every(passed));
 check("genuine28_schema_report_authenticated",sc.check_count===28&&sc.checks.length===28&&sc.checks.every(passed));
 const failed=checks.filter(x=>!x.ok);
 return {schema:1,status:failed.length?"FAIL_ROOT_CLOUD_FINALIZATION_DATA":"PASS_ROOT_CLOUD_FINALIZATION_DATA",candidate:candidateRaw.sha,genuine_review:reviewRaw.sha,check_count:checks.length,failed,checks,current_whole_texts:actualWhole,complete_current_leaf_identities:rows.length,complete_review_whole_files:readbacks.length,claim,scope:pins.new_scope,qualification:"Root executed these bounded finalization DATA predicates in Cloud. The genuine19550-check Python review and18647 author reproduction were executed by Uniform before host loss, not rerun here. No project/controller/native process or original acquisition is part of this check.",native_acceptance:false,activation:false};
}


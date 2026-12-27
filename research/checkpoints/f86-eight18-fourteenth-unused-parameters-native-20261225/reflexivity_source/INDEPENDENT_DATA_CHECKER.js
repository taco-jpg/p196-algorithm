function verifyThirteenthReflexivitySource(I,H) {
  const C=[{"path":"EXACT_LOCAL_CLOSURE_CHANGE.json","bytes":602,"sha256":"540e882a47117a052cddd0699b5e625dfddb9b442c7dcf7b9683e57c0b7601b2","git_blob_sha1":"e02919062a84f862a2e9be8dc86886d01a3b84af","mode":"100644"},{"path":"ORIGINAL_FAILED_COMPILE.log","bytes":2605,"sha256":"97b016d3031779bc3937cc9041ef35c59810850be152e1808603bc3242afb260","git_blob_sha1":"1adbd88df10387625a1fc6ea25a20029c993181d","mode":"100644"},{"path":"ORIGINAL_FAILED_ThirteenthSupport.lean.txt","bytes":29093,"sha256":"8497e2bc7887e92875ebda249e6ac97ce0048a4bd4a86fe1009d3807f4dcbe2f","git_blob_sha1":"c4f0127d1badfc5e903167ec38c2e220a0d2e8c9","mode":"100644"},{"path":"OuterElevenTenEightEighteenFourteenExclusion.audit.lean.txt","bytes":5757,"sha256":"dcf6310db129a052def9eeae1ccf17c7c06edf0ba8b7cd0d55e1a5572cfcbd89","git_blob_sha1":"621ca1766a21e5845891642fa7fb8895e573186e","mode":"100644"},{"path":"OuterElevenTenEightEighteenFourteenExclusion.lean.txt","bytes":30032,"sha256":"4e34893314ae6c6d5d21309e9ee4eb13720e6b80d7204e376fa8e4b72cc72865","git_blob_sha1":"26c29d2d67e21dd3a8436a271d94e6ce66d4ecce","mode":"100644"},{"path":"OuterElevenTenEightEighteenFourteenthSupport.audit.lean.txt","bytes":8441,"sha256":"fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9","git_blob_sha1":"3dae2c1c8457d1e1f8a501a3882aa3b30fe1462a","mode":"100644"},{"path":"OuterElevenTenEightEighteenFourteenthSupport.lean.txt","bytes":77773,"sha256":"ebce775b1b8fbd5e5d72fc9c9db964dd2069e92299d91ab8fc7e20ac8ddabf46","git_blob_sha1":"2ef0c69056fa14a28a6af4478cf4bcb5f7c800d8","mode":"100644"},{"path":"OuterElevenTenEightEighteenThirteenthSupport.audit.lean.txt","bytes":5498,"sha256":"9a22f985ed13854f71d154566b9117c461421d57471052be1f2331d7e32bcb11","git_blob_sha1":"31f6f1c9b5ef9eaf35de2b14b031230d988ac5b6","mode":"100644"},{"path":"OuterElevenTenEightEighteenThirteenthSupport.lean.txt","bytes":29101,"sha256":"3f07e20aacfba30d15fcd85df297361e9a7a79bf391886f3643206b416905f87","git_blob_sha1":"d232c468ddf507a33a1a15abbe7999413af5c0e6","mode":"100644"},{"path":"PUBLIC_TYPES_AND_BINDINGS.json","bytes":41293,"sha256":"4699aaa8db79d45ee1ee58c6f33860017fbf1c52269d7e1d592aab28d23574c1","git_blob_sha1":"39a9a196f8812edbcf4d26be6c3eef96170da705","mode":"100644"}];
  const P=[{"path":"review/INDEPENDENT_SOURCE_REVIEW.json","bytes":13385,"sha256":"d0f5672d543b57ca1b27ba1c6480311be03ac96d6d761ec97d217a62ecf749cf","git_blob_sha1":"f14ae24105503cecaa37a215335c0a90b15c1e0b"},{"path":"review/reviews/thirteenth/INDEPENDENT_SOURCE_REVIEW.json","bytes":27391,"sha256":"d90accfa070411e0f3b46a34a0e75fb935896a70529208559f1fd4c0be9a67c7","git_blob_sha1":"3670af588d9ee4b9ea34e04681914685c51856bb"},{"path":"review/reviews/exclusion/INDEPENDENT_SOURCE_REVIEW.json","bytes":28254,"sha256":"5b3cc78776b0f676b82b0e198e658a37684a5e49425948966d33e6ad432843ee","git_blob_sha1":"29daaea6591c575a76d3d4f53bee339e38ea09e9"},{"path":"review/reviews/joint/INDEPENDENT_SOURCE_REVIEW.json","bytes":35832,"sha256":"f4e5ac7e990869e90c388f50f190f5bec19a1ce631f29ca79ae64f358b225194","git_blob_sha1":"50f4a6dc0d41afa90cc7091a61f9910845174a6e"},{"path":"review/INDEPENDENT_PUBLIC_TYPES.json","bytes":44908,"sha256":"4a4137592ef81d929595fa47d9a62e156eb0be94d2147936340867b0cb175619","git_blob_sha1":"8843dcc81e731637d13af409af484ff9e9b33eeb"},{"path":"candidate/TARGETS.json","bytes":6172,"sha256":"b798dc36a6e33c34b86da38f519e12da8b0a0c5cc803ce991547bbf7a445ec4f","git_blob_sha1":"3e0dce727d0ab7ab71bda6d5b8a7bd7fde15899a"},{"path":"candidate/EXACT_SOURCE_CLOSURE.json","bytes":192908,"sha256":"9a67d559bd11eb9ec83045a3b936478716de9adec0ece33db54dab7b107f1ee5","git_blob_sha1":"17be464b7dd94519498225c2d36e6371d91003de"},{"path":"candidate/INPUT_BINDINGS.json","bytes":305375,"sha256":"ebcd16c48ffc063d3df679b10e4685dc5421795e609c0e12f22fd30440831357","git_blob_sha1":"5276f387f0218fde16490e8e3bb995e2e094cce3"}];
  const ROOT="research/checkpoints/f86-eight18-thirteenth-reflexivity-source-20261225";
  const PRIOR_ROOT="research/checkpoints/f86-eight18-twelfth-thirteenth-alias-repair-source-20261225";
  const checks=[];const ck=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
  const J=s=>JSON.parse(s),eq=(a,b)=>H.canon(a)===H.canon(b);
  const files=I.files,prior=I.prior,g=I.git;
  ck("current_exact_paths",eq(Object.keys(files).sort(),C.map(x=>x.path).sort()));
  for(const r of C) {
    const p=H.fingerprint(files[r.path]);
    for(const k of ["bytes","sha256","git_blob_sha1"]) ck("current:"+r.path+":"+k,p[k]===r[k]);
    const a=g.packet.tree.find(x=>x.path===r.path&&x.type==="blob");
    ck("current:"+r.path+":actual_git",a&&a.sha===r.git_blob_sha1&&a.mode==="100644"&&a.size===r.bytes);
  }
  ck("raw_candidate",g.commit.sha==="fc1cffbc22dd89ac12d6555258fbcdabf0d01dcb");
  ck("raw_tree",g.commit.tree.sha==="d45afa3fd7f7fac1609605286d8532f77450f866");
  ck("sole_actual_failure_head_parent",g.commit.parents.length===1&&g.commit.parents[0].sha==="2ba372005161b11fd639de27e7e833b940f2a10a");
  ck("packet_complete",g.packet.truncated===false&&g.packet.sha==="153611c787080d6bfc17305470b02ba16caf046c"&&g.packet.tree.length===10);
  ck("exact_ten_additions",g.compare.files.length===10&&g.compare.files.every(x=>x.status==="added")&&eq(g.compare.files.map(x=>x.filename).sort(),C.map(x=>ROOT+"/"+x.path).sort()));
  ck("prior_exact_paths",eq(Object.keys(prior).sort(),P.map(x=>x.path).sort()));
  for(const r of P) {
    const p=H.fingerprint(prior[r.path]);
    for(const k of ["bytes","sha256","git_blob_sha1"]) ck("prior:"+r.path+":"+k,p[k]===r[k]);
    const path=r.path.replace(/^(review|candidate)\//,"");
    const a=g.priorPacket.tree.find(x=>x.path===path&&x.type==="blob");
    ck("prior:"+r.path+":actual_git",a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode==="100644");
  }
  ck("prior_commit",g.priorCommit.sha==="9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2");
  ck("prior_sole_candidate_parent",g.priorCommit.parents.length===1&&g.priorCommit.parents[0].sha==="06c137f97eb7fcbb8ae73628387175cebbdaa088");
  ck("prior_packet_complete",g.priorPacket.sha==="2fe749139d122cdd57db87ee123197741da4e440"&&g.priorPacket.truncated===false);
  const main=J(prior["review/INDEPENDENT_SOURCE_REVIEW.json"]);
  ck("genuine_prior_status",main.schema===1&&main.status==="PASS_UNCOMPILED");
  ck("genuine_prior_count",main.static_verification.check_count===3126&&main.static_verification.author_predicates===533&&main.static_verification.failed===0);
  ck("prior_historical_scope",main.accepted_inputs===48&&eq(main.exact_source_scope,{new_modules:4,endpoints:4}));
  const change=J(files["EXACT_LOCAL_CLOSURE_CHANGE.json"]);
  const old=files["ORIGINAL_FAILED_ThirteenthSupport.lean.txt"];
  const fresh=files["OuterElevenTenEightEighteenThirteenthSupport.lean.txt"];
  ck("one_exact_forward_span",old.split(change.old).length===2&&old.replace(change.old,change.new)===fresh);
  ck("one_exact_inverse_span",fresh.split(change.new).length===2&&fresh.replace(change.new,change.old)===old);
  ck("only_eight_added_bytes",H.utf8(fresh).length-H.utf8(old).length===8&&change.byte_delta===8&&change.changes===1);
  ck("literal_old",change.old==="hB hC hcB hBLow12 hCut (by rw [hB12]) (by rw [hB12]; decide)");
  ck("literal_new",change.new==="hB hC hcB hBLow12 hCut (by rw [hB12]; decide) (by rw [hB12]; decide)");
  ck("existing_local_lemma_bounds",fresh.includes("(hlo : 14 ≤ B 12) (hhi : B 12 ≤ 16)"));
  ck("same_B12_fact",fresh.includes("have hB12 : FutureB U L 12 = 14 := by"));
  ck("same_call_arguments",fresh.includes("future_large_twelve (FutureB U L) (L + 1) (indexB L 12 hL (by decide))\n      "+change.new));
  const log=files["ORIGINAL_FAILED_COMPILE.log"];
  ck("exact_error_location",log.startsWith("P196/Actual196NongrowthAdjacency/OuterElevenTenEightEighteenThirteenthSupport.lean:499:30: error: unsolved goals\n"));
  ck("single_error",log.split(": error:").length===2);
  ck("single_closed_remaining_goal",log.trimEnd().endsWith("⊢ 14 ≤ 14")&&log.split("⊢").length===2);
  ck("original_run_identity",change.actual_run===52022083425&&change.actual_job===160848540719&&change.actual_head==="2ba372005161b11fd639de27e7e833b940f2a10a");
  const getHeaders=s=>Array.from(s.matchAll(/^(?:private )?(?:theorem|abbrev|def|structure)\s+[A-Za-z0-9_]+/gm)).map(m=>{const end=s.indexOf(":=",m.index);return {name:m[0],header:s.slice(m.index,end)};});
  const oh=getHeaders(old),nh=getHeaders(fresh);
  ck("all_28_headers_present",oh.length===28&&nh.length===28);
  for(let i=0;i<oh.length;i++)ck("same_header:"+oh[i].name,eq(oh[i],nh[i]));
  const publicStart=s=>s.indexOf("theorem actual196_");
  ck("whole_public_suffix_unchanged",old.slice(publicStart(old))===fresh.slice(publicStart(fresh)));
  const contracts=J(files["PUBLIC_TYPES_AND_BINDINGS.json"]),types=J(prior["review/INDEPENDENT_PUBLIC_TYPES.json"]);
  ck("three_current_targets",contracts.schema===1&&contracts.targets.length===3);
  ck("current_chain_scope",eq(contracts.scope,{accepted_inputs:49,new_modules:3,new_endpoints:3,native_stages:9}));
  ck("frozen_pending_admission_label_preserved",contracts.successful_TwelfthZero_restore_only.formal_root_admission_pending===true);
  const labels=["thirteenth","exclusion","joint"],typeBindings=[];
  const binderNames=["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"];
  const prefix=" :\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →";
  for(let n=0;n<3;n++) {
    const t=contracts.targets[n],label=labels[n],pr=J(prior["review/reviews/"+label+"/INDEPENDENT_SOURCE_REVIEW.json"]);
    const s=files[t.source_file],a=files[t.audit_file],sp=H.fingerprint(s),ap=H.fingerprint(a);
    ck(label+":prior_status",pr.schema===1&&pr.status==="PASS_UNCOMPILED"&&pr.candidate.commit==="06c137f97eb7fcbb8ae73628387175cebbdaa088");
    ck(label+":prior_module_endpoint",pr.module===t.module&&pr.endpoint===t.endpoint);
    ck(label+":prior_exact_scope",eq(pr.exact_source_scope,{new_modules:1,endpoints:1}));
    ck(label+":prior_receipt_pin",H.fingerprint(prior["review/reviews/"+label+"/INDEPENDENT_SOURCE_REVIEW.json"]).sha256===t.prior_source_authority.sha256);
    ck(label+":source_binding",sp.bytes===t.source_bytes&&sp.sha256===t.source_sha256&&sp.git_blob_sha1===t.source_git_blob_sha1);
    ck(label+":audit_binding",ap.bytes===t.audit_bytes&&ap.sha256===t.audit_sha256&&ap.sha256===pr.audit.sha256);
    ck(label+":unchanged_body_or_inverse",n===0?H.fingerprint(old).sha256===pr.source.sha256:sp.sha256===pr.source.sha256);
    const endName=t.endpoint.split(".").pop(),marker="theorem "+endName;
    const at=s.indexOf(marker),beg=at+marker.length,end=s.indexOf(" := by",beg),st=s.slice(beg,end);
    const abeg=a.indexOf("example")+"example".length,aend=a.indexOf(" := by",abeg),lit=a.slice(abeg,aend);
    ck(label+":one_public_endpoint",(s.match(/^theorem actual196_/gm)||[]).length===1&&at>=0);
    ck(label+":one_full_literal_example",(a.match(/^example$/gm)||[]).length===1&&aend>abeg);
    ck(label+":source_type_exact",st===t.original_type.literal_type&&st===pr.complete_source_type);
    ck(label+":literal_type_exact",lit===t.original_type.audit_literal_type&&lit===pr.complete_literal_audit_type);
    ck(label+":types_have_initial_LF",st.startsWith("\n")&&lit.startsWith("\n"));
    ck(label+":telescope_exact",t.original_type.public_telescope===pr.public_telescope&&st.startsWith(pr.public_telescope+prefix)&&lit.startsWith(pr.public_telescope+prefix));
    const names=Array.from(pr.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)).map(m=>m[1]);
    ck(label+":17_named_binders",eq(names,binderNames));
    ck(label+":14_premises",pr.original_binders===17&&pr.original_premises===14&&pr.conclusion_implications===5);
    ck(label+":literal_exact_endpoint_call",a.includes("  exact "+t.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
    ck(label+":one_axiom_request",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+t.endpoint));
    ck(label+":one_exact_audit_import",eq(a.match(/^import .+$/gm),["import "+t.module]));
    const imported=n===0?"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero":contracts.targets[n-1].module;
    ck(label+":source_import_chain",eq(s.match(/^import .+$/gm),["import "+imported]));
    for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ck(label+":option:"+option,s.includes(option));
    ck(label+":no_proof_escape",!/(^|\n)\s*(axiom|sorry|admit)\b|\bnative_decide\b/.test(s));
    ck(label+":prior_public_record",types.targets.some(x=>x.module===t.module&&x.complete_source_type===st&&x.complete_literal_audit_type===lit));
    typeBindings.push({name:label,module:t.module,endpoint:t.endpoint,source:{file:t.source_file,...sp},audit:{file:t.audit_file,...ap},public_telescope:pr.public_telescope,complete_source_type:st,complete_literal_audit_type:lit,source_type_sha256:H.fingerprint(st).sha256,literal_type_sha256:H.fingerprint(lit).sha256,header_count:getHeaders(s).length});
  }
  const admission=J(I.admission_text),adpin=H.fingerprint(I.admission_text);
  ck("genuine_admission_bytes",adpin.bytes===34213&&adpin.sha256==="d352817a8d206e389167a5fa3df0d587625970b2239956d3ec7feceeaf2fd20e"&&adpin.git_blob_sha1==="887d468b5cb97e6b54558190993de75af608ecf7");
  ck("genuine_admission_status",admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&admission.accepted_modules===1&&admission.accepted_endpoints===1);
  ck("only_prefix_accepted",admission.accepted_inputs_before===48&&admission.branch_closure_count_after===49&&admission.targets.length===1);
  ck("aggregate_failed_preserved",admission.original_run.run===52022083425&&admission.original_run.job===160848540719&&admission.original_run.head==="2ba372005161b11fd639de27e7e833b940f2a10a"&&admission.original_run.aggregate==="failure");
  ck("no_later_success_inferred",admission.failed_next.compile_returncode===1&&admission.failed_next.later_modules_unattempted===2&&admission.failed_next.module===contracts.targets[0].module);
  const accepted=admission.targets[0],oldInputs=J(prior["candidate/INPUT_BINDINGS.json"]),oldGraph=J(prior["candidate/EXACT_SOURCE_CLOSURE.json"]);
  ck("old48_provider_records",oldInputs.accepted_inputs===48&&oldInputs.accepted_records.length===48);
  ck("old52_graph",oldGraph.nodes===52&&oldGraph.project_edges===88&&oldGraph.standard_edges===5&&Object.keys(oldGraph.graph).length===52);
  ck("old93_total_edges",oldGraph.edges.length===93&&oldGraph.edges.filter(x=>x.kind==="project").length===88&&oldGraph.edges.filter(x=>x.kind==="standard").length===5);
  for(const [m,imports] of Object.entries(oldGraph.graph)) {
    ck("graph_no_duplicate_imports:"+m,new Set(imports).size===imports.length);
    for(const im of imports)ck("graph_closed:"+m+"->"+im,im.startsWith("P196.")?Object.prototype.hasOwnProperty.call(oldGraph.graph,im):im.startsWith("Std"));
  }
  for(const r of oldInputs.accepted_records) {
    ck("accepted48_graph:"+r.module,eq(oldGraph.graph[r.module],r.imports));
    ck("accepted48_source_pin:"+r.module,r.source&&Number.isInteger(r.source.bytes)&&/^[a-f0-9]{64}$/.test(r.source.sha256));
    ck("accepted48_object_pin:"+r.module,r.object&&Number.isInteger(r.object.bytes)&&/^[a-f0-9]{64}$/.test(r.object.sha256));
  }
  const oldZero=oldGraph.targets.find(t=>t.module===accepted.module);
  ck("prefix_source_exact",oldZero&&accepted.source.bytes===oldZero.source.bytes&&accepted.source.sha256===oldZero.source.sha256&&accepted.source.git_blob_sha1===oldZero.source.git_blob_sha1);
  ck("prefix_audit_exact",oldZero&&accepted.audit.bytes===oldZero.audit.bytes&&accepted.audit.sha256===oldZero.audit.sha256&&accepted.audit.git_blob_sha1===oldZero.audit.git_blob_sha1);
  ck("prefix_not_already_in_old48",!oldInputs.accepted_records.some(r=>r.module===accepted.module));
  ck("prefix_object_pin",accepted.object.bytes===6023432&&accepted.object.sha256==="857b9cbe98b16eeeafc1438aa53f7283cb9c97436c318345b57b264caf92ad06"&&accepted.object.git_blob_sha1==="e2a204cb9d2004c1f205342fc8fe7a5420143014");
  ck("prefix_original_provider",accepted.object.commit==="35b11e69eb1705e7766b41d86c74a6b3e46dbe0c"&&accepted.object.original_zip_mode===33188&&accepted.object.original_permission_mode===420);
  ck("prefix_null_authorities",accepted.trace_sha256===null&&accepted.canonical_replay_key===null);
  ck("prefix_three_passed_stages",accepted.stages.length===3&&eq(accepted.stages.map(x=>x.stage),["compile","official_replay","imported_audit"])&&accepted.stages.every(x=>x.status==="passed"&&x.returncode===0));
  ck("current49_plus3_same_graph",oldInputs.accepted_records.length+1+contracts.targets.length===oldGraph.nodes);
  for(const t of contracts.targets)ck("current_import_graph:"+t.module,eq(oldGraph.graph[t.module],files[t.source_file].match(/^import (.+)$/gm).map(x=>x.slice(7))));
  const result={schema:1,status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,type_bindings:typeBindings,qualifications:{old_full_review_reused:true,old_check_count:3126,old_author_check_count:533,old_checks_not_rerun_here:true,current_source_uncompiled:true,current_native_execution:0,current_controller_execution:0,current_original_endpoint_requests:0}};
  return result;
}

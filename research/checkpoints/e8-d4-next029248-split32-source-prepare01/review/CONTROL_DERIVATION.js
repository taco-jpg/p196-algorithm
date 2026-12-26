function applyRegions(original, groups) {
 let text=original;const out=[];
 for (const [name,before,after] of groups) {
  if(!before||before===after)throw Error("Empty or unchanged region "+name);
  const offsets=[];for(let i=0;(i=text.indexOf(before,i))>=0;i+=before.length)offsets.push(i);
  if(!offsets.length)throw Error("Missing region "+name);
  const prior=pin(text),afterOffsets=offsets.map((o,i)=>o+i*(after.length-before.length));
  for(let i=offsets.length-1;i>=0;i--)text=text.slice(0,offsets[i])+after+text.slice(offsets[i]+before.length);
  out.push({name,before,after,occurrences:offsets.length,before_offsets_utf16:offsets,after_offsets_utf16:afterOffsets,input:prior,output:pin(text)});
 }
 let back=text;
 for(const g of out.slice().reverse()){
  for(const at of g.after_offsets_utf16.slice().reverse()){
   if(back.slice(at,at+g.after.length)!==g.after)throw Error("Inverse region "+g.name);
   back=back.slice(0,at)+g.before+back.slice(at+g.after.length);
  }
  if(JSON.stringify(pin(back))!==JSON.stringify(g.input))throw Error("Intermediate inverse "+g.name);
 }
 if(back!==original)throw Error("Complete inverse mismatch");
 return {text,groups:out,baseline:pin(original),derived:pin(text),forward_byte_exact:true,inverse_byte_exact:true};
}


function prettyPython(value) {
 const s=JSON.stringify(value,null,4);let out="",quote=false,esc=false;
 for(let i=0;i<s.length;){const c=s[i];if(quote){out+=c;i++;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quote=false;}
 else if(c==='"'){quote=true;out+=c;i++;}
 else {const m=s.slice(i).match(/^(true|false|null)\b/);if(m){out+=({true:"True",false:"False",null:"None"})[m[1]];i+=m[1].length;}else {out+=c;i++;}}}
 return out;
}


function jsonInverse(before,after) {
 const a=JSON.parse(before),b=JSON.parse(after),keys=[...new Set([...Object.keys(a),...Object.keys(b)])],groups=[];
 for(const key of keys)if(JSON.stringify(a[key])!==JSON.stringify(b[key])||Object.hasOwn(a,key)!==Object.hasOwn(b,key))
  groups.push({key,before_present:Object.hasOwn(a,key),after_present:Object.hasOwn(b,key),before:a[key]??null,after:b[key]??null});
 const apply=(initial,forward)=>{const x=JSON.parse(JSON.stringify(initial));for(const g of groups){const present=forward?g.after_present:g.before_present,value=forward?g.after:g.before;if(present)x[g.key]=JSON.parse(JSON.stringify(value));else delete x[g.key];}
 const ordered={};for(const key of forward?Object.keys(b):Object.keys(a))ordered[key]=x[key];return JSON.stringify(ordered,null,2)+"\n";};
 if(apply(a,true)!==after||apply(b,false)!==before)throw Error("Whole JSON byte inverse");
 return {baseline:pin(before),derived:pin(after),groups,original_top_key_order:Object.keys(a),derived_top_key_order:Object.keys(b),forward_byte_exact:true,inverse_byte_exact:true};
}


function assembleFixedInputs() {
  const pre="d4_next029248_split32_source_prepare01_";
  const A=new Function(load("frontier_integrity_source")+";return {textPin,sha1,sha256,utf8};")();
  const pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes}),clone=x=>JSON.parse(JSON.stringify(x));
  const cfg=load(pre+"prep_config"),oldOuter=JSON.parse(load(pre+"baseline_outer").text);
  const packet=JSON.parse(load(pre+"source_packet").text),dep=JSON.parse(load(pre+"new_dependencies").text);
  const peer=JSON.parse(load(pre+"source_peer").text),pc=JSON.parse(load(pre+"source_peer_checks").text),pt=JSON.parse(load(pre+"source_peer_whole_tree").text);
  if(peer.schema!=="e8-next4096-independent-source-api-review-v1"||peer.status!=="INDEPENDENT_SOURCE_API_REVIEW_PASS_UNCOMPILED"||
     peer.check_count!==4692||pc.checks.length!==4692||pt.checks.length!==871)throw Error("Genuine root source peer is required");
  const sourceCP=packet.checkpoint;
  const evidenceAssets=packet.members.map(f=>({name:f.path.slice(sourceCP.length+1),bundle_path:"original_source_packet/"+f.path.slice(sourceCP.length+1),...pin(f),source_path:f.path}));
  evidenceAssets.push(
    {name:"source_packet",bundle_path:"original_source_packet/SOURCE_PACKET.json",...pin(load(pre+"source_packet")),body_store:pre+"source_packet"},
    {name:"source_author",bundle_path:"original_source_packet/AUTHOR_READBACK.json",...pin(load(pre+"source_author")),body_store:pre+"source_author"},
    {name:"source_peer",bundle_path:"reviews/source_review.root.json",...pin(load(pre+"source_peer")),body_store:pre+"source_peer"},
    {name:"source_peer_checks",bundle_path:"reviews/static_checks.root.json",...pin(load(pre+"source_peer_checks")),body_store:pre+"source_peer_checks"},
    {name:"source_peer_whole_tree",bundle_path:"reviews/whole_tree.root.json",...pin(load(pre+"source_peer_whole_tree")),body_store:pre+"source_peer_whole_tree"},
    {name:"preceding20_acceptance",bundle_path:"accepted_history/ACCEPTED_PRECEDING20_ROOT.json",...pin(load(pre+"preceding20_acceptance_root")),body_store:pre+"preceding20_acceptance_root"});
  const evidenceCopies=evidenceAssets.map(x=>({bundle_path:x.bundle_path,path:cfg.evidence_prefix+"/"+x.bundle_path.replaceAll("/","__"),sha256:x.sha256,bytes:x.bytes}));
  const st=clone(oldOuter.staging);
  st.input_checkpoint_prefix=cfg.checkpoint;st.source_branch=cfg.source_branch;st.source_plan_path=cfg.source_plan_path;
  st.source_modules=Object.fromEntries(dep.targets.map(x=>[x.module,x]));st.source_files=packet.source_files;st.target_order=dep.target_order;
  st.evidence_copies=evidenceCopies;
  st.actual_metadata=st.actual_metadata.map(x=>({...x,path:x.path.replace("d4_next028736_split32_from646_v1","d4_next029248_split32_from646_v1")}));
  st.required_project_dependency_names=dep.required_accepted_modules;
  st.original203_binding={path:"original_source_packet/DEPENDENCIES.json",...pin(load(pre+"new_dependencies"))};
  st.source_packet={path:"original_source_packet/SOURCE_PACKET.json",...pin(load(pre+"source_packet"))};
  st.source_contract={path:"original_source_packet/CONTRACT.json",...pin(load(pre+"new_contract"))};
  st.source_peer={path:"reviews/source_review.root.json",...pin(load(pre+"source_peer")),status:peer.status};
  st.source_peer_checks={path:"reviews/static_checks.root.json",...pin(load(pre+"source_peer_checks"))};
  st.source_peer_whole_tree={path:"reviews/whole_tree.root.json",...pin(load(pre+"source_peer_whole_tree"))};
  st.preceding20_acceptance={path:"accepted_history/ACCEPTED_PRECEDING20_ROOT.json",...pin(load(pre+"preceding20_acceptance_root")),publication:"8a67a85d511dc27f50066dc292aac41ac12d88bd"};
  const candidate=load(pre+"source_candidate");
  st.repair_candidate={commit:candidate.commit,tree:candidate.tree,parent:candidate.parent.commit};
  st.target_count=160;st.printed_endpoints=160;st.same_cohort_edges=dep.same_cohort_edges;
  const iv=JSON.parse(load(pre+"new_inverses").text);
  const originals=iv.original_32_facade_derivatives.map(x=>({module:x.module,range:packet.source_files.find(f=>f.module===x.module).range,pin:x.original,public_header_and_footer_exact:true}));
  delete st.original_unattempted_four;st.original_unattempted_thirty_two=originals;
  st.exact_public_statements=dep.targets.map(x=>({module:x.module,endpoint:x.endpoints[0],type:x.expanded_public_type}));
  st.original_bundle_members=160+1+evidenceAssets.length;
  const stage=clone(oldOuter.staging.source_stage);
  stage.repair_candidate=st.repair_candidate;stage.source_files=st.source_files;stage.source_packet=st.source_packet;
  stage.source_peer=st.source_peer;stage.source_peer_checks=st.source_peer_checks;stage.source_peer_whole_tree=st.source_peer_whole_tree;
  stage.preceding20_acceptance=st.preceding20_acceptance;
  stage.accepted_dependency_names=st.required_project_dependency_names;stage.original203_binding=st.original203_binding;
  stage.actual_metadata=st.actual_metadata;stage.same_cohort_edges=st.same_cohort_edges;
  stage.unique_interval=[29248,33344];stage.unique_indices=4096;
  delete stage.original_unattempted_four_preserved;stage.original_unattempted_thirty_two_preserved=originals;
  delete stage.unselected249_not_scheduled;stage.unselected217_not_scheduled=true;
  delete stage.prior_accepted155_not_scheduled;stage.prior_accepted175_not_scheduled=true;
  delete stage.prior4_of_original257_now_accepted_not_scheduled;stage.prior8_of_original257_now_accepted_not_scheduled=true;
  stage.prior_accepted_unique_indices=48704;
  st.source_stage=stage;
  const plan=JSON.parse(load(pre+"baseline_proof_plan").text);
  plan.branch=cfg.source_branch;plan.target_order=st.target_order;plan.modules=st.source_modules;
  plan.target_counts={modules:160,restoration_modules:0,new_proof_modules:160,literal_data_modules:0,printed_endpoints:160,restored_endpoints:0,new_endpoints:160};
  plan.scope.proof_modules=160;plan.scope.printed_endpoints=160;plan.scope.source_index_interval=[29248,33344];
  plan.scope.unique_source_indices=4096;plan.scope.private_decisions=128;plan.scope.typed_joins=96;plan.scope.same_cohort_edges=128;
  delete plan.scope.prior_accepted155_not_scheduled;plan.scope.prior_accepted175_not_scheduled=true;
  delete plan.scope.prior4_of_original257_now_accepted_not_scheduled;plan.scope.prior8_of_original257_now_accepted_not_scheduled=true;
  delete plan.scope.unselected249_not_scheduled;plan.scope.unselected217_not_scheduled=true;
  plan.evidence=plan.evidence.slice(0,465).concat([...evidenceCopies,...st.actual_metadata].map(({path,sha256,bytes})=>({path,sha256,bytes})));
  delete plan.d4_next028736_split32_staging;plan.d4_next029248_split32_staging=stage;
  const save=(key,value)=>{const text=JSON.stringify(value,null,2)+"\n",p={...A.textPin(text),text};store(pre+key,p);return p};
  const proof=save("prepared_proof_plan",plan);
  st.proof_plan={path:cfg.checkpoint+"/bundle/proof_plan.json",sha256:proof.sha256,bytes:proof.bytes};
  const bundleAssets=evidenceAssets.concat(st.source_files.map(x=>({name:"target:"+x.module,bundle_path:"source/"+x.module.replaceAll(".","/")+".lean",...pin(x),source_path:sourceCP+"/"+x.path})),
    [{name:"proof_plan",bundle_path:"proof_plan.json",...pin(proof),body_store:pre+"prepared_proof_plan"}]);
  const bundleBindings=bundleAssets.map(x=>({path:"bundle/"+x.bundle_path,sha256:x.sha256,bytes:x.bytes}));
  const stat=JSON.parse(load(pre+"baseline_static").text);
  stat.schema="e8-d4-next029248-split32-hosted-static-input-files-v1";stat.input_checkpoint_prefix=cfg.checkpoint;
  stat.bundle_files=bundleBindings;stat.bundle_file_count=bundleAssets.length;stat.bundle_bytes=bundleAssets.reduce((n,x)=>n+x.bytes,0);
  const staticFile=save("prepared_static",stat);
  st.static_inputs={path:cfg.control_prefix+"/STATIC_FILES.json",sha256:staticFile.sha256,bytes:staticFile.bytes};
  store(pre+"new_staging",st);store(pre+"bundle_assets",bundleAssets);store(pre+"evidence_assets",evidenceAssets);store(pre+"new_bundle_bindings",bundleBindings);
  const counts={bundle:bundleAssets.length,evidence:evidenceAssets.length,actual_metadata:3,new_writes:bundleAssets.length+3,proof_evidence:plan.evidence.length,targets:160,endpoints:160,imports:203,pairs:646};
  store(pre+"expected_counts",counts);store(pre+"new_scope",plan.scope);
  if(counts.bundle!==384||counts.evidence!==223||counts.new_writes!==387||counts.proof_evidence!==691)throw Error("Fixed160 counts");
  return {proof:pin(proof),static:pin(staticFile),counts};
}


function deriveDriver(inputs) {
 const {baseline,functions,constantOffsets,cfg,staging,bundleBindings,proofPlan,staticPin}=inputs;
 const functionEdits={}, groups=[];
 const literal=(name,value)=>{
  const i=constantOffsets.findIndex(x=>x.name===name);if(i<0)throw Error("Missing constant "+name);
  const start=constantOffsets[i].offset,end=constantOffsets[i+1].offset,before=baseline.slice(start,end);
  const trailing=before.match(/\n+$/)?.[0]||"\n";
  groups.push(["constant:"+name,before,name+" = "+prettyPython(value)+trailing]);
 };
 literal("BRANCH",cfg.branch);literal("WORKFLOW",cfg.workflow);
 literal("SCHEMA","e8-d4-next029248-split32-hosted-source-prepare-plan-v1");
 literal("C11",cfg.control_prefix);
 literal("STATIC_INPUTS",{path:cfg.control_prefix+"/STATIC_FILES.json",sha256:staticPin.sha256,bytes:staticPin.bytes});
 literal("INPUT_CHECKPOINT",cfg.checkpoint);literal("STAGING",staging);literal("BUNDLE_BINDINGS",bundleBindings);
 literal("NEW_PLAN",cfg.source_plan_path);literal("EVIDENCE_PREFIX",cfg.evidence_prefix);
 literal("LOCAL_BRANCH",cfg.source_branch);literal("COHORT_ID",cfg.cohort_id);
 literal("TARGET_ORDER",proofPlan.target_order);literal("TARGET_BINDINGS",proofPlan.modules);
 literal("EXPECTED_COUNTS",proofPlan.target_counts);literal("EXPECTED_SCOPE",proofPlan.scope);
 groups.push(["fixed-profile-docstring",
  "Restore original646 and freeze only sixteen32 children plus four next unattempted128 facades.",
  "Restore original646 and freeze only128 new32 children plus32 next unattempted128 facades."]);
 const edit=(name,changes)=>{
  const r=applyRegions(functions[name],changes);functionEdits[name]=r;groups.push(["function:"+name,functions[name],r.text]);
 };
 edit("common",[["fixed runner and workflow job","next028736","next029248"]]);
 edit("validate_static",[
  ["static schema","next028736","next029248"],
  ["fixed384 input inventory",'len(manifest["bundle_files"]) == 73','len(manifest["bundle_files"]) == 384']
 ]);
 edit("build_actual_specification",[["fixed copy diagnostic","Exact 73-input copy readback differs","Exact 384-input copy readback differs"]]);
 const oldValidator=functions.validate_split32_plan;
 const reviewStart=oldValidator.indexOf('    review = read_json(');
 const reviewEnd=oldValidator.indexOf('    packet = read_json(',reviewStart);
 if(reviewStart<0||reviewEnd<=reviewStart)throw Error("Review boundary");
 const newReview=String.raw`
    review = read_json(regular(bundle, STAGING["source_peer"]["path"]))
    need(review["schema"] == "e8-next4096-independent-source-api-review-v1" and
         review["status"] == "INDEPENDENT_SOURCE_API_REVIEW_PASS_UNCOMPILED" and
         review["reviewer"] == "/root" and review["candidate"] == STAGING["repair_candidate"] and
         review["source_packet"] ==
             {key: STAGING["source_packet"][key] for key in ("git_blob", "sha256", "bytes")} and
         review["source_files"] == [
             {key: item[key] for key in ("module", "path", "git_blob", "sha256", "bytes", "range", "endpoint")}
             for item in STAGING["source_files"]] and
         len(review["source_files"]) == 160 and
         sum(item["bytes"] for item in review["source_files"]) == 214752 and
         review["scope"] == {"start": 29248, "end_exclusive": 33344, "unique_indices": 4096,
             "original128_sources": 32, "new32_children": 128, "new128_facades": 32,
             "modules": 160, "endpoints": 160, "private_decisions": 128, "typed_joins": 96,
             "external_imports": 203, "actual_input_pairs": 646} and
         review["source_checks"] == {
             "all217_full_Git_payloads_exact": True, "source_bytes": 214752,
             "closed_witness_unchanged": True, "no_sorry_admit_native_decide_new_axioms": True,
             "all192_derivations_forward_and_reverse_exact": True,
             "child_inverse_groups": 384, "facade_inverse_groups": 224,
             "original128_inverse_groups": 128, "typed_joins": 96,
             "same_cohort_imports": 128, "original128_public_types_preserved": True} and
         review["dependencies"] == {
             "descriptor": {key: STAGING["original203_binding"][key] for key in ("git_blob", "sha256", "bytes")},
             "actual_input_pairs": 646, "complete_original_records": 203,
             "all_fields_and_provenance_exact": True, "recursive_closure_exact": True,
             "no_new_canonical_map": True, "no_accepted_targets_scheduled": True} and
         review["coverage"] == {
             "interval": [29248, 33344], "unique_indices": 4096,
             "disjoint_from_current_accepted": {
                 "publication": STAGING["preceding20_acceptance"]["publication"],
                 "root": {key: STAGING["preceding20_acceptance"][key] for key in ("git_blob", "sha256", "bytes")},
                 "modules": 175, "covered": 48704,
                 "union": [[0, 29248], [101440, 114752], [199744, 205888]]}} and
         review["checks"] == {key: STAGING["source_peer_checks"][key] for key in ("git_blob", "sha256", "bytes")} and
         review["check_count"] == 4692 and
         review["whole_tree"] == {key: STAGING["source_peer_whole_tree"][key] for key in ("git_blob", "sha256", "bytes")} and
         review["whole_tree_checks"] == 871 and
         all(type(review[key]) is int and review[key] == 0 for key in
             ("new_proof_acceptance", "source_predicate_evaluations", "compiler_invocations",
              "original_log_or_archive_reads", "ref_writes")) and review["P196_status"] == "UNDECIDED",
         "Genuine independent160-source review or exact current accepted coverage differs")
    review_checks = read_json(regular(bundle, STAGING["source_peer_checks"]["path"]))
    need(review_checks["schema"] == "e8-next4096-independent-source-api-checks-v1" and
         review_checks["status"] == "ALL_PASS" and len(review_checks["checks"]) == 4692 and
         all(item["ok"] is True for item in review_checks["checks"]),
         "The complete genuine independent source checks differ")
    whole = read_json(regular(bundle, STAGING["source_peer_whole_tree"]["path"]))
    need(whole["status"] == "FULL_EXPECTED_OVERLAY_AND_UNCHANGED_PARENT" and
         whole["candidate_tree"] == STAGING["repair_candidate"]["tree"] and
         whole["parent_tree"] == "308d766cea2dc5fcf8892867174b36bc839f0426" and
         whole["files"] == 218 and len(whole["checks"]) == 871 and
         all(item["ok"] is True for item in whole["checks"]),
         "The independent source overlay and preserved parent differ")
    prior = read_json(regular(bundle, STAGING["preceding20_acceptance"]["path"]))
    need(prior["schema"] == "e8-d4-next028736-original-root-acceptance-v1" and
         prior["status"] == "LEAN_ACCEPTED_20_MODULES_20_ENDPOINTS_512_UNIQUE_INDICES" and
         prior["new_modules"] == prior["new_endpoints"] == 20 and prior["new_unique_indices"] == 512 and
         prior["source_index_interval"] == [28736, 29248] and
         prior["accepted_D4_after"] == {
             "modules": 175, "endpoints": 175, "covered": 48704, "total": 237443, "remaining": 188739,
             "coverage": [[0, 29248], [101440, 114752], [199744, 205888]]} and
         prior["canonical_intake_created"] is False and
         all(prior["verification"][key] is True for key in
             ("strict_Lean4_build", "official_same_object_replay", "imported_endpoint_axiom_audit",
              "source_statement_review", "all60_original_actions_pass", "original_source_and_objects_unchanged")) and
         type(prior["verification"]["new_root_compilation_or_replay"]) is int and
         prior["verification"]["new_root_compilation_or_replay"] == 0,
         "Preceding20 original acceptance must be preserved and excluded, without creating another input")
`;
 const oldFutureStart=oldValidator.indexOf('         contract["required_future_guards"] == [');
 const oldFutureEnd=oldValidator.indexOf('         all(contract[key] is None for key in',oldFutureStart);
 const newFuture=String.raw`         contract["required_future_guards"] == [
             "Restore the exact original646 source and object records under their original provenance.",
             "Require all160 new target paths absent in the restored original646 workspace; source915f absence was not independently inspected here.",
             "Create128 new32 children and32 original-name128 typed facades in that restored workspace. Their32 original unaccepted128 proof bodies remain immutable history; no accepted or existing source file may be overwritten.",
             "Reject any different or extra target, dependency, interval, public parameter, source body, or accepted-target replay.",
             "Use exact closed independent source/API peer; do not treat author static checks as compiler acceptance."] and
`;
 const vchanges=[
  ["genuine root review schema and preceding acceptance",oldValidator.slice(reviewStart,reviewEnd),newReview],
  ["source profile identities","next028736","next029248"],
  ["preserve actual preceding20 acceptance schema",'prior["schema"] == "e8-d4-next029248-original-root-acceptance-v1"','prior["schema"] == "e8-d4-next028736-original-root-acceptance-v1"'],
  ["fixed scope diagnostic","Only the sixteen32 children and four original128 facades are allowed","Only128 new32 children and32 original128 facades are allowed"],
  ["actual packet status",'"SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW"','"SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW"'],
  ["source count and bytes",'packet["source_count"] == 20 and packet["source_bytes"] == 26844','packet["source_count"] == 160 and packet["source_bytes"] == 214752'],
  ["packet exact new range and counts",
   String.raw`packet["scope"] == {"start": 28736, "end_exclusive": 29248, "unique_indices": 512,
             "original128_sources": 4, "new32_children": 16, "new128_facades": 4,
             "modules": 20, "endpoints": 20, "private_decisions": 16, "typed_joins": 12,
             "external_imports": 203, "actual_input_pairs": 646}`,
   String.raw`packet["scope"] == {"start": 29248, "end_exclusive": 33344, "unique_indices": 4096,
             "original128_sources": 32, "new32_children": 128, "new128_facades": 32,
             "modules": 160, "endpoints": 160, "private_decisions": 128, "typed_joins": 96,
             "external_imports": 203, "actual_input_pairs": 646}`],
  ["packet diagnostic","The closed twenty-source next-block packet differs","The closed160-source next-block packet differs"],
  ["current source contract partition",
   String.raw`"accepted155_not_scheduled", "original257_snapshot_preserved",
              "prior4_now_accepted_not_scheduled",
              "selected4_original128_replaced_by_exact16plus4_derivatives",
              "other249_not_scheduled", "excluded1024_not_scheduled"`,
   String.raw`"accepted155_not_scheduled", "preceding20_attempted_not_scheduled", "original257_snapshot_preserved",
              "prior4_now_accepted_not_scheduled",
              "selected32_original128_replaced_by_exact128plus32_derivatives",
              "other217_not_scheduled", "excluded1024_not_scheduled"`],
  ["actual160 future source guards",oldValidator.slice(oldFutureStart,oldFutureEnd),newFuture],
  ["public statement diagnostic","The four original public statements, exact new scope or preservation differs","The32 original public statements, exact new scope or preservation differs"],
  ["exact128 internal edges",'len(edges) == 16','len(edges) == 128'],
  ["internal edge diagnostic","Exact actual203 closure or sixteen child-to-facade edges differ","Exact actual203 closure or128 child-to-facade edges differ"]
 ];
 edit("validate_split32_plan",vchanges);
 edit("prepare",[
  ["fixed387 fresh writes",'len({name for name, _ in prepared}) == 76','len({name for name, _ in prepared}) == 387'],
  ["staging schema","next028736","next029248"],
  ["selected target count",'"selected_target_count": 20','"selected_target_count": 160'],
  ["selected endpoint count",'"selected_endpoint_count": 20','"selected_endpoint_count": 160'],
  ["result target count",'"target_count": 20','"target_count": 160'],
  ["result endpoint count",'"printed_endpoints": 20','"printed_endpoints": 160']
 ]);
 edit("checked_staging",[
  ["staging schema","next028736","next029248"],
  ["scope diagnostic","fixed twenty-source split32 scope","fixed160-source split32 scope"],
  ["checked target count",'record["selected_target_count"] == 20','record["selected_target_count"] == 160'],
  ["checked endpoint count",'record["selected_endpoint_count"] == 20','record["selected_endpoint_count"] == 160']
 ]);
 edit("freeze",[
  ["freeze output identities","next028736","next029248"],
  ["fixed commit description","sixteen32 children and four original128 facades","128 new32 children and32 original128 facades"],
  ["target count",'"target_count": 20','"target_count": 160'],
  ["endpoint count",'"printed_endpoints": 20','"printed_endpoints": 160'],
  ["proof count",'"proof_modules": 20','"proof_modules": 160']
 ]);
 const result=applyRegions(baseline,groups);
 const finalFunctions={};const matches=[...result.text.matchAll(/^def (\w+)\(/gm)];
 for(let i=0;i<matches.length;i++)finalFunctions[matches[i][1]]=result.text.slice(matches[i].index,matches[i+1]?.index??result.text.length);
 const changed=Object.keys(functions).filter(k=>functions[k]!==finalFunctions[k]);
 if(changed.join("|")!==["common","validate_static","build_actual_specification","validate_split32_plan","prepare","checked_staging","freeze"].join("|"))throw Error("Unexpected changed functions");
 if(Object.keys(finalFunctions).length!==41)throw Error("Function count");
 return {...result,functionEdits,changed_functions:changed,unchanged_functions:Object.keys(functions).filter(k=>!changed.includes(k)),functions:finalFunctions};
}


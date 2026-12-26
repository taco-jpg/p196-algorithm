/* Metadata-only custody verifier. No compiler, intake, network, or original acquisition is invoked by this function. */
function auditPhase11FrozenSource(input, pin, hashTree, scanDocs) {
 const checks=[], canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const check=(name,ok,evidence={})=>checks.push({name,pass:!!ok,evidence});
 const R=input.receipt.json,F=input.freeze.json,A=input.actual_commit.json,P=input.proof_plan.json,S=input.staging.json,C=input.changed.json,V=input.validation.json;
 const prefix=input.assignment.root_whole_output.prefix+"/",files=R.files,byPath=Object.fromEntries(files.map(f=>[f.path,f])),expected=input.expected_packet.json;
 const match=(r,b)=>!!r&&r.sha256===b.sha256&&r.bytes===b.bytes&&(!b.git_blob||r.git_blob_sha===b.git_blob);
 for(const x of input.full_text_inputs) check("full-text pin "+x.label,eq(pin(x.text),x.pin),{pin:x.pin});
 check("complete original receipt",R.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&R.complete_member_count===495&&files.length===495,{status:R.status,files:files.length});
 check("collector execution identity",R.publisher_commit===input.assignment.collector_head&&R.publisher_run===input.assignment.run,{head:R.publisher_commit,run:R.publisher_run});
 check("original preparation identity",R.original_head==="5d7153e90e4458afef99c8fa6ba3364a3030b2e4"&&R.original_run===52020076086&&R.original_job===160842146564&&R.original_attempt===1,{head:R.original_head,run:R.original_run,job:R.original_job});
 check("original run success metadata",eq(R.original_run_metadata,{conclusion:"success",head_branch:"research/e8-phase-eleven-carry-sixth-source-prepare04",head_sha:R.original_head,id:R.original_run,path:".github/workflows/research-e8-phase-eleven-carry-sixth-source-prepare04.yml",run_attempt:1,status:"completed"}));
 check("collector zero execution",["proof_calls","intake_calls","source_helper_calls","ref_writes","commit_writes"].every(k=>R[k]===0));
 const artifacts=[{artifact_id:17940207103,bytes:492,label:"original_upload_receipt",sha256:"54173a7912484b78952b11f046bc4dc434b2a3515e5c8d4916b24c66af01c5c0",status:"EXACT_ARCHIVE_AND_MEMBERS_PREPARED"},{artifact_id:17940595730,bytes:9609176,label:"original_output",sha256:"eabfbcdd354c86377014475989e43ca2ca2d462a6de70fdfb1dd3dedc706e0a9",status:"EXACT_ARCHIVE_AND_MEMBERS_PREPARED"}];
 check("both exact original archive identities",eq(R.artifacts,artifacts),{artifacts});
 check("whole output root",R.current_tree===input.assignment.output_tree&&R.output_tree===input.assignment.output_tree,{tree:R.output_tree});
 check("unique original output paths",new Set(files.map(f=>f.path)).size===files.length);
 const dirs=new Map([["",[]]]);
 for(const f of files){
  const rel=f.path.slice(prefix.length);
  check("preserved file metadata "+rel,f.path.startsWith(prefix)&&rel&&!rel.split("/").some(x=>!x||x==="."||x==="..")&&/^[a-f0-9]{40}$/.test(f.git_blob_sha)&&/^[a-f0-9]{64}$/.test(f.sha256)&&Number.isSafeInteger(f.bytes)&&f.bytes>=0,{git_blob:f.git_blob_sha,sha256:f.sha256,bytes:f.bytes});
  const parts=rel.split("/"),leaf=parts.pop();let d="";
  for(const p of parts){const n=d?d+"/"+p:p;if(!dirs.has(n)){dirs.set(n,[]);dirs.get(d).push({path:p,mode:"040000",type:"tree",child:n});}d=n;}
  dirs.get(d).push({path:leaf,mode:"100644",type:"blob",sha:f.git_blob_sha});
 }
 const hashes=new Map();
 for(const d of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length))hashes.set(d,hashTree(dirs.get(d).map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.type==="tree"?hashes.get(e.child):e.sha}))));
 check("receipt reconstructs exact root-preserved prefix",hashes.get("")===input.assignment.root_whole_output.prefix_tree&&dirs.size===51,{prefix_tree:hashes.get(""),directories:dirs.size});
 check("root publication sole parent/tree",input.root_publication.sha===input.assignment.root_whole_output.publication.commit&&input.root_publication.tree.sha===input.assignment.root_whole_output.publication.tree&&input.root_publication.parents.length===1&&input.root_publication.parents[0].sha===input.assignment.root_whole_output.publication.parent);
 check("root publication exact prefix link",input.prefix_binding.length===1&&input.prefix_binding[0].type==="tree"&&input.prefix_binding[0].git_blob===hashes.get(""),{binding:input.prefix_binding[0]});
 const frozen={source_commit:"18b1b28748070a86f8b7d71ef4329361e8f2799e",source_tree:"2a0536f5aa7ffff6b7ed2a8519a1d0a1232849cb",parent_commit:"8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65"};
 for(const [k,v] of Object.entries(frozen))check("freeze "+k,F[k]===v&&A[k]===v&&input.freeze_phase.json[k]===v,{actual:F[k],expected:v});
 check("freeze exact local branch and prerequisite",F.branch==="e8-native-source/e8-phase-eleven-carry-sixth04"&&A.local_branch===F.branch&&F.bundle_base==="d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 check("freeze remains source only",F.status==="PHASE_ELEVEN_CARRY_SIXTH_FROZEN_NOT_COMPILED"&&F.all_new_targets_uncompiled===true&&F.new_acceptance_claimed===false&&F.all_preexisting_sources_preserved===true&&["compiler_invocations","checker_invocations","predicate_or_graph_queries","original_intake_main_invocations","remote_ref_mutations"].every(k=>F[k]===0));
 check("freeze scope 3/10/102",F.target_count===3&&F.proof_modules===3&&F.literal_modules===0&&F.printed_endpoints===10&&F.required_project_dependencies===102);
 check("both plan aliases exact",match(byPath[prefix+"original_output/freeze/phase_eleven_carry_sixth_source_pins.json"],input.proof_plan.pin)&&match(byPath[prefix+"original_output/freeze/changed_files/"+F.source_plan.path],input.proof_plan.pin));
 check("actual plan equals reviewed plan",eq(input.proof_plan.pin,expected.controls.proof_plan)&&F.source_plan.sha256===input.proof_plan.pin.sha256&&F.source_plan.bytes===input.proof_plan.pin.bytes&&F.source_plan.path==="research/ci/e8_prefix_certificate_recovery/phase_eleven_carry_sixth04_source_pins.json"&&F.source_input_plan_sha256===input.proof_plan.pin.sha256);
 check("opaque bundle exact metadata",match(byPath[prefix+"original_output/freeze/"+F.bundle.path],input.assignment.bundle)&&F.bundle.sha256===input.assignment.bundle.sha256&&F.bundle.bytes===input.assignment.bundle.bytes,{bundle:input.assignment.bundle,body_read:false});
 check("saved Git bundle head and prerequisite output",input.bundle_heads.text===F.source_commit+" refs/heads/"+F.branch+"\n"&&input.bundle_verify.text.includes(F.source_commit+" refs/heads/"+F.branch)&&input.bundle_verify.text.includes(F.bundle_base));
 check("commit intent binds actual freeze",input.intent.json.tree===F.source_tree&&input.intent.json.parent===F.parent_commit&&input.intent.json.local_branch===F.branch&&eq(input.intent.json.source_plan,F.source_plan)&&input.intent.json.changed_files_sha256===F.changed_files_sha256&&input.intent.json.new_acceptance_claimed===false);
 check("source delta metadata exact",files.some(f=>f.sha256===F.source_delta_sha256&&f.path===prefix+"original_output/freeze/SOURCE_DELTA.patch"),{sha256:F.source_delta_sha256,body_read:false});
 for(const [k,x] of [["changed_files_sha256",input.changed],["staging_review_sha256",input.staging],["source_validation_sha256",input.validation]])check("freeze binds "+k,F[k]===x.pin.sha256,{pin:x.pin});
 const original={pairs:622,source_plan_sha256:"a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",intake_receipt_sha256:"ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",modules_sha256:"5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0"};
 check("exact original622 identity across actual stages",eq(P.native_input,original)&&eq(F.actual_input,original)&&eq(S.native_input,original)&&eq(input.actual_intake_bindings.json,original)&&eq(input.prepare.json.accepted_input,original));
 check("original622 receipt/map/plan text identity",input.input_map.pin.sha256===original.modules_sha256&&input.input_receipt.pin.sha256===original.intake_receipt_sha256&&input.input_plan.pin.sha256===original.source_plan_sha256&&Object.keys(input.input_map.json).length===622&&input.input_receipt.json.pairs===622&&input.input_receipt.json.modules_sha256===original.modules_sha256&&input.input_receipt.json.source_plan_sha256===original.source_plan_sha256);
 const records=input.complete_original.json.records,names=Object.keys(records).sort();
 check("exact 102 required names",names.length===102&&eq(Object.keys(S.accepted_dependency_bindings).sort(),names)&&eq(P.phase_eleven_carry_staging.accepted_dependency_names,names));
 for(const n of names){
  check("whole accepted record in original map "+n,eq(records[n],input.input_map.json[n]),{source_sha256:records[n].source_sha256,object_sha256:records[n].object_sha256,full_record_compared:true});
  check("whole accepted record in staging "+n,eq(records[n],S.accepted_dependency_bindings[n]),{full_record_compared:true});
 }
 const targets=["P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction","P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement","P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"];
 check("exact active target order",eq(P.target_order,targets)&&eq(Object.keys(P.modules),targets)&&eq(C.selected_new_source_modules,targets));
 check("exact printed endpoint counts",eq(targets.map(n=>P.modules[n].endpoints.length),[3,6,1])&&P.target_counts.printed_endpoints===10&&S.selected_endpoint_count===10&&S.selected_target_count===3);
 const edges=[{module:targets[1],imports:[targets[0]]},{module:targets[2],imports:[targets[1]]}];
 check("two real same-cohort edges",eq(P.phase_eleven_carry_staging.same_cohort_imports,edges)&&eq(input.complete_original.json.same_cohort_imports,edges)&&P.phase_eleven_carry_staging.pending_external_source_dependencies.length===0&&P.phase_eleven_carry_staging.pending_provider_accepted_input===false&&P.phase_eleven_carry_staging.same_batch_predecessors_require_successful_strict_gates===true);
 const preflight=[];
 for(const [i,n] of targets.entries()){
  const m=P.modules[n],src=input.sources[i],ns=[...src.text.matchAll(/^namespace\s+([^\s]+)\s*$/gm)].map(x=>x[1]),prints=[...src.text.matchAll(/^#print axioms\s+([^\s]+)\s*$/gm)].map(x=>x[1].includes(".")?x[1]:ns[0]+"."+x[1]),imports=[...src.text.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(x=>x[1]);
  check("target source identity "+n,src.pin.sha256===m.sha256&&src.pin.bytes===m.bytes&&match(byPath[prefix+"original_output/freeze/changed_files/"+m.path],src.pin),{source:src.pin,path:m.path});
  check("target imports/prints "+n,eq(imports,m.imports)&&ns.length===1&&eq(prints,m.endpoints)&&m.endpoints.every(ep=>new RegExp("^theorem\\s+"+ep.split(".").at(-1)+"(?:\\s|\\()","m").test(src.text)),{imports,printed_endpoints:prints});
  check("target options unchanged "+n,eq(src.text.split("\n").filter(l=>/^set_option /.test(l)),m.options));
  check("target absent from accepted622 "+n,!(n in input.input_map.json)&&m.classification==="NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"&&m.definition_only===false);
  const observed=new Set(),pending=new Set();const visit=x=>{if(observed.has(x)||pending.has(x))return;if(P.modules[x]){pending.add(x);P.modules[x].imports.forEach(visit);}else if(x.startsWith("P196.")){if(!records[x])throw Error("Missing required "+x);observed.add(x);records[x].imports.forEach(visit);}};
  m.imports.forEach(visit);check("recursive original dependency closure "+n,eq([...observed].sort(),names),{accepted_records:observed.size,pending_predecessors:[...pending]});
  const d=scanDocs(src.text);preflight.push({module:n,source:src.pin,...d});check("bounded declaration-doc/module-doc preflight "+n,d.all_comments_closed&&d.occurrences.length===0,{declaration_doc_count:d.declaration_doc_count,module_doc_count:d.module_doc_count,occurrences:d.occurrences});
 }
 check("native proof limits unchanged",eq(P.limits,{cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true}));
 check("prepare records no execution/acceptance",input.prepare.json.status==="PHASE_ELEVEN_CARRY_SIXTH_STAGED_SOURCE_ONLY_NOT_COMPILED"&&input.prepare.json.target_count===3&&input.prepare.json.printed_endpoints===10&&input.prepare.json.required_project_dependencies===102&&input.prepare.json.acceptance_claimed===false&&["compiler_invocations","checker_invocations","query_invocations","original_intake_main_invocations"].every(k=>input.prepare.json[k]===0));
 check("staging records no execution/acceptance",S.status==="STAGED_SOURCE_ONLY_NOT_RUN"&&S.all_accepted_source_files_preserved===true&&S.all_new_targets_uncompiled===true&&["compiler_invoked","checker_invoked","intake_main_invoked","predicate_evaluated","catalog_invoked","git_mutation","source_commit_or_context_created","new_acceptance_claimed"].every(k=>S[k]===false));
 check("staging current driver/plan",S.helper_sha256===expected.controls.driver.sha256&&S.source_input_plan_sha256===input.proof_plan.pin.sha256&&S.base_head===F.parent_commit&&eq(Object.values(S.source_plan_outputs),[F.source_plan]));
 check("staging exact 86 fresh writes",S.writes.length===86&&input.inventory.json.writes.length===86&&new Set(S.writes.map(x=>x.path)).size===86);
 const writes=new Map(S.writes.map(x=>[x.path,x])),changes=new Map(C.files.map(x=>[x.path,x]));
 for(const w of input.inventory.json.writes){const a=writes.get(w.path),c=changes.get(w.path),f=byPath[prefix+"original_output/freeze/changed_files/"+w.path];check("expected frozen write "+w.path,!!a&&a.sha256===w.sha256&&a.bytes===w.bytes&&a.replaced_original_sha256===null&&!!c&&c.sha256===w.sha256&&c.bytes===w.bytes&&c.status_before_stage==="??"&&match(f,w),{actual_blob:f?.git_blob_sha,sha256:w.sha256,bytes:w.bytes,kind:w.kind});}
 const catalog=C.files.filter(x=>!writes.has(x.path));
 check("89 changed files comprise 86 writes plus 3 catalogs",C.files.length===89&&catalog.length===3&&eq(catalog.map(x=>x.path).sort(),["docs/FILE_INDEX.md","docs/catalog/files.csv","docs/catalog/summary.json"])&&catalog.every(x=>x.status_before_stage===" M"&&V.catalog_outputs.includes(x.path)),{catalog_changes:catalog});
 for(const x of C.files)check("changed member preserved "+x.path,match(byPath[prefix+"original_output/freeze/changed_files/"+x.path],x),{sha256:x.sha256,bytes:x.bytes});
 check("changed ledger preserves preexisting sources",C.base_commit===F.parent_commit&&C.all_preexisting_sources_preserved===true&&C.status==="EXACT_SOURCE_DELTA_SAVED_BEFORE_GIT_MUTATION");
 check("generic maintenance validation has zero proof scope",V.status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE"&&["selected_proof_modules","printed_endpoints","builds","replays","axiom_audits"].every(k=>V[k]===0)&&V.base===F.parent_commit&&V.maintenance_tests==="REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS",{validation:V});
 check("commit intent embeds identical maintenance result",eq(input.intent.json.source_validation,V));
 check("original changed-only verifier returned zero proof scope",input.canonical_check.json.exit_code===0&&input.canonical_check.json.status==="PASS"&&input.canonical_check.json["stdout.log"].sha256===input.canonical_stdout.pin.sha256&&input.canonical_stdout.text.includes("0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)")&&input.canonical_stdout.text.includes("[axioms] 0 endpoints checked")&&input.canonical_stdout.text.includes("ALL CHECKS PASSED (changed files only"),{command_exit:input.canonical_check.json.exit_code,stdout:input.canonical_stdout.pin});
 check("maintenance implementation guards zero scope",input.driver_api.source_maintenance.text.includes("reuse_maintenance_tests(c)")&&input.driver_api.source_maintenance.text.includes('"builds": 0, "replays": 0, "axiom_audits": 0')&&input.driver_api.source_maintenance.text.includes('"[axioms] 0 endpoints checked"'));
 check("all original evidence declarations retained by exact plan",P.evidence.length===540&&expected.counts.original_evidence_records===465&&expected.counts.total_evidence_records===540,{reviewed_control_peer:input.prior_control_peer.pin,exact_plan:input.proof_plan.pin});
 return{schema:"e8-phase11-prepare04-actual-source-independent-checks-v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),reconstructed_prefix_tree:hashes.get(""),directory_count:dirs.size,required_record_count:names.length,active_target_order:targets,internal_edges:edges,preflight,catalog_changes:catalog,scope:"Saved ordinary Git evidence only. No source mutation, proof execution, original acquisition, opaque body read, workflow invocation, or ref write."};
}

const scanDeclarationDocSequence = function(body){
 const comments=[];let i=0;
 while(i<body.length){
  if(body.startsWith("--",i)){const e=body.indexOf("\n",i);i=e<0?body.length:e+1;continue;}
  if(body[i]==='"'){i++;while(i<body.length){if(body[i]==="\\"){i+=2;continue;}if(body[i++]==='"')break;}continue;}
  if(body.startsWith("/-",i)){
   const start=i,kind=body.startsWith("/--",i)?"declaration-doc":body.startsWith("/-!",i)?"module-doc":"ordinary",line=body.slice(0,i).split("\n").length;let depth=1;i+=2;
   while(i<body.length&&depth){if(body.startsWith("/-",i)){depth++;i+=2;}else if(body.startsWith("-/",i)){depth--;i+=2;}else i++;}
   comments.push({start_utf16:start,end_utf16:i,line,kind,closed:depth===0});continue;
  }
  i++;
 }
 const occurrences=[];
 for(let k=0;k+1<comments.length;k++){const a=comments[k],b=comments[k+1];if(a.kind==="declaration-doc"&&b.kind==="module-doc"&&/^\s*$/.test(body.slice(a.end_utf16,b.start_utf16)))occurrences.push({declaration:a,module:b,exact_context:body.slice(a.start_utf16,Math.min(b.end_utf16,b.start_utf16+300))});}
 return{comment_count:comments.length,declaration_doc_count:comments.filter(x=>x.kind==="declaration-doc").length,module_doc_count:comments.filter(x=>x.kind==="module-doc").length,all_comments_closed:comments.every(x=>x.closed),occurrences};
};

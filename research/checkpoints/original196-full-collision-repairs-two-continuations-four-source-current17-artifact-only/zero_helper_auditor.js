function auditTwoHeld(state, H, options = {}) {
  let comparisons = 0;
  const checks = [];
  const C = (condition, label) => { comparisons++; if (!condition) throw Error(label); if (options.collect) checks.push(label); };
  const canonical = v => Array.isArray(v) ? "[" + v.map(canonical).join(",") + "]" : v && typeof v === "object" ? "{" + Object.keys(v).sort().map(k => JSON.stringify(k)+":"+canonical(v[k])).join(",") + "}" : JSON.stringify(v);
  const same = (a,b) => canonical(a) === canonical(b);
  const eq = (a,b,label) => C(same(a,b),label);
  const ident = (t,p,label) => { const x=H.id(t); for(const k of ["bytes","sha256","git_blob"]) eq(x[k],p[k],label+" "+k); return x; };
  const int = n => Number.isSafeInteger(n) && typeof n === "number";
  const P=state.policy, V=state.values, Cat=state.catalog, Pr=state.providers;
  const O=V.original_manifest, OC=V.original_source_catalog, OP=V.original_provider_catalog;
  const S=V.terminal_summary, T=V.terminal_metadata, A=V.adoption, F=V.frame_index, U=V.original_admission_custody;
  const pins=P.pins, run="53192185183", job=164719864448, head="63bde8be6331babdc23a702813b3567f464e534c";
  const oldIds=["52a20d0ab91c4eaf509007603a416f1876ab014e","19bfc1854a431c69ebbdcf9b2ad136c38cacedc4","595341b060a99fa758a1d9ccd1f08f0e79ccc003","fffd0ec2ccf4cd7a1f355b3835f894c74507c34c","8610cc84df29e818dbf7169ff52bf5093696adf1","bb74ce90df3360b483ac3db167bcdabd4175ba3e"];
  const ids=["48e519de0dbdbcdeb43144a855bc56de75e0bb3e","ebc1388c7ac2776911ea7f8224180d89d18bf9fb",oldIds[3],oldIds[5]];
  const status=["COMPILE_OR_INLINE_AUDIT_REJECTED","PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","COMPILE_OR_INLINE_AUDIT_REJECTED","UNENTERED_BLOCKED","PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS","UNENTERED_BLOCKED"];
  const own = ["original_failed_weighted_receipt","original_base_receipt","original_failed_projection_receipt",null,"original_physical_receipt",null];
  if(!options.semanticOnly) {
    eq(Object.keys(pins).length,25,"25 inputs");
    for(const [key,pin] of Object.entries(pins)) ident(state.texts[key],pin,"pinned "+key);
    ident(state.catalogText,P.current_source_catalog,"current catalog");
    ident(state.policyText,state.policyIdentity,"current policy");
    eq(JSON.parse(state.policyText),P,"full policy");
  }
  C(typeof P.original_run_id==="string" && P.original_run_id===run && int(P.original_job_id) && P.original_job_id===job && P.original_head===head,"typed original run");
  eq(P.continued_target_indices,[3,4],"continued indices"); eq(P.fresh_target_indices,[1,2],"fresh indices");
  eq(P.source_contracts.map(c=>[c.original_target_index,c.current_target_index,c.source.git_blob]),[[4,3,oldIds[3]],[6,4,oldIds[5]]],"old/current mapping");
  eq([P.maximum_continuation_claims_per_source,P.maximum_total_compiler_entries_per_source,P.recursive_continuation,P.old_run_retry,P.old_global_file_overwrites],[1,1,false,false,0],"once-only policy");
  eq([P.current_context_count,P.current_donor_count,P.current_required_count,P.current_unused_count],[17,0,17,0],"current counts");
  eq(Cat.sources.map(t=>t.source_identity.git_blob),ids,"four selected sources");
  eq(OC.sources.map(t=>t.source_identity.git_blob),oldIds,"six original sources");
  eq(O.status,"ROOT_FROZEN_FOR_ONE_EXECUTION","original frozen status");
  for(const [field,pin] of [["controller_identity","original_controller"],["source_catalog","original_source_catalog"],["provider_catalog","original_provider_catalog"]]) eq(O[field],pins[pin],"original "+field);
  eq([O.workflow_path,O.workflow_job_name,O.owner_anchor,O.claim_marker],[P.original_workflow_path,P.original_job_name,P.original_owner_anchor,P.original_claim_marker],"workflow authority");
  eq([O.source_selection.source_count,O.provider_policy.count],[6,15],"original context counts");
  eq([OP.count,OP.accepted_pairs.length,OP.compiled_proof_providers.length,OP.native_inline_providers.length,OP.donors.length],[15,12,3,0,0],"old provider counts");
  eq([Pr.count,Pr.accepted_pairs.length,Pr.compiled_proof_providers.length,Pr.native_inline_providers.length,Pr.donors.length,Pr.required_union,Pr.unused_providers],[17,12,5,0,0,17,0],"current provider counts");
  eq(Pr.accepted_pairs,OP.accepted_pairs,"literal twelve provider rows");
  eq(Pr.compiled_proof_providers.slice(0,3),OP.compiled_proof_providers,"literal three compiled provider rows");
  const oldRows=[...OP.accepted_pairs,...OP.compiled_proof_providers], rows=[...Pr.accepted_pairs,...Pr.compiled_proof_providers];
  eq(OP.topological_order,oldRows.map(x=>x.module),"old order"); eq(Pr.topological_order,rows.map(x=>x.module),"current order");
  eq(new Set(rows.map(x=>x.module)).size,17,"unique provider modules");
  eq(P.current_copy_base,pins.original_provider_catalog,"literal copy base");
  Pr.compiled_proof_providers.slice(3).forEach((p,i)=>{
    const q=P.original_accepted_parent_overlays[i];
    for(const k of ["module","source","object","imports"]) eq(p[k],q[k],"new exact provider "+i+" "+k);
    eq(p.status,"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY","provider status");
    eq(p.qualified_receipt,q.original_receipt,"provider receipt");eq(p.root_adoption,pins.adoption,"provider adoption");
  });
  const plan=(target,targets,copies)=>{
    const out=[];
    for(const name of target.imports.filter(s=>s.startsWith("P196."))) {
      const p=copies.find(v=>v.module===name);
      if(p) out.push({kind:"COPIED_EXACT_PROVIDER",module:name,source:p.source,object:p.object});
      else {
        const index=targets.findIndex(v=>v.module===name), parent=targets[index];
        C(index>=0 && index<targets.indexOf(target),"earlier selected parent");
        out.push({kind:"PLANNED_EARLIER_FRESH_TARGET",module:name,source:parent.source_identity,target_index:index+1,ordered_audits:parent.exact_ordered_audit_names,verification_scope:parent.verification_scope,required_status:"REQUIRE_FULL_PASS",object_resolution:"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"});
      }
    }
    return out;
  };
  const currentPlans=Cat.sources.map(t=>plan(t,Cat.sources,rows)), edges=[];
  currentPlans.forEach((ps,i)=>ps.filter(p=>p.kind==="PLANNED_EARLIER_FRESH_TARGET").forEach(p=>{
    C(!Object.hasOwn(p,"object"),"planned object absent");
    edges.push({consumer_index:i+1,provider_index:p.target_index,module:p.module,source:p.source,required_status:"REQUIRE_FULL_PASS"});
  }));
  eq(edges,P.current_same_run_edges,"exact selected edges");eq(edges,Cat.selected_target_dependencies,"catalog selected edges");
  eq(edges.map(e=>[e.consumer_index,e.provider_index]),[[3,2],[4,1],[4,3]],"selected edge vector");
  for(const overlay of P.selected_parent_overlays) {
    const o=OC.sources[overlay.original_target_index-1], n=Cat.sources[overlay.current_target_index-1], d=V[overlay.delta_pin_key];
    eq(overlay.original_source,o.source_identity,"repair original");eq(overlay.selected_source,n.source_identity,"repair selected");
    eq(overlay.module,n.module,"repair module");eq(n.module,o.module,"same module");
    for(const k of ["imports","exact_ordered_audit_names","exact_ordered_imported_audit_names","verification_scope","proof_claim"]) eq(n[k],o[k],"literal repair "+k);
    eq(n.entry_kind,"FRESH_ORIGINAL_FIRST_COMPILATION","fresh entry kind");
    C(overlay.all_public_statements_imports_and_audits_literal===true && overlay.original_source_reentry===false && overlay.current_parent_must_pass_before_child_entry===true && overlay.copied_parent_assumption===false,"repair flags");
    eq(n.source_review.PEER,overlay.current_source_peer,"repair closed peer");eq(n.source_review.DELTA,overlay.delta,"repair delta identity");
    let spans;
    const three=v=>Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,v[k]]));
    if(overlay.delta_pin_key==="selected_weighted_delta") {
      eq(three(d.old_source),overlay.original_source,"weighted old identity");eq(three(d.selected_source),overlay.selected_source,"weighted current identity");
      eq(d.original_receipt,pins.original_failed_weighted_receipt,"weighted measured receipt");
      eq(d.original_stdout,V.original_failed_weighted_receipt.stages.compile.stdout_identity,"weighted measured stdout");
      eq(d.spans.length,8,"eight weighted spans");
      spans=d.spans.map(s=>[s.offset,s.old,s.new,s.new_offset]);
    } else {
      eq(d.original,overlay.original_source,"projection old identity");eq(d.selected,overlay.selected_source,"projection current identity");
      eq(d.original_evidence.receipt,pins.original_failed_projection_receipt,"projection receipt");
      eq(d.original_evidence.stdout,V.original_failed_projection_receipt.stages.compile.stdout_identity,"projection stdout");
      eq(d.spans.length,2,"two projection spans");
      let shift=0;
      spans=d.spans.map(s=>{
        eq(H.id(o.full_source_utf8.slice(0,s.original_start_utf16)).bytes,s.original_start_utf8,"projection offsets");
        ident(s.before,s.before_identity,"before span");ident(s.after,s.after_identity,"after span");
        const r=[s.original_start_utf16,s.before,s.after,s.original_start_utf16+shift];shift+=s.after.length-s.before.length;return r;
      });
    }
    C(d.forward_exact===true && d.inverse_exact===true,"delta exact flags");
    C(!/[\uD800-\uDFFF]/.test(o.full_source_utf8+n.full_source_utf8),"BMP source offsets");
    let forward=o.full_source_utf8, inverse=n.full_source_utf8;
    spans.forEach(([i,b,a,j],k)=>{
      C(int(i)&&int(j)&&i>=0&&j>=0,"span indices");
      eq(o.full_source_utf8.slice(i,i+b.length),b,"literal before");eq(n.full_source_utf8.slice(j,j+a.length),a,"literal after");
      if(k) C(spans[k-1][0]+spans[k-1][1].length<=i&&spans[k-1][3]+spans[k-1][2].length<=j,"nonoverlap");
    });
    for(const [i,b,a,j] of [...spans].reverse()) {forward=forward.slice(0,i)+a+forward.slice(i+b.length);inverse=inverse.slice(0,j)+b+inverse.slice(j+a.length);}
    eq(forward,n.full_source_utf8,"complete forward delta");eq(inverse,o.full_source_utf8,"complete inverse delta");
  }
  const controller=state.texts.original_controller;
  eq(Object.keys(P.original_entry_invariant_functions).sort(),["run_cohort","record_unentered","finish_unentered","check_target","reserve_original","main"].sort(),"six control witnesses");
  for(const [name,s] of Object.entries(P.original_entry_invariant_functions)) {
    C(int(s.start_utf8)&&int(s.end_utf8)&&s.start_utf8<s.end_utf8,"control span bounds");
    // The controller is ASCII, so byte offsets and JS indices coincide.
    C(!/[^\x00-\x7f]/.test(controller),"ASCII original controller");
    const part=controller.slice(s.start_utf8,s.end_utf8);ident(part,s.identity,"control "+name);C(part.startsWith("def "+name+"("),"control definition");
  }
  for(const call of ["        check_target(index, target, lean, checker, env)\n","        run_cohort(lean, checker, env)\n","        await_root_bindings()\n"]) eq(controller.split(call).length-1,1,"sole original call");

  const capture=(r,label)=>{C(r&&r.isError===false&&r.structuredContent&&typeof r.structuredContent.content==="string",label+" full capture");return r.structuredContent.content;};
  for(const key of ["run","jobs","artifacts"]) {eq(JSON.parse(capture(T[key].response,"terminal "+key)),T[key].data,"terminal full "+key);eq(JSON.parse(T[key].raw),T[key].data,"terminal raw "+key);}
  const runData=T.run.data,jobData=T.jobs.data,arts=T.artifacts.data;
  eq(T.saved_original_log,P.original_log,"saved original log");C(T.endpoint_consumed===true,"endpoint remains consumed");
  C(int(runData.id)&&runData.id===Number(run)&&int(runData.run_attempt)&&runData.run_attempt===1,"typed terminal run");
  eq([runData.head_sha,runData.head_branch,runData.status,runData.conclusion,runData.workflow_id,runData.path],[head,"main","completed","failure",P.original_workflow_id,P.original_workflow_path],"terminal run fields");
  eq([jobData.total_count,jobData.jobs.length],[1,1],"one original job");
  const jb=jobData.jobs[0];C(int(jb.id)&&jb.id===job&&int(jb.run_id)&&jb.run_id===Number(run),"typed original job");
  eq([jb.head_sha,jb.name,jb.status,jb.conclusion],[head,P.original_job_name,"completed","failure"],"original job fields");
  eq([arts.total_count,arts.artifacts.length],[12,12],"twelve terminal artifacts");
  eq(V.original_preentry.activation,head,"preentry activation");
  eq(U.schema,"ROOT361_SIX_ORIGINAL_ADMISSION_CUSTODY_V1","custody schema");
  eq(U.preentry,pins.original_preentry,"preentry pin");eq(U.admission,pins.original_admission,"admission pin");
  eq(U.original_creation_custodies,Array.from({length:6},(_,i)=>pins["original_target_"+(i+1)+"_custody"]),"all six custody pins");
  C(U.update.isError===false,"original owner update success");eq(U.update.structuredContent,{id:P.original_owner_anchor},"original owner update");
  const owner=JSON.parse(capture(U.readback,"owner")),ad=V.original_admission;
  C(int(owner.id)&&owner.id===P.original_owner_anchor&&typeof owner.body==="string","owner identity");
  eq(Object.keys(ad).sort(),["schema","repository","run_id","run_attempt","head","manifest","entries"].sort(),"seven admission keys");
  C(typeof ad.run_id==="string"&&ad.run_id===run&&int(ad.run_attempt)&&ad.run_attempt===1,"admission types");
  eq([ad.schema,ad.repository,ad.head,ad.manifest,ad.entries.length],[P.original_admission_schema,"taco-jpg/p196-algorithm",head,pins.original_manifest,6],"admission full fields");
  const begin=P.original_admission_begin,end=P.original_admission_end;
  eq([begin,end],["<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->","<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"],"admission delimiters");
  eq([owner.body.split(begin).length-1,owner.body.split(end).length-1],[1,1],"unique admission markers");
  C(owner.body.indexOf(begin)<owner.body.indexOf(end),"ordered markers");
  const inner=owner.body.slice(owner.body.indexOf(begin)+begin.length,owner.body.indexOf(end));
  eq(inner,"\n"+state.texts.original_admission,"literal complete original admission");eq(JSON.parse(inner),ad,"parsed entire original admission");
  eq(S.schema,"FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1","summary schema");C(typeof S.run_id==="string"&&S.run_id===run,"summary typed run");
  eq([S.head,S.branch,S.status],[head,"main","COMPLETE_WITH_REJECTIONS_OR_UNENTERED"],"summary run fields");
  eq(S.targets.map(r=>r.status),status,"six exact status rows");
  C(S.targets.every(r=>int(r.invocations)),"invocation integer types");
  eq(S.targets.map(r=>r.invocations),[1,1,1,0,1,0],"entry partition");
  eq(S.targets.map(r=>r.source.git_blob),oldIds,"summary sources");
  eq([S.usable_provider_count,S.artifact_count,S.verified_public_theorem_audits],[17,11,5],"summary boundaries");
  for(const k of ["accepted_provider_compiles","accepted_provider_replays","repository_api_mutations","repository_checkpoint_operations","source_entry_claims_for_blocked_targets"]) eq(S[k],0,"summary zero "+k);
  eq([S.audit_probe.status,S.audit_probe.project_source_entries],["PROBE_PASS_NO_P196_CREDIT",0],"probe boundary");
  eq([A.schema,A.status],["ROOT361_NATIVE_SIX_PARTIAL_ADOPTION_V1","ADOPT_TWO_FULL_PASS_PRESERVE_TWO_REJECTIONS_TWO_UNENTERED"],"adoption scope");
  C(int(A.run_id)&&A.run_id===Number(run)&&int(A.job_id)&&A.job_id===job,"adoption typed run");
  eq([A.run_attempt,A.head],[1,head],"adoption run");
  for(const [field,pin] of [["manifest","original_manifest"],["summary","terminal_summary"],["terminal_metadata","terminal_metadata"]]) eq(A[field],pins[pin],"adoption "+field);
  eq(A.original_log,P.original_log,"adoption original log");
  eq([A.check_count,A.checks.length],[55,55],"adoption checks");C(A.checks.every(c=>c.passed===true),"adoption checks pass");
  eq(A.adopted.map(v=>v.target),[2,5],"only adopted targets");
  eq(A.accepted_receipts,[pins.original_base_receipt,pins.original_physical_receipt],"adopted receipt identities");
  eq(A.rejected.map(v=>v.source.git_blob),[oldIds[0],oldIds[2]],"rejected source identities");
  eq(A.rejected.map(v=>v.receipt),[pins.original_failed_weighted_receipt,pins.original_failed_projection_receipt],"rejected receipt identities");
  eq(A.unentered,[S.targets[3],S.targets[5]],"held original adoption rows");
  eq(F.schema,"ROOT361_SIX_ORIGINAL_FRAME_INDEX_V1","frame schema");eq(F.original_log,P.original_log,"frame original log");
  eq([F.frame_count,F.unique_count,F.frames.length,new Set(F.frames.map(f=>f.identity.git_blob)).size],[81,48,48,48],"frame count identities");
  const frameMap={};
  for(const f of F.frames) {C(Array.isArray(f.labels)&&f.labels.length>0,"frame nonempty labels");for(const label of f.labels){C(typeof label==="string"&&!Object.hasOwn(frameMap,label),"unique frame label");frameMap[label]=f.identity;}}
  eq(Object.keys(frameMap).length,81,"81 exact labels");
  eq(Object.keys(frameMap).filter(l=>l.startsWith("source-entry/")),[0,1,2,4].map(i=>"source-entry/"+oldIds[i]+".json"),"entered source frames only");
  eq(frameMap["cohort/final-summary.json"],pins.terminal_summary,"summary frame");
  for(const i of [0,1,2,4]) eq(frameMap["target"+String(i+1).padStart(3,"0")+"-complete/receipt.json"],pins[own[i]],"receipt frame "+i);
  const origins=[];
  for(let i=0;i<6;i++) {
    const ot=OC.sources[i],created=V["original_target_"+(i+1)+"_custody"],args=created.arguments, response=created.original_response, content=args.content;
    const path=P.global_entry_prefix+"/"+oldIds[i]+".json";
    ident(ot.full_source_utf8,ot.source_identity,"original source "+i);
    eq(created.tool,"mcp__codex_apps__github_create_file","original tool");eq(created.source_git_blob,oldIds[i],"creation source");
    C(response.isError===false,"creation success");eq(Object.keys(response.structuredContent),["commit_sha"],"creation response shape");
    eq(Object.keys(args).sort(),["repository_full_name","branch","path","message","content"].sort(),"create-only argument keys");
    eq([args.repository_full_name,args.branch,args.path],["taco-jpg/p196-algorithm","main",path],"exact create path");
    C(typeof args.message==="string"&&typeof content==="string","full creation arguments");
    const bid=H.id(content), b=JSON.parse(content), read=created.full_file_readback;
    eq(created.binding,b,"embedded binding");eq(created.binding_identity,bid,"embedded binding identity");
    C(read.isError===false,"file readback success");
    eq([read.structuredContent.encoding,read.structuredContent.sha,read.structuredContent.content],["utf-8",bid.git_blob,content],"exact binding readback");
    const commit=JSON.parse(capture(created.full_commit_response,"original commit"));
    eq(commit,created.full_creation_commit,"full commit equality");eq(commit.sha,response.structuredContent.commit_sha,"commit success join");
    eq(commit.parents.length,1,"single creation parent");
    eq(commit.parents[0].sha,P.original_creation_parents[oldIds[i]],"exact recorded creation parent");
    eq(created.absence_head,P.original_absence_heads[oldIds[i]],"exact recorded absence head");
    if(i===3||i===5) eq(created.absence_head,commit.parents[0].sha,"held absence and parent");
    eq(commit.files.length,1,"one added file");
    eq([commit.files[0].filename,commit.files[0].status,commit.files[0].sha],[path,"added",bid.git_blob],"single added exact binding");
    const oldPlan=plan(ot,OC.sources,oldRows);
    const expected={schema:P.original_binding_schema,status:"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",repository:"taco-jpg/p196-algorithm",branch:"main",run_id:run,run_attempt:1,head,
      workflow_id:P.original_workflow_id,workflow_path:P.original_workflow_path,job_id:job,job_name:P.original_job_name,owner_anchor:P.original_owner_anchor,claim_marker:P.original_claim_marker,
      manifest:pins.original_manifest,controller:pins.original_controller,source_catalog:pins.original_source_catalog,provider_catalog:pins.original_provider_catalog,module:ot.module,source:ot.source_identity,
      ordered_audits:ot.exact_ordered_audit_names,verification_scope:ot.verification_scope,proof_claim:ot.proof_claim,max_original_compiler_entries:1,probe_artifact:P.original_probe_artifact,initial_context_artifact:P.original_context_artifact,
      direct_project_dependency_plan:oldPlan,fresh_dependency_policy:"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",excluded_prior_sources:O.excluded_prior_source_ids,prior_http403_not_resolved_or_retried:true,root_create_only_file_required:true,global_entry_path:path};
    eq(Object.keys(b).length,31,"31 original fields");C(typeof b.run_id==="string","binding string run");eq(b,expected,"complete typed original binding");
    const entry={source_git_blob:oldIds[i],tool:"mcp__codex_apps__github_create_file",request:{repository_full_name:"taco-jpg/p196-algorithm",branch:"main",path,content_identity:bid,sha_argument_supplied:false},response_disposition:"ORIGINAL_SUCCESS_RESULT_COLLECTED",response:response.structuredContent};
    eq(ad.entries[i],entry,"complete admitted creation");eq(S.root_bindings[oldIds[i]],commit.sha,"summary binding commit");
    origins.push({source:ot.source_identity,module:ot.module,path,binding:b,binding_identity:bid,args,response_capture:response,commit,admission_entry:entry});
  }
  eq(S.root_bindings,Object.fromEntries(origins.map(v=>[v.source.git_blob,v.commit.sha])),"complete original root bindings");

  for(const i of [0,1,2,4]) {
    const r=V[own[i]], ot=OC.sources[i], row=S.targets[i], origin=origins[i];
    eq([r.source,r.module,r.exact_source_utf8],[ot.source_identity,ot.module,ot.full_source_utf8],"receipt source "+i);
    C(int(r.source_catalog_index)&&r.source_catalog_index===i,"receipt source index");
    eq([r.source_commit,r.input_manifest,r.source_catalog],[head,pins.original_manifest,pins.original_source_catalog],"receipt original context");
    C(int(r.invocations)&&r.invocations===1,"one original compiler invocation");
    eq([r.status,r.verification_status,row.status],[status[i],status[i],status[i]],"receipt exact status");
    eq(r.original_entry,row.original_entry,"summary entry");eq(r.original_entry.commit,origin.commit.sha,"entry commit");
    eq(r.original_entry.binding,origin.binding,"entry complete binding");
    eq([r.expected_public_theorem_audits,r.expected_imported_axiom_reports],[ot.exact_ordered_audit_names.length,ot.exact_ordered_imported_audit_names.length],"receipt audit counts");
    eq([r.accepted_provider_compiles,r.accepted_provider_replays,r.source_entry_claim_created_by_runner,r.root_original_binding_validated,r.local_exclusive_intent_created,r.compile_preserved_before_checker,r.provider_source_objects_unchanged],[0,0,false,true,true,true,true],"receipt guard flags");
    eq(r.runtime_integrity_before,r.runtime_integrity_after,"literal before/after runtime");
    eq(r.runtime_integrity_after.status,"EXACT","runtime exact");eq(r.source_after,ot.source_identity,"source after");
    const comp=r.stages.compile;
    C(comp.status==="COLLECTED"&&comp.process_created===true&&int(comp.exit_code)&&comp.wall_timeout===false,"strict compile collected");
    eq(comp.label,"target"+String(i+1).padStart(3,"0")+"-compile","compile label");
    eq(comp.argv.slice(1,3),["-j1","-o"],"strict compiler flags");eq(comp.argv.at(-1),ot.module.replaceAll(".","/")+".lean","compile module");
    for(const [stage,s] of Object.entries(r.stages)) {ident(s.stdout,s.stdout_identity,"complete "+stage+" stdout");ident(s.stderr,s.stderr_identity,"complete "+stage+" stderr");}
    ident(JSON.stringify(r.original_entry,null,2)+"\n",frameMap["source-entry/"+oldIds[i]+".json"],"entered frame bytes");
    if(i===0||i===2) {
      eq(Object.keys(r.stages),["compile"],"rejection one stage");eq(comp.exit_code,1,"original strict rejection");
      C(r.inline_axiom_audit.passed===false && r.object==null && !Object.hasOwn(r,"imported_axiom_audit"),"no rejection acceptance credit");
      eq(A.rejected[i===0?0:1].compiler_stdout,comp.stdout_identity,"original rejected stdout adoption");
    } else {
      const spec=P.original_accepted_parent_overlays[i===1?0:1], adopted=A.adopted[i===1?0:1];
      eq(Object.keys(r.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort(),"all three stages");
      for(const s of Object.values(r.stages)) C(s.status==="COLLECTED"&&s.process_created===true&&int(s.exit_code)&&s.exit_code===0&&s.wall_timeout===false,"all gates pass");
      eq(r.stages.official_checker.argv.slice(-2),["-v",ot.module],"same module official check");
      eq(r.object,spec.object,"exact accepted object");eq(r.object_versions.length,1,"one immutable compile object");
      eq([r.object_versions[0].stage,r.object_versions[0].identity],["compile",spec.object],"compile object identity");
      eq(pins[own[i]],spec.original_receipt,"accepted receipt pin");
      eq(r.imported_audit_source_utf8,ot.imported_audit_source_utf8,"complete imported script");
      for(const [name,names] of [["inline_axiom_audit",ot.exact_ordered_audit_names],["imported_axiom_audit",ot.exact_ordered_imported_audit_names]]) {
        C(r[name].passed===true,"audit passed");eq(r[name].expected,names,"expected ordered names");
        eq(r[name].reports.map(x=>x.name),names,"actual ordered names");
        C(r[name].reports.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))),"allowed exact axioms");
      }
      eq([adopted.target,adopted.module,adopted.source,adopted.object,adopted.audits,adopted.status],[i+1,ot.module,r.source,r.object,ot.exact_ordered_audit_names,"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"],"adopted exact tuple");
      eq(adopted.compile_carrier,r.compile_carrier,"adopted compile carrier");eq(adopted.final_carrier,r.final_carrier,"adopted final carrier");
    }
  }
  const carriers=[S.audit_probe.carrier,S.initial_context_carrier];
  for(const i of [0,1,2,4]) carriers.push(V[own[i]].compile_carrier,V[own[i]].final_carrier);
  carriers.push(S.final_evidence_carrier);
  eq([carriers.length,new Set(carriers.map(c=>c.artifact_id)).size],[11,11],"eleven unique carriers");
  eq([carriers[0].artifact_id,carriers[1].artifact_id,carriers.at(-1).artifact_id],[18423196096,18422731505,18423576044],"probe context summary IDs");
  for(const c of carriers) {
    const found=arts.artifacts.filter(a=>a.id===c.artifact_id);eq(found.length,1,"carrier artifact unique");
    const a=found[0];C(typeof c.run==="string"&&c.run===run&&c.head===head&&c.immutable_overwrite===false,"carrier original authority");
    eq([c.transport.exit_code,c.transport.wall_timeout],[0,false],"carrier successful transport");
    C(int(a.workflow_run.id)&&a.workflow_run.id===Number(run),"artifact numeric run");
    eq([a.name,a.workflow_run.head_sha,a.size_in_bytes,a.digest],[c.artifact_name,head,c.outer_archive.bytes,"sha256:"+c.outer_archive.sha256],"artifact immutable metadata");
  }
  const other=arts.artifacts.filter(a=>!carriers.some(c=>c.artifact_id===a.id));eq(other.length,1,"sole fallback");
  eq([other[0].id,other[0].name,other[0].workflow_run.id,other[0].workflow_run.head_sha],[18422507565,"original196-full-depth-two-collision-six-source-current15-artifact-only-53192185183-1-fallback",Number(run),head],"original fallback tuple");
  const returned={};
  for(const c of P.source_contracts) {
    const oi=c.original_target_index-1, ci=c.current_target_index-1, row=S.targets[oi], origin=origins[oi], ot=OC.sources[oi], n=Cat.sources[ci];
    eq(row,c.original_summary_row,"whole held row");eq(c.Root_adoption_outcome,row,"held Root outcome");
    C(int(row.invocations)&&row.invocations===0&&row.status==="UNENTERED_BLOCKED"&&row.verification_status===null&&row.original_entry===null,"exact held zero");
    C(["stages","object","object_versions","compile_carrier","final_carrier"].every(k=>!Object.hasOwn(row,k)),"held no stage or object");
    const blocked=c.original_dependency_plan.filter(p=>p.kind==="PLANNED_EARLIER_FRESH_TARGET"&&S.targets[p.target_index-1].status!=="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS").map(p=>p.module);
    eq(row.blocked_by,blocked,"exact old blockers");C(blocked.length>0,"held blocker nonempty");
    eq([c.original_native_entries,c.maximum_total_source_native_entries,c.recursive_continuation],[0,1,false],"continued policy authority");
    eq([n.source_identity,ot.source_identity,row.source],[c.source,c.source,c.source],"unchanged source identity");
    eq([n.module,ot.module,row.module],[c.module,c.module,c.module],"unchanged module");
    eq(n.full_source_utf8,ot.full_source_utf8,"unchanged full held source");
    for(const k of ["imports","verification_scope","proof_claim"]) eq(n[k],c[k],"held contract "+k);
    eq(n.exact_ordered_audit_names,c.ordered_audits,"held ordered audits");
    eq(n.exact_ordered_audit_names,ot.exact_ordered_audit_names,"old/current inline audits");
    eq(n.exact_ordered_imported_audit_names,ot.exact_ordered_imported_audit_names,"old/current imported audits");
    eq(n.entry_kind,"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION","continued entry kind");
    eq([row.expected_public_theorem_audits,row.expected_imported_axiom_reports],[n.exact_ordered_audit_names.length,n.exact_ordered_imported_audit_names.length],"held expected reports");
    const bk=c.original_binding_pin_key,ck=c.original_creation_pin_key;
    eq(ck,"original_target_"+(oi+1)+"_custody","held creation pin key");
    eq(c.original_global_path,P.global_entry_prefix+"/"+c.source.git_blob+".json","preserved original path");
    eq(c.proposed_once_only_continuation_path,P.continuation_entry_prefix+"/"+c.source.git_blob+".json","separate continuation path");
    eq(c.original_summary_record,{container:pins.terminal_summary,json_pointer:"/targets/"+oi,kind:"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"held exact summary pointer");
    eq(origin.binding_identity,c.original_binding_identity,"held binding identity");
    eq(origin.binding_identity,pins[bk],"held binding pin");
    eq(origin.commit.sha,c.original_binding_commit,"held original commit");eq(origin.commit.parents[0].sha,c.original_binding_parent,"held original parent");
    eq(origin.path,c.original_global_path,"held original full path");eq(origin.args.content,c.original_binding_full_utf8,"held literal binding");
    eq(state.texts[bk],origin.args.content,"held pinned complete text");eq(V[bk],origin.binding,"held parsed full object");
    eq(origin.binding.direct_project_dependency_plan,c.original_dependency_plan,"original dependency plan untouched");
    eq(origin.admission_entry,c.original_admission_entry,"held original admitted entry");
    eq(currentPlans[ci],c.current_dependency_plan,"current dependency overlay exact");
    returned[c.source.git_blob]={schema:"FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",source:c.source,module:c.module,ordered_audits:n.exact_ordered_audit_names,
      original_run_id:run,original_job_id:job,original_head:head,original_binding_path:c.original_global_path,original_binding_identity:c.original_binding_identity,original_binding_commit:c.original_binding_commit,original_binding:origin.binding,
      original_create_file_arguments:origin.args,original_create_file_response:origin.response_capture,
      original_single_added_file_commit:{sha:origin.commit.sha,parents:origin.commit.parents.map(p=>p.sha),file:{filename:origin.commit.files[0].filename,status:origin.commit.files[0].status,sha:origin.commit.files[0].sha}},
      original_commit_verification_provenance:{kind:"ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",container:pins[ck],original_create_file_success_container:pins[ck]},original_owner_admission:ad,
      original_summary_record:c.original_summary_record,original_summary_row:row,original_native_entries:0,zero_entry_evidence:pins,
      zero_entry_control_flow:"EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
      original_binding_run_id_preserved_as_string:true,original_failure_status_preserved:true,current_dependency_plan:currentPlans[ci],recursive_continuation:false};
    eq(Object.keys(returned[c.source.git_blob]).length,25,"25 authority fields");
  }
  eq(Object.keys(returned),[oldIds[3],oldIds[5]],"only two returned authority subjects");
  return {passed:true,comparisons,checks,authority_keys:Object.fromEntries(Object.entries(returned).map(([k,v])=>[k,Object.keys(v)])),authority_identities:Object.fromEntries(Object.entries(returned).map(([k,v])=>[k,H.id(JSON.stringify(v,null,2)+"\n")]))};
}


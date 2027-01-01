return function closeNativeHistory(H,boundaryRaw,rawByRole,Q,R,projections){
 const N=JSON.parse(boundaryRaw),O={},checks=[];const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok)=>{if(!ok)throw Error(id);checks.push(id);};
 const pinEqual=(a,b)=>a&&b&&(a.blob||a.git_blob)===(b.blob||b.git_blob)&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const known=new Map(projections.map(p=>[p.identity.git_blob,p])),qm=new Map(Q.tuples.map(q=>[q.tuple[2],q])),records=new Map(N.records.map(r=>[r.role,r]));
 check("ten-whole-input-domain",N.records.length===10&&Object.keys(rawByRole).length===10);
 for(const r of N.records){check("whole:"+r.role,pinEqual(H.pin(rawByRole[r.role]),r.identity));O[r.role]=JSON.parse(rawByRole[r.role]);}
 check("complete-peer-event-domain",N.events.length===52&&N.distinct_source_identities===46);
 const output=[],admitted=[],summaryOnly=[],generations=[],allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 const expected={135:{PASSED:11,FAILED_STRICT:4},136:{PASSED:3,FAILED_STRICT:6,BLOCKED_MISSING_ACCEPTED_PARENT:2},137:{PASSED:6,FAILED_STRICT:5,BLOCKED_MISSING_ACCEPTED_PARENT:4},138:{PASSED:6,FAILED_STRICT:3,BLOCKED_MISSING_ACCEPTED_PARENT:2}};
 for(const g of [135,136,137,138]){
  const role="Native"+g+"NativeSummary.json",S=O[role],V=O["Native"+g+"Validation.json"]||null,A=O["Native"+g+"Admissions.json"]||null,counts={};
  check("summary-no-provider-reentry:"+g,S.provider_compilations===0&&S.provider_replays===0&&S.actual196_resolved===false);
  check("generation-validation-domain:"+g,g===138?V===null&&A===null:Array.isArray(V.accepted)&&Array.isArray(V.failed)&&Array.isArray(A));
  if(V){check("validation-open:"+g,V.actual196_resolved===false&&V.global_actual_first_hit_k1_resolved===false);check("validation-cover:"+g,V.accepted.length+V.failed.length===S.targets.length&&A.length===V.accepted.length);}
  for(let i=0;i<S.targets.length;i++){
   const t=S.targets[i],s=t.target,e=N.events.find(e=>e.generation===g&&e.index===i),id=g+":"+i;
   check("event:"+id,!!e&&e.key===s.key&&e.module===s.module&&equal(e.source,s.source)&&e.status===t.status);
   check("event-stage-copy:"+id,equal(e.stages,t.stages)&&equal(e.object,t.object||null)&&equal(e.build_axioms,t.build_axioms||null)&&equal(e.imported_axioms,t.imported_axioms||null));
   check("event-scope-copy:"+id,equal(e.public_endpoints,s.ordered_public_endpoints)&&equal(e.missing,t.missing||[])&&equal(e.mathematical_scope,s.mathematical_scope)&&e.source_preentry_native_status===s.native_status);
   check("event-input-scope:"+id,e.input_files_unchanged===t.input_files_unchanged&&e.same_object_unchanged===(t.same_object_unchanged??null)&&t.actual196_resolved===false&&t.provider_compilations===0&&t.provider_replays===0);
   const q=qm.get(s.source.blob),p=known.get(s.source.blob),route=q&&R.contents[q.index];
   check("whole-source-route:"+id,!!q&&q.tuple[3]===s.source.bytes&&pinEqual(p?.identity,s.source)&&route?.query_index===q.index&&route.tuple[2]===s.source.blob);
   counts[t.status]=(counts[t.status]||0)+1;
   for(let k=0;k<t.stages.length;k++){const st=t.stages[k];check("stage-limits:"+id+":"+k,st.limits.address_space_bytes===8589934592&&st.limits.cpu_seconds===1200&&st.limits.wall_seconds===1210&&st.limits.threads===1);check("single-cpu:"+id+":"+k,equal(st.cpu_affinity,[0]));}
   let v=null,a=null;
   if(t.status==="PASSED"){
    check("three-passed-stages:"+id,equal(t.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"])&&t.stages.every(x=>x.exit_code===0&&x.wall_timeout===false&&x.status==="passed"));
    check("same-object-and-inputs:"+id,t.same_object_unchanged===true&&t.input_files_unchanged===true&&!!t.object);
    check("ordered-public-axioms:"+id,equal(Object.keys(t.build_axioms),s.ordered_public_endpoints)&&equal(t.build_axioms,t.imported_axioms)&&t.audited_public_theorems===s.ordered_public_endpoints.length&&e.exports===t.audited_public_theorems);
    for(const [name,axioms] of Object.entries(t.build_axioms))check("allowed-original-axioms:"+id+":"+name,Array.isArray(axioms)&&axioms.every(x=>allowed.has(x)));
    if(V){
     const vs=V.accepted.filter(x=>x.key===s.key),as=A.filter(x=>x.key===s.key);check("unique-Root-admission:"+id,vs.length===1&&as.length===1);v=vs[0];a=as[0];
     check("admission-identity:"+id,v.module===s.module&&a.module===s.module&&pinEqual(v.source,s.source)&&pinEqual(a.source,s.source)&&pinEqual(v.object,t.object)&&pinEqual(a.raw_olean_identity,t.object));
     for(const k of ["key","module","source","original_result","public_exports","stages","original_plan"])check("validation-admission:"+id+":"+k,equal(a[k],v[k]));
     check("validation-target:"+id,equal(v.stages,t.stages)&&equal(v.public_exports,s.ordered_public_endpoints)&&equal(v.axioms,t.imported_axioms)&&v.same_object===true&&v.inputs_unchanged===true);
     check("admission-preservation:"+id,a.same_object_unchanged===true&&a.input_files_unchanged===true&&a.source_reruns===0&&a.public_export_count===s.ordered_public_endpoints.length);
     check("Root-validation-pin:"+id,pinEqual(a.root_validation,records.get("Native"+g+"Validation.json").identity));
     check("original-run-job:"+id,String(a.execution.github_run_id)===String(V.run_id)&&String(a.execution.github_job_id)===String(V.job_id));
     admitted.push({generation:g,index:i,module:s.module,source:s.source,public_exports:v.public_exports,original_admission:a,original_validation_scope:v.scope,current_path:route.path});
    }else summaryOnly.push({generation:g,index:i,module:s.module,source:s.source,public_exports:s.ordered_public_endpoints,current_path:route.path,qualification:"Passed stages are present in the supplied original Native138 summary; no Native138 Root validation/admission was selected in this finite input domain."});
   }else{
    check("known-original-nonpass:"+id,["FAILED_STRICT","BLOCKED_MISSING_ACCEPTED_PARENT"].includes(t.status));
    if(t.status==="FAILED_STRICT")check("strict-failure:"+id,t.stages.length===1&&t.stages[0].name==="strict-build"&&t.stages[0].exit_code!==0);
    else check("blocked-no-entry:"+id,t.stages.length===0&&Array.isArray(t.missing)&&t.missing.length>0&&t.proof_invocations===0);
    check("no-nonpass-object-credit:"+id,!t.object&&e.exports===0);
    if(V){const fs=V.failed.filter(x=>x.key===s.key);check("retained-Root-nonpass:"+id,fs.length===1&&fs[0].accepted===false&&fs[0].status===t.status&&pinEqual(fs[0].source,s.source)&&equal(fs[0].stages,t.stages));}
   }
   output.push({...e,summary_identity:records.get(role).identity,summary_current_path:R.contents[records.get(role).query_index].path,source_current_path:route.path,source_query_index:q.index,source_whole_authenticated:true,original_dependency_bindings:s.current_import_bindings||[],original_source_family_history:s.exact_source_family_history||[],original_public_headers:s.ordered_endpoint_headers||[],Root_admission_present:!!a,current_canonical_acceptance:false});
  }
  check("exact-generation-counts:"+g,equal(counts,expected[g]));generations.push({generation:g,counts,Root_admission_supplied:!!A,Root_admitted_exports:A?A.reduce((n,a)=>n+a.public_export_count,0):0,summary_reported_exports:S.targets.reduce((n,t)=>n+(t.audited_public_theorems||0),0)});
 }
 check("complete-event-source-domain",output.length===52&&new Set(output.map(e=>e.source.blob)).size===46);
 check("supplied-Root-admission-domain",admitted.length===20&&admitted.reduce((n,a)=>n+a.public_exports.length,0)===37&&summaryOnly.length===6&&summaryOnly.reduce((n,a)=>n+a.public_exports.length,0)===14);
 return{schema:"p196.fixed99.Native135-138.complete-historical-status-join.v1",status:"PASS_SOURCE_STATUS_CORRESPONDENCE_ONLY",inputs:N.records,peer_whole_read_boundary:H.pin(boundaryRaw),generations,events:output,Root_admitted:admitted,summary_only_passes:summaryOnly,conditions:checks.length,checks,qualifications:["All10 original records and all46 distinct source bodies are whole-identity joined; all52 historical events remain separate.","Native135–137 supply20 exact original Root admissions and37 public exports; Native138 supplies only six passed summary targets/14 exports.","Original strict compilation, official replay and imported axiom stages are recorded under their original source/module/object/runtime identities. No new execution, current canonical acceptance, provider replay, or global P196 conclusion is supplied.","All failures, missing-parent blocks, prior exact source histories, source-only preentry descriptions and copied dependencies remain literal."],original_Actions_requests:0,execution:false,current_canonical_acceptance:false,Native134_selected:false};
};
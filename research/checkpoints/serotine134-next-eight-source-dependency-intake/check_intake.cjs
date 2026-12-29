"use strict";
function checkIntake(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const B=id=>{const t=I.bodies[id];if(typeof t!=="string")throw Error("Missing whole input "+id);return t;};
 const J=id=>JSON.parse(B(id)),R=id=>I.references.find(r=>r.id===id),pin=(t,p)=>["bytes","sha256","git_blob"].every(k=>H(t)[k]===p[k]);
 const raw=(s,n)=>{const ms=[...s.matchAll(new RegExp("^theorem\\s+"+n+"\\b","gm"))];if(ms.length!==1)throw Error("Public theorem identity "+n);const b=ms[0].index+ms[0][0].length,e=s.indexOf(":= by",b);if(e<b)throw Error("Proof boundary "+n);return s.slice(b,e);};
 const prints=s=>{const out=[],ns=[];for(const l of s.split("\n")){let m;if(m=/^namespace\s+(\S+)/.exec(l))ns.push(m[1]);else if(/^end(?:\s|$)/.test(l))ns.pop();else if(m=/^#print axioms\s+(\S+)/.exec(l))out.push(m[1].startsWith("P196.")?m[1]:[...ns,m[1]].join("."));}return out;};
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"],P=I.intake,U=J("baseline:union138"),um=new Map(U.providers.map(x=>[x.module,x])),cm=new Map(P.candidates.map(x=>[x.module,x]));
 for(const r of I.references){add("whole_complete_pin:"+r.id,r.complete===true&&pin(B(r.id),r));add("immutable_origin:"+r.id,/^[a-f0-9]{40}$/.test(r.commit)&&["git_file","git_api_metadata"].includes(r.kind)&&r.path.length>0);}
 add("preparation_not_executable",P.status==="SOURCE_DEPENDENCY_PREPARATION_NOT_EXECUTABLE"&&P.proposed_native_execution===null&&!P.frozen&&!P.activation_allowed);
 add("eight_current_source_slots",P.candidate_slot_count===8&&P.complete_source_rows===8&&P.candidates.length===8&&P.pending_slot===null);
 add("selected138_literal",U.provider_count===138&&U.providers.length===138&&P.existing_selected_provider_count===138);
 add("current_next2_unpromoted",P.current_next2.formal_result.commit==="f84f59ec019c4224861a5f13a8212fdd7dbcb5fc"&&P.current_next2.received_descriptor===null&&P.current_next2.custody_admission===null&&!P.current_next2.provider_append_performed);
 add("zero_execution_operations",Object.values(P.operations).every(x=>x===0));
 add("eight_distinct_candidate_modules",cm.size===P.candidates.length);
 add("candidate_endpoint_total19",P.candidates.reduce((n,r)=>n+r.endpoints.length,0)===19&&P.complete_endpoint_count===19);
 const missing=[];
 for(const r of P.candidates){
  const s=B(r.id+":source"),a=B(r.id+":audit"),api=J(r.id+":api"),meta=J(r.id+":source_commit");
  add("source_current:"+r.id,pin(s,r.source)&&r.source.commit===r.core&&r.source.path===api.source.path&&api.source_origin===r.core);
  add("audit_current:"+r.id,pin(a,r.audit)&&r.audit.commit===(r.audit_core||r.core)&&r.audit.path===api.audit.path&&api.audit_origin===r.audit.commit);
  add("source_tree:"+r.id,meta.sha===r.core&&meta.tree.sha===r.source_tree);
  add("namespace:"+r.id,s.includes("namespace "+r.module)&&a.split("\n").includes("import "+r.module));
  add("numeric_interface_count:"+r.id,api.module===r.module&&api.endpoints.length===r.endpoint_count&&api.explicit_imported_types===r.endpoint_count&&(api.full_type_count===r.endpoint_count||(r.id==="task51"&&api.full_type_count===undefined&&Object.keys(api.full_public_types).length===r.endpoint_count)));
  add("source_audit_prints:"+r.id,eq(prints(s),r.endpoints)&&eq(prints(a),r.endpoints));
  add("source_obvious_holes_absent:"+r.id,!/^\s*axiom\b/m.test(s)&&!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s));
  const imp=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  add("all_direct_imports:"+r.id,eq(imp,r.imports));
  for(const m of imp){const status=um.has(m)?"selected138":cm.has(m)?"new_candidate":m==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"?"received_task33":null;add("resolved_import:"+r.id+":"+m,status!==null);if(!status)missing.push(m);}
  for(const map of maps)add("complete_current_map:"+r.id+":"+map,eq(Object.keys(api[map]).sort(),[...r.endpoints].sort())&&eq(api[map],r[map]));
  for(const ep of r.endpoints){
   const t=raw(s,ep.split(".").pop());
   add("full_raw_source:"+ep,t===api.raw_public_types[ep]);
   add("full_raw_audit:"+ep,t===api.raw_expanded_types[ep]&&a.includes("example"+t+":="));
   add("full_trimmed_types:"+ep,t.trim()===api.full_public_types[ep]&&t.trim()===api.full_expanded_types[ep]);
   add("complete_callers:"+ep,api.argument_order[ep].length===api.explicit_argument_counts[ep]&&a.includes("exact "+ep+" "+api.argument_order[ep].join(" ")));
  }
  if(r.genuine){const g=J(r.id+":genuine");add("current_existing_genuine:"+r.id,g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&g.source_origin===r.core&&g.audit_origin===r.audit.commit&&pin(s,g.source)&&pin(a,g.audit));for(const map of [...maps,"argument_order","explicit_argument_counts"])add("genuine_current_map:"+r.id+":"+map,eq(api[map],g[map]));}
  else add("review_pending_is_explicit:"+r.id,r.id==="twoeight"&&r.intake_state==="CURRENT_SOURCE_BOUND_GENUINE_PENDING");
 }
 add("no_unresolved_held_imports",missing.length===0);
 add("dependency_order",P.candidates.every((r,i)=>r.imports.every(m=>!cm.has(m)||P.candidates.findIndex(x=>x.module===m)<i)));
 add("prospective_scope_unfrozen",P.prospective_scope.modules===8&&P.prospective_scope.endpoints===19&&P.prospective_scope.native_stages===24&&!P.prospective_scope.ready&&!P.prospective_scope.scope_freeze_performed);
 const N=J("next2:result"),NA=J("next2:authority");
 add("next2_saved_native_acceptance",N.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&N.checks_failed===0&&N.checks_passed===252&&N.accepted_module_count===2&&N.accepted_endpoint_count===3&&N.native_stage_count===6&&NA.status==="NATIVE_ACCEPTANCE_VERIFIED_RECEIVED_CUSTODY_PENDING");
 add("next2_exact_identity",N.identity.run_id===52415921890&&N.identity.job_id===162139352668&&N.source_core==="fb3da5520d9d97bf9b6c118e121e19a103a9b8e8");
 add("next2_existing_retention_boundary",N.retained_provider_count===138&&!N.provider_retention_performed&&NA.retained_provider_count===138&&!NA.provider_retention_performed);
 add("next2_not_new_compile_candidates",N.accepted.every(x=>!cm.has(x.module)));
 const T=P.additional_received_import_only[0],D=J("task33:descriptor"),A=J("task33:accepted_record"),C=J("task33:dependency_context"),G=J("task33:genuine"),L=J("task33:member_directory");
 add("task33_import_only",P.additional_received_import_only.length===1&&T.kind==="HISTORICALLY_ACCEPTED_RECEIVED_IMPORT_ONLY"&&!T.requires_new_proof&&!T.rebuild&&!T.replay&&!T.object_body_read&&!um.has(T.module));
 add("task33_exact_source",pin(B("task33:source"),T.source)&&G.source_origin===T.source.commit&&pin(B("task33:source"),G.source));
 add("task33_descriptor",D.status==="VERIFIED"&&D.carrier.commit===T.carrier.commit&&pin(B("task33:descriptor"),T.descriptor));
 const dp=D.providers[T.module],member=D.carrier.members[T.module+"/object"],sourceMember=D.carrier.members[T.module+"/source"];
 add("task33_descriptor_pair",dp.source.sha256===T.source.sha256&&dp.source.bytes===T.source.bytes&&dp.object.sha256===T.object.sha256&&dp.object.bytes===T.object.bytes&&eq(member,T.object));
 add("task33_actual_git_object_leaf",L.some(x=>x.path===member.path&&x.sha===member.git_blob&&x.size===member.bytes)&&L.some(x=>x.path===sourceMember.path&&x.sha===sourceMember.git_blob&&x.size===sourceMember.bytes));
 add("task33_accepted_record",A.status==="STANDALONE_ACCEPTED_MODULE"&&A.module===T.module&&A.source_sha256===T.source.sha256&&A.object.sha256===T.object.sha256&&A.object.bytes===T.object.bytes&&A.explicit_imported_types===4);
 add("task33_source_imports",eq([...B("task33:source").matchAll(/^import (.+)$/gm)].map(m=>m[1]),T.imports)&&eq(dp.imports,T.imports)&&T.imports.every(m=>um.has(m)));
 add("task33_current_full_interface",[...maps,"argument_order","explicit_argument_counts"].every(k=>eq(D.full_public_types[T.module][k],G[k]))&&G.endpoints.length===4);
 add("task33_historical_context124",C.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT"&&C.provider_union_count===124&&Object.keys(C.dependencies).length===124);
 for(const [m,p] of Object.entries(C.dependencies)){const q=um.get(m);add("task33_literal_dependency_pair:"+m,!!q&&q.source.bytes===p.source.bytes&&q.source.sha256===p.source.sha256&&q.object.bytes===p.object.bytes&&q.object.sha256===p.object.sha256);}
 for(const n of ["compile","replay","audit"]){const id="task33:"+n+"_receipt",s=J(id),rr=A.stage_receipts.find(x=>x.name==="01-"+n),orig=D.carrier.members[T.module+"/"+n+"_receipt"];add("task33_saved_receipt:"+n,!!rr&&rr.status==="PASS"&&rr.sha256===H(B(id)).sha256&&pin(B(id),orig)&&s.status==="PASS");}
 return {schema:"p196-current-source-intake-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:"current source/API/dependency identities only",mathematical_suite_invocations:0,native_invocations:0,parser_invocations:0};
}
module.exports={checkIntake};

"use strict";
function buildSixSourceAssembly(input,H) {
 const out={},checks=[],J=x=>JSON.stringify(x,null,2)+"\n",check=(id,p)=>checks.push({id,pass:!!p});
 const C=x=>Array.isArray(x)?x.map(C):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,C(x[k])])):x,same=(a,b)=>JSON.stringify(C(a))===JSON.stringify(C(b));
 const old=JSON.parse(input.prior_nine_scope),base=JSON.parse(input.base91_union),partial=JSON.parse(input.partial_acceptances),targets=input.current_targets;
 const modules=targets.map(t=>t.module),accepted=partial.accepted.map(x=>x.module);
 check("six-original-targets4-through9",same(modules,old.targets.slice(3).map(t=>t.module)));
 check("exact-original-base91",base.provider_count===91&&base.order.length===91&&base.providers.length===91);
 check("actual-retired-nine",input.actual_retired_nine.sha==="5a2b96755fdc58cdb1c65b619d804e2217eb6b10");
 check("actual-repaired-source",input.actual_repaired_source.sha==="8a3695f779737a347a092069e91a7286b9df0780"&&input.actual_repaired_source.parents[0].sha===input.actual_retired_nine.sha);
 check("actual-current-genuine-final",input.actual_parent.sha==="6c0e72a13943f3bf99f933c4fd107632d29cb44c"&&input.actual_parent.parents.length===1&&input.actual_parent.parents[0].sha===input.actual_repaired_report.sha);
 check("accepted3-excluded",accepted.length===3&&!modules.some(m=>accepted.includes(m))&&same(accepted,old.targets.slice(0,3).map(t=>t.module)));
 check("actual-partial-partition",same(partial.partition.accepted,accepted)&&partial.partition.failed.length===1&&partial.partition.unattempted.length===5);
 check("source-order6",modules.length===6&&new Set(modules).size===6);
 check("future-eight-unbound",input.future_eight_result===null&&input.future_eight_retirement===null&&input.future_activation_base===null);
 check("zero-runtime-custody-actions",Object.values(input.operations).every(x=>x===0));
 const schemas=["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"],raw={},full={},expanded={},typePins={},bindings={};
 function publicTypes(body,module){const result={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=body.indexOf(":=",m.index+m[0].length);if(end<0)throw Error("declaration end");result[module+"."+m[1]]=body.slice(m.index+m[0].length,end).trim();}return result;}
 function auditTypes(body,endpoints){const result={},matches=[...body.matchAll(/^example\b/gm)];if(matches.length!==endpoints.length)throw Error("audit example count");matches.forEach((m,i)=>{result[endpoints[i]]=body.slice(m.index+m[0].length,body.indexOf(":=",m.index+m[0].length)).trim();});return result;}
 for(let i=0;i<6;i++) {
  const t=targets[i],source=input.complete_bodies["source:"+i],audit=input.complete_bodies["audit:"+i],review=input.complete_bodies["review:"+i],r=JSON.parse(review.text);
  for(const[role,item]of[["source",source],["audit",audit],["review",review]]) {
   const p=H(item.text),expected=role==="review"?t.original_source_review:{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
   check("whole-text-"+i+"-"+role,same(p,item.pin));
   check("target-pin-"+i+"-"+role,p.bytes===expected.bytes&&p.sha256===expected.sha256&&p.git_blob===expected.git_blob);
   const a=input.original_authority.find(a=>a.module===t.module&&a.role===role);check("authority-"+i+"-"+role,!!a&&same(a.pin,item.pin));
  }
  check("schema-"+i,r.schema===t.source_review_schema&&schemas.includes(r.schema));
  check("source-api-status-"+i,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false);
  check("source-origin-"+i,r.reviewed_commit===t.source_origin_commit&&r.source.commit===t.source_origin_commit&&r.source.path===t.source_origin_path);
  check("literal-audit-origin-"+i,r.audit.commit===t.audit_origin_commit&&r.audit.path===t.audit_origin_path);
  for(const role of["source","audit"])check("review-pins-"+i+"-"+role,r[role].bytes===t[role+"_bytes"]&&r[role].sha256===t[role+"_sha256"]&&r[role].git_blob_sha1===t[role+"_git_blob"]);
  check("module-endpoint-"+i,r.module===t.module&&same(r.endpoints,t.endpoints)&&t.endpoints.length===1&&t.explicit_imported_types===1);
  check("source-imports-"+i,same([...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports));
  check("audit-import-"+i,same([...audit.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[t.module]));
  const pt=publicTypes(source.text,t.module),at=auditTypes(audit.text,t.endpoints);
  check("public-full-type-"+i,same(pt,r.full_public_types));check("expanded-full-type-"+i,same(at,r.full_expanded_types));
  check("full-type-equality-"+i,same(pt,at)&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const cmd=[...source.text.matchAll(/^#print axioms (.+)$/gm)],start=source.text.indexOf("namespace "+t.module+"\n"),end=source.text.lastIndexOf("end "+t.module);
  check("namespace-"+i,start>=0&&end>start);
  check("source-print-"+i,cmd.length===1&&cmd.every((m,j)=>m[1]===t.endpoints[j]||/^[A-Za-z_][A-Za-z0-9_]*$/.test(m[1])&&m.index>start&&m.index<end&&t.module+"."+m[1]===t.endpoints[j]));
  check("audit-print-"+i,same([...audit.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
  check("five-sources-exact-"+i,i===0||source.pin.git_blob===old.targets[i+3].source_git_blob);
  check("six-audits-exact-"+i,audit.pin.git_blob===old.targets[i+3].audit_git_blob);
  for(const n of t.endpoints){full[n]=pt[n];expanded[n]=at[n];raw[n]=r.raw_public_types[n];typePins[n]=H(pt[n]);}
  out[t.source_path.slice(input.prefix.length+1)]=source.text;out[t.audit_path.slice(input.prefix.length+1)]=audit.text;out[t.original_source_review.local_file]=review.text;
  bindings[t.module]={source:{commit:t.source_origin_commit,path:t.source_origin_path,...source.pin},audit:{commit:t.audit_origin_commit,path:t.audit_origin_path,...audit.pin},genuine:t.original_source_review,schema:t.source_review_schema};
 }
 const seen=new Set(base.order),extra=[];
 for(let i=0;i<3;i++){const item=input.expected_extra3[i],a=item.acceptance,t=item.source_target;
  check("accepted-provider-"+i,a.module===accepted[i]&&a.module===t.module&&a.source_sha256===t.source_sha256&&a.source_bytes===t.source_bytes);
  check("accepted-stages-"+i,a.stage_receipts.length===3&&a.stage_receipts.every(s=>s.status==="PASS"));
  check("accepted-object-pin-"+i,Number.isInteger(a.object.bytes)&&a.object.bytes>0&&/^[0-9a-f]{64}$/.test(a.object.sha256));
  check("accepted-dependencies-"+i,t.imports.filter(n=>n.startsWith("P196.")).every(n=>seen.has(n)));seen.add(a.module);
  extra.push({module:a.module,imports:t.imports,source:{bytes:a.source_bytes,sha256:a.source_sha256,git_blob:t.source_git_blob,original_commit:t.source_origin_commit,original_path:t.source_origin_path},object:{...a.object,received_commit:null,received_path:null,git_blob:null},restoration:"received_git3",accepted_key:null,accepted_key_verification_pending:true,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",native_acceptance:a,portable_custody_status:"PENDING_METADATA_BINDING",production_restoration_performed:false});
 }
 check("provider94-expectation",seen.size===94);
 for(const t of targets){check("topological-"+t.module,t.imports.filter(n=>n.startsWith("P196.")).every(n=>seen.has(n)));seen.add(t.module);}
 check("closure100",seen.size===100);
 const targetSha=H(JSON.stringify(C(targets))).sha256;
 out["scope.json"]=J({...old,schema:"p196-six-source-union94-fixed-scope-v1",status:"PREPARED_INACTIVE",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:6,new_endpoint_count:6,old_module_count:94,provider_union_count:94,new_native_stages:18,target_sources_unchanged:true,extra3_restoration_binding_pending:true,future_eight_outcome:null,future_eight_retirement:null});
 out["TARGETS.json"]=J({schema:"p196-six-source-targets-v1",targets,target_descriptor_sha256:targetSha,source_edit_by_assembler:false,full_endpoints:6,native_stages:18});
 out["FULL_PUBLIC_TYPES.json"]=J({schema:"p196-six-complete-public-types-v1",full_type_count:6,full_public_types:full,full_expanded_types:expanded,raw_public_types:raw,trimmed_type_pins:typePins});
 out["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]=J({schema:"p196-six-source-review-schema-allowlist-v1",allowed:schemas,per_module:Object.fromEntries(targets.map(t=>[t.module,t.source_review_schema])),immutable_reports_unchanged:true});
 out["SOURCE_API_BINDINGS.json"]=J({schema:"p196-six-source-api-bindings-v1",source_preparation_origin:null,actual_repaired_source:input.actual_repaired_source,actual_repaired_report:input.actual_repaired_report,actual_genuine_final:input.actual_parent,modules:bindings,original_authority:input.original_authority,original_module_recompilation_requested:false});
 out["PROVIDER_UNION.json"]=input.base91_union;
 out["PROVIDER_UNION94_EXPECTED.json"]=J({schema:"p196-six-provider94-expectation-v1",status:"EXACT_NATIVE_ACCEPTANCE_METADATA_PORTABLE_CUSTODY_PENDING",base_provider_count:91,extra_provider_count:3,provider_count:94,order:base.order.concat(accepted),base_union_pin:H(input.base91_union),base_providers:base.providers,expected_extra_providers:extra,original_artifact_requests:0,accepted_proof_replays:0,production_intake_performed:false});
 out["PRECEDING_NINE_PARTIAL_ACCEPTANCES.json"]=input.partial_acceptances;
 out["RESTORATION_INTERFACE.json"]=J({schema:"p196-six-received-git3-interface-v1",status:"AGREED_INTERFACE_AWAITING_ACTUAL_PACKET",restorer:"restore_received_git3.py",plan:"EXTRA_PROVIDER_RESTORATION_PLAN.json",plan_schema:"p196-six-received-git3-restoration-plan-v1",call:"restore(here, context, evidence, cache, base_result)",base_result:{status:"VERIFIED",provider_count:91,source_object_files:182},extra_result:{status:"VERIFIED_RECEIVED_GIT3_DATA_ONLY",base_provider_count:91,extra_provider_count:3,provider_count:94,source_object_files:6},completed_context:{provider_count:94,source_object_files:188},result_file:"EXTRA_RECEIVED_GIT3_RESULT.json",provider_order:accepted,old_map_fields:["source_bytes","source_sha256","object_bytes","object_sha256","imports","restoration","accepted_key","acceptance_kind"],old91_rows_unchanged:true,accepted_proof_replays:0,original_artifact_requests:0,restorer_origin:null,plan_origin:null,restoration_owner:"R134 / verification_access",runtime_owner:"Incoming"});
 out["SOURCE_ASSEMBLY_DELTA.json"]=J({schema:"p196-six-source-assembly-delta-v1",prior_snapshot:input.actual_retired_nine.sha,original_targets:old.targets,selected_original_indexes:[3,4,5,6,7,8],current_targets:targets,only_current_mathematical_source_successor:targets[0].source_origin_commit,remaining_five_sources_exact:true,all_six_audits_exact:true,audit_slot_remapping:targets.map((t,i)=>({module:t.module,before_slot:i+4,after_slot:i+1,before:old.targets[i+3].audit_path,after:t.audit_path,git_blob:t.audit_git_blob})),accepted_three_import_only:accepted,scope_expansion_with_EIGHT:false,actual_future_retirement:null,original_proof_replays:0});
 out["READINESS.json"]=J({schema:"p196-six-preparation-readiness-v1",status:"SOURCE_ASSEMBLY_COMPLETE_RUNTIME_INTEGRATION_PENDING",source_preparation_commit:null,actual_source_genuine_parent:input.actual_parent.sha,actual_preceding_nine_retirement:input.actual_retired_nine.sha,source_api_complete:true,fixed_modules:6,full_endpoints:6,new_native_stages:18,expected_provider_count:94,base91_provider_pins_complete:true,new3_native_acceptance_pins_complete:true,new3_portable_carrier_binding_complete:false,new3_restorer_source_complete:false,runtime_controller_complete:false,source_cache_snapshot:null,current_root_control:null,current_independent_control:null,future_eight_result:null,future_eight_retirement:null,activation_base:null,blockers:["R134 actual three-provider portable-custody plan and strict restoration source must be bound.","Complete SIX runtime, exact cache mappings and fresh current controls must be published.","Root alone supplies the actual future EIGHT outcome/retirement and activation lineage."],operations:input.operations});
 out["ARGUMENT.md"]="# Fixed SIX source assembly\n\nThe six targets are exactly the last six modules from the retired NINE selection. The first uses the measured TenSeventeenFour successor and its current genuine report; the other five sources and all six audits are byte-identical to the retired selection. Source review schemas are pinned per target, including the measured-repair report's distinct schema.\n\nThe three accepted prefix modules become import-only dependencies. The existing 91-provider union remains exact. Its 91/182 restoration boundary must succeed before an independently bound exact-three restorer can produce the 94/188 completed context. Their object lengths and digests are known from actual saved acceptance metadata; portable Git custody and the restoration implementation remain explicit pending obligations. No accepted module is scheduled for compilation or replay.\n\nThis source checkpoint is not an executable activation candidate. The future EIGHT outcome, retirement, both current runtime controls, and activation are unbound. No source theorem, public type, or literal audit is altered by this assembly.\n";
 const failed=checks.filter(x=>!x.pass);if(failed.length)throw Error("SIX source checks "+JSON.stringify(failed));
 out["AUTHOR_CHECKS.json"]=J({schema:"p196-six-source-assembly-author-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,mathematical_source_review_reperformed:false,native_acceptance:false,operations:input.operations});
 return out;
}
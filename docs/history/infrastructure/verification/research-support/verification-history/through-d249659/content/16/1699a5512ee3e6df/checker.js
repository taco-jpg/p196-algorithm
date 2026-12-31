return function checkFreeze(I,H){
 const checks=[];function ck(name,b){checks.push({name,pass:!!b});}
 function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x}
 function enc(x){return JSON.stringify(sort(x),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}
 function orderLike(x,t){if(Array.isArray(t))return x.map((r,i)=>orderLike(r,t[i]));if(t&&typeof t==="object")return Object.fromEntries(Object.keys(t).map(k=>[k,orderLike(x[k],t[k])]));return x;}
 const eq=(a,b)=>enc(a)===enc(b),uniq=x=>[...new Set(x)].sort(),J=JSON.parse;
 const F=J(I.guard),C=J(I.config),M=J(I.map),B=J(I.rebind),R=J(I.ready),oldF=J(I.old_guard),oldC=J(I.old_config),oldM=J(I.old_map),peer=J(I.peer);
 ck("Root independent source review",peer.status==="PASS_FRESH_ADAPTER_SOURCE_REVIEW"&&peer.comparisons===300&&peer.failed===0&&peer.assessments===14);
 ck("Root reviewed exact prior bytes",eq(peer.guard,H.pin(I.old_guard))&&eq(peer.config,H.pin(I.old_config))&&eq(peer.map,H.pin(I.old_map))&&eq(peer.adapter,H.pin(I.adapter)));
 const inverseF=J(I.guard);for(const k of ["status","execution_authorized","qualification"])inverseF[k]=oldF[k];
 ck("Guard value inverse and original-order byte reconstruction",eq(inverseF,oldF)&&JSON.stringify(orderLike(inverseF,oldF),null,2)+"\n"===I.old_guard);
 ck("Frozen guard flags",F.status==="ROOT_FROZEN_ONE_NATIVE_ENTRY"&&F.execution_authorized===true&&F.qualification.startsWith("Root972 review closed; frozen for one exact646137 native entry"));
 const inverseC=J(I.config);inverseC.fresh_authority.pin=oldC.fresh_authority.pin;
 ck("Config value inverse and original-order byte reconstruction",eq(inverseC,oldC)&&JSON.stringify(orderLike(inverseC,oldC),null,2)+"\n"===I.old_config);
 ck("Config binds frozen guard",eq(C.fresh_authority.pin,H.pin(I.guard)));
 ck("Adapter unchanged",eq(C.adapter_pin,H.pin(I.adapter))&&eq(C.adapter_pin,oldC.adapter_pin));
 const inverseM=J(I.map);inverseM.status=oldM.status;
 for(let i=0;i<M.files.length;i++){const r=M.files[i],o=oldM.files[i];if(r.path==="CONFIG.local.json"||r.path===C.fresh_authority.path)inverseM.files[i]=o;else ck("Unchanged staged row "+r.path,eq(r,o));}
 ck("Map value inverse and original-order byte reconstruction",eq(inverseM,oldM)&&JSON.stringify(orderLike(inverseM,oldM),null,2)+"\n"===I.old_map);
 ck("Frozen map status",M.status===F.status&&M.files.length===67&&M.missing.length===0&&M.native_actions===0);
 ck("Frozen map exact config",eq(M.files.find(r=>r.path==="CONFIG.local.json").pin,H.pin(I.config)));
 const gf=M.files.find(r=>r.path===C.fresh_authority.path);
 ck("Frozen map exact guard",eq(gf.pin,H.pin(I.guard))&&gf.role==="FROZEN_FRESH_AUTHORITY");
 const guards=[...J(I.guards17).guards,J(I.guard8).guard8],global=J(I.canonical803),local=J(I.local8),history=J(I.historical71);
 const ids=uniq([...global.consumed_source_ids,...local.local_actual_entries.map(r=>r.source),...guards.flatMap(g=>g.consumed.map(r=>r.source_id))]);
 const historic=uniq([...history.subjects.map(r=>r.source.git_blob),...local.external_native64_additions]),selected=uniq([...historic,...guards.flatMap(g=>g.source_ids)]),reserved=selected.filter(s=>!ids.includes(s));
 ck("Independent851 union",ids.length===851&&eq(F.consumed_source_ids,ids)&&F.consumed_count===851);
 ck("Independent44 reservations",reserved.length===44&&eq(F.reserved_source_ids,reserved));
 const D=F.inputs,fp=H.pin(I.guard);
 const A={};
 for(const k of ["reservation","registry","global_consumption","owner_snapshot"])A[k]=D[k].pin;
 for(const k of ["consumption","active_selection","join"])A[k]=fp;
 Object.assign(A,{target_unconsumed:true,scope:"PINNED_PREENTRY_SNAPSHOT_LOCAL_DURABLE_ENTRY_REVALIDATED_SEPARATELY",provider_overlap:0,observed_global_counts:[1104,803],local_consumption_union:ids.length,canonical_registry_adoption_by_this_run:false,private_task_or_ci_identity_claimed:false,external_original_outcomes:"EXACT_ORIGINAL_GUARD1_TO8_RECORDS_BOUND",active_selection_record_role:"PINNED_GUARD1_TO8_AND_ROOT972_OWNERSHIP",externally_reserved_count:reserved.length,canonical_global_snapshot_mutated:false,guard_scopes:guards.map(g=>({label:"Guard"+g.guard,authority:g.authority,selection:g.selection,consumed:uniq(g.consumed.map(r=>r.source_id)),selected:uniq(g.source_ids)})),known_consumed_source_ids:ids,reserved_source_ids:reserved,original_local_overlay:D.local_overlay.pin,retained_historical_exclusions:D.historical_selection.pin,consumption_scope:"KNOWN_ACTUAL_CONSUMPTION_PLUS_CONSERVATIVE_SELECTED_EXCLUSIONS"});
 ck("Independent public-authority dictionary",eq(A,B.public_authority));
 const E={schema:"p196.root972.prepared-authority-rebind.v1",status:"EXACT_ORIGINAL_CONTEXT_FRESH_AUTHORITY_BOUND_NATIVE_NOT_RUN",target:"646137",source:"646137d668645465989a23a11863737669216e09",module:"P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth",context:R.context,original_ready:H.pin(I.ready),original_config:R.config,original_adapter:R.adapter,fresh_config:H.pin(I.config),fresh_adapter:C.adapter_pin,fresh_guard:fp,public_authority:A,context_files:H.pin(enc(R.context_files)),runtime_records:H.pin(enc(R.runtime_records)),restored_accepted_objects:H.pin(enc(R.restored_accepted_objects)),selected_target:H.pin(enc(R.selected_target)),provider_count:125,context_file_count:253,runtime_record_count:1497,native_actions:0,provider_builds:0,provider_replays:0,restoration_actions:0,fixture_runs:0,original_ready_modified:false,mathematical_source_audit_or_provider_change:false};
 for(const k of Object.keys(E))ck("Independent receipt field "+k,eq(E[k],B[k]));
 ck("Exact independent receipt bytes",enc(E)===I.rebind);
 const P=new Function(I.projection)()(I.config,I.guard,I.ready,H,"FROZEN");
 ck("Original projection exact frozen bytes",P.raw===I.rebind&&eq(P.pin,H.pin(I.rebind)));
 ck("Receipt explicit original tuples",eq(B.original_ready,C.prepared_origin.ready.pin)&&eq(B.original_config,C.prepared_origin.config.pin)&&eq(B.original_adapter,C.prepared_origin.adapter.pin));
 let unsafe=[];function scan(x,p){if(typeof x==="number"&&!Number.isSafeInteger(x))unsafe.push(p);else if(Array.isArray(x))x.forEach((r,i)=>scan(r,p+"."+i));else if(x&&typeof x==="object")for(const[k,v]of Object.entries(x))scan(v,p+"."+k);}
 for(const k of ["context_files","runtime_records","restored_accepted_objects","selected_target"])scan(R[k],k);
 ck("No integer projection precision gap",unsafe.length===0);
 return {schema:"p196.frozen-authority-delta-peer-result.v1",status:checks.every(r=>r.pass)?"CLOSED_SOURCE_DELTA_ONLY":"FAIL",comparisons:checks.length,failures:checks.filter(r=>!r.pass),checks,python_executions:0,lean_executions:0,activation_actions:0,authority_rebind_file_created:false};
};
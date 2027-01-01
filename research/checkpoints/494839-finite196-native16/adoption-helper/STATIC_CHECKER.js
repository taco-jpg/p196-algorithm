function checkNative16AdopterStatic(x,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:H.equal(a,b)}),ok=(label,v)=>checks.push({label,pass:!!v}),p=k=>JSON.parse(x[k].raw);
 for(const[k,w]of Object.entries(x))eq("whole input "+k,H.textPin(w.raw),w.pin);
 const src=x.source.raw,iv=p("inverse"),F=p("interface"),P=p("plan"),V=p("providers"),L=p("ledger"),A=p("prior_adoption"),Q=p("observer_peer"),O=p("observation"),OI=p("observer_input"),R=p("member_readback"),C=p("custody"),S=p("physical_readback");
 const marker="const NATIVE16_ADOPTION_BINDINGS=",start=src.indexOf(marker),end=src.indexOf(";\n",start),B=JSON.parse(src.slice(start+marker.length,end));
 eq("donor whole identity",[iv.before,iv.before_utf8],[x.parent.pin,x.parent.raw]);eq("current whole identity",[iv.after,iv.after_utf8],[x.source.pin,src]);
 let z=iv.before_utf8;for(const[i,e]of iv.ordered_edits.entries()){eq("forward region "+i,z.slice(e.at_utf16,e.at_utf16+e.before.length),e.before);z=z.slice(0,e.at_utf16)+e.after+z.slice(e.at_utf16+e.before.length);}eq("complete forward",z,src);
 for(const[i,e]of [...iv.ordered_edits].reverse().entries()){eq("reverse region "+i,z.slice(e.at_utf16,e.at_utf16+e.after.length),e.after);z=z.slice(0,e.at_utf16)+e.before+z.slice(e.at_utf16+e.after.length);}eq("complete reverse",z,x.parent.raw);
 const candidateBlock=s=>s.slice(s.indexOf("  const candidates=obs.admitted_candidates;"),s.indexOf("  const totalProviders="));eq("exact candidate receipt/type/object/axiom gates literal",candidateBlock(src),candidateBlock(x.parent.raw));
 const history=p("observer_history");eq("exact host error history pin",B.actual_evidence.observer_error_history,x.observer_history.pin);eq("host error identity",[history.schema,history.status,history.first_invocation,history.native_or_original_replays],["P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1","UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE",1,0]);eq("same observer input after host error",[history.observer,history.plan,history.input],[B.observer,B.plan,B.actual_evidence.observer_input]);eq("retained invalid serialization",history.invalid_serialization,B.observer_execution.invalid_serialization);ok("invalid serialization is not evidence",!H.equal(history.invalid_serialization,x.observation.pin));eq("truthful invocation counts",[B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.original_job_log_requests],[2,1,1]);eq("first invocation completion not asserted",B.observer_execution.first_invocation_completion,"NOT_ASSERTED");ok("output retains host history",src.includes("observer_execution:copy(B.observer_execution),observer_error_history:D.observer_error_history.pin"));eq("interface Root execution account",F.actual_evidence_binding.reported_root_observer_execution,B.observer_execution);
 let syntax=true;try{new Function(src);}catch(e){syntax=false;}ok("syntax without invocation",syntax);
 eq("interface source and bindings",[F.subject.helper,F.subject.whole_inverse,F.fixed_bindings,F.unbound_fields],[x.source.pin,x.inverse.pin,B,[]]);
 for(const[k,v]of Object.entries({plan:"plan",observer:"observer",observer_schema:"schema",observer_peer:"observer_peer",prior_providers:"providers",prior_consumption:"ledger",prior_adoption:"prior_adoption"}))eq("frozen "+k,B[k],x[v].pin);
 eq("closed observer peer",[Q.status,Q.findings,Q.source,Q.plan,Q.schema_document,Q.API],["CLOSED_CURRENT_BYTE_OBSERVER",[],x.observer.pin,x.plan.pin,x.schema.pin,x.observer_API.pin]);
 eq("frozen counts",B.expected_counts,P.counts);eq("target type audit counts",[P.targets.length,P.targets.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),P.targets.reduce((n,t)=>n+t.audits.length,0)],[5,23,16]);
 eq("prior schemas",[V.schema,L.schema,A.schema],[B.parent_schemas.providers,B.parent_schemas.current,B.parent_schemas.adoption]);
 eq("prior counts and bytes",[V.providers.length,V.counts.providers,V.counts.total_object_bytes,V.providers.reduce((n,r)=>n+r.object.bytes,0),L.count,L.excluded_source_ids.length,new Set(L.excluded_source_ids).size],[140,140,77433688,77433688,1048,1048,1048]);
 eq("first138 literal",V.providers.slice(0,138),p("prior138").providers);
 const h=V.providers[129];eq("held source/type origins",[h.original_run.run_id,h.imported_type_original_run.run_id,h.source_consumption_delta],[53143451248,53157969285,0]);
 eq("separate held authority",[A.prior_held_base_safety_adoption,P.baseline.held_base_safety_adoption],[B.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption]);
 eq("separate Native12 authority",[A.prior_native12_adoption,P.baseline.native12_adoption],[B.prior_native12_adoption,B.prior_native12_adoption]);
 eq("Native11 zero-entry history",B.historical_native11_pre_entry,P.historical_native11_pre_entry);
 for(const k of ["global_status","closed_original_routes","additional_prior_closed_routes"])ok("prior inherited field "+k,Object.hasOwn(A,k));

 const N={},refs={};eq("observer input schema",OI.schema,P.input_contract.schema);
 for(const name of ["run","jobs","result","inventory","activation","custody"]){const d=OI.documents[name];eq("original whole bytes "+name,H.textPin(d.raw),d.pin);N[name]=JSON.parse(d.raw);refs[name]=d.pin;}
 eq("actual observation status",[O.schema,O.status,O.findings],["P196_FINITE196_NATIVE16_OBSERVATION_V1","VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",[]]);
 eq("actual checks",[O.comparisons,O.checks.length,O.checks.every(r=>r.pass===true)],[826,826,true]);eq("actual plan and refs",[O.plan,O.documents],[x.plan.pin,refs]);eq("actual origin",[O.run_id,O.job_id,O.head],[B.origin.run_id,B.origin.job_id,B.origin.head]);
 for(const[k,v]of Object.entries({observation:"observation",observer_input:"observer_input",member_readback:"member_readback",custody:"custody",physical_stage_readback:"physical_readback"}))eq("exact actual pin "+k,B.actual_evidence[k],x[v].pin);
 eq("terminal run",[N.run.id,N.run.head_sha,N.run.run_attempt,N.run.run_number,N.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"]);
 eq("sole terminal job",[N.jobs.jobs.length,N.jobs.jobs[0].id,N.jobs.jobs[0].run_id,N.jobs.jobs[0].status],[1,B.origin.job_id,B.origin.run_id,"completed"]);
 eq("whole activation",[N.activation,refs.activation],[P.original_activation,P.frozen.activation]);eq("whole custody",N.custody,C);
 eq("custody identity",[C.schema,C.status,C.run_id,C.job_id,C.head,C.complete_current_member_access],["P196_FINITE196_NATIVE16_ROOT_CUSTODY_V1","ROOT_AUTHENTICATED_CURRENT_NATIVE_EVIDENCE",B.origin.run_id,B.origin.job_id,B.origin.head,true]);
 for(const k of ["run","jobs","result","inventory","activation"])eq("custody "+k,C.documents[k],refs[k]);
 const I=N.inventory;eq("result identity",[N.result.inventory,N.result.run_id,N.result.head,N.result.native_exit_code],[refs.inventory,B.origin.run_id,B.origin.head,1]);
 eq("inventory identity",[I.schema,I.status,I.run_id,I.head],["P196_FINITE196_NATIVE16_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head]);
 eq("inventory cardinality",[I.files.length,I.file_count,I.unique_blob_count,I.total_bytes],[64,64,57,2250067]);
 eq("observer read all members",[O.all_current_members_read,O.current_member_count],[true,I.file_count]);
 eq("readback identity",[R.schema,R.status,R.inventory,C.member_readback],["P196_FINITE196_NATIVE16_CURRENT_MEMBER_READBACK_V1","ALL_CURRENT_MEMBER_BYTES_HASH_MATCH",refs.inventory,x.member_readback.pin]);
 eq("readback cardinality",[R.files.length,R.member_count,R.unique_blob_count,R.total_bytes],[I.file_count,I.file_count,I.unique_blob_count,I.total_bytes]);
 eq("nested readback origin",R.origin,{run_id:B.origin.run_id,job_id:B.origin.job_id,head:B.origin.head});
 eq("physical original bytes",[R.physical_checkpoint,C.physical_commit,I.raw_tree,R.physical_prefix,R.physical_stage_readback],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.raw_tree,P.checkpoint_root+"/original/raw",x.physical_readback.pin]);
 eq("physical checkpoint verified",[S.status,S.commit,S.mismatches],["ALL_PATHS_MATCH",B.actual_evidence.physical_commit,0]);
 const M=new Map(I.files.map(r=>[r.path,r.pin])),seen=new Set();eq("unique current paths",M.size,64);eq("unique blobs and raw totals",[new Set(I.files.map(r=>r.pin.git_blob)).size,I.files.reduce((n,r)=>n+r.pin.bytes,0)],[57,2250067]);
 for(const r of R.files){ok("readback unique "+r.path,!seen.has(r.path));seen.add(r.path);eq("whole original member "+r.path,[r.pin,r.status],[M.get(r.path),"WHOLE_CURRENT_BYTES_MATCH"]);}
 eq("actual complete partial partition",[O.selected_sources,O.source_dispositions.length,O.complete_batch,M.has("BATCH_RECEIPT.json")],[5,5,true,true]);
 eq("actual dispositions",O.source_dispositions.map(r=>[r.index,r.status,r.consumed]),[[0,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[1,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[2,"SOURCE_AND_TYPE_PASS_CANDIDATE",true],[3,"SOURCE_REJECTED",true],[4,"SOURCE_REJECTED",true]]);
 for(const t of P.targets){const s=O.source_dispositions[t.index],d="source_"+t.index;eq("selected identity "+t.index,[s.index,s.module,s.source],[t.index,t.module,t.source]);eq("actual consumption "+t.index,s.consumed,M.has(d+"/SOURCE_CONSUMED.json"));ok("selected fresh "+t.index,!L.excluded_source_ids.includes(t.source.git_blob));if(s.status==="SOURCE_REJECTED")ok("no rejected type entry "+t.index,!M.has(d+"_public_types/AUDIT_ENTRY.json"));}
 eq("only full-PASS candidates",O.admitted_candidates.map(r=>r.index),[0,1,2]);

 for(const c of O.admitted_candidates){const t=P.targets[c.index],s="source_"+c.index,a=s+"_public_types";
 eq("candidate complete identity "+c.index,[c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits]);
 eq("literal source and driver "+c.index,[M.get(s+"/SOURCE.lean.txt"),M.get(a+"/AUDIT.lean.txt")],[t.source,t.public_type_audit.source]);
 eq("actual source object "+c.index,[c.object_member.path,c.object_member.pin,M.get(c.object_member.path)],[s+"/"+t.module.split(".").at(-1)+".olean",c.object,c.object]);
 eq("actual imported-type object "+c.index,[c.type_object_member.path,M.get(c.type_object_member.path)],[a+"/Audit.olean",c.type_object_member.pin]);ok("positive actual object bytes "+c.index,c.object.bytes>0&&c.type_object_member.pin.bytes>0);
 eq("actual exact receipts "+c.index,[c.source_receipt,c.qualified_receipt,c.type_receipt],[M.get(s+"/RECEIPT.json"),M.get(s+"/QUALIFIED_RECEIPT.json"),M.get(a+"/RECEIPT.json")]);
 eq("ordered actual axioms "+c.index,c.printed_axioms.map(r=>r.declaration),t.audits);ok("allowed standard axioms "+c.index,c.printed_axioms.every(r=>r.axioms.every(q=>P.allowed_axioms.includes(q))&&!r.axioms.includes("sorryAx")));
 for(const path of [s+"/PROCESS_STARTED.json",s+"/STDOUT.txt",s+"/STDERR.txt",a+"/AUDIT_ENTRY.json",a+"/STDOUT.txt",a+"/STDERR.txt"])ok("exact evidence "+path,M.has(path));
 }
 eq("derived actual admission totals",[O.admitted_source_count,O.admitted_full_types,O.admitted_ordered_audits],[O.admitted_candidates.length,O.admitted_candidates.reduce((n,r)=>n+r.public_type_count,0),O.admitted_candidates.reduce((n,r)=>n+r.ordered_audits.length,0)]);
 ok("first140 append invariant retained",src.includes('exact(providers.slice(0,140),prior.providers,"first140 complete rows remain literal")'));
 ok("dynamic partition gates retained",src.includes("targets.length===B.expected_counts.new_sources")&&src.includes("SOURCE_PASS_TYPE_REJECTED")&&src.includes("EXPLICIT_UNINVOKED")&&src.includes("UNKNOWN_AFTER_SOURCE_PROCESS_ENTRY"));
 eq("no author invocation",[F.validation_scope.helper_invocations,F.validation_scope.actual_observer_invocations,F.actual_evidence_binding.helper_invocations,F.actual_evidence_binding.actual_observer_invocations_by_author],[0,0,0,0]);
 return{schema:"P196_NATIVE16_ADOPTER_STATIC_CHECKS_V1",status:checks.every(r=>r.pass)?"CLOSED_STATIC_BINDING_CHECKS":"FINDINGS",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,execution:{helper:0,observer:0,native:0,endpoints:0,refs:0},scope:"Source/inverse and actual input-schema preflight only; no adopter or observer invocation, no adoption documents generated."};
}

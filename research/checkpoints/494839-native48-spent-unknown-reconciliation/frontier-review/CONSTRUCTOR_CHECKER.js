function checkRecoveryConstructorStatic(I,S,C,E,K,P,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name,actual:a,expected:b});};
 const k=JSON.parse(K.raw),peer=JSON.parse(P.raw),im=JSON.parse(I.input_map.raw),D=I.documents,B=JSON.parse(D.bindings.raw),A=JSON.parse(D.prior_adoption.raw),R=JSON.parse(D.prior_ratification.raw);
 for(const[n,w]of[["source",S],["constructor",C],["evidence",E],["composition",K],["evidence_peer",P]])eq("whole "+n,H.textPin(w.raw),w.pin);
 eq("whole composition",S.raw,E.raw+C.raw);eq("composition pin",k.source,S.pin);eq("evidence prefix",k.parts[0].pin,E.pin);eq("constructor suffix",k.parts[1].pin,C.pin);eq("exact second offset",k.parts[1].offset_utf16,E.raw.length);
 eq("two declared functions",[...S.raw.matchAll(/^function\s+(\w+)\s*\(/gm)].map(m=>m[1]),["checkNative48SpentUnknownRecoveryEvidence","reconcileNative48SpentUnknownAdopter"]);
 eq("no original source installed",k.original_source_included,false);eq("no retained validator installed",k.retained_validator_source_included,false);eq("zero author constructor calls",k.constructor_invocations_by_author,0);
 eq("closed evidence source",peer.subject.evidence_checker,E.pin);eq("closed evidence input",peer.subject.input_map,I.input_map.pin);eq("closed evidence findings",peer.findings,[]);eq("closed evidence unknown",peer.original_adopter_outcome,"UNKNOWN");
 const clauses=[
 'exact(Object.keys(X).sort(),["entry","peer","source"]',
 'exact(H.textPin(X[name].raw),X[name].pin',
 'exact(peer.status,"CLOSED_NATIVE48_SPENT_UNKNOWN_RECOVERY_STATIC_REVIEW"',
 'exact(peer.findings,[]',
 'for(const k of Object.keys(subject))exact(peer.subject[k],subject[k]',
 'exact(entry.schema,"P196_ROOT_NATIVE48_SPENT_UNKNOWN_RECOVERY_ENTRY_V1"',
 'exact(entry.status,"ROOT_AUTHORIZED_SINGLE_BOUNDED_RECOVERY"',
 'exact(entry.entry,"reconcileNative48SpentUnknownAdopter(I,H,X)"',
 'for(const k of Object.keys(subject))exact(entry[k],subject[k]',
 'exact(entry.peer,X.peer.pin',
 '[true,false,0,0,0],"one separate authorized reconciliation with no replay grants"',
 'exact(entry.original_adopter_outcome,"UNKNOWN"',
 'const states=copy(O.source_dispositions),passed=evidence.derived_partition.passed',
 'for(const i of passed)',
 'object:copy(r.candidate_object)',
 'source_peer:copy(t.peer),source_API:copy(t.api),imports:copy(t.imports)',
 'const providers=[...copy(P.providers),...copy(admissions)]',
 'exact(admissions.map(r=>r.index),[0,3,4]',
 'exact(consumed.map(r=>r.index),[0,1,3,4,6]',
 'exact(rejected.map(r=>r.index),[1,6]',
 'exact(uninvoked.map(r=>r.index),[2,5,7,8]',
 'exact(providers.slice(0,233),P.providers',
 'new Set(providers.map(r=>r.module)).size===providers.length',
 'new Set(providers.map(r=>r.source.git_blob)).size===providers.length',
 'const histories=Object.fromEntries(S.history_keys.map(k=>[k,copy(A[k])]))',
 'record_value:copy(U)',
 'entry_record:copy(j("unknown_entry"))',
 'result_pin_returned:false,result:null,outcome:"UNKNOWN"',
 'entry_spent:true,automatic_retry_allowed:false,original_builder_pass_claimed:false',
 'original_current_builder_result_reconstructed:false',
 'binary_bytes_reread_by_reconciliation:false',
 'automatic_retry_allowed:false,root_ratification_required:true',
 'status:"INDEPENDENT_NATIVE48_EVIDENCE_RECONCILED_PENDING_ROOT_RATIFICATION"',
 'original_adopter_entry_outcome:"UNKNOWN",original_adopter_result:null',
 'for(const k of S.history_keys)exact(adoption[k],A[k]',
 'global_status:copy(A.global_status)',
 'status:"INDEPENDENT_NATIVE48_SOURCE_CONSUMPTION_UNION_PENDING_ROOT_RATIFICATION"',
 'data_function_entry_added_to_source_ledger:false',
 'status:"INDEPENDENT_NATIVE48_QUALIFIED_OBJECT_UNION_PENDING_ROOT_RATIFICATION"',
 'exact(pool.providers.slice(233),admissions',
 'documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc}',
 'original_entry_spent:true,original_entry_replay_authorized:false'
 ];
 for(const c of clauses)eq("exact output/guard clause "+c,C.raw.includes(c),true);
 eq("caller guard before construction",C.raw.indexOf('exact(entry.original_adopter_outcome,"UNKNOWN"')<C.raw.indexOf('const states='),true);
 eq("history guards before serialization",C.raw.indexOf('for(const k of S.history_keys)exact(adoption[k],A[k]')<C.raw.indexOf('const adoptionDoc=wrap(adoption)'),true);
 eq("no dynamic evaluation",/\b(?:eval|Function)\s*\(/.test(C.raw),false);eq("no tools/network/files",/\b(?:tools|fetch|XMLHttpRequest|WebSocket|process|fs)\s*[.(]/.test(C.raw),false);
 for(const field of ["observer_execution","actual_companion_checkpoint","current_native48_publication_history","actual_complete_validation_preflight","actual_syntax_preflight","current_transport_history","frozen_manifest_identity","current_activation_consumer_reuse","historical_native47_source","historical_native47_bindings","historical_native47_input_map"])eq("binding field "+field,Object.prototype.hasOwnProperty.call(B,field),true);
 for(const field of ["observer_execution","observer_result","actual_observer_entry","actual_observer_receipt","current_native47_publication_history","complete_validation_preflight","syntax_only_preflight","original_execution_authority","native42_transport_history","current_native47_activation_consumer_reuse","global_status","closed_original_routes","additional_prior_closed_routes","prior_held_type_adoption"])eq("prior field "+field,Object.prototype.hasOwnProperty.call(A,field),true);
 for(const field of ["source","bindings","input_map","entry","result","full_peer","root_postcheck"])eq("prior receipt field "+field,Object.prototype.hasOwnProperty.call(B.records.prior_adopter_receipt,field),true);
 for(const key of ["adoption","current","providers"])eq("prior receipt output "+key,B.records.prior_adopter_receipt.outputs[key],D["prior_"+key].pin);
 eq("prior complete result",B.records.prior_adopter_receipt.result,R.actual_adopter_result);
 eq("all240 historical fields exist",im.history_keys.length===240&&im.history_keys.every(k=>Object.prototype.hasOwnProperty.call(A,k)),true);
 eq("prior global status remains open",A.global_status,{Decimal196Conjecture:"OPEN",unrestricted_original_no_finite_DFA:"OPEN",actual_certificate:"NONE"});
 return{schema:"P196_NATIVE48_RECOVERY_CONSTRUCTOR_INDEPENDENT_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_TEXT_AND_CURRENT_DATA_JOINS",comparisons:checks.length,checks,findings,constructor_invocations:0,adoption_outputs_created:0,interface_review:"PENDING_FINAL_INTERFACE"};
}

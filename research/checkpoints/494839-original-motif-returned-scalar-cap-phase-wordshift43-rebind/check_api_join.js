function joinReturnedCapRebindAPI(A,I,Pins,H){
 const checks=[],ck=(name,x)=>checks.push({name,ok:!!x}),eq=(name,a,b)=>ck(name,H.equal(a,b)),O=JSON.parse(I.old_API.raw),K=JSON.parse(I.contracts.raw),C=JSON.parse(I.closure.raw),Q=JSON.parse(I.qualification.raw),P=I.parent;
 const unchanged=["schema","subject","complete_declarations","own_declarations","public_types","full_type_packet","complete_public_type_driver","ordered_axiom_audits","source_axiom_commands","standard_library_contracts","current_authority","whole_addition","literal_reuse","source_packet","WORK","authorship","mathematical_scope","proof_interfaces","open_obligations","counts","native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations","findings","native43_ordered_axiom_audit_names"];
 for(const k of unchanged)eq("unchanged complete API field "+k,A[k],O[k]);
 eq("current contract document",A.used_defining_contracts.document,Pins.CONTRACTS);eq("current callable contract rows",A.direct_defining_contracts,K.contracts);eq("current dependency closure",A.dependency_closure,Pins.CLOSURE);eq("current qualification",A.current_qualification,Pins.QUALIFICATION);
 for(const key of ["parents","direct_parents"]){eq(key+" count",A[key].length,O[key].length);A[key].forEach((x,i)=>eq(key+" complete row "+i,x,x.module===P.module?P:O[key][i]));}
 for(const k of Object.keys(O.history))eq("historical API field retained "+k,A.history[k],O.history[k]);
 eq("prior exact static retained",A.history.native43_parent_specification_successor.prior_primary_static_checks,O.static_checks);
 eq("new static checker",A.static_checks.checker,Pins.CHECKER);eq("new static input",A.static_checks.input,Pins.INPUT);eq("new static parts",A.static_checks.input_parts,Pins.INPUT_PARTS);eq("new static result",A.static_checks.checks,Pins.CHECKS);
 ck("new check result bound",A.static_checks.comparisons===620&&A.static_checks.findings.length===0);
 eq("retained whole source peer",A.distinct_peer.retained_whole_source_type_API_peer,I.old_peer.pin);eq("retained audit alias peer",A.distinct_peer.retained_audit_alias_peer,I.alias_peer.pin);
 eq("effective parent resolution",A.parent_specification_resolution.current_parent,P);eq("effective contracts resolution",A.parent_specification_resolution.current_callable_contracts,Pins.CONTRACTS);eq("effective closure resolution",A.parent_specification_resolution.current_complete_closure,Pins.CLOSURE);
 ck("subject formal type literal",A.parent_specification_resolution.subject_source_changed===false&&A.parent_specification_resolution.subject_driver_changed===false&&A.parent_specification_resolution.subject_public_type_changed===false);
 ck("original subject uninvoked",A.history.native43_parent_specification_successor.subject_native43==="EXPLICITLY_UNINVOKED");
 ck("own compilation count zero",A.source_compiler_invocations===0&&A.imported_driver_invocations===0&&A.native_invocations===0);
 eq("qualified scope exact",A.counts.qualified_parents,C.counts.qualified_parents);eq("pending scope exact",A.counts.pending_parents,C.counts.pending_parents);
 eq("own type text",A.public_types,JSON.parse(I.types.raw).types);eq("own full UTF8",A.subject.full_source_utf8,I.source.raw);eq("own driver UTF8",A.subject.full_driver_utf8,I.driver.raw);
 const banned=[JSON.parse(I.parent_inverse.raw).before.source.pin.git_blob,JSON.parse(I.parent_inverse.raw).before.driver.pin.git_blob,I.old_parent_API.git_blob],found=[];
 function scan(x,p){if(x&&typeof x==="object"){if(x.git_blob&&banned.includes(x.git_blob))found.push(p.join("."));for(const[k,v]of Object.entries(x))if(k!=="history")scan(v,[...p,k]);}}
 scan(A,[]);ck("no stale active WordShift identity in API",found.length===0);
 return{schema:"P196_RETURNED_CAP_CURRENT_API_DELTA_JOIN_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),native_invocations:0};
}
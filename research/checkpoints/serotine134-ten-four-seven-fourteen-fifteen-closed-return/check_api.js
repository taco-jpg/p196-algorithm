function checkTask52CApi(A,C,I,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("source-only author API schema",A.schema==="p196-task52-guarded-return-complete-source-api-bindings-v1"&&A.status==="SOURCE_ONLY_UNCOMPILED");
 check("current module and endpoints",A.module===I.module&&eq(A.endpoints,I.endpoints));
 check("numeric full endpoint/import counts",A.full_endpoint_count===2&&A.full_type_count===2&&typeof A.explicit_imported_types==="number"&&A.explicit_imported_types===2);
 for(const which of ["source","audit"]){const r=I.references[which];check(which+" commit string",typeof A[which+"_origin_commit"]==="string"&&A[which+"_origin_commit"]===I.source_core);check(which+" origin path",A[which+"_origin_path"]===r.path);check(which+" origin alias",eq(A[which+"_origin"],{commit:r.commit,path:r.path}));check(which+" complete immutable pin",eq(A[which],r));}
 check("raw public map complete",eq(A.raw_public_types,C.raw_public_types));
 check("raw expanded map complete",eq(A.raw_expanded_types,C.raw_public_types));
 check("full public map complete",eq(A.full_public_types,C.full_public_types));
 check("full expanded map complete",eq(A.full_expanded_types,C.full_public_types));
 check("full imported type equality",A.full_expanded_audit_matches_public_type_byte_for_byte===true);
 check("trimmed standard endpoint representation",A.source_review_representation==="standard-endpoint-maps-trimmed");
 check("exact all caller orders",eq(A.argument_order,C.argument_order));
 check("exact all caller counts",eq(A.explicit_argument_counts,C.explicit_argument_counts));
 for(const ep of I.endpoints){check("raw type pin "+ep,eq(A.raw_type_pins[ep],H(C.raw_public_types[ep])));check("full type pin "+ep,eq(A.full_type_pins[ep],H(C.full_public_types[ep])));check("source diagnostic command "+ep,A.axiom_print_commands.includes("#print axioms "+ep));}
 for(const [tag,key]of [["Task44","parent44"],["Task49","parent49"],["Task52","parent52"],["Task52b","parentB"]]){
  check(tag+" exact source",eq(A.parent_bindings[tag].source,I.references[key+"_source"]));
  check(tag+" exact audit",eq(A.parent_bindings[tag].audit,I.references[key+"_audit"]));
  check(tag+" exact current API",eq(A.parent_bindings[tag].api,I.references[key+"_api"]));
  check(tag+" native pending",A.parent_bindings[tag].native_acceptance===false);
  if(I.references[key+"_review"]){check(tag+" actual source genuine",eq(A.parent_bindings[tag].genuine,I.references[key+"_review"])&&A.parent_bindings[tag].status==="SOURCE_API_PASS_NATIVE_PENDING");}
  else check(tag+" genuine explicitly pending",A.parent_bindings[tag].genuine===null&&A.parent_bindings[tag].status==="GENUINE_REVIEW_PENDING_NATIVE_PENDING");
 }
 check("current author only",A.independent_review_pending===true&&A.author===I.author);
 check("native false and axioms unobserved",A.native_acceptance===false&&A.observed_axioms===null);
 check("guarded scope explicit",A.scope.includes("u=0,v=1,original e*c=0")&&A.scope.includes("uniform descent"));
 check("source checks pass",C.checks_failed===0&&C.native_processes===0&&C.scalar_diagnostic_reexecutions===0);
 return{schema:"p196-task52-guarded-return-current-author-api-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows};
}

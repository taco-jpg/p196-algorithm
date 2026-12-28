function checkTask33Bindings(A,C,I,H){
 const rows=[],add=(id,ok)=>rows.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("schema",A.schema==="p196-task33-measured-carry-repair-api-binding-v1");
 add("source-only",A.status==="SOURCE_ONLY_UNCOMPILED"&&A.native_acceptance===false&&A.independent_review_pending===true);
 add("author-distinct-from-reviewer",A.author===I.author&&C.independent_review===false);
 add("actual-source-origin",A.source_origin_commit===I.core&&A.source.commit===I.core&&A.source_author_snapshot===I.core);
 add("actual-source-path",A.source_origin_path===I.references.current_source.path&&A.source.path===I.references.current_source.path);
 add("whole-source-pin",eq(A.source,I.references.current_source));
 add("original-audit-origin",A.audit_origin_commit===I.original_audit_authority.commit&&A.audit.commit===I.original_audit_authority.commit);
 add("original-audit-path",A.audit_origin_path===I.original_audit_authority.path&&A.audit.path===I.original_audit_authority.path);
 add("whole-original-audit-pin",eq(A.audit,I.original_audit_authority));
 add("actual-literal-audit-copy",eq(A.audit_copy,I.references.audit_copy));
 add("module",A.module===I.module);
 add("endpoints",eq(A.endpoints,I.endpoints));
 add("numeric-imported-four",typeof A.explicit_imported_types==="number"&&A.explicit_imported_types===4);
 add("full-count-four",A.full_type_count===4&&A.full_endpoint_count===4);
 add("source-checks-pass",C.checks_failed===0&&C.source_commit===I.core);
 for(let k=0;k<I.endpoints.length;k++){const e=I.endpoints[k];
  add("raw-public/"+e,A.raw_public_types[e]===C.raw_public_types[e]);
  add("raw-audit/"+e,A.raw_expanded_types[e]===C.raw_expanded_types[e]);
  add("full-public/"+e,A.full_public_types[e]===C.raw_public_types[e].trim());
  add("full-audit/"+e,A.full_expanded_types[e]===C.raw_expanded_types[e].trim());
  add("caller-order/"+e,eq(A.argument_order[e],C.argument_order[e]));
  add("caller-count/"+e,A.explicit_argument_counts[e]===I.argument_counts[k]);
  add("raw-public-pin/"+e,eq(A.raw_public_type_pins[e],H(C.raw_public_types[e])));
  add("raw-audit-pin/"+e,eq(A.raw_expanded_type_pins[e],H(C.raw_expanded_types[e])));
  add("raw-byte-count/"+e,A.complete_raw_type_bytes[k]===I.raw_type_bytes[k]);
 }
 add("public-declarations-unchanged",A.public_declarations_changed===false);
 add("audit-unchanged",A.audit_changed===false);
 add("source-prints",eq(A.source_axiom_commands,I.endpoints));
 add("audit-prints",eq(A.audit_axiom_commands,I.endpoints));
 add("historical-review-explicit",eq(A.prior_genuine,I.references.historical_review)&&A.prior_genuine_scope.includes("Historical b9"));
 add("accepted-task32-authority",eq(A.accepted_task32_authority,I.references.result));
 return{schema:"p196-task33-measured-carry-repair-api-checks-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,rows,native_processes:0,source_commit:I.core};
}

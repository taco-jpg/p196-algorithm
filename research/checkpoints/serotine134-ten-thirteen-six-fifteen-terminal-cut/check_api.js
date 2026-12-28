function checkTerminalApi(A,C,I,H){
 const rows=[],add=(id,ok)=>rows.push({id,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("author-schema",A.schema==="p196-task44-terminal-full-api-binding-v1");
 add("source-only-status",A.status==="SOURCE_ONLY_UNCOMPILED"&&A.native_acceptance===false&&A.independent_review_pending===true);
 add("author-identity",A.author===I.author&&C.independent_review===false);
 add("source-string-origin",typeof A.source_origin_commit==="string"&&A.source_origin_commit===I.core&&A.source_author_snapshot===I.core);
 add("audit-string-origin",typeof A.audit_origin_commit==="string"&&A.audit_origin_commit===I.core);
 add("source-full-locator",eq(A.source,I.references.current_source)&&A.source_origin_path===I.references.current_source.path);
 add("audit-full-locator",eq(A.audit,I.references.current_audit)&&A.audit_origin_path===I.references.current_audit.path);
 add("module",A.module===I.module);add("endpoint-inventory",eq(A.endpoints,I.endpoints));
 add("numeric-imported-two",typeof A.explicit_imported_types==="number"&&A.explicit_imported_types===2);
 add("full-count-two",A.full_type_count===2&&A.full_endpoint_count===2);
 add("representation",A.source_review_representation==="standard-endpoint-maps-trimmed");
 for(let k=0;k<I.endpoints.length;k++){const e=I.endpoints[k],p=C.raw_public_types[e],a=C.raw_expanded_types[e];
  add("raw-public/"+e,A.raw_public_types[e]===p);add("raw-expanded/"+e,A.raw_expanded_types[e]===a);
  add("full-public/"+e,A.full_public_types[e]===p.trim());add("full-expanded/"+e,A.full_expanded_types[e]===a.trim());
  add("call-order/"+e,eq(A.argument_order[e],C.argument_order[e]));add("caller-count/"+e,A.explicit_argument_counts[e]===I.argument_counts[k]);
  add("raw-public-pin/"+e,eq(A.raw_public_type_pins[e],H(p)));add("raw-expanded-pin/"+e,eq(A.raw_expanded_type_pins[e],H(a)));
  add("raw-char-and-byte-count/"+e,A.complete_raw_type_characters[k]===p.length&&A.complete_raw_type_bytes[k]===H(p).bytes);
 }
 add("source-prints",eq(A.source_axiom_commands,I.endpoints.map(e=>"#print axioms "+e)));
 add("audit-prints",eq(A.audit_axiom_commands,I.endpoints.map(e=>"#print axioms "+e)));
 add("whole-audit-type-equality",A.full_expanded_audit_matches_public_type_byte_for_byte===true&&eq(A.raw_public_types,A.raw_expanded_types));
 add("parent-status-qualified",A.direct_dependencies.length===3&&A.direct_dependencies[2].whole_genuine_status==="SOURCE_API_PASS_NATIVE_PENDING");
 add("exact-current-parent-genuine",eq(A.direct_dependencies[2].genuine_report,I.references.parent_genuine));
 add("extension-bound",A.type_extension.inserted_chars===8&&A.type_extension.inserted_utf8_bytes===10&&A.type_extension.inverse_recovers_full_parent);
 add("no-native-parser-claim",A.lean_parse_verified===false&&A.observed_axioms===null);
 add("author-source-count-attribution",A.author_source_checks_passed===C.checks_passed&&A.author_source_checks_failed===C.checks_failed&&C.checks_failed===0);
 return{schema:"p196-task44-terminal-author-api-checks-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",source_commit:I.core,checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,rows,independent_review:false,native_processes:0};
}

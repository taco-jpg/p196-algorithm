function checkTask49Binding(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const b=I.binding,api=I.api,core=I.actual_core,fin=I.actual_final;
 ck("actual_source_core",core.sha==="f133b9a88c6a8763c610fbbe9f31ee125d70960f"&&core.tree.sha==="3c2431c36e286e07f8bb03bd38c3694ffc1a1d46");
 ck("actual_author_final",fin.sha==="22aeb7db8240753e1b9b8f15499316d17bd365e6"&&fin.tree.sha==="f5c8c25e9fa5938736606571d771686f087669b7");
 ck("actual_final_parent",eq(fin.parents.map(x=>x.sha),["7824df876b3347e42bfa94b311efd3f4455777e0"]));
 for(const r of I.leaves){const h=H(I[r.role]);for(const stage of ["core","final"]){const l=r[stage].leaf;ck(stage+"_actual_"+r.role,l.type==="blob"&&l.mode==="100644"&&l.sha===h.git_blob&&l.size===h.bytes);}}
 ck("author_source_origin_string",b.source_origin_commit===core.sha&&typeof b.source_origin_commit==="string");
 ck("author_audit_origin_string",b.audit_origin_commit===core.sha&&typeof b.audit_origin_commit==="string");
 ck("author_source_path",b.source_origin_path===I.prefix+"/sources/TenThirteenSixFifteenTerminalCut.lean.txt");
 ck("author_audit_path",b.audit_origin_path===I.prefix+"/sources/ImportedAudit.lean.txt");
 ck("author_source_snapshot",b.source_author_snapshot===core.sha);
 for(const f of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("author_current_"+f,eq(b[f],api[f]));
 ck("author_numeric_counts",b.explicit_imported_types===2&&b.full_type_count===2&&b.full_endpoint_count===2);
 ck("author_exact_imported_expansion",b.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("author_still_native_pending",b.native_acceptance===false&&b.lean_parse_verified===false);
 ck("parent_current_genuine_binding",I.current_status.parent.whole_genuine_status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.current_status.parent.genuine_report.commit==="62c7ac422073539b52d208161596a98a7426e935");
 const pg=I.current_status.parent.genuine_report,ph=H(I.parent_genuine_text);
 ck("parent_report_complete_pin",ph.bytes===pg.bytes&&ph.git_blob===pg.git_blob&&ph.sha256===pg.sha256);
 ck("actual_parent_review",I.actual_parent_review.sha===pg.commit&&I.actual_parent_review.tree.sha==="d8367c27a5838121adcc51f11d7a84c1f53058b9");
 ck("source_audit_absent_from_author_edits",!I.delta.some(x=>x.path.includes("/sources/")));
 ck("only_documentary_prior_changes",eq(I.delta.filter(x=>x.before).map(x=>x.path.split("/").at(-1)).sort(),["MATHEMATICS.md","STATUS.json","TYPE_EXTENSION.json"]));
 ck("author_delta_confined",I.delta.every(x=>x.path.startsWith(I.prefix+"/")));
 for(const f of ["parent_raw_type","current_raw_type","frame","added_utf8_bytes","added_chars"])ck("unchanged_type_extension_"+f,eq(I.current_extension[f],I.extension[f]));
 ck("receipt_unchanged_proofs",I.receipt.source_audit_public_types_unchanged===true&&I.receipt.proof_body_changes===0);
 ck("receipt_no_census_or_old_suite_replay",I.receipt.new_arithmetic_reruns===0&&I.receipt.old_suite_replays===0);
 ck("author_checks_attributed",b.author_source_checks_passed===320&&b.author_source_checks_failed===0);
 return C;
}

module.exports={checkTask49Binding};

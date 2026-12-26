function checkFourthComposition(I,H,parse){
 const checks=[],ck=(name,p)=>checks.push({name,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),A=I.api;
 const ds=parse(I.source),d=ds[0],f=A.endpoints[0],raw=d.header.slice(("theorem "+d.name).length);
 const ix=I.audit.indexOf("example"),ar=I.audit.slice(ix+7,I.audit.indexOf(":=",ix));
 ck("source_pin",eq(H.pin(I.source),{bytes:A.source.bytes,sha256:A.source.sha256,git_blob_sha1:A.source.git_blob_sha1}));
 ck("audit_pin",eq(H.pin(I.audit),{bytes:A.audit.bytes,sha256:A.audit.sha256,git_blob_sha1:A.audit.git_blob_sha1}));
 ck("paired_origins",A.source.commit===A.paired_source_commit&&A.audit.commit===A.paired_source_commit);
 ck("one_public_no_private",ds.length===1&&!d.private);
 ck("literal_full_type",raw===ar&&raw===A.raw_public_types[f]&&ar===A.raw_expanded_types[f]&&raw.trim()===A.full_public_types[f]&&ar.trim()===A.full_expanded_types[f]);
 ck("nine_explicit_callers",A.explicit_argument_counts[f]===9&&I.audit.includes("exact "+f+" k W d hk hc hW h0 h1 h2"));
 ck("exact_two_imports",eq(I.source.match(/^import .+$/gm),I.reuse.direct_imports.map(s=>"import "+s)));
 for(const p of I.reuse.providers){
  const R=JSON.parse(p.genuine_review.content),pin=H.pin(p.genuine_review.content);
  ck(p.role+"_genuine_review_pin",pin.bytes===p.genuine_review.bytes&&pin.git_blob_sha1===p.genuine_review.git_blob_sha1&&pin.sha256===p.genuine_review.sha256);
  ck(p.role+"_genuine_source_status",R.schema==="p196-independent-source-api-review-v1"&&R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.checks_failed===0&&R.blockers.length===0&&R.native_acceptance===false);
  ck(p.role+"_paired_origins",R.reviewed_commit===p.source.commit&&p.audit.commit===p.source.commit);
  ck(p.role+"_whole_source",H.pin(p.source_text).git_blob_sha1===p.source.git_blob_sha1&&H.pin(p.source_text).sha256===p.source.sha256);
  ck(p.role+"_whole_audit",H.pin(p.audit_text).git_blob_sha1===p.audit.git_blob_sha1&&H.pin(p.audit_text).sha256===p.audit.sha256);
  const pd=parse(p.source_text).find(x=>p.endpoint.endsWith("."+x.name)),pt=pd.header.slice(("theorem "+pd.name).length);
  ck(p.role+"_literal_supplier_type",pt===R.raw_public_types[p.endpoint]&&pt.trim()===R.full_public_types[p.endpoint]&&R.full_public_types[p.endpoint]===R.full_expanded_types[p.endpoint]);
  ck(p.role+"_one_public_call",I.source.split(p.endpoint.slice(p.endpoint.lastIndexOf(".",p.endpoint.lastIndexOf(".")-1)+1)).length===2);
 }
 const E=I.extension;let transformed=E.base_complete_type;for(const e of E.header_substitutions)transformed=transformed.replace(e.before,e.after);transformed+=E.appended_correlated_fourth_fields;
 ck("full_interface_forward",transformed===raw&&raw===E.complete_new_type);
 let inverse=raw.slice(0,-E.appended_correlated_fourth_fields.length);for(const e of [...E.header_substitutions].reverse())inverse=inverse.replace(e.after,e.before);
 ck("full_interface_inverse",inverse===E.base_complete_type);
 ck("four_actual_times",[1,2,3,4].every(j=>raw.includes("orbit 196 (k-"+j+")")));
 ck("four_complete_joins",(raw.match(/∀ i : Nat/g)||[]).length===4);
 ck("all_eight_cut_arrays",(raw.match(/\[carry /g)||[]).length===8);
 ck("same_third_provider_input",I.source.includes("(k-3) W c (by omega) hcc hW hc0 hc1 hc2"));
 ck("exact_clock_subtraction",I.source.includes("have htime : (k-3)-1 = k-4 := by omega")&&I.source.includes("rw [htime] at hrc"));
 ck("guard_and_width",raw.includes("(hk : 4 ≤ k)")&&raw.includes("6 ≤ W ∧")&&raw.includes("Canonical (orbit 196 (k-4)) r (W-1)"));
 ck("source_assembly",I.assembly.parts.map(p=>p.text).join("")===I.source);
 ck("single_print_inside",I.source.indexOf("#print axioms "+f)<I.source.indexOf("end "+A.module)&&(I.source.match(/^#print axioms /gm)||[]).length===1);
 ck("audit_print",I.audit.includes("#print axioms "+f)&&(I.audit.match(/^#print axioms /gm)||[]).length===1);
 ck("no_scalar_proof_or_placeholder",!(/\b(sorry|admit|native_decide|decide|unsafe|axiom)\b/).test(I.source.replace(/#print axioms[^\n]*/g,"")));
 ck("pending_native",A.native_acceptance===false&&I.reuse.own_native_acceptance===false);
 return{schema:"p196-eleven-nine-fourth-author-check-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,source_review:"AUTHOR_ONLY_INDEPENDENT_REVIEW_PENDING",scalar_executions:0};
}

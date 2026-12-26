function verifyTwoFourRepairDocuments(I,H,base){
 const out=[],ck=(name,pass)=>out.push({group:"author_documentation",name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const docs=I.author_docs,D=JSON.parse(docs["SOURCE_DELTA.json"].content),A=JSON.parse(docs["FULL_API.json"].content),R=JSON.parse(docs["AUTHOR_REVIEW.json"].content);
 for(const [n,r]of Object.entries(docs)){const h=H.pin(r.content);ck("hash_"+n,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob_sha1===r.api_git_blob&&r.git_blob_sha1===r.api_git_blob);}
 ck("delta_pairs",D.baseline_pair===I.baseline_provenance.baseline_source.commit&&D.current_pair===I.source.commit);
 ck("delta_evidence",D.original_evidence===I.diagnostic.commit&&D.original_diagnostic_path===I.diagnostic.path);
 ck("delta_forward",I.baseline_source.content.split(D.before).length===2&&I.baseline_source.content.replace(D.before,D.after)===I.source.content);
 ck("delta_inverse",I.source.content.split(D.after).length===2&&I.source.content.replace(D.after,D.before)===I.baseline_source.content);
 for(const [n,text]of [["source_before",I.baseline_source.content],["source_after",I.source.content],["audit",I.audit.content]]){const h=H.pin(text),p=D[n];ck("delta_pin_"+n,h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob_sha1===p.git_blob);}
 ck("delta_scope",eq(D.changed_private_proofs,["growing_four_seven_third"])&&D.statement_count===18&&D.unchanged_signatures===18&&D.unchanged_complete_declarations===17&&D.changed_public_statements===0&&D.changed_public_proofs===0&&D.audit_changed===false);
 ck("runtime_unmeasured",D.runtime_effect==="UNMEASURED"&&A.native_acceptance===false&&R.native_acceptance===false);
 ck("api_pair_and_count",A.source_pair===I.source.commit&&A.full_type_count===1&&A.explicit_callers===13);
 ck("api_full_maps",eq(A.inventory.full_public_types,base.full_public_types)&&eq(A.inventory.full_expanded_types,base.full_expanded_types));
 ck("api_raw_maps",eq(A.inventory.raw_public_types,base.raw_public_types)&&eq(A.inventory.raw_expanded_types,base.raw_expanded_types));
 ck("api_genuine_prior",eq(A.previous_genuine_review,{commit:I.baseline_provenance.baseline_genuine_review.commit,path:I.baseline_provenance.baseline_genuine_review.path}));
 ck("author_fiftytwo_separate",R.checks_passed===52&&R.checks_failed===0&&R.blockers.length===0);
 ck("author_no_scalar_repeat",R.scalar_reexecutions===0);
 ck("checkpoint_partial_acceptance",docs["CHECKPOINT.md"].content.includes("Source35 full2 was accepted")&&docs["CHECKPOINT.md"].content.includes("must not be reexecuted"));
 return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}

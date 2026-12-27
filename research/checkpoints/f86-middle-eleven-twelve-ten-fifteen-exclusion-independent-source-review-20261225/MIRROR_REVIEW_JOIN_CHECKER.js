function verifyMirrorReviewJoin(F,H){
 const r=JSON.parse(F.main),rb=JSON.parse(F.readback),raw=JSON.parse(F.raw),pp=JSON.parse(F.types),checks=[];
 const add=(name,ok)=>checks.push({name,ok:!!ok});
 add("mirror.raw_commit",raw.sha==="fc2d00d40fed63ec024b4746e91560c8c8e98b04");
 add("mirror.sole_current_parent",H.canon(raw.parents.map(x=>x.sha))===H.canon(["2c8c25630d2917e10804a59fbc71ec21cd864eef"]));
 add("mirror.status",r.schema===1&&r.status==="PASS_UNCOMPILED");
 add("mirror.current_candidate",r.candidate.commit==="2c8c25630d2917e10804a59fbc71ec21cd864eef");
 for(const [key,text]of[["source",F.source],["audit",F.audit]]){const p=H.fingerprint(text);add("mirror."+key+"_bytes",p.bytes===r[key].bytes);add("mirror."+key+"_sha",p.sha256===r[key].sha256);add("mirror."+key+"_git",p.git_blob_sha1===r[key].git_blob_sha1);}
 add("mirror.source_full_type",r.complete_source_type===pp.complete_source_type);
 add("mirror.expanded_literal_type",r.complete_literal_audit_type===pp.complete_literal_audit_type);
 add("mirror.scope_1_1",r.exact_source_scope.new_modules===1&&r.exact_source_scope.endpoints===1);
 add("mirror.original17_14_5",r.original_binders===17&&r.original_premises===14&&(r.original_conclusion_implications??r.conclusion_implications)===5);
 add("mirror.no_new_premises",r.additional_public_premises===0&&H.canon(r.new_public_premises)===H.canon([]));
 add("mirror.uncompiled",r.compiled===false);
 add("mirror.readback_candidate",rb.candidate.commit===r.candidate.commit);
 return{schema:1,checks,failed:checks.filter(x=>!x.ok)};
}

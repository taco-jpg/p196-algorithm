function checkBinding(I,R,H){
 const out=[],check=(id,p)=>out.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const A=JSON.parse(I.bodies.api_bindings);
 check("author-role",R.role==="SOURCE_AUTHOR"&&R.author==="R134 /root/verification_access");
 check("source-only-status",R.status==="SOURCE_ONLY_UNCOMPILED"&&!R.independent_review&&!R.native_verified&&!R.strict_compile&&!R.official_same_object_replay&&!R.imported_native_audit);
 for(const f of ["reviewed_commit","source_origin_commit","audit_origin_commit"])check(f,typeof R[f]==="string"&&R[f]===I.source_commit);
 for(const k of ["source","audit"]){
  const r=I.references[k],p=H(I.bodies[k]);
  check(k+"/object-origin",R[k].origin_commit===I.source_commit);
  check(k+"/path",R[k+"_path"]===r.path&&R[k].path===r.path);
  for(const n of ["bytes","sha256","git_blob"]){check(k+"/"+n,R[k][n]===p[n]&&R[k+"_"+n]===p[n]);}
 }
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("complete/"+k,eq(R[k],A[k]));
 check("numeric-full-count",R.explicit_imported_types===2&&R.full_type_count===2);
 check("both-complete-types",R.all_full_public_types_checked&&R.all_full_expanded_types_checked&&R.full_expanded_audit_matches_public_type_byte_for_byte);
 check("author-result-only",R.current_author_checks.passed===340&&R.current_author_checks.failed===0&&!R.independent_review);
 check("residuals-retained",R.math_outcome.both_third_predecessor_alternatives_retained&&R.math_outcome.terminal_families.length===2&&!R.math_outcome.full_family_exclusion&&!R.math_outcome.occurrence_claim);
 check("no-replay-or-census",R.reuse.old_donor_suites_replayed===0&&R.reuse.new_scalar_census_runs===0);
 return{schema:"p196-nine-fourteen-ten-three-author-binding-checks-v1",source_commit:I.source_commit,checks_passed:out.filter(x=>x.passed).length,checks_failed:out.filter(x=>!x.passed).length,checks:out};
}

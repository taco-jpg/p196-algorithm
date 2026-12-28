function checkAdmission(I,B,R,H){
 const rows=[],check=(id,ok)=>rows.push({id,passed:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [k,r]of Object.entries(I.references)){const h=H(B[k]);for(const p of["bytes","sha256","git_blob"])check("reference/"+k+"/"+p,h[p]===r[p]);}
 const O=JSON.parse(B.original_report),recovered={...R};
 delete recovered.admission_completion;recovered.source_origin=O.source_origin;recovered.audit_origin=O.audit_origin;
 check("exact-two-alias-completion-inverse",eq(recovered,O));
 check("required-standard-schema",R.schema==="p196-independent-source-api-review-v1");
 check("required-status",R.status==="SOURCE_API_PASS_NATIVE_PENDING"&&R.native_acceptance===false&&R.blockers.length===0);
 check("reviewed-source",R.reviewed_commit===I.source_core&&R.source_origin_commit===I.source_core);
 for(const role of["source","audit"]){
  const fields=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
  const old=fields.filter(k=>k in O).map(k=>O[k]).concat("commit"in O[role]?[O[role].commit]:[]);
  const current=fields.filter(k=>k in R).map(k=>R[k]).concat("commit"in R[role]?[R[role].commit]:[]);
  check(role+"/old-rejection-explicit",!old.every(x=>x===I.source_core));
  check(role+"/current-all-aliases-exact",current.every(x=>typeof x==="string"&&x===I.source_core));
  check(role+"/path",R[role].path===I.references[role].path&&R[role+"_origin_path"]===I.references[role].path);
  const h=H(B[role]);for(const k of["bytes","sha256","git_blob"])check(role+"/"+k,R[role][k]===h[k]);
 }
 check("adapter/actual-alias-guard",B.admission_adapter.includes('require(values and all(value == expected_commit for value in values), role + " exact origin aliases")'));
 check("all-mathematics-and-report-check-counts-unchanged",R.checks_passed===O.checks_passed&&R.checks_failed===O.checks_failed&&R.checks_passed===212&&R.checks_failed===0);
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","findings","reviewer_qualification"])check("preserved/"+k,eq(R[k],O[k]));
 const ep=R.endpoints[0],name=ep.split(".").pop(),start=B.source.indexOf("theorem "+name)+("theorem "+name).length,end=B.source.indexOf(":=",start),raw=B.source.slice(start,end);
 const as=B.audit.indexOf("example")+7,ae=B.audit.indexOf(":=",as),auditRaw=B.audit.slice(as,ae);
 check("current-full-public-raw",R.raw_public_types[ep]===raw);
 check("current-full-audit-raw",R.raw_expanded_types[ep]===auditRaw&&auditRaw===raw);
 check("current-trimmed-full-maps",R.full_public_types[ep]===raw.trim()&&R.full_expanded_types[ep]===auditRaw.trim());
 check("numeric-full-one",R.explicit_imported_types===1&&R.full_type_count===1&&R.full_endpoint_count===1&&R.endpoints.length===1);
 check("caller13",R.explicit_argument_counts[ep]===13&&R.argument_order[ep].length===13);
 check("no-reproof-or-source-change",R.admission_completion.original_mathematical_checks.reexecuted_here===false&&R.admission_completion.new_mathematical_credit===false&&R.admission_completion.source_changed===false&&R.admission_completion.audit_changed===false);
 check("source-only",R.native_acceptance===false&&R.lean_parse_verified===false&&R.observed_axioms===null);
 return{schema:"p196-r134-current-admission-completion-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,qualification:"New documentary identity and standard-admission checks only; the original212 mathematical checks and55 report checks were not replayed."};
}

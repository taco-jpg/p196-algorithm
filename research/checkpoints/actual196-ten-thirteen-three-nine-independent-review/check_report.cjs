"use strict";
function run(report,result,input,H){
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(name,pass)=>checks.push({name,pass:!!pass});
  const refs=new Map(input.references.map(r=>[r.alias,r])),api=JSON.parse(refs.get("bound/API_BINDINGS.json").text);
  check("standard source-review schema",report.schema==="p196-independent-source-api-review-v1");
  check("current source-only status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false);
  check("zero current source failures",report.checks_failed===0&&result.checks_failed===0&&report.checks_passed===result.checks_passed);
  check("exact module and endpoints",report.module===input.module&&eq(report.endpoints,result.endpoints));
  check("actual reviewed source",report.reviewed_commit===input.source_commit&&report.source_commit===input.source_commit);
  check("strict endpoint-map representation",report.source_review_representation==="standard-endpoint-maps-trimmed");
  check("numeric imported5",typeof report.explicit_imported_types==="number"&&report.explicit_imported_types===5);
  check("both declared endpoint counts",report.full_type_count===5&&report.full_endpoint_count===5);
  check("exact complete source/audit equality claim",report.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check("no candidate blockers or edits",eq(report.blockers,[])&&eq(report.candidate_source_corrections,[]));
  for(const role of ["source","audit"]){
    const entry=report[role],expected=api[role];
    check(role+" complete entry",eq(entry,expected));
    check(role+" exact origin commit",entry.commit===input.source_commit);
    check(role+" exact original path",entry.path===expected.path&&report[role+"_path"]===expected.path&&report[role+"_origin_path"]===expected.path);
    const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
    for(const alias of aliases)if(alias in report)check(alias+" string authority",typeof report[alias]==="string"&&report[alias]===input.source_commit);
    check(role+" SHA alias",report[role+"_sha256"]===entry.sha256);
    check(role+" Git alias",report[role+"_git_blob"]===entry.git_blob);
  }
  for(const name of result.endpoints){
    for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
      check(key+" "+name,typeof report[key]==="object"&&!Array.isArray(report[key])&&report[key][name]===result[key][name]);
    check("exact argument vector "+name,eq(report.argument_order[name],result.argument_order[name]));
    check("exact caller count "+name,report.explicit_argument_counts[name]===result.explicit_argument_counts[name]);
    check("exact qualified caller "+name,eq(report.audit_callers[name],result.audit_callers[name]));
  }
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check(key+" complete keys",eq(Object.keys(report[key]),result.endpoints));
  check("raw lengths620/1154/226/239/219",eq(report.complete_raw_type_bytes,[620,1154,226,239,219]));
  check("trimmed lengths614/1148/220/233/213",eq(report.complete_trimmed_type_bytes,[614,1148,220,233,213]));
  check("current actual author final",report.author_final===input.author_final);
  check("source author is distinct",report.source_author==="Serotine134"&&report.reviewer==="Native117"&&report.reviewer_agent==="/root/native117_retry"&&report.independent_review===true);
  check("prior contribution disclosed",report.reviewer_participation.current_source_authored_by_reviewer===false&&report.reviewer_participation.reviewer_prior_roles.includes("d06"));
  check("author checks separately attributed",report.author_checks_separately_attributed.source_checks===296&&report.author_checks_separately_attributed.executed_by_this_review===0&&report.author_checker_executions===0);
  check("complete independent findings",report.findings.length===16&&report.findings.every(f=>f.status==="PASS"&&f.detail.length>100));
  check("no current compiler/kernel/axiom claim",report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null);
  check("global problem unresolved",report.p196_resolved===false);
  check("ordinary reference manifest count",report.whole_input_reference_count===input.references.length&&report.whole_input_reference_bytes===input.references.reduce((n,r)=>n+r.pin.bytes,0));
  check("zero forbidden operations",Object.values(report.operations).every(v=>v===0));
  check("fresh source checks not old-suite credit",report.check_counting.author296_not_added===true&&report.check_counting.scalar_diagnostics_not_rerun===true);
  const failures=checks.filter(c=>!c.pass);
  return {schema:"p196-ten-thirteen-three-nine-independent-report-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures};
}
module.exports={run};

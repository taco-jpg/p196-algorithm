function checkSixThirteenReport(i,r,P){
const c=[],C=(name,pass)=>c.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p=P.declarations(i.files.source.content).find(x=>!x.private),a=P.auditExamples(i.files.audit.content)[0],ep=r.module+"."+p.name;
C("source-api schema",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
C("reviewed exact source pair",r.reviewed_commit===i.pair.sha&&r.source_commit===i.pair.sha&&r.audit_commit===i.pair.sha);
C("one exact public endpoint",r.module==="P196.Actual196NongrowthAdjacency.SixThirteenNineIncomingProfile"&&eq(r.endpoints,[ep]));
C("full count1",r.full_type_count===1&&r.explicit_imported_types===1);
C("raw public audit types exact",eq(r.raw_public_types,{[ep]:p.raw_type})&&eq(r.raw_expanded_types,{[ep]:a.raw_type}));
C("full public audit types exact",eq(r.full_public_types,{[ep]:p.raw_type.trim()})&&eq(r.full_expanded_types,{[ep]:a.raw_type.trim()}));
C("full imported type byte match",p.raw_type===a.raw_type&&r.raw_public_and_audit_byte_identical===true&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
C("exact argument order9",eq(r.argument_order[ep],P.explicitArguments(p.raw_type))&&r.explicit_argument_counts[ep]===9);
for(const role of ["source","audit"]){const v=r[role],e=i.files[role];C(role+" actual pair path",v.commit===i.pair.sha&&v.path===i.prefix+"/sources/"+(role==="source"?"SixThirteenNineIncomingProfile.lean.txt":"ImportedAudit.lean.txt"));C(role+" complete bytes SHA and both Git aliases",v.bytes===e.pin.bytes&&v.sha256===e.pin.sha256&&v.git_blob===e.pin.git_blob&&v.git_blob_sha1===e.pin.git_blob);}
C("no blockers or source edits",r.checks_failed===0&&r.blockers.length===0&&r.source_corrections_requested.length===0);
C("native and Lean parsing honestly pending",r.native_acceptance===false&&r.lean_parse_verified===false&&r.observed_native_axioms===null);
C("separate author and independent review",r.reviewed_author_documents==="76ac3327a90cd0cbdf36954a13d51cfa10a7f8e7"&&r.reviewed_author_final==="221d5403027de5fc9cc12e9d1e25db96eba554e7"&&r.author_checks_attributed.returned_reproduction_checks===115&&r.author_checks_attributed.counted_as_independent_review===false);
C("no census native or old replay claim",r.new_scalar_diagnostic_runs===0&&r.native_runs===0&&r.accepted_donor_receipt.original_endpoint_reacquisitions===0&&r.accepted_donor_receipt.parser_reinvocations===0);
C("research conclusion not global closure",r.original196_status==="UNDECIDED"&&r.findings.length===7);
return{checks:c,checks_passed:c.filter(x=>x.pass).length,checks_failed:c.filter(x=>!x.pass).length,blockers:c.filter(x=>!x.pass).map(x=>x.name)};
}
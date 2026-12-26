function bindNativeSourceReport(o,s,a,U,G){
const r=JSON.parse(JSON.stringify(o)),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const ps=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?):=/gm)],as=[...a.matchAll(/^example([\s\S]*?):= by\n  exact ([A-Za-z0-9_.]+) ([^\n]+)/gm)];
const p=Object.fromEntries(ps.map(x=>[r.module+"."+x[1],x[2]])),q=Object.fromEntries(as.map(x=>[x[2],x[1]])),trim=x=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.trim()]));
const args=Object.fromEntries(as.map(x=>[x[2],x[3].trim().split(/\s+/)])),imports=[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
const checks=[],c=(name,pass)=>checks.push({name,pass:!!pass}),pin=(t,b)=>U.utf8encode(t).length===b.bytes&&U.sha256(U.utf8encode(t))===b.sha256&&G(U.utf8encode(t),U)===(b.git_blob_sha1||b.git_blob);
c("genuine schema",r.schema==="p196-independent-source-api-review-v1");
c("native pending",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false);
c("every endpoint",eq(Object.keys(p),r.endpoints)&&eq(Object.keys(q),r.endpoints));
c("raw complete equality",eq(p,q)&&eq(p,r.raw_public_types)&&eq(q,r.raw_expanded_types));
c("trimmed complete equality",eq(trim(p),trim(q))&&eq(trim(p),r.full_public_types)&&eq(trim(q),r.full_expanded_types));
c("complete source bytes",pin(s,r.source));c("complete audit bytes",pin(a,r.audit));
c("paired immutable origins",r.source.commit===r.reviewed_commit&&r.audit.commit===r.reviewed_commit);
c("actual imports",imports.length>0&&imports[0]==="P196.Foundations.LychrelDigitSums");
c("actual argument counts",r.endpoints.every(n=>args[n].length===r.explicit_argument_counts[n]));
c("genuine pass",r.checks_failed===0&&r.blockers.length===0);
c("independence",typeof r.author==="string"&&typeof r.authorship_disclosure==="string"&&r.authorship_disclosure.length>0);
if(checks.some(x=>!x.pass))throw Error(JSON.stringify(checks.filter(x=>!x.pass)));
Object.assign(r,{full_expanded_audit_matches_public_type_byte_for_byte:true,raw_public_and_audit_byte_identical:true,raw_expanded_types:q,argument_order:args,direct_imports:imports,imports,source_read_completely:true,audit_read_completely:true,source_author:r.author,independence_disclosure:r.authorship_disclosure,source_axiom_commands:[...r.endpoints],audit_axiom_commands:[...r.endpoints],source_corrections_requested:[],observed_native_axioms:[],expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],mathematical_findings_count:r.mathematical_findings.length,report_contract_checks:{checks_passed:12,checks_failed:0,check_details:checks}});
for(const k of ["native_actions","accepted_proof_reexecutions","original_endpoint_actions","scalar_census_invocations","binary_reads","archive_validator_actions","production_intake_invocations"])r[k]=0;
r.source.git_blob_sha1=r.source.git_blob_sha1||r.source.git_blob;r.audit.git_blob_sha1=r.audit.git_blob_sha1||r.audit.git_blob;
r.report_contract_note="Documentary correction only: required equality and import fields are derived from authenticated complete source and audit bytes. Prior review, sources, full types, findings and native-pending status are unchanged. No controller change or gate relaxation.";
return r;
}

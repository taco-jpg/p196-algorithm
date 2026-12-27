function reproduceRootRepairedFiveReview(readLocal,readReference){
const util=readLocal("evidence_utilities.js"),U=new Function(util+";return makeEvidenceUtilities;")()(),G=new Function(util+";return defsGitBlob;")();
const mf=JSON.parse(readLocal("METADATA_MANIFEST.json")),parts=mf.parts.map(x=>{const s=readLocal(x.path),b=U.utf8encode(s);if(b.length!==x.bytes||U.sha256(b)!==x.sha256||G(b,U)!==x.git_blob)throw Error("metadata part "+x.path);return s;}),all=parts.join(""),ab=U.utf8encode(all);
if(ab.length!==mf.complete.bytes||U.sha256(ab)!==mf.complete.sha256||G(ab,U)!==mf.complete.git_blob)throw Error("whole metadata");
const I=JSON.parse(all),refs=JSON.parse(readLocal("INPUT_REFERENCES.json"));I.files={};I.bindingFiles={};I.previousBlockedFiles={};
for(const r of refs){const content=readReference(r),b=U.utf8encode(content);if(G(b,U)!==r.git_blob)throw Error("reference blob "+r.path);const v={content,sha:r.git_blob},n=r.path.slice(I.prefix.length+1);
if(r.group==="core")I.files[n]=v;else if(r.group==="binding")I.bindingFiles[n]=v;else if(r.group==="blocked_old")I.previousBlockedFiles[n]=v;else if(r.group==="final_receipt")I.finalReceipt=content;else throw Error("reference group");
}
const F=I.files;
const author=new Function(F["preparation/reproduce_five_even_upper_clock.js"].content+";return reproduceEvenUpperClock;")()(p=>F[p].content);
if(JSON.stringify(author)!==JSON.stringify(JSON.parse(readLocal("AUTHOR_REPRODUCTION.json"))))throw Error("author reproduction");
I.authorReproduction=author;
const P=new Function(F["preparation/python_regions.js"].content+";return pythonRegions;")(),S=new Function(F["preparation/source_helpers.js"].content+";return {same,semanticChanges};")(),LP=new Function(readLocal("LEAN_TEXT.js")+";return {declarations,explicitArguments,auditExamples};")();
const core=new Function(readLocal("review_core.js")+";return reviewRepairedFiveCore;")()(I,U,G,P,LP);
const bf=new Function(readLocal("review_binding_final.js")+";return reviewRepairedFiveBindingFinal;")()(I,U,G,S);
const checks=[...core.checks,...bf.checks],expected=JSON.parse(readLocal("COMBINED_REVIEW.json")),ct=JSON.parse(I.bindingFiles["CONTROL_REVIEW_CONTRACT.json"].content);
if(JSON.stringify(checks)!==JSON.stringify(expected.checks)||checks.length!==500||checks.some(x=>!x.pass))throw Error("complete current500 checks");
if(expected.schema!==ct.required_schema||expected.status!==ct.required_status||expected.reviewed_commit!==I.core.sha||expected.source_snapshot!==I.core.sha||expected.blockers.length!==0)throw Error("native control report interface");
for(const role of Object.keys(ct.roles))if(!S.same(expected[role],ct.roles[role]))throw Error("native role "+role);
for(const key of ["new_module_count","new_endpoint_count","new_native_stages","old_module_count","target_descriptor_sha256","source_api_reviews_preserved","source_audit_changed"])if(expected[key]!==ct[key])throw Error("native contract "+key);
return{schema:"p196-repaired-five-root-control-serialized-reproduction-v1",status:"EXACT_CURRENT_SOURCE_CONTROL_PASS_NATIVE_PENDING",complete_reference_versions:refs.length,current_core_versions:107,current_binding_versions:6,current_final_versions:1,historical_blocked_versions:12,core_checks:core.checks_passed,binding_checks:bf.binding_checks,final_checks:bf.final_checks,checks_passed:checks.length,checks_failed:0,author_checks:author.actual_static_checks_passed,exact_all_check_records:true,native_report_interface_exact:true,native_runs:0,original_endpoints:0,accepted_proof_replays:0,scalar_executions:0};
}

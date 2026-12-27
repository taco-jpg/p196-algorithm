function reproduceRootThreeReview(readLocal,readReference){
 const util=readLocal("evidence_utilities.js"),U=new Function(util+";return makeEvidenceUtilities;")()(),G=new Function(util+";return defsGitBlob;")();
 const refs=JSON.parse(readLocal("INPUT_REFERENCES.json")),I=JSON.parse(readLocal("REVIEW_METADATA.json"));I.files={};I.bindingFiles={};
 for(const r of refs){const content=readReference(r),bytes=U.utf8encode(content);if(G(bytes,U)!==r.git_blob)throw Error("reference blob "+r.path);if(r.group==="core")I.files[r.path.slice(I.prefix.length+1)]={content,sha:r.git_blob};else if(r.group==="binding")I.bindingFiles[r.path.slice(I.prefix.length+1)]={content,sha:r.git_blob};else if(r.group==="final_receipt")I.finalReceipt=content;else if(r.group==="joint_qualification")I.jointQualificationText=content;else throw Error("reference group");}
 const F=I.files;
 const author=new Function(F["preparation/reproduce_three_five_thirteen_profiles.js"].content+";return reproduceThreeFiveThirteen;")()(p=>F[p].content);
 if(JSON.stringify(author)!==JSON.stringify(JSON.parse(readLocal("AUTHOR_REPRODUCTION.json"))))throw Error("author reproduction");
 I.authorReproduction=author;
 const P=new Function(readLocal("python_regions.js")+";return pythonRegions;")();
 const S=new Function(F["preparation/source_helpers.js"].content+";return {same,forward,semanticChanges};")();
 const H=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const d=JSON.parse(I.bindingFiles["FINAL_BINDING_DELTA.json"].content),p=d.binding_producer;
 const out=new Function(p.source+";return "+p.function_name+";")()(p.complete_inputs.Core,p.complete_inputs.Auth,H,S);
 const bc=new Function(p.complete_checker_source+";return checkThreeBinding;")()(p.complete_inputs,out,H,S);
 I.bindingReproduction={checks:bc.checks_passed,failed:bc.checks_failed,exact:Object.entries(out.files).every(([n,s])=>s===I.bindingFiles[n].content)&&JSON.stringify(out.frames)===JSON.stringify(d.frames)};
 const core=new Function(readLocal("review_core.js")+";return reviewThreeCore;")()({...I,bindingFiles:{}},U,G,P);
 const binding=new Function(readLocal("review_binding.js")+";return reviewThreeBinding;")()(I,U,G,S);
 const final=new Function(readLocal("review_final.js")+";return reviewThreeFinal;")()(I,U,G);
 const checks=[...core.checks,...binding.checks,...final.checks],expected=JSON.parse(readLocal("COMBINED_REVIEW.json"));
 if(JSON.stringify(checks)!==JSON.stringify(expected.checks))throw Error("complete445 current checks differ");
 if(checks.length!==445||checks.some(x=>!x.pass))throw Error("current review failed");
 return{schema:"p196-three-five-thirteen-root-serialized-reproduction-v1",status:"EXACT_ALL_CURRENT_REVIEW_INPUTS_PASS",complete_reference_versions:refs.length,core_checks:core.checks_passed,binding_checks:binding.checks_passed,final_checks:final.checks_passed,checks_passed:checks.length,checks_failed:0,author_checks:author.actual_static_checks_passed,author_binding_checks:bc.checks_passed,exact_all_check_records:true,native_runs:0,original_endpoints:0,proof_replays:0,scalar_executions:0};
}

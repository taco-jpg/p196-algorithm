function build237repair01(B,H,currentSourceAuthority,authorHandoff){
 const oldR=B["HOSTED_RUNNER.py"].text,oldW=B["HOSTED_WORKFLOW.yml.txt"].text;
 const currentSource=B["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"].pin;
 const oldTarget=JSON.parse(oldR.match(/^TARGETS = (.*)$/m)[1])[0];
 const target=JSON.parse(JSON.stringify(oldTarget));
 target.source_origin_handoff=authorHandoff?authorHandoff.descriptor:null;
 target.source_origin_status="Four proof-normalization spans from actual failed237transport01; current repaired source remains uncompiled and unadmitted.";
 target.prior_source_review_blob=oldTarget.source_review_blob;
 target.prior_source_review_publication=oldTarget.source_review_publication;
 target.source_review_blob=currentSourceAuthority?currentSourceAuthority.main.git_blob_sha1:null;
 target.source_review_publication=currentSourceAuthority?currentSourceAuthority.publication:null;
 target.source_review_path=currentSourceAuthority?currentSourceAuthority.path:null;
 target.source_review_local_path=currentSourceAuthority?currentSourceAuthority.local_path:null;
 target.source_review_origin=currentSourceAuthority?{kind:"immutable_git_blob",repository:"taco-jpg/p196-algorithm",blob_sha:currentSourceAuthority.main.git_blob_sha1}:null;
 target.source_review_scope=currentSourceAuthority?"Current genuine Root repair review is bound; retain original108/22 without rerun. Full17 statement and literal audit, all actual suppliers and original2+2 query order remain unchanged.":"CURRENT_ROOT_REPAIR_SOURCE_REVIEW_PENDING; historical108/22 is retained without rerun and does not approve this repair.";
 target.source_pin=[currentSource.bytes,currentSource.sha256];
 target.source_git_sha1=currentSource.git_blob_sha1;
 function py(x){if(x===null)return "None";if(typeof x==="boolean")return x?"True":"False";if(Array.isArray(x))return "["+x.map(py).join(",")+"]";if(typeof x==="object")return "{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+":"+py(v)).join(",")+"}";return JSON.stringify(x);}
 const root="research/checkpoints/thirteen-complete-successor-core-hosted237-repair01";
 const workflow=".github/workflows/p196-thirteen-complete-successor-core-repair01.yml";
 const rg=[],wg=[];let r=oldR,w=oldW;
 function rep(text,before,after,n,name,groups){if(text.split(before).length-1!==n)throw Error("Exact occurrence "+name);groups.push({name,before,after,occurrences:n});return text.split(before).join(after);}
 r=rep(r,'"""Sole generic237 complete-Q13 successor with39 required accepted providers; no provider replay, repository build, ref write, or credential use."""','"""Sole237repair01 complete-Q13 successor with39 accepted providers; no provider replay, repository build, ref write, or credential use."""',1,"repair_scope_docstring",rg);
 r=rep(r,'PACKET = "research/checkpoints/thirteen-complete-successor-core-hosted237"','PACKET = "'+root+'"',1,"dedicated_packet",rg);
 r=rep(r,oldR.match(/^TARGETS = .*$/m)[0],"TARGETS = "+py([target]),1,"exact_repaired_source_and_current_authority",rg);
 r=rep(r,'"p196-thirteen-complete-successor-native237-result-v1"','"p196-thirteen-complete-successor-native237-repair01-result-v1"',1,"result_schema",rg);
 r=rep(r,'"PASS_THIRTEEN_COMPLETE_SUCCESSOR_CORE"','"PASS_THIRTEEN_COMPLETE_SUCCESSOR_REPAIR01_CORE"',1,"repair_terminal_label",rg);
 r=rep(r,'"ROOT_APPROVED_THIRTEEN_COMPLETE_SUCCESSOR_CORE_ACCEPTED_OBJECTS_ONLY"','"ROOT_APPROVED_THIRTEEN_COMPLETE_SUCCESSOR_REPAIR01_CORE_ACCEPTED_OBJECTS_ONLY"',1,"fresh_activation_status",rg);
 const rp=H.fingerprint(r);
 w=rep(w,"name: P196 sole thirteen complete successor with39 admitted providers","name: P196 sole thirteen complete successor repair01 with39 admitted providers",1,"repair_display_name",wg);
 w=rep(w,"research/checkpoints/thirteen-complete-successor-core-hosted237",root,2,"repair_packet_paths",wg);
 w=rep(w,"p196-thirteen-complete-successor-core-single-root-custody","p196-thirteen-complete-successor-core-repair01-single-root-custody",1,"repair_concurrency",wg);
 w=rep(w,"Verify the exact activated runner and the sole thirteen complete successor core","Verify the exact activated runner and the repaired thirteen complete successor core",1,"repair_step_label",wg);
 w=rep(w,"p196-thirteen-complete-successor-core-hosted","p196-thirteen-complete-successor-core-repair01-hosted",2,"fresh_runtime_and_artifact_path",wg);
 w=rep(w,H.fingerprint(oldR).sha256,rp.sha256,2,"current_runner_pins",wg);
 w=rep(w,".github/workflows/p196-thirteen-complete-successor-core.yml",workflow,1,"exact_current_workflow_fetch",wg);
 w=rep(w,"p196-thirteen-complete-successor-core-native-","p196-thirteen-complete-successor-core-repair01-native-",1,"repair_artifact_label",wg);
 function invert(text,groups){for(const g of [...groups].reverse()){if(text.split(g.after).length-1!==g.occurrences)throw Error("inverse "+g.name);text=text.split(g.after).join(g.before);}return text;}
 if(invert(r,rg)!==oldR||invert(w,wg)!==oldW)throw Error("Whole executable inverse mismatch");
 return {root,workflow,target,runner:r,workflow_text:w,runner_pin:rp,workflow_pin:H.fingerprint(w),runner_groups:rg,workflow_groups:wg,whole_inverse:true,source_review_pending:currentSourceAuthority===null};
}

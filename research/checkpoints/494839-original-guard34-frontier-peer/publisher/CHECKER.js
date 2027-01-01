export const checkGuard34ActivationPublisher = function(x,hash,canonical){
 const rows=[],eq=(a,b)=>canonical(a)===canonical(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const add=(name,pass)=>rows.push({name,pass:!!pass});
 const i=x.inverse,s=x.source;
 add("parent.whole_text",x.parent===i.whole_before);add("parent.whole_identity",pinEq(hash(x.parent),i.before));
 add("current.whole_text",s===i.whole_after);add("current.whole_identity",pinEq(hash(s),i.after)&&pinEq(hash(s),x.sourcePin));
 let forward=i.whole_before;for(const [a,b] of i.edits)forward=forward.split(a).join(b);
 let reverse=i.whole_after;for(const [a,b] of [...i.edits].reverse())reverse=reverse.split(b).join(a);
 add("inverse.forward_exact",forward===s);add("inverse.reverse_exact",reverse===x.parent&&pinEq(hash(reverse),i.inverse_restored));
 add("delta.exact_six_pairs",eq(i.edits,[["activateGuard33","activateGuard34"],["g33_","g34_"],["guard33","guard34"],["Guard33","Guard34"],["cp615","cp617"],["checkpoint615","checkpoint617"]]));
 for(const [a,b] of i.edits)add("delta.occurs."+a,x.parent.includes(a)&&s.includes(b));
 const parts=[
 ["holds",'load("g34_freeze_held")||load("g34_control_peer_required")'],
 ["peer",'!load("g34_final_control_peer_pin")'],
 ["stage",'load("cp617_stage_verification")?.status!=="ALL_PATHS_MATCH"'],
 ["single_success",'load("g34_activation_successful")'],
 ["unknown_confirmation",'head===load("g34_activation_candidate_commit")'],
 ["complete_parent",'const head=JSON.parse(rr.structuredContent.content).object.sha;'],
 ["five_control_paths",'[["controller",root+"/CONTROLLER.py",load("g34_frozen_controller_pin")],["authority",root+"/AUTHORITY.json",load("g34_frozen_authority_pin")],["manifest",root+"/MANIFEST.json",load("g34_manifest_pin")],["selection",root+"/SELECTION.json",load("g34_selection_pin")],["workflow",".github/workflows/research-494839-original-guard34-once.yml",load("g34_frozen_workflow_pin")]]'],
 ["parent_hashes",'const got=H.textPin(r.structuredContent.content);if(!H.equal(got,pin))throw Error("actual parent control mismatch "+name)'],
 ["activation_absent",'dir.some(f=>f.name==="ACTIVATE.json")'],
 ["actual_stage_parent",'stage_commit:head,automatic_retry_allowed:false'],
 ["sole_file_tree",'const e=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'],
 ["commit_parent",'parent_sha:head,tree_sha:tr.structuredContent.sha'],
 ["nonforced_expected_head",'expected_sha:head,sha:cm.structuredContent.sha,force:false'],
 ["attempt_record",'unpublished_commit:load("g34_activation_candidate_commit"),observed_head:head'],
 ["only_success_mark",'if(up.structuredContent?.success){store("g34_activation_successful",true)']
 ];
 for(const [name,fragment] of parts)add("preserved_policy."+name,s.includes(fragment));
 add("inert_definition_only",s.trimStart().startsWith("async function activateGuard34(){")&&s.trimEnd().endsWith("}")&&s.match(/activateGuard34\(/g)?.length===1);
 add("old_active_generation_absent",!s.includes("g33_")&&!s.includes("guard33")&&!s.includes("cp615"));
 return{schema:"P196_GUARD34_ACTIVATION_PUBLISHER_NARROW_PEER_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,execution:{publisher:0,native:0,original_endpoint:0,refs:0,source:0,static_text_only:true}};
};

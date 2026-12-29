function recoverNative674Finalization(t, attachments, authorEvidence, peerEvidence, H, J) {
 const require=(x,m)=>{if(!x)throw Error(m);},eq=(a,b)=>J(a)===J(b);
 const known={...t.complete_changed_texts}, ids={...t.all_current_control_identities}, changes={};
 require(Object.keys(ids).length===485 && Object.keys(known).length===67,"Exact qualified template");
 const tp=JSON.parse(known["target_plan.json"]);
 require(tp.base_authority.commit==="06e9a03147735e8dfd2e812a95a642755785b9fc" &&
  tp.base_authority.tree==="eed3ba77ead432bc1f99e7b4cce23b90129bf15c" &&
  tp.accepted_catalog_unchanged===737 && tp.targets.length===3 &&
  tp.authority.accepted_pairs===389 && tp.providers.length===1 && tp.providers[0].id==="original673" &&
  tp.targets.reduce((n,x)=>n+x.source_bytes,0)===54374 &&
  tp.targets.reduce((n,x)=>n+x.theorem_body_count,0)===26 &&
  tp.targets.reduce((n,x)=>n+x.expected_audits.length,0)===15,"Fixed scope");
 require(Object.keys(attachments).length===6,"Six current documentary attachments");
 for(const[p,s]of Object.entries(attachments)){
  require(p.startsWith("adopted_peers/")&&p.endsWith(".json")&&!p.includes("\\")&&
   !p.split("/").some(x=>x==="."||x===".."||x==="")&&!(p in ids)&&typeof s==="string","Attachment path");
  known[p]=s;changes[p]=s;ids[p]=H.id(s);
 }
 for(const e of [authorEvidence,peerEvidence])for(const k of ["report","binding","index"]){
  const r=e[k];require(r&&typeof known[r.path]==="string"&&eq(H.id(known[r.path]),
   {bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}),"Complete evidence");
 }
 const plan=JSON.parse(known["target_plan.json"]);
 plan.status="FINAL_ROOT_BOUND_FIXED3_INPUTS_ACTUAL_CANDIDATE_GATE_PENDING";
 plan.current_control_logic_review.author_evidence=authorEvidence;
 plan.current_control_logic_review.peer_evidence=peerEvidence;
 plan.current_control_logic_review.status="CURRENT_AUTHOR_AND_COMPLETE_INDEPENDENT_CONTROL_PEER_SEALED_ACTUAL_CANDIDATE_GATE_PENDING";
 plan.current_control_logic_review.final_digest_substitution_complete=true;
 plan.current_control_logic_review.actual_candidate_review_pending=true;
 changes["target_plan.json"]=J(plan);ids["target_plan.json"]=H.id(changes["target_plan.json"]);
 for(const p of ["run_new_targets.py","restore_runtime36.py"]){
  const a='PLAN_SHA = "__P196_NATIVE674_PLAN_SHA256__"',b='PLAN_SHA = "'+ids["target_plan.json"].sha256+'"';
  require(known[p].split(a).length===2,"One plan slot");
  changes[p]=known[p].replace(a,b);require(changes[p].replace(b,a)===known[p],"Exact plan-slot inverse");
  ids[p]=H.id(changes[p]);
 }
 const manifest=JSON.parse(known["controls_manifest.json"]);
 manifest.status="FINAL_ROOT_BOUND_INPUTS_ACTUAL_CANDIDATE_GATE_PENDING";
 manifest.final_binding_required={owner:"Root",two_PLAN_SHA_slots_completed:true,
  workflow_manifest_digest_substituted_after_manifest_serialization:true,
  current_author_and_independent_peer_documents_attached:true,
  actual_candidate_preservation_and_unique_activation_gate_pending:true};
 manifest.files=Object.entries(ids).filter(([p])=>p!=="controls_manifest.json")
  .sort(([a],[b])=>a.localeCompare(b)).map(([path,id])=>({path,...id}));
 changes["controls_manifest.json"]=J(manifest);ids["controls_manifest.json"]=H.id(changes["controls_manifest.json"]);
 const wa="--manifest-sha __P196_NATIVE674_MANIFEST_SHA256__",wb="--manifest-sha "+ids["controls_manifest.json"].sha256;
 require(t.complete_workflow.split(wa).length===2,"One workflow slot");
 const workflow=t.complete_workflow.replace(wa,wb);
 require(workflow.replace(wb,wa)===t.complete_workflow,"Exact workflow inverse");
 const restored=JSON.parse(changes["target_plan.json"]);restored.status=tp.status;restored.current_control_logic_review=tp.current_control_logic_review;
 require(J(restored)===known["target_plan.json"],"Only documentary plan delta");
 require(eq(plan.resources,tp.resources)&&eq(plan.targets,tp.targets)&&eq(plan.providers,tp.providers),"Scope provider resource preservation");
 for(const[p,id]of Object.entries(t.all_current_control_identities))if(!(p in changes))require(eq(id,ids[p]),"Unchanged literal identity");
 require(Object.keys(ids).length===491&&manifest.files.length===490&&Object.keys(changes).length===10,"Exact final cardinalities");
 return {complete_changes_from_template:changes,all_final_control_identities:ids,complete_workflow:workflow,
  plan:ids["target_plan.json"],manifest:ids["controls_manifest.json"],workflow:H.id(workflow),
  complete_inverse_verified:true,controls:491,manifest_rows:490,changed_outputs:10,
  original_finalizer_reinvocations:0,recovery_reconstructions:1,candidate_actions:0,native_actions:0};
}
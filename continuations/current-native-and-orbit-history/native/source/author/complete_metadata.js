"use strict";
/* Pure deterministic current producer metadata completion. No I/O or execution. */
return function completeCurrentProducer(H,oldRaw,np,context){
 const SOURCE={bytes:1829678,git_blob:"937856e7a0c7e9d18cf0d76bd3d5bdf5d844900d",sha256:"4a1da58cd58d9d5d7fd0ca653ed6807f412b3d77baf04556bec822897c3c1405"};
 const PREPARER={bytes:29587,git_blob:"5062ff9314933af0b1a79ce1dc0355fc879feab3",sha256:"a013f0ea93bd9baf86b021d90c5c8e7400ab8cde979fccf220c4bc7de161dade"};
 const SELECT={bytes:3297,git_blob:"1c9d7ed56ebbcc29c08e4e0f3f60ef36f6670809",sha256:"d9f35edb44d53d1741ac607b8158a98a6ab87aa96272c5af24ce9a826540526c"};
 const BINDING={bytes:13501130,git_blob:"741fefc214d940e85ecf3bd9eea53390009b47c9",sha256:"5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"};
 const PARTS={bytes:3543,git_blob:"2aa449cccb533de9864b645fda3fc53a55a875bf",sha256:"2907550c4bffe597ae7148ffb8c5d96592431c2c428c16c1fe135158bf40045d"};
 const CHECKS=[];function need(ok,name){CHECKS.push({name,passed:!!ok});if(!ok)throw Error(name);}
 function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>canonical(k)+":"+canonical(v[k])).join(",")+"}";}
 const clone=v=>JSON.parse(JSON.stringify(v)),eq=(a,b)=>canonical(a)===canonical(b),pin=p=>({bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256});
 const pretty=v=>JSON.stringify(JSON.parse(canonical(v)),null,2)+"\n";
 const record=(role,body)=>({role,identity:H.pin(body),body});
 function parsed(r){const body=r.complete_utf8??r.body;need(typeof body==="string"&&eq(H.pin(body),pin(r.identity)),"Complete identity "+(r.role??"input"));return JSON.parse(body);}
 need(eq(H.pin(oldRaw),SOURCE),"Exact predecessor937856");
 need(eq(context.native_preparation_helper,PREPARER)&&eq(context.DATA_selection,SELECT),"Exact unchanged helper and genuine selected DATA");
 need(np.status==="GENERATED_SOURCE_COMPONENT_REQUIRES_COMPLETE_METADATA_PROPAGATION_AND_INDEPENDENT_ROOT_REVIEW","Prepared SOURCE-only status");
 need(eq(np.predecessor,SOURCE)&&eq(np.donor_binding,BINDING)&&eq(np.input_selection,SELECT)&&eq(np.data_evidence,context.DATA_reviews),"Exact prepared selection joins");
 for(const k of ["actual_source_review","actual_Python","actual_cache_availability","actual_restored_marker","actual_restored_census","actual_authority","actual_controller","actual_run","actual_native"])need(np[k]===null,"Prepared actual null "+k);
 const old=JSON.parse(oldRaw),oldRows=Object.fromEntries(old.records.map(r=>[r.role,r]));
 for(const r of old.records)need(typeof r.body==="string"&&eq(H.pin(r.body),pin(r.identity)),"Complete predecessor record "+r.role);
 const donor=parsed(np.donor),draftManifest=parsed(np.manifest);
 need(donor.run_id==="52441574576"&&donor.controller_commit==="bae9e5842ea58076f1ebaaca102e8846daa67429"&&donor.original_data_commit==="c25609d39aa4bbeb5cdfdb26e99921c751760eb0","Fixed current failed donor");
 need(eq(donor.marker,{bytes:8014721,sha256:"a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"})&&donor.native_acceptance===false&&donor.cache_availability===null&&donor.completed_build_count===null,"Observed marker with no cache or native acceptance");
 const controls=np.controls.map(r=>{const body=r.complete_utf8;need(typeof body==="string"&&eq(H.pin(body),pin(r.identity)),"Prepared control "+r.role);return record(r.role,body);});
 need(controls.length===12&&new Set(controls.map(r=>r.role)).size===12,"Twelve exact controls");
 for(const r of controls){const n=r.role.slice("controls/".length),entry=draftManifest.files.find(x=>x.path===n);need(entry&&eq(pin(entry),pin(r.identity)),"Manifest control tuple "+n);}
 need(np.fixture_methods===40&&np.unchanged_fixture_methods===37&&np.changed_controls.length===5&&np.unchanged_controls.length===7,"Finite five/three scope");
 const oldRole=parsed(oldRows["role-interface.json"]),roles=clone(oldRole);
 roles.predecessor=pin(oldRows["role-interface.json"].identity);
 roles.existing_donor_input_roles=Object.fromEntries(Object.entries(donor.files).map(([n,x])=>[n,pin(x.identity)]));
 roles.status="SOURCE_ONLY_CURRENT_FAILED_DONOR_BOUND_UNEXECUTED";
 const rolesRec=record("role-interface.json",pretty(roles));
 for(const k of Object.keys(oldRole).filter(k=>!["predecessor","existing_donor_input_roles","status"].includes(k)))need(eq(roles[k],oldRole[k]),"Literal role-interface field "+k);
 const manifest=clone(draftManifest);manifest.original_role_interface=pin(rolesRec.identity);
 const manifestRec=record("source-manifest.json",canonical(manifest)+"\n");
 need(eq(Object.keys(manifest).filter(k=>!eq(manifest[k],draftManifest[k])),["original_role_interface"]),"Only prepared manifest role-interface pin completed");
 const template=parsed(oldRows["binding-template.json"]),oldTemplate=clone(template);
 template.compiler_policy_execution.donor=clone(donor);
 template.control_files=Object.fromEntries(manifest.files.map(r=>[r.path,{bytes:r.bytes,sha256:r.sha256}]));
 template.purpose="Inert chained-progress template. Derive the whole binding from authenticated741f by changing only control_files and compiler_policy_execution; complete source/runtime/native-command/cache-epoch values remain literal.";
 const templateRec=record("binding-template.json",pretty(template));
 for(const k of Object.keys(oldTemplate).filter(k=>!["compiler_policy_execution","control_files","purpose"].includes(k)))need(eq(template[k],oldTemplate[k]),"Literal binding-template field "+k);
 const expectedExecution=clone(oldTemplate.compiler_policy_execution);expectedExecution.donor=clone(donor);
 need(eq(template.compiler_policy_execution,expectedExecution)&&template.source===null&&template.compiler_policy_execution.source_state_sha256===null,"Only donor changed in inert execution template");
 const authority=parsed(oldRows["authority-template.json"]),oldAuthority=clone(authority);authority.progress_donor=clone(donor);
 const authorityRec=record("authority-template.json",pretty(authority));
 for(const k of Object.keys(oldAuthority).filter(k=>k!=="progress_donor"))need(eq(authority[k],oldAuthority[k]),"Literal inert authority field "+k);
 const contract=parsed(oldRows["contract.json"]),oldContract=clone(contract);
 contract.predecessor=pin(oldRows["contract.json"].identity);contract.source_manifest=pin(manifestRec.identity);contract.controls.source=pin(manifestRec.identity);
 contract.original_role_interface=pin(rolesRec.identity);contract.progress_donor=clone(donor);contract.authority.assembly_fence=29;contract.authority.transport_fence=31;
 contract.historical_local_author_fixtures=clone(contract.local_author_fixtures);
 contract.local_author_fixtures={receipt:null,tests:40,actual:null,github_native_or_authority_credit:false,scope:"Current changed 40-method suite is unexecuted. Exact predecessor local40 and failed38/40 remain historical only."};
 contract.final_binding_order=contract.final_binding_order.map(t=>t.replace("complete oldd38e binding","complete accepted741f binding").replace("current26/28","current29/31").replace("sole terminalebdd parent","sole terminalbae9 parent"));
 contract.status="SOURCE_ONLY_CURRENT_FAILED_PROGRESS_DONOR_BOUND_UNEXECUTED";
 for(const k of ["budgets","canonical_verifier","canonical_verifier_delta","current_census_context","historical_census_context","historical_native","literal_audits","mode","policy","requirements","runtime_fit"])need(eq(contract[k],oldContract[k]),"Protected contract field "+k);
 need(Object.values(contract.actual).every(x=>x===null)&&contract.source_binding===null&&contract.actual_restored_census===null&&contract.controls.actual_tests===null&&contract.controls.actual_syntax===null,"Current contract execution remains unbound");
 const contractRec=record("contract.json",pretty(contract));
 const recipe=parsed(oldRows["recipe.json"]),oldRecipe=clone(recipe);
 recipe.predecessor=pin(oldRows["recipe.json"].identity);recipe.source_manifest=pin(manifestRec.identity);recipe.runtime_contract=pin(contractRec.identity);recipe.role_interface=pin(rolesRec.identity);recipe.binding_template=pin(templateRec.identity);recipe.authorization_template=pin(authorityRec.identity);
 recipe.historical_author_task=recipe.author_task;recipe.author_task="/root/portable_final_gate_context";
 recipe.input_materialization.control_files=clone(manifest.files);recipe.input_materialization.input_data_files=clone(manifest.input_data_files);recipe.input_materialization.required_source_parent=donor.controller_commit;
 recipe.workflow_rendering.template=pin(controls.find(r=>r.role==="controls/workflow.yml.in").identity);
 recipe.binding_derivation.argv=recipe.binding_derivation.argv.map(x=>x===oldRecipe.source_manifest.sha256?manifestRec.identity.sha256:x==="<whole-authenticated-d38e>"?"<whole-authenticated-741f>":x);
 recipe.binding_derivation.old_whole=clone(BINDING);recipe.binding_derivation.bounded_old_parts=clone(PARTS);
 recipe.binding_derivation.expected_output=clone(np.exact_binding_derivation.new_binding_identity);recipe.binding_derivation.actual_output=null;
 recipe.final_source_steps=contract.final_binding_order.map((action,i)=>({step:i+1,action,actual:null,...(i===1?{old_binding:clone(BINDING)}:{})}));
 recipe.historical_qualifications=clone(recipe.qualifications);
 recipe.qualifications=[
  "Current five changed controls and three changed fixture methods are SOURCE-only. All40 Python methods remain required; predecessor local40 and actual earlier runs confer no current pass.",
  "The complete failed donor52441574576/a1 is selected through independently reviewed ordinary Git DATAc256 and genuine Root adoption. Canonical phase timed out at18480s; report incomplete/rules-only; five audits skipped.",
  "The exact saved marker is8,014,721 bytes with SHA256 a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b. Its complete bytes and full cache census must be authenticated on restore. Current availability, completed-build count and eventual runtime fit remain unknown.",
  "Historical23/25 branch label remains the exact cache scope. The new expected ownership is29/31; genuine grants, controls, new controller and run are not issued by this SOURCE.",
  "All7492 fresh official replays, accepted_unchanged0,8181/8185 source joins, standard axioms and five fresh audits remain mandatory. No inherited replay or native acceptance.",
  "Five270s audit-command ceilings share the unchanged300s outer step. This records the inherited envelope; no worst-case runtime-fit claim or silent budget change is made.",
  "Consumer/exporter and Final11 current chained-progress admission require their own complete reviewed SOURCE and changed-source fixtures. Producer SOURCE does not transfer old acceptance."
 ];
 recipe.preparation_boundary="Producer-first exact current failed progress donor on frozen00e9/cf938. Complete current metadata is selected; source reviews, derived whole binding, restored-cache eligibility, genuine grants, controller, current40 tests and native outcome remain separately unbound.";
 recipe.status="SOURCE_ONLY_CURRENT_FAILED_PROGRESS_DONOR_BOUND_EXECUTION_UNBOUND";
 for(const k of ["actual","current_observed_census","full22_literal_audit","historical_routes","new_capture_bound","retained_R3_equivalence","runtime_order","step_budget_transition","tracked_file_capacity_successor","unchanged_bounds"])need(eq(recipe[k],oldRecipe[k]),"Protected recipe field "+k);
 need(recipe.input_materialization.controller_static_leaf_count===33&&recipe.input_materialization.expected_total_controller_leaf_count===36&&recipe.input_materialization.input_data_files.length===21&&recipe.input_materialization.control_files.length===12,"Exact controller materialization domain");
 const recipeRec=record("recipe.json",pretty(recipe));
 const current=[...controls,record("donor.json",np.donor.complete_utf8),manifestRec,rolesRec,templateRec,authorityRec,contractRec,recipeRec];
 const metadataPairs=[];
 function makePair(path,before,after,notes){
  need(before!==after,"Changed whole body "+path);
  let l=0;while(l<before.length&&l<after.length&&before[l]===after[l])l++;if(l&&/[\uDC00-\uDFFF]/.test(before[l]||""))l--;
  let e=0;while(e<before.length-l&&e<after.length-l&&before[before.length-1-e]===after[after.length-1-e])e++;if(e&&/[\uDC00-\uDFFF]/.test(before[before.length-e]||""))e--;
  const head=before.slice(0,l),remove=before.slice(l,before.length-e),insert=after.slice(l,after.length-e),tail=before.slice(before.length-e),offset=H.utf8(head).length;
  need(head+insert+tail===after&&after.slice(0,l)+remove+after.slice(after.length-e)===before,"Whole forward/inverse "+path);
  return {path,before:record("before/"+path,before),after:record("after/"+path,after),coordinate:"UTF8 bytes",forward:[{offset,remove,insert}],inverse:[{offset,remove:insert,insert:remove}],notes};
 }
 for(const r of current.filter(r=>!r.role.startsWith("controls/")))metadataPairs.push(makePair(r.role,oldRows[r.role].body,r.body,["Exact current metadata and complete historical preimage."]));
 const manifestCompletion=makePair("prepared-manifest-to-completed-manifest",np.manifest.complete_utf8,manifestRec.body,["Only /original_role_interface changes; every other parsed manifest value remains exact."]);
 const nativeCorrespondence=parsed(np.correspondence);
 need(nativeCorrespondence.pairs.length===5&&metadataPairs.length===7&&current.length===19,"Five executable plus seven metadata pairs and19current records");
 const correspondence={schema:"p196.current-chained-progress-producer.whole-correspondence.v1",predecessor:SOURCE,native_pair_count:nativeCorrespondence.pairs.length,metadata_pair_count:metadataPairs.length,pairs:[...nativeCorrespondence.pairs,...metadataPairs],manifest_completion:manifestCompletion,manifest_semantic_changed_fields:["/original_role_interface"]};
 const sourceSelection={manifest:pin(manifestRec.identity),contract:pin(contractRec.identity),roles:pin(rolesRec.identity),binding_template:pin(templateRec.identity),authority_template:pin(authorityRec.identity),recipe:pin(recipeRec.identity),donor:pin(np.donor.identity),controls:clone(manifest.files),donor_inputs:manifest.input_data_files.filter(x=>x.path.startsWith("inputs/compilation-progress/")),actuals:{authority:null,binding:null,consumer:null,controller:null,native:null,restored_census:null,run:null}};
 return {schema:"p196.current-chained-progress-producer.metadata-completion.v1",status:"SOURCE_UNREVIEWED_UNEXECUTED",records:current,selection:sourceSelection,whole_correspondence:record("correspondence.json",pretty(correspondence)),prepared_manifest:np.manifest,manifest_completion_pair:manifestCompletion,input_selection:clone(SELECT),input_context:clone(context),exact_binding_derivation:clone(np.exact_binding_derivation),checks:CHECKS,check_count:CHECKS.length,actual_Python:null,actual_source_review:null,actual_cache_availability:null,actual_authority:null,actual_controller:null,actual_run:null,actual_native:null};
};
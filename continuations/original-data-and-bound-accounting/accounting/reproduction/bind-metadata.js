return function bindMetadata(H,E,I,B,refs){
 const J=JSON.stringify,clone=x=>JSON.parse(J(x)),eq=(a,b)=>J(a)===J(b),ck=E.ck;
 const M=JSON.parse(I.manifest),R=JSON.parse(I.recipe);
 ck("exact predecessor manifest",H.pin(I.manifest).git_blob==="32253c3eee936dde7471328719de578bb6445df2");
 ck("exact predecessor recipe",H.pin(I.recipe).git_blob==="73bc03ce3ffcc13b07e709279fe85f688b986708");
 const status="INERT_MAIN34_PHYSICAL_ADOPTION_BOUND_ACCOUNTING_RUNTIME_PENDING";
 function pretty(raw,role,changes,added){
  const before=raw,forward=[],obj=JSON.parse(raw),fmt=x=>J(x,null,2).replace(/\n/g,"\n  ");
  ck(role+"/exact pretty before",J(obj,null,2)+"\n"===raw);
  for(const[key,value]of Object.entries(changes)){
   ck(role+"/existing field/"+key,Object.hasOwn(obj,key));
   const old=J(key)+": "+fmt(obj[key]),next=J(key)+": "+fmt(value),at=raw.indexOf(old);
   ck(role+"/unique field/"+key,old!==next&&at>=0&&raw.indexOf(old,at+old.length)<0);
   forward.push({path:"/"+key,offset_utf8:H.utf8(raw.slice(0,at)).length,before:old,after:next});raw=raw.slice(0,at)+next+raw.slice(at+old.length);
  }
  for(const[key,value]of Object.entries(added||{})){
   ck(role+"/new field/"+key,!Object.hasOwn(obj,key)&&raw.endsWith("\n}\n"));
   const at=raw.length-3,next=",\n  "+J(key)+": "+fmt(value);
   forward.push({path:"/"+key,offset_utf8:H.utf8(raw.slice(0,at)).length,before:"",after:next});raw=raw.slice(0,at)+next+raw.slice(at);
  }
  return E.verifyPair({role,unit:"UTF8 bytes; exact current metadata field replacements and append",before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(raw),complete_utf8:raw},forward,inverse:[...forward].reverse().map(h=>({...h,before:h.after,after:h.before}))});
 }
 const binding={
  schema:"p196.accounting.C51.physical-adoption-metadata-binding.v1",
  predecessor_SOURCE:refs.predecessor_SOURCE,predecessor_INDEX:refs.predecessor_INDEX,
  predecessor_Root_SOURCE:refs.RootApproval,guidance:refs.guidance,
  physical_evidence:B.evidence,candidate:B.candidate,ordered_parents:B.ordered_parents,
  binder:refs.binder,binder_inputs:refs.binder_inputs,binder_result:refs.binder_result,
  core_correspondence:refs.core_correspondence,checker:refs.checker,checker_result:refs.checker_result,
  source_conditions:{builder:757,checker:2801,separate_pair_checks:60,qualified_JS_models:5},
  measurement:B.measurement,
  preservation:"All611 rows, all47 prior parts, all174 C50 aliases and the original Main34 overlay alias remain literal. Only the current C51 component and plan aliases are replaced.",
  history:"Original960a/source selectors, null evidence observations and all unbound chronological stages remain immutable predecessor evidence. The old reproduction programs retain their original scopes.",
  current_scope:"Three genuine physical ACTUAL/adoption identities and truthful inert status; dependent component/plan/DATA/fit metadata only.",
  actual_worker_execution:false,physical_mutation:false,authority:null,
  native31:null,docs32:null,final_candidate:null,final_INPUT:null,actual_map:null,complete_checkpoint_history_fit:null,complete_output_fit:null,complete_custody_fit:null,actual_runtime:null
 };
 const replacement={"current/component-C51.json":B.component.after.identity,"current/plan.json":B.plan.after.identity,"current/DATA.json":B.data.after.identity,"fit.json":B.fit.after.identity};
 const manifest=pretty(I.manifest,"C51-physical-adoption-manifest",{
  status,
  physical_source:{...M.physical_source,independent_actual_review:B.evidence.physical_independent_ACTUAL,Root_actual_adoption:B.evidence.physical_Root_adoption,Root_actual_evidence:B.evidence.physical_ACTUAL},
  current:{...M.current,component:B.component.after.identity,plan:B.plan.after.identity,DATA:B.data.after.identity,fit:B.fit.after.identity},
  selected_input_measurement:{...M.selected_input_measurement,total_bytes:B.measurement.declared_input_bytes,maximum_bytes:B.measurement.maximum_input_bytes,headroom:B.measurement.aggregate_headroom,maximum_headroom:B.measurement.per_input_headroom},
  payload_records_excluding_manifest_and_recipe:M.payload_records_excluding_manifest_and_recipe.map(r=>replacement[r.path]?{...r,identity:replacement[r.path]}:r)
 },{physical_adoption_binding:binding});
 const recipe=pretty(I.recipe,"C51-physical-adoption-recipe",{
  status,manifest:manifest.after.identity,
  complete_required_data:{...R.complete_required_data,current_component:B.component.after.identity,current_plan:B.plan.after.identity,current_DATA:B.data.after.identity},
  next_actual_binding:{...R.next_actual_binding,
   required_before_runtime:["Independent review and Root adoption of this exact finite physical-adoption metadata successor.","Fresh actual INPUT/SOURCE/authority/controller binding by Root. All currently null authority and runtime fields remain null in this packet."],
   selected_physical_evidence:B.evidence
  }
 },{physical_adoption_binding:{...binding,invocation:"new Function(binderText)()(H, new Function(editorText)()(H), exactInputs)",input_rule:"Use the twelve exact complete input bodies selected by binder_inputs. The only accepted evidence is the genuine fixed Main34 candidate, exact ordered parents, existing SOURCE and611-operation adoption; altered or partial inputs fail closed.",historical_reproduction:"The unchanged earlier reproduction field documents the preserved unbound and immutable-candidate stages. Do not relabel their author-time nulls or execute the old binder as an actual-adoption binder.",next:"Review this SOURCE and its complete pairs, then bind runtime controls separately. No worker/Python/native execution or map/history/retention fit is inferred."}});
 const MA=JSON.parse(manifest.after.complete_utf8),RA=JSON.parse(recipe.after.complete_utf8);
 for(const[k,v]of Object.entries(M))if(!["status","physical_source","current","selected_input_measurement","payload_records_excluding_manifest_and_recipe"].includes(k))ck("manifest retained field/"+k,eq(MA[k],v));
 for(const[k,v]of Object.entries(R))if(!["status","manifest","complete_required_data","next_actual_binding"].includes(k))ck("recipe retained field/"+k,eq(RA[k],v));
 ck("unchanged worker source and every future null",eq(MA.runtime_source_unchanged,M.runtime_source_unchanged)&&eq(MA.future,M.future)&&eq(MA.distinct_context_gates,M.distinct_context_gates));
 ck("unchanged runtime observations",eq(RA.next_actual_binding.mandatory_runtime_observations,R.next_actual_binding.mandatory_runtime_observations)&&eq(RA.next_actual_binding.fixed_runtime,R.next_actual_binding.fixed_runtime));
 ck("metadata source is inert",RA.physical_adoption_binding.actual_worker_execution===false&&RA.physical_adoption_binding.authority===null&&MA.physical_adoption_binding.actual_map===null);
 return{manifest,recipe,pairs:[manifest,recipe],checks:E.checks,binding};
};
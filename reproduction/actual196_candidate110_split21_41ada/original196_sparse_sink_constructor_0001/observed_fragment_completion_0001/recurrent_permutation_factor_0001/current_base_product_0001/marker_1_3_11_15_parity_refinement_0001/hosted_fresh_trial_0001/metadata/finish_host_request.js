function finishMarkerHostRequest(input,H) {
  "use strict";
  const {oldRequest,oldReaderRequest,oldReviewFields,shared,manifest,manifestRaw,planRaw,programDerivationRaw,controlDeltaRaw,recipeRaw,ancestryRaw,checkpoint,staticCount,delta,programDelta,materialization}=input;
  const raw=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
  const rename=s=>s.replaceAll("Symbol13Or14Parity","Marker1_3_11_15Parity").replaceAll("symbol13Or14Parity","marker1_3_11_15Parity").replaceAll("symbol13_or14_parity","marker_1_3_11_15_parity").replaceAll("symbol13-or14-parity","marker-1-3-11-15-parity").replaceAll("SYMBOL13_OR14","MARKER_1_3_11_15");
  function tr(v){if(typeof v==="string")return rename(v);if(Array.isArray(v))return v.map(tr);if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,tr(x)]));return v;}
  const plan=JSON.parse(planRaw),mp=H.describe(manifestRaw),pp=H.describe(planRaw);
  const common={hosted_plan_sha256:pp.sha256,hosted_plan_bytes:pp.bytes,hosted_plan_git_blob:pp.git_blob,
    source_manifest:mp,program_derivation:H.describe(programDerivationRaw),control_derivation:H.describe(controlDeltaRaw),
    expected_control_files_recipe:H.describe(recipeRaw),expected_intake_control_count:JSON.parse(recipeRaw).exact_result_count};
  const operationExtra={...common,program_checkpoint:checkpoint.commit,
    program_literal_edits:programDelta.literal_edits,program_substitutions:programDelta.literal_substitutions,
    control_documents:delta.documents,control_value_replacements:delta.operations,author_static_comparisons:staticCount,
    frozen_runtime_files:plan.frozen_files.length,custody_controls:plan.custody_control_paths.length,
    branch_forward_ancestry:H.describe(ancestryRaw),candidate_changed_paths:materialization.changed_paths};
  const request=tr(oldRequest);
  for(const [group,extra]of [["operations",operationExtra],["intake",common]]){
    for(const key of Object.keys(request[group].required_fields)){
      if(Object.hasOwn(shared,key))request[group].required_fields[key]=clone(shared[key]);
      else if(Object.hasOwn(extra,key))request[group].required_fields[key]=clone(extra[key]);
    }
  }
  request.source_manifest=mp;request.hosted_plan=pp;request.shared_runtime_fields=clone(shared);
  const reader=tr(oldReaderRequest);reader.required_fields=clone(request.intake.required_fields);reader.source_manifest=mp;reader.hosted_plan=pp;
  if(Object.keys(request.operations.required_fields).length!==155||Object.keys(request.intake.required_fields).length!==82)throw Error("Exact retained request shape");
  for(const group of["operations","intake"])for(const[k,v]of Object.entries(shared))if(Object.hasOwn(request[group].required_fields,k)&&JSON.stringify(request[group].required_fields[k])!==JSON.stringify(v))throw Error("Typed projection "+group+"/"+k);
  if(JSON.stringify(reader.required_fields)!==JSON.stringify(request.intake.required_fields))throw Error("Reader mirror");
  return {request,reader,requestRaw:raw(request),readerRaw:raw(reader),source_only:true,actual_calls:0};
}

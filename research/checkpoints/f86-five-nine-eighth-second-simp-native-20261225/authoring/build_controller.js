function buildController(input) {
  const before=input.controller;let text=before;const replacements=[];
  function rep(label,oldText,newText,expected=1) {const count=text.split(oldText).length-1;if(count!==expected)throw Error(label+" occurrence count "+count);replacements.push({label,before:oldText,after:newText,occurrences:count});text=text.split(oldText).join(newText);}
  rep("selected_source_sha256",input.oldSourceSha,input.sourceSha);
  rep("fresh_owned_route",'BRANCH = "'+input.oldBranch+'"','BRANCH = "'+input.branch+'"');
  rep("genuine_current_source_review_sha256",'SOURCE_REVIEW_SHA = "'+input.oldReviewSha+'"','SOURCE_REVIEW_SHA = "'+input.reviewSha+'"');
  rep("genuine_current_binding_sha256",'SOURCE_BINDINGS_SHA = "'+input.oldBindingsSha+'"','SOURCE_BINDINGS_SHA = "'+input.bindingsSha+'"');
  rep("historical_current_claim_fence",'claim.get("fence") == 1','claim.get("fence") == 2');
  rep("current_pins_fence",'pins.get("native_task_fence") == 1','pins.get("native_task_fence") == 2');
  rep("separate_current_source_prefix",'"second_source/','"current_source/',text.split('"second_source/').length-1);
  const start=text.indexOf('    checked = source_bindings["independent_data_verification"]\n'),end=text.indexOf('    need(current_union["accepted_inputs"] == 38',start);
  if(start<0||end<start)throw Error("source guard boundaries");
  rep("genuine_current_review_and_companion_schema",text.slice(start,end),input.reviewGuard);
  const a=text.indexOf('         and source_review["input_authority"]["additional_original_component"] ==\n'),z=text.indexOf('         and (packet / target["source_file"]).read_bytes()',a);
  if(a<0||z<a)throw Error("input guard boundaries");
  rep("unchanged_accepted_input_review_schema",text.slice(a,z),input.provenanceGuard);
  let inverse=text;
  for(const row of [...replacements].reverse()){const count=inverse.split(row.after).length-1;if(count!==row.occurrences)throw Error("inverse "+row.label+" "+count);inverse=inverse.split(row.after).join(row.before);}
  if(inverse!==before)throw Error("controller inverse");
  const nativeStart=before.indexOf("        def stage("),nativeEnd=before.indexOf("        need(len(record",nativeStart),suffix=before.slice(before.indexOf("def restore_and_bind38("));
  if(text.slice(text.indexOf("def restore_and_bind38("))!==suffix)throw Error("native/restoration suffix changed");
  return {body:text,replacements,native:before.slice(nativeStart,nativeEnd),suffix,main:before.slice(before.indexOf("def main():")),inverse_exact:true};
}

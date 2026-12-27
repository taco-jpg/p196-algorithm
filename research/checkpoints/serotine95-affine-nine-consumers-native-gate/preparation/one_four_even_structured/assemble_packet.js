function assembleOneFourPacket(I,R,programs,reproduction,H,U){
 if(R.checks_failed!==0||reproduction.status!=="EXACT_SAVED_INPUT_REPRODUCTION"||reproduction.checks_passed!==R.checks_passed||reproduction.checks_failed!==0||reproduction.generated_files!==Object.keys(R.files).length||reproduction.descriptor!==R.descriptor)throw Error("Complete successful saved reproduction required");
 const P="preparation/one_four_even_structured",json=x=>JSON.stringify(x,null,2)+"\n",out={...R.files};
 const input=JSON.stringify(I),parts=[];let offset=0,index=0;
 while(offset<input.length){
  let end=Math.min(input.length,offset+60000);
  const last=input.charCodeAt(end-1);if(end<input.length&&last>=0xd800&&last<=0xdbff)end--;
  const content=input.slice(offset,end),name="INPUTS.part-"+String(index).padStart(3,"0")+".json.txt";
  out[P+"/"+name]=content;parts.push({index,file:name,pin:H(content)});offset=end;index++;
 }
 if(parts.map(x=>out[P+"/"+x.file]).join("")!==input)throw Error("Complete input concatenation");
 const inputManifest={schema:"p196-one-four-even-inputs-manifest-v1",complete_input_pin:H(input),parts,parts_are_complete_utf8_text:true,concatenation:"Concatenate the exact part contents in ascending index, with no separators.",native_or_scalar_execution:false};
 out[P+"/INPUTS_MANIFEST.json"]=json(inputManifest);
 for(const[name,text]of Object.entries(programs))out[P+"/"+name]=text;
 const generatedPins={schema:"p196-one-four-even-generated-pins-v1",files:Object.entries(R.files).sort(([a],[b])=>a.localeCompare(b)).map(([path,text])=>({path,pin:H(text)})),removed_active_paths:R.removed};
 out[P+"/GENERATED_FILE_PINS.json"]=json(generatedPins);
 out[P+"/PREPARATION_PROGRAM_BINDINGS.json"]=json({schema:"p196-one-four-even-program-bindings-v1",programs:Object.entries(programs).map(([name,text])=>({path:P+"/"+name,...H(text)})),entrypoint:P+"/build_one_four_even.js",reproducer:P+"/reproduce.mjs",binder:P+"/bind_one_four_even_core.js",assembly:P+"/assemble_packet.js",pure_js_only:true,baseline_builder:{commit:"32772e912f4900c5b3c3b96860ffa14792f24269",path:I.gate+"/preparation/thirteen_pending/build_thirteen_pending.js",bytes:44265,git_blob:"83ee27ac317a368f1cfe07078da9e5f07580d233",sha256:"c68f937058fef8c2e6b94195c5cdd83dd394f21f9baba04229d93163524d161c"}});
 out[P+"/REPRODUCTION.json"]=json({schema:"p196-one-four-even-reproduction-v1",status:"EXACT_SAVED_INPUT_REPRODUCTION",input:H(input),parts:parts.length,generated_files:Object.keys(R.files).length,checks_passed:R.checks_passed,checks_failed:0,descriptor:R.descriptor,complete_result_exact:true,saved_runner_body_result:reproduction,execution:"Pure JavaScript builder and the complete saved reproducer body were executed with read-only UTF8 in-memory file adapters. Only ES module imports and import.meta.url were supplied by those adapters. No Python controller, Lean, native replay, original parser or scalar enumeration was invoked.",native_actions:0,original_requests:0,ref_mutations:0});
 const entries=Object.entries(out).map(([path,text])=>({path,...H(text),origin:"current_preparation"}));
 for(const name of I.unchanged_files){
  if(Object.hasOwn(out,name))throw Error("Protected unchanged file was generated: "+name);
  entries.push({path:name,bytes:I.baseline[name].bytes,sha256:I.baseline[name].sha256,git_blob:I.baseline[name].git_blob,origin:"unchanged_original_restoration"});
 }
 entries.sort((a,b)=>a.path.localeCompare(b.path));
 const manifest={schema:"p196-one-four-even-current-core-file-manifest-v1",gate:I.gate,self_path:"CURRENT_CORE_FILE_MANIFEST.json",self_hash_excluded_to_avoid_self_reference:true,complete_current_text_files_including_manifest:entries.length+1,entries,current_preparation:P,generated_output_count:Object.keys(R.files).length,input_part_count:parts.length,unchanged_original_graft_subtree:I.context.base_original_members.entry.sha,original_graft_payloads_read:0,original_grafts:111,source_audit_review_files:3,planned_core_parents:I.planned_core_parents,removed_active_paths:R.removed,historical_inherited_preparations_excluded_from_current_manifest:true,identity_binding:"The later core receipt binds this exact manifest to the actual immutable core; this manifest has no self-referential commit field.",inactive_workflow:true};
 out["CURRENT_CORE_FILE_MANIFEST.json"]=json(manifest);
 return{files:out,manifest,input_manifest:inputManifest,generated_pins:generatedPins,input_pin:H(input),prepared_file_count:Object.keys(out).length,current_file_count:entries.length+1,removed:R.removed};
}
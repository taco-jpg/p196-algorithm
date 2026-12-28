function reproducePostSevenAuthorUnit(texts,manifest,G,H){
 const get=pin=>{const t=texts[pin.git_blob];if(typeof t!=="string"||JSON.stringify(G.textPin(t))!==JSON.stringify(pin))throw Error("Exact body unavailable "+pin.git_blob);return t;};
 const records=Object.fromEntries(Object.entries(manifest.records).map(([key,pin])=>[key,{pin,text:get(pin)}]));
 const parse=k=>JSON.parse(records[k].text),c=parse("context"),bind=parse("runtime_bindings");
 const leaves={};for(const row of bind.paths)if(row.kind!=="new_ordinary_control")leaves[row.path]={path:row.path,mode:row.mode,type:row.type,sha:row.git_blob,size:row.bytes};
 for(const path of [c.native_prefix,"reports/research/EightFoundationAfterCrop623Intake01/52195700673"]){const parent=path.slice(0,path.lastIndexOf("/")),name=path.slice(path.lastIndexOf("/")+1),entry=bind.inherited_canonical_nodes[parent].complete_metadata.tree.find(x=>x.path===name);if(!entry)throw Error("Missing full graft metadata");leaves[path]={...entry,path};}
 const inputs={records,runtime_files:manifest.runtime_files.map(f=>({...f,text:get(f.pin)})),source_base:JSON.parse(get(manifest.source_base)),inherited:{root:c.fixed.tree,nodes:bind.inherited_canonical_nodes,leaves}};
 const d=eval("("+get(manifest.deriver)+")")({context:c,baseline:{wrapper:records.baseline_wrapper.text,assembler:records.baseline_assembler.text,outer:parse("baseline_outer"),directory:parse("baseline_directory")},directory:parse("directory"),input_plan:parse("input_plan"),helper_pin:records.intake_helper.pin,input_transport_pin:records.input_transport.pin,delta_assembler_pin:records.actual_delta_assembler.pin,target_pin:records.target_receipt.pin,acceptance:parse("acceptance")},G);
 const wf=eval("("+get(manifest.workflow_deriver)+")")(records.baseline_workflow.text,d,c,parse("input_parts"),parse("original_parts"),G);d.workflow=wf.text;d.inverse.text.workflow=wf.inverse;
 const hi=eval("("+get(manifest.helper_selection_deriver)+")");d.inverse.selected_existing_helpers={input_transport:hi(records.baseline_input_transport.text,records.current_input_transport.text,G),delta_assembler:hi(records.baseline_delta_assembler.text,records.current_delta_assembler.text,G)};
 const expected={assembler:"current_assembler",wrapper:"current_wrapper",workflow:"current_workflow",outer:"current_outer",result_plan:"current_result_plan",directory:"directory"};
 const controls=[];for(const [role,key]of Object.entries(expected)){const pass=d[role]===records[key].text;controls.push({role,pin:G.textPin(d[role]),pass});if(!pass)throw Error("Reproduction mismatch "+role);}
 if(JSON.stringify(d.inverse,null,2)+"\n"!==records.inverse.text)throw Error("Complete inverse reproduction");
 const result=eval("("+get(manifest.verifier)+")")(inputs,G,H);
 if(result.failed||JSON.stringify(result,null,2)+"\n"!==get(manifest.expected_static))throw Error("Static byte reproduction");
 return{schema:"p196.postseven-foundation625.complete-reproduction.v1",status:"PASS_EXACT_CONTROLS_INVERSES_AND_STATIC_REPRODUCTION",controls,complete_inverse:records.inverse.pin,static:manifest.expected_static,check_count:result.check_count,source_or_proof_actions:0,runtime_or_original_actions:0};
}

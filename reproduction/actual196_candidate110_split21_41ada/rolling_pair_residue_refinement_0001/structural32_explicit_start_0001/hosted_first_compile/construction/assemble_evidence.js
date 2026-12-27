function assembleStructural32Evidence(a,H){
 const s=JSON.parse(JSON.stringify(a.state));
 function put(path,raw){if(s.files[path])throw Error("Existing path "+path);s.files[path]={raw,pin:H.pinText(raw)};}
 function json(path,obj){put(path,JSON.stringify(obj,null,2)+"\n");}
 for(const[name,file]of Object.entries(a.donorFiles))s.files["donor_inputs/"+name]=JSON.parse(JSON.stringify(file));
 for(const [path,key]of [["donor_inputs/source_manifest.json","donor_manifest"],["donor_inputs/review_request.json","donor_request"]])s.files[path]=JSON.parse(JSON.stringify(a.inputs[key]));
 s.files["donor_inputs/owned_decoder/review_request.json"]=JSON.parse(JSON.stringify(a.donorDecoderRequest));
 for(const [path,rec]of Object.entries(a.templates.templates))s.files["derivation/templates/"+path]={raw:rec.raw,pin:rec.pin};
 const gt=a.guardTemplate;s.files["derivation/templates/require_actual_dependencies.py.template"]={raw:gt.raw,pin:gt.pin};
 json("derivation/donor_to_templates.json",{schema:"p196.structural32.program_template_derivations.v1",donor:s.lineage,prior_template_checks_adopted_without_replay:true,records:a.templates.derivations,additional_FULL_guard:{...gt,raw:undefined},subject_evaluations:0});
 json("derivation/template_binding.json",{schema:"p196.structural32.current_literal_binding.v1",records:s.program_binding_derivations,coordinator_guard_status_delta:s.coordinator_guard_status_delta,source_program_evaluations:0});
 for(const [path,key]of [["checkout_projection_correction","checkout_index_projection_correction"],["coordinator_current_literal_correction","coordinator_current_literal_correction"],["workflow_concurrency_correction","workflow_concurrency_correction"]])json("derivation/"+path+".json",s[key]);
 for(const [name,record]of Object.entries(a.before))for(const path of record.paths)if(record.state.files[path])s.files["history/"+name+"/"+path]=JSON.parse(JSON.stringify(record.state.files[path]));
 for(const[path,raw]of Object.entries(a.constructors))put("construction/"+path,raw);
 for(const phase of a.phaseNames){put("validation/check_"+phase+".js",a.checkers[phase]);json("validation/"+phase+"_checks.json",a.results[phase]);}
 json("validation/current_check_summary.json",a.summary);
 for(const[path,value]of Object.entries(a.history))json("history/"+path+".json",value);
 for(const path of Object.keys(a.checkpointFiles).filter(x=>x.startsWith("history/")))s.files["history/blocked_preparation/"+path.slice("history/".length)]=JSON.parse(JSON.stringify(a.checkpointFiles[path]));
 json("history/blocked_preparation_checkpoint.json",{commit:"4491583aaf250f5745244fec8ec4b2edf4d51e9e",tree:"8b39d894c4c7ed0e8aeee376b4f109e5efb7dbf5",companion:"5a77551a1e2db480e399909c17fe25697895a06b",prefix:"reproduction/actual196_candidate110_split21_41ada/rolling_pair_residue_refinement_0001/structural32_explicit_start_0001/operations_preparation_checkpoint_0001",historical_status:"BLOCKED_GENERIC16_FULL_PENDING",historical_checkpoint_preserved:true,old52checks_adopted_without_replay:true,current_FULL_supplier:s.lineage.additional_genuine_FULL.commit});
 for(const row of a.parent.files)s.files["prepared_source/"+row.path]={raw:null,pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},existing_blob:true};
 return s;
}
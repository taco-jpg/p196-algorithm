function buildLateThreeDiagnosticSuccessor(oldPacket,oldFiles,selected,extras,oldAuthority,G){
 const packet=JSON.parse(JSON.stringify(oldPacket)), cp=packet.names.checkpoint;
 const replacements={current_workflow:"workflow",current_api:"api",consumption_contract:"contract",runtime_bindings:"runtime",complete_control_inverse:"inverse",control_generator_inputs:"core_inputs",api_generator_inputs:"API_inputs",static_input_assembler:"verifier_assembler",static_input_index:"verifier_inputs",static_checks:"static_checks",static_verifier:"verifier"};
 const files=[],history=[];
 for(const f of oldFiles){if(f.role==="packet")continue;const r=JSON.parse(JSON.stringify(f));let pin=replacements[f.role]?selected[replacements[f.role]].pin:null;if(f.path===packet.names.ci+"/display_original_failed_target_logs.py"){pin=extras.corrected_diagnostic.pin;r.role="corrected_diagnostic_runtime";}
 if(pin){history.push({...f,path:cp+"/diagnostic_correction/held/"+f.path.replaceAll("/","__"),role:"held_"+f.role});r.pin=pin;r.full_body_verified=true;}files.push(r);}
 const add=(role,pin,name)=>files.push({path:cp+"/diagnostic_correction/"+name,mode:"100644",type:"blob",pin,role,kind:"ordinary",full_body_verified:true});
 files.push(...history);
 for(const [role,x]of Object.entries(selected)){if(["workflow","api","contract","runtime","inverse","core_inputs","API_inputs","verifier_assembler","verifier_inputs","static_checks","verifier"].includes(role))continue;add("diagnostic_"+role,x.pin,role+(/generator$/.test(role)||role==="generator"||role==="metadata_inverse_generator"?".js":".json"));}
 for(const [role,x]of Object.entries(extras))add(role,x.pin,role+(role==="corrected_diagnostic"?".py":role==="root_verifier"?".js":".json"));
 for(const [role,x]of Object.entries(oldAuthority))add("held_"+role,x.pin,"held_"+role+".json");
 files.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);if(new Set(files.map(f=>f.path)).size!==files.length)throw Error("duplicate path");
 packet.schema="p196.e8.late-terminal-three-sixth625-native01-diagnostic-successor-packet.v1";
 packet.status="FROZEN_DIAGNOSTIC_SUCCESSOR_AWAITING_GENUINE_REVIEW_AND_ROOT_FIRST_ACTIVATION";
 for(const role of ["workflow","api","inverse","contract","runtime"])packet.controls[role]=selected[role].pin;
 packet.controls.diagnostic=extras.corrected_diagnostic.pin;
 packet.author_static={verifier:selected.verifier.pin,inputs:selected.verifier_inputs.pin,assembler:selected.verifier_assembler.pin,checks:selected.static_checks.pin,passed:1233,failed:0,execution:"PURE_JAVASCRIPT_ONLY",source_mathematics_repeated:false,stable_held_checks_reused:oldPacket.author_static,reused_count_not_added_to_current:3183};
 packet.derivation.inputs=selected.core_inputs.pin;packet.derivation.API_inputs=selected.API_inputs.pin;
 packet.derivation.diagnostic_successor_generator=selected.generator.pin;packet.derivation.diagnostic_successor_inputs=selected.generator_inputs.pin;packet.derivation.metadata_inverse_generator=selected.metadata_inverse_generator.pin;packet.derivation.metadata_inverse=selected.metadata_inverse.pin;
 packet.diagnostic_correction={root_author:extras.root_correction.pin,root_checks:extras.root_checks.pin,old:extras.old_diagnostic.pin,current:extras.corrected_diagnostic.pin,one_literal:"e8-native-fixed-carry624- -> e8-native-fixed-carry625-",source_position_utf16:4496,held_candidate:"9d15d70ebfd8c131ba8ecfcb94a440eced5a60c1",held_tree:"f190be7080af1831a7b3b48b1d24cfa1ee2b268e",held_packet:oldAuthority.packet.pin,held_handoff:oldAuthority.handoff.pin,held_status:"UNACTIVATED_SUPERSEDED_FOR_FIRST_NATIVE_SELECTION",sibling_parent:oldPacket.fixed_parent,unchanged:"Sources, wrapper, outer, gate, accepted inputs, all target types, runtime guards, limits and bundle/graft identities.",qualification:"Future failure-display context correction only. It does not identify the historical compiler failure or establish the earliest failed diagnostic assertion."};
 packet.current_preseal_input_assembly_correction=selected.input_assembly_correction.pin;
 packet.complete_payloads=files;packet.role_paths={};for(const f of files){if(f.kind==="ordinary"&&!packet.role_paths[f.role])packet.role_paths[f.role]=f.path;}
 packet.role_paths.corrected_diagnostic_runtime=packet.names.ci+"/display_original_failed_target_logs.py";
 packet.packet_self_membership="This packet is added at PACKET.json after computing its bytes; its identity is fixed by the complete candidate plan and final handoff, with no self-hash cycle.";
 packet.actual_native=null;packet.actual_native_acceptance=null;packet.proof_credit=0;packet.detached_snapshot=null;
 return{files,packet};
}
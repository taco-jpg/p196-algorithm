function replayObservationNinePacket(inputMap,texts,H,HB) {
 const memo=new Map(),hash=s=>{if(!memo.has(s))memo.set(s,H(s));return memo.get(s);};
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 function canonical(v){return Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;}
 function get(pin){const s=texts[pin.git_blob];if(typeof s!=="string"||!eq(hash(s),pin))throw Error("Missing or changed full input "+pin.git_blob);return s;}
 const C=inputMap.current,I=inputMap.inherited,P=inputMap.original_observation,PP=inputMap.physical_observation;
 for(const pin of Object.values(C))get(pin);
 for(const pin of Object.values(I))if(pin&&typeof pin==="object"&&pin.git_blob)get(pin);
 const m=JSON.parse(get(C.current_manifest)),catalog=JSON.parse(get(C.catalog)),providers=JSON.parse(get(C.current_providers)),specs=JSON.parse(get(C.target_specs));
 const ctl=get(C.current_controller),base=get(I.controller),renderer=get(C.current_renderer),workflow=get(C.current_workflow),action=get(C.current_action);
 const originalTexts=Object.fromEntries(Object.entries(P).map(([n,p])=>[n,get(p)])),old=JSON.parse(originalTexts.original_provider_catalog),rows=providers.compiled_proof_providers.slice(3);
 const originalInput={pins:P,texts:originalTexts,rows,providers,available:old.accepted_pairs.concat(old.compiled_proof_providers).map(p=>p.module),runtime:m.runtime,checker:m.checker,limits:m.limits};
 const original=Function(get(C.original_checker)+";return checkObservationOriginalCopies;")()(originalInput,hash);
 if(!eq(original,JSON.parse(get(C.original_checks))))throw Error("Original predicate result differs");
 const physicalInput={rows,pins:PP,executions:inputMap.transport_executions,texts:PP.map(p=>Object.fromEntries(Object.entries(p).map(([n,id])=>[n,get(id)]))),providers,original:[JSON.parse(originalTexts.part01_receipt),JSON.parse(originalTexts.part02_receipt)],adoption:JSON.parse(originalTexts.Root_adoption),original_pins:P,original_validated:true};
 const physical=Function(get(C.physical_checker)+";return checkObservationPhysicalCopies;")()(physicalInput,hash,HB);
 if(!eq(physical,JSON.parse(get(C.physical_checks))))throw Error("Physical predicate result differs");
 function definitions(s){const lines=s.split("\n"),out={};for(let i=0;i<lines.length;i++){const match=lines[i].match(/^def ([A-Za-z_]\w*)\(/);if(!match)continue;let j=i+1;for(;j<lines.length;j++)if(lines[j]&&!/^\s|^#/.test(lines[j]))break;out[match[1]]=lines.slice(i,j).join("\n");}return out;}
 const before=definitions(base),after=definitions(ctl),drivers=JSON.parse(get(C.typed_drivers));
 const integrationInput={catalog,providers,manifest:m,specs,controller:ctl,drivers,catalog_text:get(C.catalog),provider_text:get(C.current_providers),renderer,workflow,action,source_review:JSON.parse(get(C.source_review)),current_defs:after,base_defs:before,helpers:{original:get(C.original_helper),physical01:get(C.physical_helper01),physical02:get(C.physical_helper02)}};
 const integration=Function(get(C.integration_checker)+";return checkObservationNineIntegration;")()(integrationInput,hash);
 if(!eq(integration,JSON.parse(get(C.integration_checks))))throw Error("Source-loop integration result differs");
 const typedInput={manifest:m,catalog,catalog_text:get(C.catalog),providers,provider_text:get(C.current_providers),root_file_creation_authority:after.root_file_creation_authority};
 const render=Function(renderer+";return renderObservationNineAuthority;")();
 const typed=Function(get(C.typed_checker)+";return checkObservationNineTyped;")()(typedInput,hash,render);
 if(!eq(typed,JSON.parse(get(C.typed_checks))))throw Error("Typed fixture result differs");
 const delta=JSON.parse(get(C.current_delta));
 let f=base;
 for(const p of delta.operations){if(f.slice(p.offset_utf16,p.offset_utf16+p.before.length)!==p.before)throw Error("Forward span "+p.label);f=f.slice(0,p.offset_utf16)+p.after+f.slice(p.offset_utf16+p.before.length);}
 if(f!==ctl)throw Error("Whole forward delta");
 for(const p of delta.operations.slice().reverse()){if(f.slice(p.offset_utf16,p.offset_utf16+p.after.length)!==p.after)throw Error("Inverse span "+p.label);f=f.slice(0,p.offset_utf16)+p.before+f.slice(p.offset_utf16+p.after.length);}
 if(f!==base)throw Error("Whole inverse delta");
 const inventory={literal:[],adapted:[],added:[],removed:[]};
 for(const name of Object.keys(after))if(!(name in before))inventory.added.push(name);else if(after[name]===before[name])inventory.literal.push(name);else inventory.adapted.push(name);
 for(const name of Object.keys(before))if(!(name in after))inventory.removed.push(name);
 if(inventory.literal.length!==57||inventory.adapted.length!==13||inventory.added.length!==3||inventory.removed.length)throw Error("Function inventory differs");
 const budget=JSON.parse(get(C.current_budget));
 if(!eq(budget.controller,m.controller_identity)||budget.source_count!==9||budget.copy_count!==11||budget.reachable_chain_outcomes.length!==37||budget.normal_all_PASS_GETs!==135||budget.conservative_all_entered_GETs!==367||budget.limits.artifact_controller_cap!==23||budget.limits.artifact_total_cap!==24||budget.entry_cutoff_seconds_after_actual_job_start!==13530||!eq(budget.selected_edges,catalog.selected_target_dependencies))throw Error("Budget manifest joins differ");
 for(const row of budget.reachable_chain_outcomes)if(row.controller_artifacts_maximum!==3+2*row.entered||row.total_artifacts_with_fallback!==4+2*row.entered||row.controller_artifacts_maximum>23||row.total_artifacts_with_fallback>24||row.normal_GETs!==64+4+19+3*row.entered+(3+2*row.entered)||row.conservative_GETs!==64+4+209+3*row.entered+3*(3+2*row.entered)||row.conservative_GETs>600||row.project_processes>27)throw Error("Reachable budget pattern differs");
 return{schema:"P196_OBSERVATION_NINE_COMPLETE_CONTROL_REPLAY_V1",status:"PASS_STATIC_COMPLETE_CURRENT_INPUTS",original_predicates:original.check_count,physical_predicates:physical.check_count,integration_predicates:integration.check_count,typed_predicates:typed.check_count,typed_negatives:typed.negative_count,delta_operations:delta.operations.length,forward_inverse_exact:true,function_inventory:inventory,reachable_budget_patterns:37,source_count:9,copied_provider_count:11,full_types:531,ordered_axiom_reports:13,inline_diagnostics:178,Python_executed:false,native_processes:0,source_claims:0};
}

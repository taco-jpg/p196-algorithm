function buildProgramStage2(input,h) {
 const {cfg,dc,mappings}=input,F=input.files,state=input.state;
 const helper=new Function(input.helperRaw+";return {baseRenameValue,replaceProgramLiteral};")();
 const V=v=>helper.baseRenameValue(v,mappings),r=(p,b,a,n)=>helper.replaceProgramLiteral(state,p,b,a,n);
 const json=(p,v)=>{const raw=JSON.stringify(v,null,2)+"\n";F[p]={raw,value:v,pin:h.pinText(raw),origin:"NEW_CURRENT_METADATA"};};
 const prog=p=>{F[p]={raw:state.programs[p],pin:h.pinText(state.programs[p]),origin:"EXACT_SOURCE_DERIVATIVE"};};
 const oldSource=JSON.parse(dc["plan.json"].raw);
 for(const p of Object.keys(state.programs)) {
  for(const [before,after] of [[oldSource.source_sha256,cfg.source.sha256],[String(oldSource.source_bytes),String(cfg.source.bytes)],[oldSource.compile_preparation_commit,cfg.source_commit],[oldSource.source_api_review_sha256,cfg.peer.sha256]]) {
   if(state.programs[p].includes(before))r(p,before,after);
  }
 }
 const hp="compile_source/harness/compile_new_module.py";
 r(hp,dc["compile_source/harness/execution_inputs.json"].pin.sha256,F["compile_source/harness/execution_inputs.json"].pin.sha256,1);
 r(hp,"default=600","default=60",1);r(hp,"default=65536","default=262144",1);
 r(hp,"1<=args.seconds<=1200","args.seconds==60",1);prog(hp);
 const contract=V(JSON.parse(dc["compile_source/first_compile_contract.json"].raw));
 Object.assign(contract,{source_boundary_commit:cfg.source_commit,source_sha256:cfg.source.sha256,source_bytes:cfg.source.bytes,source_review_sha256:cfg.peer.sha256,source_review_status:cfg.required_source_API_status,
 harness_sha256:F[hp].pin.sha256,execution_inputs_sha256:F["compile_source/harness/execution_inputs.json"].pin.sha256,inventory_sha256:F["compile_source/harness/import_inventory.json"].pin.sha256,endpoint_plan_sha256:F["compile_source/harness/endpoint_plan.json"].pin.sha256,requirements_sha256:F["requirements.json"].pin.sha256,
 endpoint_count:4,endpoints:cfg.endpoints,compiler_timeout_seconds:60,Root_source_API_commit:cfg.Root_API.commit,Root_source_API_review_sha256:cfg.Root_API.sha256,
 official_timeout_per_step:60,planned_fresh_endpoint_count:4,scheduled_proof_stage_budget_seconds:180,target_axiom_print_commands:4});
 json("compile_source/first_compile_contract.json",contract);
 r("install_new_source.py",dc["compile_source/first_compile_contract.json"].pin.sha256,F["compile_source/first_compile_contract.json"].pin.sha256,1);prog("install_new_source.py");
 const gp="require_actual_dependencies.py";
 r(gp,"root_review['independent']['commit']","root_review['independent_review_commit']",1);
 r(gp,"root_review['independent']['record']['sha256']","root_review['independent_review_record']['sha256']",1);
 r(gp,"root_review['compiler_calls'] == 0","root_review['actual_compile'] is None",1);prog(gp);
 const rp="restore_inputs.py";
 r(rp,dc["requirements.json"].pin.sha256,F["requirements.json"].pin.sha256,2);
 r(rp,dc["checkout_payload_index.json"].pin.sha256,F["checkout_payload_index.json"].pin.sha256,1);
 r(rp,"CHECKOUT_INDEX_BYTES = "+dc["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+F["checkout_payload_index.json"].pin.bytes,1);
 r(rp,JSON.parse(dc["checkout_payload_index.json"].raw).git_tree,F["checkout_payload_index.json"].value.git_tree,1);
 r(rp,"== 1357572 and","== "+F["checkout_payload_index.json"].value.total_payload_bytes+" and",1);prog(rp);
 const helperPath="official/replay_owned_module.py";
 r(helperPath,"'timeout_per_step':180","'timeout_per_step':60",1);
 r(helperPath,"timeout=180","timeout=60",1);prog(helperPath);
 const wp="official/run_same_object.py",cp="run_first_compile.py";
 const donorNames=["physical_edges_checked","new_negative_words_rejected","bounded_prefixes_nonbad"];
 const shortNames=cfg.endpoints.map(x=>x.split(".").pop());
 const oldNamesSpaced=JSON.stringify(donorNames).replaceAll('","','", "');
 const newNamesSpaced=JSON.stringify(shortNames).replaceAll('","','", "');
 r(wp,"audit three endpoints","audit four endpoints",1);
 r(wp,"Exactly the accepted three endpoint statements","Exactly the accepted four endpoint statements",1);
 r(wp,oldNamesSpaced,newNamesSpaced,2);
 r(wp,dc[helperPath].pin.sha256,F[helperPath].pin.sha256,1);
 r(wp,"endpoint['endpoint_count'] == 3","endpoint['endpoint_count'] == 4",1);
 r(wp,"review['endpoint_count'] == 3","review['endpoint_count'] == 4",1);
 r(wp,"cr['timeout_seconds'] == 600","cr['timeout_seconds'] == 60",1);
 r(wp,"'timeout_seconds': 180","'timeout_seconds': 60",1);
 r(wp,"plan['official_timeout_per_step'] == 180","plan['official_timeout_per_step'] == 60",1);
 r(wp,"rec['timeout_per_step'] == 180","rec['timeout_per_step'] == 60",1);
 r(wp,"fresh_endpoint_audits=3","fresh_endpoint_audits=4",1);
 r(wp,"'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 4",1);prog(wp);
 r(cp,"review['endpoint_count'] == 3","review['endpoint_count'] == 4",1);
 r(cp,"len(parent_inventory['files']) == 5","len(parent_inventory['files']) == 10",1);
 r(cp,"Five exact published current mathematical-source custody inputs","Ten exact published current mathematical-source custody inputs",1);
 r(cp,"cr['timeout_seconds'] == 600","cr['timeout_seconds'] == 60",1);
 r(cp,"'target_axiom_print_commands': 3","'target_axiom_print_commands': 4",1);
 r(cp,"plan['endpoint_count'] == 3","plan['endpoint_count'] == 4",1);
 r(cp,JSON.stringify(donorNames.map(n=>cfg.namespace+"."+n)),JSON.stringify(cfg.endpoints),1);
 r(cp,"plan['first_timeout_seconds'] == 600","plan['first_timeout_seconds'] == 60",1);
 r(cp,"plan['official_timeout_per_step'] == 180","plan['official_timeout_per_step'] == 60",1);
 r(cp,"'--seconds', '600'","'--seconds', '60'",1);
 r(cp,"STATE / 'compile_helper.log', 660","STATE / 'compile_helper.log', 120",1);
 r(cp,"STATE / 'official_wrapper.log', 420","STATE / 'official_wrapper.log', 180",1);
 r(cp,"official['fresh_endpoint_audits'] == 3","official['fresh_endpoint_audits'] == 4",1);
 r(cp,"'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 4",1);
 for(const p of ["print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft"])prog(p);
 return {files:F,state};
}
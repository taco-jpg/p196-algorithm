async function prepareCanonicalZeroRuntime() {
 const H=eval("("+load("p196_hash_utf8_function")+")"),P=eval("("+load("p196_put_raw_helper")+")");
 const J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const pkg="research/ci/d13_query13_seed_zero_canonical",oldpkg="research/ci/d13_query13_seed_repair_pilot";
 const branch="research/d13-query13-seed-zero-canonical-ci",lane="seedzero",prefix="d13-query13-seed-zero-canonical-";
 const parent="8dcb3d4f4bc71bb39a5fc0c3d78f9a725ee6c7cd",baseTree="74dc6d0945fe31bdda10bc54d1230d92d2fbcf3e";
 const module="P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedZeroCanonicalLookup";
 const ns="UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedZeroCanonicalLookup",endpoint=ns+".canonical_seed_zero";
 const source=load("seed_zero_canonical_source01_text"),audit=load("seed_zero_canonical_audit_text");
 const sid=load("canonical_zero_source_manifest").source,aid=load("canonical_zero_source_manifest").audit;
 for(const [raw,id]of[[source,sid],[audit,aid]]){const q=H(raw);if(q.sha256!==id.sha256||q.bytes!==id.bytes)throw Error("source pin")}
 const c=load("seed_repair_context538"),oldPins=load("canonical_zero_baseline_source_pins_seed000.json");
 const cfg={pkg,branch,lane,prefix,parent,baseTree,module,namespace:ns,endpoint,source:sid,audit:aid,accepted_context:clone(oldPins.accepted_context)};
 store("canonical_zero_config",cfg);store("canonical_zero_runtime_rows",[]);
 async function stage(name,raw,role="new_control"){
   const key="canonical_zero_native_"+name.replace(/[^a-zA-Z0-9]/g,"_");
   const id=await P(key,raw),row={path:pkg+"/"+name,...id,mode:"100644",role};
   const rows=load("canonical_zero_runtime_rows");rows.push(row);store("canonical_zero_runtime_rows",rows);return row;
 }
 function edit(raw,repls){
   const groups=[];let now=raw;
   for(const [before,after]of repls){const count=now.split(before).length-1;if(!count)throw Error("missing "+before);
     const positions=[];let at=0;while((at=now.indexOf(before,at))>=0){positions.push(at);at+=before.length}
     const current_positions=positions.map((v,i)=>v+i*(after.length-before.length));now=now.split(before).join(after);groups.push({before,after,count,positions,current_positions});
   }
   let back=now;for(const g of [...groups].reverse()){for(let j=g.positions.length-1;j>=0;j--){const i=g.current_positions[j];if(back.slice(i,i+g.after.length)!==g.after)throw Error("inverse position");back=back.slice(0,i)+g.before+back.slice(i+g.after.length)}}
   if(back!==raw)throw Error("inverse");
   return{text:now,groups,before:H(raw),after:H(now),inverse_exact:true};
 }
 const oldGate=load("canonical_zero_baseline_gate.py_text");
 const replaceLine=(name,value)=>[oldGate.split("\n").find(s=>s.startsWith(name+" = ")),name+" = "+JSON.stringify(value)];
 const gate=edit(oldGate,[
 ['"""Only missing Query13 row/seed cohorts; all538 accepted dependencies are copied only."""','"""Isolated canonical Seed0 lookup; all538 accepted dependencies are copied only."""'],
 [oldpkg,pkg],replaceLine("TARGET_SOURCE_PINS",{[module]:sid.sha256}),
 replaceLine("TARGET_ENDPOINTS",{[module]:[endpoint]}),replaceLine("TARGET_AUDIT_NAMESPACES",{[module]:ns}),
 replaceLine("LANE_TARGETS",{[lane]:[module]}),["d13-query13-seed-repair-pilot-",prefix]
 ]);
 const report=edit(load("canonical_zero_baseline_make_report.py_text"),[
 ["'seed000'","'"+lane+"'"],["d13-query13-seed-repair-pilot-",prefix],["reports/research/Query13SeedRepairPilot/","reports/research/Query13SeedZeroCanonical/"],[oldpkg,pkg]]);
 const publisher=edit(load("canonical_zero_baseline_publish_lane.py_text"),[
 ["research/d13-query13-seed-repair-pilot-ci",branch],["'seed000'","'"+lane+"'"],
 ["reports/research/Query13SeedRepairPilot/","reports/research/Query13SeedZeroCanonical/"],
 ["Record actual Query13 seed-repair pilot ","Record actual Query13 canonical Seed0 lookup "],["d13-query13-seed-repair-pilot-",prefix]]);
 const gr=await stage("gate.py",gate.text),rr=await stage("make_report.py",report.text),pr=await stage("publish_lane.py",publisher.text);
 const controlDelta={schema:"p196-canonical-zero-controller-delta.v1",status:"EXACT_FORWARD_AND_INVERSE_SOURCE_ONLY",baseline_source_commit:"1804ea7008be75e6955b3fa1e683e9e66157edd3",files:[
 {name:"gate.py",baseline:load("canonical_zero_baseline_gate.py_identity"),current:gr,...gate,text:undefined},
 {name:"make_report.py",baseline:load("canonical_zero_baseline_make_report.py_identity"),current:rr,...report,text:undefined},
 {name:"publish_lane.py",baseline:load("canonical_zero_baseline_publish_lane.py_identity"),current:pr,...publisher,text:undefined}],
 copy538_unchanged:oldPins.restoration_helper,proof_execution:false};
 const dr=await stage("CONTROLLER_DELTA.json",J(controlDelta));
 const cp=clone(load("canonical_zero_baseline_COPY_PLAN.json"));
 cp.cohorts={[lane]:{target_order:[module],audit_count:1}};cp.current_output_prefix=prefix;
 cp.scope="Copy the unchanged original538 pairs; stage only the new isolated canonicalSeed0 lookup source.";
 const cpr=await stage("COPY_PLAN.json",J(cp));
 const names=load("canonical_zero_closure_names"),closure={schema:"p196-canonical-zero-accepted-closure.v1",status:"EXACT_ACCEPTED_METADATA_CLOSURE",accepted_context:cfg.accepted_context,direct_imports:[module.replace("RemainingSeedZeroCanonicalLookup","Definitions")],count:names.length,modules:Object.fromEntries(names.map(n=>[n,c.modules[n]])),native_calls:0,object_reads_or_decodes:0};
 const clr=await stage("ACCEPTED_CLOSURE.json",J(closure));
 const oldFailure=load("canonical_zero_source_manifest").original_failure;
 const failures={schema:"p196-canonical-zero-prior-failure-scope.v1",status:"ORIGINAL_FAILURES_PRESERVED_NO_RETRY",prior_block000:oldPins.current_source_factoring.original_failure,repaired_block000:oldFailure,helper_acceptance:{module:"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition",accepted:true,reused_in_this_candidate:false},scope:"The first captured marker is absent, which cannot isolate a failure site under possible output buffering. This fresh target proves only the original Seed0 canonical lookup. No table, monitor, or original source is altered."};
 const fr=await stage("ORIGINAL_FAILURES.json",J(failures));
 const sm={schema:"p196-canonical-zero-native-source.v1",status:"SOURCE_API_REVIEWED_NATIVE_PENDING",module,source:sid,audit:aid,endpoints:[endpoint],direct_imports:closure.direct_imports,actual_basis:cfg.accepted_context,original_proposal:load("canonical_zero_source_manifest_identity"),proposal_basis_qualification:"The historical source proposal cites available539; this native caller deliberately restores only exact538 because Definitions and its full closure are already accepted there.",source_peer:load("canonical_zero_root_source_peer_identity"),original_failures:fr,diagnostic_checks:2,native_targets:1,audits:1,no_mathematical_source_transform:true};
 const smr=await stage("SOURCE_MANIFEST.json",J(sm));
 const peer=await stage("ROOT_SOURCE_PEER.json",load("canonical_zero_root_source_peer_text"),"source_peer");
 const ar={path:pkg+"/audits/RemainingSeedZeroCanonicalLookup.txt",...aid,mode:"100644",role:"target_audit"};
 const sr={path:pkg+"/sources/"+module.replaceAll(".","/")+".lean",...sid,mode:"100644",role:"new_uncompiled_target"};
 let rows=load("canonical_zero_runtime_rows");rows.push(ar,sr);store("canonical_zero_runtime_rows",rows);
 const pins=clone(oldPins);
 pins.schema="p196-query13-canonical-zero-native-plan-v1";pins.branch=branch;pins.parent_commit=parent;pins.original_source_commit="1804ea7008be75e6955b3fa1e683e9e66157edd3";pins.lane=lane;pins.target_order=[module];
 pins.targets={[module]:{source:"sources/"+module.replaceAll(".","/")+".lean",object:"lib/"+module.replaceAll(".","/")+".olean",source_sha256:sid.sha256,source_bytes:sid.bytes,source_blob:sid.blob,imports:closure.direct_imports,endpoints:[endpoint],audit_namespace:ns,public_source_path:sr.path}};
 pins.target_reachable_project_dependencies=names;pins.target_reachable_project_dependency_count=names.length;
 pins.scope="Compile only the fresh isolated canonicalSeed0 lookup. Copy exactly538 original accepted source/object pairs, without compiling or replaying accepted proofs. The failed16-seed source and its original failures remain unchanged. No monitor state, table entry, resource cap, or accepted object changes. Acceptance here, if obtained, certifies only this lookup.";
 pins.historical_seed_repair_target_order=clone(oldPins.target_order);pins.historical_seed_repair_source_split=clone(oldPins.source_split);pins.historical_seed_repair_current_source_factoring=clone(oldPins.current_source_factoring);
 pins.source_split={version:"canonical-seed-zero-lookup-source01",target_count:1,audits:1,source_manifest:smr,diagnostic_checks:2,no_mathematical_source_transform:true};
 pins.current_source_factoring={native_status:"NOT_STARTED",target_count:1,imported_audits:1,accepted_dependencies:538,original_failures:fr,source_peer:peer,controller_delta:dr};
 pins.files=clone(c.files);pins.files[pins.targets[module].source]={sha256:sid.sha256,bytes:sid.bytes};
 pins.controller_sha256=gr.sha256;pins.copy_plan=cpr;
 for(const row of rows){if(pins.public_files[row.path])throw Error("old public path collision");pins.public_files[row.path]={sha256:row.sha256,bytes:row.bytes}}
 store("canonical_zero_pins_object",pins);
 const pinrow=await stage("source_pins_seedzero.json",J(pins),"current_caller");
 const oldW=load("canonical_zero_baseline_workflow.yml_text");
 const workflow=edit(oldW,[
 ["research-d13-query13-seed-repair-pilot-ci","research-d13-query13-seed-zero-canonical-ci"],
 ["research/d13-query13-seed-repair-pilot-ci",branch],
 [oldpkg,pkg],["research/checkpoints/d13-query13-seed-repair-pilot/","research/checkpoints/d13-query13-seed-zero-canonical/"],
 ["lane: seed000","lane: "+lane],[load("canonical_zero_baseline_source_pins_seed000.json_identity").sha256,pinrow.sha256],
 ["d13-query13-seed-repair-pilot-",prefix],
 [load("canonical_zero_baseline_make_report.py_identity").sha256,rr.sha256],
 [load("canonical_zero_baseline_publish_lane.py_identity").sha256,pr.sha256],
 [oldPins.current_source_factoring.controller_delta.sha256,dr.sha256],
 ["Verify only the new composition and repaired seed block","Verify only the new isolated canonical Seed0 lookup"]]);
 const wr=await stage("workflow.yml",workflow.text,"inactive_native_workflow_template");
 const livewr={...wr,path:".github/workflows/research-d13-query13-seed-zero-canonical-ci.yml",role:"inactive_new_branch_workflow"};
 rows=load("canonical_zero_runtime_rows");rows.push(livewr);store("canonical_zero_runtime_rows",rows);
 const wdr=await stage("WORKFLOW_DELTA.json",J({schema:"p196-canonical-zero-workflow-delta.v1",baseline:load("canonical_zero_baseline_workflow.yml_identity"),current:wr,...workflow,text:undefined}));
 store("canonical_zero_native_control_records",{gate:gr,report:rr,publisher:pr,controller_delta:dr,copy_plan:cpr,closure:clr,source_manifest:smr,original_failures:fr,peer,audit:ar,source:sr,pins:pinrow,workflow:wr,workflow_installed:livewr,workflow_delta:wdr});
 return {status:"RUNTIME_AND_CALLER_FROZEN_SOURCE_ONLY",counts:{accepted:538,accepted_files:1256,new_targets:1,audits:1,inputs:1257,closure:names.length,public_files:Object.keys(pins.public_files).length},records:load("canonical_zero_native_control_records")};
}

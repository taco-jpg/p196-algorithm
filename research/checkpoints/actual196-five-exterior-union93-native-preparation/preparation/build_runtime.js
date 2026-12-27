"use strict";
function buildFiveRuntime(input,H,R) {
 const J=x=>JSON.stringify(x,null,2)+"\n",files={...input.preparation},prefix=input.prefix,
 scope=JSON.parse(files["scope.json"]),base=input.baseline,cn="prepare_five_union93_gate.py",
 wn="research-serotine95-five-exterior-union93.yml.txt",frames=[];
 const binding=JSON.parse(files["ORIGIN_CACHE_BINDING.json"]);
 if(!/^[0-9a-f]{40}$/.test(binding.snapshot_commit)||binding.status!=="ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING")
  throw Error("Actual complete data snapshot required");
 if(scope.targets.length!==5||scope.new_endpoint_count!==5||scope.new_native_stages!==15||scope.old_module_count!==93||
  scope.status!=="PREPARED_INACTIVE"||scope.activation_base!==null)throw Error("Fixed inactive FIVE scope");
 const modules=scope.targets.map(t=>t.module),endpoints=scope.targets.flatMap(t=>t.endpoints),
 descriptor=H(R.stable(scope.targets)).sha256;
 let controller=base.controller,workflow=base.workflow;
 function once(s,a,b){if(!a||a===b||s.split(a).length!==2)throw Error("Nonunique frame "+a.slice(0,80));return s.replace(a,b);}
 function cf(id,a,b){controller=once(controller,a,b);frames.push({file:cn,id,before:a,after:b});}
 function wf(id,a,b){workflow=once(workflow,a,b);frames.push({file:wn,id,before:a,after:b});}
 function match(id,re,b){const m=controller.match(re);if(!m)throw Error(id);cf(id,m[0],b);}
 function block(name,edit){const b=R.blocks(controller).list.find(x=>x.name===name);if(!b)throw Error(name);cf("callable:"+name,b.body,edit(b.body));}

 cf("purpose",'"""Inactive eight new modules with 93 verified import-only providers; no accepted proof replay."""',
  '"""Inactive five new modules with 93 verified import-only providers; no accepted proof replay."""');
 cf("source-prefix",'SOURCE_PACKET="'+base.source_prefix+'"','SOURCE_PACKET="'+prefix+'"');
 cf("workflow-path",'WORKFLOW=".github/workflows/research-serotine95-eight-exterior-union93.yml"','WORKFLOW=".github/workflows/'+wn.slice(0,-4)+'"');
 match("modules",/EXPECTED_MODULES=\[[\s\S]*?\n\]/,"EXPECTED_MODULES="+JSON.stringify(modules,null,1));
 match("endpoints",/EXPECTED_ENDPOINTS=\[[\s\S]*?\n\]/,"EXPECTED_ENDPOINTS="+JSON.stringify(endpoints,null,1));
 match("descriptor",/TARGET_DESCRIPTOR_SHA="[0-9a-f]{64}"/,'TARGET_DESCRIPTOR_SHA="'+descriptor+'"');
 const oldPins=JSON.parse(controller.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/)[1]),pins={};
 for(const n of Object.keys(oldPins)){if(typeof files[n]!=="string")throw Error("Missing "+n);
  const p=H(files[n]);pins[n]="git_blob" in oldPins[n]?p:{bytes:p.bytes,sha256:p.sha256};}
 match("input-pins",/INPUT_PINS=\{[\s\S]*?\n\}/,"INPUT_PINS="+JSON.stringify(pins,null,1));
 for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const re=new RegExp(name+"=\\[[\\s\\S]*?\\n\\]"),m=controller.match(re),old=JSON.parse(m[0].slice(name.length+1));
  const next=old.filter(n=>!n.startsWith("reviews/")).map(n=>n==="prepare_eight_union93_gate.py"?cn:
   n==="research-serotine95-eight-exterior-union93.yml.txt"?wn:n);
  next.splice(next.indexOf("git_origin_cache.py"),0,...scope.targets.map(t=>t.original_source_review.local_file));
  if(new Set(next).size!==next.length)throw Error("Duplicate files");
  cf(name,m[0],name+"="+JSON.stringify(next,null,1));
 }
 block("load_scope",b=>{
  b=once(b,"p196-eight-exterior-union93-fixed-scope-v1","p196-five-exterior-union93-fixed-scope-v1");
  b=once(b,'scope["new_module_count"]==8 and scope["new_endpoint_count"]==8','scope["new_module_count"]==5 and scope["new_endpoint_count"]==5');
  b=once(b,'scope["new_native_stages"]==24','scope["new_native_stages"]==15');
  return once(b,"BLOCKED: fixed EIGHT scope is not frozen","BLOCKED: fixed FIVE scope is not frozen");
 });
 block("bind_control_review",b=>{
  b=once(b,"p196-eight-exterior-union93-control-review-v1","p196-five-exterior-union93-control-review-v1");
  b=once(b,'review["new_module_count"]==8 and review["new_endpoint_count"]==8','review["new_module_count"]==5 and review["new_endpoint_count"]==5');
  b=once(b,'review["new_native_stages"]==24','review["new_native_stages"]==15');
  b=once(b,'"prepare_eight_union93_gate.py"','"'+cn+'"');
  return once(b,'"research-serotine95-eight-exterior-union93.yml.txt"','"'+wn+'"');
 });

 const schemas=JSON.parse(files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);
 block("preflight",b=>{
  b=once(b,'"research-serotine95-eight-exterior-union93.yml"','"'+wn.slice(0,-4)+'"');
  b=once(b,'HERE/"research-serotine95-eight-exterior-union93.yml.txt"','HERE/"'+wn+'"');
  b=once(b,"p196-eight-exterior-union93-project-closure-v1","p196-five-exterior-union93-project-closure-v1");
  b=once(b,'project["old_module_count"]==93 and project["new_module_count"]==8','project["old_module_count"]==93 and project["new_module_count"]==5');
  b=once(b,'project["new_endpoint_count"]==8 and project["new_native_stages"]==24','project["new_endpoint_count"]==5 and project["new_native_stages"]==15');
  b=once(b,"p196-eight-source-review-schema-allowlist-v1","p196-five-source-review-schema-allowlist-v1");
  const a='assert schemas["allowed"]==["p196-independent-source-api-review-v1","p196-genuine-source-api-review-v1"]',
   n='assert schemas["allowed"]=='+JSON.stringify(schemas.allowed);
  if(a!==n)b=once(b,a,n);
  return once(b,'assert 0<=index<len(EXPECTED_MODULES)==8','assert 0<=index<len(EXPECTED_MODULES)==5');
 });
 block("NativeGate",b=>{
  b=once(b,'len(self.receipts)==24 and len(self.accepted)==8','len(self.receipts)==15 and len(self.accepted)==5');
  b=once(b,'"modules":self.accepted,"endpoint_count":8,"explicit_imported_types":8,','"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5,');
  return once(b,'"strict_compilations":8,"official_same_object_replays":8,"native_processes":24,','"strict_compilations":5,"official_same_object_replays":5,"native_processes":15,');
 });
 wf("title","name: Verify eight exterior modules against 93 restored accepted providers","name: Verify five exterior modules against 93 restored accepted providers");
 wf("concurrency","group: p196-serotine95-eight-exterior-union93","group: p196-serotine95-five-exterior-union93");
 wf("preflight-label","name: Check eight reviewed modules, eight endpoints and 93 accepted providers","name: Check five reviewed modules, five endpoints and 93 accepted providers");
 wf("native-label","name: Eight strict compiles, official same-object replays and eight full-type imported audits","name: Five strict compiles, official same-object replays and five full-type imported audits");
 wf("executable-paths",workflow,workflow.replaceAll(base.source_prefix,prefix).replaceAll("prepare_eight_union93_gate.py",cn));
 files[cn]=controller;files[wn]=workflow;
 const before=R.blocks(base.controller),after=R.blocks(controller),changed=[],unchanged=[];
 for(const b of after.list){const a=before.list.find(x=>x.name===b.name);if(!a)throw Error("Added callable");(a.body===b.body?unchanged:changed).push(b.name);}
 if(!R.same(changed,["load_scope","bind_control_review","preflight","NativeGate"]))throw Error("Unexpected callable delta");
 const roles={};
 for(const [role,item]of Object.entries(base.contract.roles)){
  let n=item.path.slice(base.source_prefix.length+1);
  if(n==="prepare_eight_union93_gate.py")n=cn;if(n==="research-serotine95-eight-exterior-union93.yml.txt")n=wn;
  if(typeof files[n]!=="string")throw Error("Missing role "+role);roles[role]={path:prefix+"/"+n,...H(files[n])};
 }

 files["FUNCTION_BINDINGS.json"]=J({schema:"p196-five-runtime-function-bindings-v1",
  baseline_source_core:base.source_core,baseline_read_at:input.retirement.sha,
  baseline_controller:H(base.controller),current_controller:H(controller),
  changed_controller_callables:changed,unchanged_controller_callables:unchanged,
  callables:after.list.map(x=>({name:x.name,before:H(before.list.find(b=>b.name===x.name).body),after:H(x.body),changed:changed.includes(x.name)})),
  strict_native_stage_body_unchanged:true,prepare_whole_body_unchanged:true,source_qualified_print_guard_unchanged:true,provider93_restoration_unchanged:true});
 files["CONTROL_DELTA.json"]=J({schema:"p196-five-runtime-control-delta-v1",baseline_source_core:base.source_core,
  baseline_read_at:input.retirement.sha,actual_data_snapshot:binding.snapshot_commit,
  controller_before:H(base.controller),controller_after:H(controller),workflow_before:H(base.workflow),workflow_after:H(workflow),
  frames,changed_callables:changed,unchanged_callables:unchanged,reader_frames:input.reader_frames,
  mathematical_source_changes_in_gate:0,selected_provider_identity_changes:0,original_provider_count:93,source_object_files:186,
  legacy_modules:6,legacy_grafts:111,strict_native_stage_body_unchanged:true,resource_and_checker_guards_unchanged:true});
 files["CONTROL_REVIEW_CONTRACT.json"]=J({schema:"p196-five-exterior-union93-review-contract-v1",
  required_report_schema:"p196-five-exterior-union93-control-review-v1",required_status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",
  reviewed_commit:null,source_identity_binding_pending:true,new_module_count:5,new_endpoint_count:5,old_module_count:93,new_native_stages:15,
  legacy_module_count:6,legacy_graft_count:111,target_descriptor_sha256:descriptor,required_literals:base.contract.required_literals,
  required_positive_fields:["checks_passed"],required_nonempty_fields:["reviewer"],roles,
  freeze_fields:["status","source_commit","activation_base","root_control_review","independent_control_review"],
  controls_required:["root","independent"],distinct_reviewer_strings_required:true,current_approval:false,
  actual_preceding_retirement:input.retirement.sha,actual_data_snapshot:binding.snapshot_commit,exact_source_repair:input.source_repair,
  current_root_control:null,current_independent_control:null,activation_base:null,
  review_requirements:[
   "Authenticate the fixed original target indexes3 through7, five exact current source/audit/review pairs and full types.",
   "The measured1439 source is the actual two-byte local-let repair; all audits and the other four source versions are unchanged.",
   "Inspect four changed whole controller blocks and reversible global/workflow frames.",
   "Preserve whole prepare, all93 accepted provider rows,91+2 restoration programs,186 context files and old6/111 grafts.",
   "Verify cache globals and exact historical mappings; original16 opaque members and16 saved logs remain unread during preparation.",
   "Preserve strict native stages, resources, official checker and all full imported audits.",
   "Exclude the newly accepted EIGHT3 from selected targets and from the preserved93-provider union.",
   "Require fresh Root and independent controls before any freeze or ref action."
  ],
  author_disclosure:{runtime_preparer:"Incoming",source_repair_author:"Root",current_source_reviewer:"R126",
   prior_EIGHT_control_findings:"Historical evidence only; fresh current controls required"}});
 files["RESTORATION_CONTRACT.json"]=J({...JSON.parse(base.restoration_contract),schema:"p196-five-union93-restoration-contract-v1",
  status:"UNCHANGED_VERIFIED_PROVIDER93_RESTORATION_SOURCE",fixed_provider_count:93,fixed_source_object_files:186,
  changed_restorer_bytes:0,accepted_EIGHT3_added:false});
 files["RESTORATION_DELTA.json"]=J({schema:"p196-five-union93-restoration-delta-v1",
  unchanged_programs:Object.fromEntries(["original_provider.py","restore_original_members.py","restore_union91.py","restore_existing_git2.py"].map(n=>[n,H(files[n])])),
  unchanged_plans:Object.fromEntries(["PROVIDER_UNION.json","PROVIDER_UNION93.json","EXTRA_PROVIDER_RESTORATION_PLAN.json"].map(n=>[n,H(files[n])])),
  base_provider_count:91,extra_existing_git_count:2,complete_provider_count:93,complete_source_object_files:186,
  old_mapping_and_prepare_body_unchanged:true,opaque_payload_reads:0,original_endpoint_requests:0,accepted_proof_replays:0});

 files["READINESS.json"]=J({schema:"p196-five-runtime-readiness-v1",status:"PREPARED_INACTIVE_CURRENT_SOURCE_CONTROLS_PENDING",
  current_runtime_commit:null,source_identity_binding_pending:true,actual_preceding_retirement:input.retirement.sha,
  actual_data_snapshot:binding.snapshot_commit,selected_modules:modules,full_endpoints:5,new_native_stages:15,
  import_only_providers:93,source_object_files:186,source_api_reviews_complete:true,restoration_source_unchanged:true,
  source_qualified_print_guard_preserved:true,cache_addresses:JSON.parse(files["GIT_ORIGIN_CACHE_MANIFEST.json"]).entries.length,
  current_root_control:null,current_independent_control:null,activation_base:null,
  blockers:["Actual current core must be bound and receive fresh Root and independent control reviews."],
  native_executions:0,original_endpoint_requests:0,opaque_payload_reads:0,ref_mutations:0});
 files["CHECKPOINT.md"]="# Inactive remaining FIVE on the original93 provider context\n\nThe selected original EIGHT indexes are3 through7, in their original order. Only FourteenThreeNine uses the measured two-byte local-let repair. The other four source versions and all five literal audits remain exact.\n\nThe93 accepted providers,186 context files,91+2 restoration, original official checker, strict flags, process/resource limits and whole prepare function are preserved. The three modules accepted in the preceding EIGHT run are excluded from this selection and are not added as providers.\n\nThe original outcome is bound by actual retirement metadata. Complete files and forward/inverse frames reproduce all source, cache and control changes. Current control approval, activation and native outcome remain pending.\n";
 return {files,frames,descriptor,roles,changed,unchanged};
}

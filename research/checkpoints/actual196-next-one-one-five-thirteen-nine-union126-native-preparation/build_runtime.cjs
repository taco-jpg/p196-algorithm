"use strict";
function buildNextReturnChain(input,H,U){
  const {baseline:B,sourceFiles:S,dataFiles:D,cacheBindingBody,baselineContract:C,prefix,baselinePrefix,dataCommit}=input;
  const J=x=>JSON.stringify(x,null,2)+"\n",copy=x=>JSON.parse(JSON.stringify(x)),assert=(x,m)=>{if(!x)throw Error(m);};
  const memo=new Map(),pin=s=>{if(!memo.has(s))memo.set(s,H(s));return memo.get(s);};
  const old=B["prepare_next_history_gate.py"],targets=JSON.parse(S["TARGET_AUTHORITY_BINDINGS.json"]).targets;
  const oldControls=U.pyJSON(U.pyAssignment(old,"CONTROL_FILES").raw),oldExec=U.pyJSON(U.pyAssignment(old,"EXECUTABLE_INPUT_FILES").raw);
  const oldReview="source-reviews/OneSixFourteenEightReturnObstruction/COMBINED_REVIEW.json";
  const reviews=targets.map(t=>t.original_source_review.local_file);
  const mapFiles=a=>a.flatMap(n=>n===oldReview?reviews:[n]);
  const controls=mapFiles(oldControls),execFiles=mapFiles(oldExec),files={};
  for(const n of new Set([...controls,...execFiles,...Object.values(C.roles).map(v=>v.path.slice(baselinePrefix.length+1))]))if(B[n]!==undefined)files[n]=B[n];
  Object.assign(files,S,D);delete files[oldReview];
  files["ORIGIN_CACHE_BINDING.json"]=cacheBindingBody;
  const helperFrames=[
    {id:"current-module-description",before:'"""Exact current-source and reviewed-snapshot contracts for the fixed two-module gate."""',after:'"""Exact source and reviewed-snapshot contracts for the three-module return-chain gate."""',count:1},
    {id:"current-schema",before:"p196-next-two-source-review-schema-allowlist-v1",after:"p196-next-three-source-review-schema-allowlist-v1",count:1}
  ];
  const readerFrames=[
    {id:"current-cache-prefix",before:'CACHE_PREFIX = "'+baselinePrefix+'/origin-cache"',after:'CACHE_PREFIX = "'+prefix+'/origin-cache"',count:1},
    {id:"current-cache-counts",before:"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 481, 101, 46",after:"ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 490, 109, 46",count:1}
  ];
  function apply(text,frames){for(const f of frames){assert(text.split(f.before).length-1===f.count,"frame count "+f.id);text=text.split(f.before).join(f.after);}return text;}
  function inverse(text,frames){for(const f of [...frames].reverse()){assert(text.split(f.after).length-1===f.count,"inverse count "+f.id);text=text.split(f.after).join(f.before);}return text;}
  files["source_review_contract.py"]=apply(B["source_review_contract.py"],helperFrames);
  files["git_origin_cache.py"]=apply(B["git_origin_cache.py"],readerFrames);
  const allow=JSON.parse(S["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);allow.schema="p196-next-three-source-review-schema-allowlist-v1";files["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]=J(allow);
  const inventory=JSON.parse(S["FULL_TYPE_INVENTORY.json"]);inventory.schema="p196-next-three-complete-type-inventory-v1";files["FULL_TYPE_INVENTORY.json"]=J(inventory);
  const scope=JSON.parse(B["scope.json"]);
  Object.assign(scope,{schema:"p196-next-three-nongrowing-return-chain-fixed-scope-v1",status:"PREPARED_CURRENT_CONTROLS_PENDING",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:3,new_endpoint_count:14,new_native_stages:9,source_intake_final:"cd58e880c2001273caedb0bb39d02e4ce501fad9",actual_data_snapshot:dataCommit,actual_data_binding:dataCommit,origin_cache_snapshot_binding_pending:false,restoration_source_core:"61ca8711436764f3a547111ef92cff96b2f1cb18",current_source_genuine_finals:targets.map(t=>t.source_review_final),current_retained_pool:124,selected_retained_provider_subset:124,prospective_selected_provider_count:127,task33_selected_or_imported:false,task33_acceptance_separate:true,provider_pool_decision_pending:false,provider_append_required:false,provider_append_binding:null});
  delete scope.task33_status;delete scope.task33_required_by_selected_targets;
  files["scope.json"]=J(scope);
  const authority=JSON.parse(S["TARGET_AUTHORITY_BINDINGS.json"]);Object.assign(authority,{status:"CURRENT_SOURCE_API_TYPES_BOUND",prospective_provider_decision_pending:false,task33_current_status:"SEPARATE_ACCEPTED_AUTHORITY_EXCLUDED_FROM_SELECTED124",current_retained_provider_count:124,prospective_selected_provider_count:127,provider_append_required:false,full_type_inventory:inventory,qualification:"Exact current source/audit/genuine bytes select Task19, Task26 and Task42. Their import closure is contained in the retained124 subset plus preceding selected targets. Separately accepted Task33 is neither selected nor imported. All three current source genuines are source/API authority only; new native acceptance remains pending."});
  files["TARGET_AUTHORITY_BINDINGS.json"]=J(authority);
  const inputPins=U.pyJSON(U.pyAssignment(old,"INPUT_PINS").raw);
  for(const n of Object.keys(inputPins)){assert(typeof files[n]==="string","input missing "+n);inputPins[n]=pin(files[n]);}
  const frames=[];let controller=old;
  function replace(id,b,a,count=1){const f={id,before:b,after:a,count};controller=apply(controller,[f]);frames.push(f);}
  function assignment(name,value){replace("constant."+name,U.pyAssignment(controller,name).whole,name+"="+JSON.stringify(value,null,1));}
  replace("module-description",'"""One repaired return-cut module over 124 import-only providers; actual Task32 receiving is required."""','"""Three reviewed return-chain modules over the exact124 import-only provider subset."""');
  assignment("SOURCE_PACKET",prefix);assignment("EXPECTED_MODULES",targets.map(t=>t.module));assignment("EXPECTED_ENDPOINTS",targets.flatMap(t=>t.endpoints));assignment("TARGET_DESCRIPTOR_SHA",pin(U.canonical(targets)).sha256);assignment("INPUT_PINS",inputPins);assignment("CONTROL_FILES",controls);assignment("EXECUTABLE_INPUT_FILES",execFiles);
  for(const [b,a]of [
    ["p196-next-one-union124-fixed-scope-v1","p196-next-three-nongrowing-return-chain-fixed-scope-v1"],
    ["p196-next-one-union124-control-review-v1","p196-next-three-nongrowing-return-chain-control-review-v1"],
    ["p196-next-one-union124-project-closure-v1","p196-next-three-nongrowing-return-chain-project-closure-v1"],
    ["p196-next-two-source-review-schema-allowlist-v1","p196-next-three-source-review-schema-allowlist-v1"],
    ['scope["new_module_count"]==1 and scope["new_endpoint_count"]==4','scope["new_module_count"]==3 and scope["new_endpoint_count"]==14'],
    ['scope["old_module_count"]==scope["provider_union_count"]==124 and scope["new_native_stages"]==3','scope["old_module_count"]==scope["provider_union_count"]==124 and scope["new_native_stages"]==9'],
    ["BLOCKED: fixed NEXT1 scope is not frozen","BLOCKED: fixed NEXT3 return-chain scope is not frozen"],
    ['review["new_module_count"]==1 and review["new_endpoint_count"]==4','review["new_module_count"]==3 and review["new_endpoint_count"]==14'],
    ['review["old_module_count"]==124 and review["new_native_stages"]==3','review["old_module_count"]==124 and review["new_native_stages"]==9'],
    ['project["old_module_count"]==124 and project["new_module_count"]==1','project["old_module_count"]==124 and project["new_module_count"]==3'],
    ['project["new_endpoint_count"]==4 and project["new_native_stages"]==3','project["new_endpoint_count"]==14 and project["new_native_stages"]==9'],
    ['full_inventory["new_module_count"]==1 and full_inventory["new_endpoint_count"]==4','full_inventory["new_module_count"]==3 and full_inventory["new_endpoint_count"]==14'],
    ["assert 0<=index<len(EXPECTED_MODULES)==1","assert 0<=index<len(EXPECTED_MODULES)==3"],
    ["assert len(self.receipts)==3 and len(self.accepted)==1","assert len(self.receipts)==9 and len(self.accepted)==3"],
    ['"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4,\n            "strict_compilations":1,"official_same_object_replays":1,"native_processes":3,','"modules":self.accepted,"endpoint_count":14,"explicit_imported_types":14,\n            "strict_compilations":3,"official_same_object_replays":3,"native_processes":9,']
  ])replace("bounded."+frames.length,b,a);
  files["prepare_next_history_gate.py"]=controller;
  const workflowFrames=[
    {id:"packet-paths",before:baselinePrefix,after:prefix,count:21},
    {id:"display-title",before:"Verify one return-cut module against 124 restored accepted providers",after:"Verify three return-chain modules against 124 restored accepted providers",count:1},
    {id:"display-preflight",before:"Check one reviewed module, four endpoints and 124 accepted providers",after:"Check three reviewed modules, fourteen endpoints and 124 accepted providers",count:1},
    {id:"display-native",before:"One strict compile, official same-object replay and four full-type imported audits",after:"Three strict compiles, official same-object replays and fourteen full-type imported audits",count:1}
  ];
  files["research-serotine95-next-history.yml.txt"]=apply(B["research-serotine95-next-history.yml.txt"],workflowFrames);
  assert(inverse(controller,frames)===old,"complete controller inverse");
  assert(inverse(files["source_review_contract.py"],helperFrames)===B["source_review_contract.py"],"helper inverse");
  assert(inverse(files["git_origin_cache.py"],readerFrames)===B["git_origin_cache.py"],"reader inverse");
  assert(inverse(files["research-serotine95-next-history.yml.txt"],workflowFrames)===B["research-serotine95-next-history.yml.txt"],"workflow inverse");
  const blocks0=U.receiverBlocks(old),blocks1=U.receiverBlocks(controller),methods0=U.methods(old),methods1=U.methods(controller);
  assert(Object.keys(blocks0).length===28&&Object.keys(methods0).length===7,"baseline methods");
  const callableLedger=Object.keys(blocks0).map(name=>({name,before:pin(blocks0[name]),after:pin(blocks1[name]),literal:blocks0[name]===blocks1[name]}));
  const methodLedger=Object.keys(methods0).map(name=>({name,before:pin(methods0[name]),after:pin(methods1[name]),literal:methods0[name]===methods1[name]}));
  assert(blocks0.prepare===blocks1.prepare&&methods0.stage===methods1.stage,"literal restoration/stage");
  assert(callableLedger.filter(x=>x.literal).length===24&&methodLedger.filter(x=>x.literal).length===6,"bounded function delta");
  files["FUNCTION_BINDINGS.json"]=J({schema:"p196-next-three-return-chain-function-bindings-v1",baseline_commit:"61ca8711436764f3a547111ef92cff96b2f1cb18",baseline_controller:pin(old),current_controller:pin(controller),top_level_callables:callableLedger,native_methods:methodLedger,literal_top_level:24,literal_native_methods:6,native_stage:pin(methods1.stage),prepare:pin(blocks1.prepare),resources_literal:true,restoration_programs_literal:true});
  const programs=[
    {file:"prepare_next_history_gate.py",before:pin(old),after:pin(controller),frames},
    {file:"git_origin_cache.py",before:pin(B["git_origin_cache.py"]),after:pin(files["git_origin_cache.py"]),frames:readerFrames},
    {file:"source_review_contract.py",before:pin(B["source_review_contract.py"]),after:pin(files["source_review_contract.py"]),frames:helperFrames},
    {file:"research-serotine95-next-history.yml.txt",before:pin(B["research-serotine95-next-history.yml.txt"]),after:pin(files["research-serotine95-next-history.yml.txt"]),frames:workflowFrames}
  ];
  files["PROGRAM_DELTA.json"]=J({schema:"p196-next-three-return-chain-program-delta-v1",baseline:{commit:"61ca8711436764f3a547111ef92cff96b2f1cb18",prefix:baselinePrefix},current_prefix:prefix,programs,complete_forward_inverse:true,scope:{new_modules:3,new_endpoints:14,new_native_stages:9,old_providers:124,prospective_selected_providers:127},qualification:"Only target/count/schema constants, seven input pins, cache-prefix/count constants and four scoped native-count conditions change. The whole prepare restoration body, strict stage and old-provider guards remain literal."});
  const contract=copy(C);Object.assign(contract,{schema:"p196-next-three-nongrowing-return-chain-review-contract-v1",required_report_schema:"p196-next-three-nongrowing-return-chain-control-review-v1",reviewed_commit:null,source_identity_binding_pending:true,new_module_count:3,new_endpoint_count:14,new_native_stages:9,target_descriptor_sha256:pin(U.canonical(targets)).sha256,current_approval:null,future_activation_base:null,actual_data_core:dataCommit,actual_installer_core:null,source_intake_baseline:"cd58e880c2001273caedb0bb39d02e4ce501fad9",current_source_genuine_finals:targets.map(t=>t.source_review_final),current_source_genuine_reports:targets.map(t=>t.original_source_review),restoration_runtime_baseline:"61ca8711436764f3a547111ef92cff96b2f1cb18",status:"ACTUAL_EXECUTABLE_SOURCE_IDENTITY_BINDING_PENDING",author_disclosure:"native117_retry authors this current three-target runtime adaptation. V1 authored the corrected61ca baseline. Earlier focused runtime review does not constitute approval of this new source.",review_requirements:["Exactly Task19, Task26 and Task42:3 modules,14 full endpoints,9 native stages over a selected124-provider subset; prospective selected127.","All current original source/audit and three genuine report authorities, four full/raw maps and exact imported-type counts remain intact.","Every124 seven-field project projection equals the unchanged union124 row;127 graph nodes and244 edges equal imports filtered to P196 names.","All inherited restoration callables and the full prepare body remain literal; accepted providers are import-only.","Current490-address cache preserves481 prior mappings except destination and appends exactly9 ordinary mappings from8 origins;46 opaque members remain metadata-linked.","Actual reader/controller/allowlist schema and status checks must agree with all current metadata; no predicate is weakened.","All28 top-level callable bodies,7 native methods and exact5290-byte stage are accounted for by the reversible program delta.","Two distinct non-author current controls must bind the actual source core and all72 runtime roles before Root freezes the five allowed fields."],roles:{}});
  delete contract.superseded_controls;
  for(const [role,v]of Object.entries(C.roles)){const name=v.path.slice(baselinePrefix.length+1);assert(files[name]!==undefined,"role missing "+name);contract.roles[role]={path:prefix+"/"+name,...pin(files[name])};}
  files["CONTROL_REVIEW_CONTRACT.json"]=J(contract);
  const restorers=Object.keys(B).filter(n=>/^restore_.*\.py$/.test(n)).sort();
  files["RESTORATION_CONTRACT.json"]=J({schema:"p196-retained124-literal-restoration-contract-v1",status:"EXACT_RETAINED124_ALREADY_RECEIVED",baseline_commit:"61ca8711436764f3a547111ef92cff96b2f1cb18",provider_union:pin(B["PROVIDER_UNION124.json"]),provider_count:124,source_object_files:248,prepare_body:pin(blocks1.prepare),restorers:Object.fromEntries(restorers.map(n=>[n,pin(B[n])])),validator:pin(B["validate_received_originals.py"]),new_receiver_required:false,old_module_builds:0,old_module_replays:0,original_requests:0,qualification:"All previously accepted providers are restored from the same verified original carriers. All historical contexts, stage records, direct dependency identities and resource caps remain exact. Separately accepted Task33 is outside this selected124 subset."});
  files["RESTORATION_DELTA.json"]=J({schema:"p196-retained124-zero-restoration-delta-v1",baseline_commit:"61ca8711436764f3a547111ef92cff96b2f1cb18",changed_restoration_functions:[],all_restorer_files_literal:restorers,prepare_body_literal:true,validator_literal:true,provider_union_rows_literal:124,source_object_files:248});
  files["INHERITANCE.json"]=J({schema:"p196-next-three-return-chain-current-inheritance-v1",status:"EXECUTABLE_CORE_PREPARED_CURRENT_CONTROLS_PENDING",current_prefix:prefix,baseline_runtime:"61ca8711436764f3a547111ef92cff96b2f1cb18",baseline_author_final:"47a4a87c109240e6c789537c70270e239d164563",source_api_subset_final:"cd58e880c2001273caedb0bb39d02e4ce501fad9",actual_data:dataCommit,current_controller:pin(controller),native_stage:pin(methods1.stage),new_module_count:3,new_endpoint_count:14,new_native_stages:9,selected_retained_provider_count:124,prospective_selected_module_count:127,cache_addresses:490,cache_origins:109,cache_opaque:46,all124_provider_rows_literal:true,all_restorers_literal:true,task33_excluded:true,activation_allowed:false});
  files["READINESS.json"]=J({schema:"p196-next-three-return-chain-readiness-v1",status:"ACTUAL_EXECUTABLE_SOURCE_IDENTITY_BINDING_PENDING",source_commit:null,source_identity_binding_pending:true,current_control_reviews_complete:false,activation_allowed:false,source_reviews_complete:true,received_provider_count:124,new_module_count:3,new_endpoint_count:14,new_native_stages:9,prospective_selected_module_count:127,actual_data:dataCommit,cache:{addresses:490,origins:109,opaque:46},original_requests:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0});
  files["PREPARATION_STATE.json"]=J({schema:"p196-nongrowing-return-chain-preparation-state-v1",status:"EXECUTABLE_CORE_PREPARED_IDENTITY_AND_CURRENT_CONTROLS_PENDING",activation_ready:false,baseline_source:"61ca8711436764f3a547111ef92cff96b2f1cb18",baseline_author_final:"47a4a87c109240e6c789537c70270e239d164563",source_api_subset_final:"cd58e880c2001273caedb0bb39d02e4ce501fad9",selected_retained_providers:124,new_modules:3,new_endpoints:14,new_native_stages:9,prospective_selected_providers:127,task33_selected_or_imported:false,provider_append_required:false,actual_data:dataCommit,current_control_reviews:null,scope_freeze:null,original_requests:0,original_parser_invocations:0,artifact_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_processes:0,ref_mutations:0});
  files["CHECKPOINT.md"]="# Task19 → Task26 → Task42 native preparation\n\nThis immutable source packet selects three reviewed modules, fourteen full endpoints and nine new strict native stages over the exact retained124 dependency subset. The prospective selected set has127 modules. Separately accepted Task33 is not selected, imported or appended.\n\nThe corrected61ca runtime supplies all original-provider restoration and strict resource controls. The full prepare body and5290-byte NativeGate.stage body remain literal. PROGRAM_DELTA.json gives complete reversible frames for the controller, cache adapter, source-review adapter and workflow candidate. Current source identity and two non-author controls are required before Root activation. This packet performs no native, accepted-proof, original, parser, archive or ref operation.\n";
  const metadataPairs=[];
  for(const n of ["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json","ORIGIN_CACHE_BINDING.json"]){const before=JSON.parse(B[n]),after=JSON.parse(files[n]),f=U.diffJson(before,after),orders=U.objectOrders(before,after);assert(J(U.restoreOrders(U.applyFrames(before,f),orders))===files[n],"whole JSON forward "+n);assert(J(U.restoreOrders(U.applyFrames(after,f,true),orders,true))===B[n],"whole JSON inverse "+n);metadataPairs.push({file:n,before:pin(B[n]),after:pin(files[n]),frames:f,object_key_orders:orders});}
  files["CONTROL_DELTA.json"]=J({schema:"p196-next-three-return-chain-control-delta-v1",baseline_commit:"61ca8711436764f3a547111ef92cff96b2f1cb18",baseline_prefix:baselinePrefix,current_prefix:prefix,program_delta_file:"PROGRAM_DELTA.json",metadata_pairs:metadataPairs,cache_delta:{baseline_manifest:pin(B["GIT_ORIGIN_CACHE_MANIFEST.json"]),current_manifest:pin(files["GIT_ORIGIN_CACHE_MANIFEST.json"]),inherited_mappings:481,new_ordinary_mappings:9,new_origins:8,opaque_mappings:46,old_mappings_literal_except_cache_prefix:true},source_api_subset:"cd58e880c2001273caedb0bb39d02e4ce501fad9",source_or_audit_changes:0,provider_row_changes:0,complete_inverses_verified:true});
  const sm=JSON.parse(S["SOURCE_MANIFEST.json"]);sm.files=Object.fromEntries(Object.keys(sm.files).map(n=>[n,pin(files[n])]));sm.file_count=Object.keys(sm.files).length;files["SOURCE_MANIFEST.json"]=J(sm);
  const checks=[
    {name:"controller-full-inverse",pass:inverse(controller,frames)===old},
    {name:"helper-full-inverse",pass:inverse(files["source_review_contract.py"],helperFrames)===B["source_review_contract.py"]},
    {name:"reader-full-inverse",pass:inverse(files["git_origin_cache.py"],readerFrames)===B["git_origin_cache.py"]},
    {name:"workflow-full-inverse",pass:inverse(files["research-serotine95-next-history.yml.txt"],workflowFrames)===B["research-serotine95-next-history.yml.txt"]},
    {name:"whole-prepare-literal",pass:blocks0.prepare===blocks1.prepare},
    {name:"strict5290-stage-literal",pass:methods0.stage===methods1.stage&&pin(methods1.stage).bytes===5290},
    {name:"all124-provider-union-bytes-literal",pass:files["PROVIDER_UNION124.json"]===B["PROVIDER_UNION124.json"]},
    {name:"controller-input-pin-count69",pass:Object.keys(inputPins).length===69},
    {name:"current-contract-role-count72",pass:Object.keys(contract.roles).length===72}
  ];
  for(const[n,p]of Object.entries(inputPins))checks.push({name:"input-pin:"+n,pass:JSON.stringify(pin(files[n]))===JSON.stringify(p)});
  const project=JSON.parse(files["PROJECT_CLOSURE.json"]),union=JSON.parse(files["PROVIDER_UNION124.json"]),keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
  for(let i=0;i<124;i++)checks.push({name:"provider-projection:"+i,pass:U.canonical(project.old_modules[i])===U.canonical(Object.fromEntries(keys.map(k=>[k,union.providers[i][k]])))});
  let seen=new Set(),edgeCount=0;for(const node of [...project.old_modules,...project.new_modules]){const deps=node.imports.filter(n=>n.startsWith("P196."));edgeCount+=deps.length;checks.push({name:"filtered-adjacency:"+node.module,pass:JSON.stringify(project.project_edges[node.module])===JSON.stringify(deps)&&deps.every(d=>seen.has(d))});seen.add(node.module);}
  checks.push({name:"exact127-nodes244-edges",pass:seen.size===127&&edgeCount===244});
  assert(checks.every(c=>c.pass),"prepublication source check failed");
  files["AUTHOR_CHECKS.json"]=J({schema:"p196-next-three-return-chain-core-author-checks-v1",status:"SOURCE_ONLY_CHECKS_PASS_CURRENT_CONTROLS_PENDING",checks_passed:checks.length,checks_failed:0,checks,old_arithmetic_suites_replayed:0,source_author:"native117_retry",native_processes:0,original_requests:0});
  for(const n of controls)assert(files[n]!==undefined,"control file missing "+n);
  return{files,programs,frames,inputPins,contract,scope,checks,controls,execFiles,callableLedger,methodLedger,physicalGrafts:JSON.parse(B["ORIGINAL_GIT_BINDINGS.json"]).grafts,changedInputPins:Object.keys(inputPins).filter(n=>JSON.stringify(inputPins[n])!==JSON.stringify(U.pyJSON(U.pyAssignment(old,"INPUT_PINS").raw)[n]))};
}
module.exports={buildNextReturnChain};

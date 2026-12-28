"use strict";
function buildCarryRetry(I,H,U){
 const clone=x=>JSON.parse(JSON.stringify(x)),pretty=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const F={...I.baseline},checks=[],C=(name,pass)=>{checks.push({name,pass:pass===true});if(!pass)throw Error(name);};
 const P=I.prefix,oldScope=JSON.parse(I.baseline["scope.json"]),scope=clone(oldScope),targets=scope.targets;
 const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
 const sourceFrames=[],sourceAPIs=[];
 for(let i=0;i<3;i++){
  const t=targets[i],a=I.authorBindings.modules[i],review=JSON.parse(I.reviews[i].body);
  C("current module order "+i,t.module===a.module&&t.module===review.module&&eq(t.endpoints,a.endpoints)&&eq(t.endpoints,review.endpoints));
  const localSource=t.source_path.slice(P.length+1),localAudit=t.audit_path.slice(P.length+1),oldSource=F[localSource],newSource=I.sources[i].body,audit=F[localAudit];
  C("actual source pin "+i,eq(H(newSource),{bytes:a.source.bytes,sha256:a.source.sha256,git_blob:a.source.git_blob}));
  C("literal original audit "+i,eq(H(audit),{bytes:a.audit.bytes,sha256:a.audit.sha256,git_blob:a.audit.git_blob})&&a.audit.commit===t.audit_origin_commit&&a.audit.path===t.audit_origin_path);
  let start=0;while(start<oldSource.length&&oldSource[start]===newSource[start])start++;
  let end=0;while(end<oldSource.length-start&&oldSource.at(-1-end)===newSource.at(-1-end))end++;
  const before=oldSource.slice(start,oldSource.length-end),after=newSource.slice(start,newSource.length-end);
  C("sole source carry frame "+i,oldSource.slice(0,start)+after+oldSource.slice(oldSource.length-end)===newSource&&H(newSource).bytes-H(oldSource).bytes===87&&after.includes("haCases"));
  sourceFrames.push({module:t.module,local_file:localSource,offset:start,before,after,common_suffix_chars:end,before_pin:H(oldSource),after_pin:H(newSource)});
  const api=U.extractNative119(newSource,audit,t.module),oldAPI=U.extractNative119(oldSource,audit,t.module);
  for(const role of maps){C("complete unchanged "+role+" "+i,eq(api[role],oldAPI[role])&&eq(api[role],a[role])&&eq(api[role],review[role]));}
  C("current full public count "+i,api.public_names.length===t.endpoints.length&&api.example_count===t.endpoints.length&&eq(api.public_names,t.endpoints));
  for(const name of Object.keys(oldAPI.blocks))if(name!=="two_eleven_growing_second_scalar")
    C("literal unaffected declaration "+t.module+"."+name,oldAPI.blocks[name]===api.blocks[name]);
  C("standard genuine status/schema "+i,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.checks_passed>0);
  C("strict current origin aliases "+i,review.reviewed_commit===a.source.commit&&review.source_origin===a.source.commit&&review.audit_origin===a.audit.commit);
  for(const role of ["source","audit"]){const origin=a[role],entry=review[role];C("genuine full "+role+" "+i,entry.path===origin.path&&entry.bytes===origin.bytes&&entry.sha256===origin.sha256&&(entry.git_blob||entry.git_blob_sha1)===origin.git_blob);}
  C("exact numeric endpoint admission "+i,typeof review.explicit_imported_types==="number"&&review.explicit_imported_types===t.endpoints.length);
  const sourcePin=H(newSource),r=I.reviews[i].origin;
  Object.assign(t,{source_origin_commit:a.source.commit,source_origin_path:a.source.path,source_bytes:sourcePin.bytes,source_sha256:sourcePin.sha256,source_git_blob:sourcePin.git_blob,review_snapshot_commit:a.source.commit,review_snapshot_files:{},source_review_final:I.genuineFinal,original_source_review:{...r,local_file:t.original_source_review.local_file}});
  F[localSource]=newSource;F[t.original_source_review.local_file]=I.reviews[i].body;
  sourceAPIs.push({module:t.module,source:a.source,audit:a.audit,review:r,explicit_imported_types:t.endpoints.length,...Object.fromEntries(maps.map(k=>[k,api[k]]))});
 }
 F["scope.json"]=pretty(scope);
 const allow=JSON.parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]);for(const t of targets)allow.reviewed_snapshot_commit_per_module[t.module]=t.review_snapshot_commit;
 F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]=pretty(allow);
 C("source adapter untouched",F["source_review_contract.py"]===I.baseline["source_review_contract.py"]);
 C("exact schema triple",allow.schema==="p196-next-three-source-review-schema-allowlist-v1"&&F["source_review_contract.py"].includes(allow.schema)&&F["prepare_next_history_gate.py"].includes(allow.schema));
 F["GIT_ORIGIN_CACHE_MANIFEST.json"]=I.manifestBody;F["DATA_READINESS.json"]=I.dataReadiness;
 const cb=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]);Object.assign(cb,{snapshot_commit:I.data.commit,snapshot_tree:I.data.tree,snapshot_cache_tree:I.data.cache_tree,manifest_origin:{commit:I.data.commit,path:P+"/GIT_ORIGIN_CACHE_MANIFEST.json",...H(I.manifestBody)},snapshot_actual_metadata:I.data.metadata,snapshot_cache_path_chain:I.data.cache_path_chain,address_count:496,original_api_commit_count:111});
 cb.qualification="Actual current DATA binds496 addresses/111 origins/46 opaque entries. All490 prior mappings and109 origin records are literal; six ordinary repaired source/current genuine addresses are appended. Selected provider subset124 and all original audits/restorers remain literal. No original, saved-log, opaque body, proof replay or native operation occurred.";
 F["ORIGIN_CACHE_BINDING.json"]=pretty(cb);
 const readerBefore="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 490, 109, 46",readerAfter="ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 496, 111, 46";
 C("single reader constant frame",F["git_origin_cache.py"].split(readerBefore).length===2);F["git_origin_cache.py"]=F["git_origin_cache.py"].replace(readerBefore,readerAfter);
 const controller=F["prepare_next_history_gate.py"],oldPins=U.pyJSON(U.pyAssignment(controller,"INPUT_PINS").raw),pins=clone(oldPins);
 const inputChanges=[];for(const name of Object.keys(pins)){const pin=H(F[name]);if(!eq(pin,pins[name])){inputChanges.push(name);pins[name]=pin;}}
 C("exact four changed runtime input pins",eq(inputChanges,["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]));
 C("all69 runtime input roles retained",Object.keys(pins).length===69);
 const oldPinRaw=U.pyAssignment(controller,"INPUT_PINS").raw;C("literal old pin serialization",oldPinRaw===JSON.stringify(oldPins,null,1));
 const targetHash=H(U.canonical(targets)).sha256,oldTargetRaw=U.pyAssignment(controller,"TARGET_DESCRIPTOR_SHA").raw;
 C("baseline target descriptor binding",oldTargetRaw===JSON.stringify(H(U.canonical(oldScope.targets)).sha256));
 const programs={controller:[{id:"four_input_pins",before:oldPinRaw,after:JSON.stringify(pins,null,1),count:1},{id:"current_target_descriptor",before:"TARGET_DESCRIPTOR_SHA="+oldTargetRaw,after:"TARGET_DESCRIPTOR_SHA="+JSON.stringify(targetHash),count:1}],reader:[{id:"current_cache_cardinality",before:readerBefore,after:readerAfter,count:1}]};
 let changed=controller;for(const f of programs.controller){C("controller frame "+f.id,changed.split(f.before).length-1===1);changed=changed.replace(f.before,f.after);}F["prepare_next_history_gate.py"]=changed;
 let inverse=changed;for(const f of [...programs.controller].reverse())inverse=inverse.replace(f.after,f.before);C("complete controller inverse",inverse===controller);
 const b=U.receiverBlocks(controller),a=U.receiverBlocks(changed),bm=U.methods(controller),am=U.methods(changed);
 C("all28 top-level bodies literal",Object.keys(b).length===28&&eq(b,a));C("all7 native methods literal",Object.keys(bm).length===7&&eq(bm,am));C("strict stage5290 literal",H(am.stage).bytes===5290&&am.stage===bm.stage);
 C("full prepare literal",a.prepare===b.prepare);
 for(const name of Object.keys(I.baseline).filter(n=>/^restore_.*\.py$/.test(n)||n==="validate_received_originals.py"))C("literal restoration program "+name,F[name]===I.baseline[name]);
 C("literal workflow",F["research-serotine95-next-history.yml.txt"]===I.baseline["research-serotine95-next-history.yml.txt"]);
 C("literal complete14 type inventory",F["FULL_TYPE_INVENTORY.json"]===I.baseline["FULL_TYPE_INVENTORY.json"]);
 C("literal project graph/projections",F["PROJECT_CLOSURE.json"]===I.baseline["PROJECT_CLOSURE.json"]);
 C("literal selected124 provider union",F["PROVIDER_UNION124.json"]===I.baseline["PROVIDER_UNION124.json"]);
 const auth=JSON.parse(F["TARGET_AUTHORITY_BINDINGS.json"]);auth.targets=clone(targets);auth.status="CURRENT_REPAIRED_SOURCE_API_SUBSET_REVIEWED_NATIVE_PENDING";auth.qualification="Current private two-eleven carry split sources and V1 per-module review origins replace the failed source authority. All14 types/original audits and selected124 dependency subset remain literal. This does not confer native acceptance.";
 F["TARGET_AUTHORITY_BINDINGS.json"]=pretty(auth);
 const prep=JSON.parse(F["PREPARATION_STATE.json"]);Object.assign(prep,{baseline_source:I.baselineSource,baseline_author_final:I.baselineAuthor,source_api_subset_final:I.repairAuthor,actual_data:I.data.commit,current_control_reviews:null,scope_freeze:null});prep.current_source_genuine_final=I.genuineFinal;prep.failed_run_closed=52279933600;F["PREPARATION_STATE.json"]=pretty(prep);
 const inh=JSON.parse(F["INHERITANCE.json"]);Object.assign(inh,{baseline_runtime:I.baselineSource,baseline_author_final:I.baselineAuthor,source_api_subset_final:I.repairAuthor,actual_data:I.data.commit,current_controller:H(changed),cache_addresses:496,cache_origins:111});inh.all28_controller_callable_bodies_literal=true;inh.all7_native_methods_literal=true;inh.current_source_genuine_final=I.genuineFinal;F["INHERITANCE.json"]=pretty(inh);
 const ready=JSON.parse(F["READINESS.json"]);Object.assign(ready,{status:"ACTUAL_EXECUTABLE_SOURCE_IDENTITY_BINDING_PENDING",source_commit:null,source_identity_binding_pending:true,current_control_reviews_complete:false,activation_allowed:false,actual_data:I.data.commit,cache:{addresses:496,origins:111,opaque:46}});F["READINESS.json"]=pretty(ready);
 const contract=clone(I.parentContract);Object.assign(contract,{reviewed_commit:null,source_identity_binding_pending:true,actual_data_core:I.data.commit,actual_installer_core:null,target_descriptor_sha256:targetHash,current_source_genuine_finals:targets.map(t=>I.genuineFinal),current_source_genuine_reports:targets.map(t=>clone(t.original_source_review)),restoration_runtime_baseline:I.baselineSource,status:"ACTUAL_CURRENT_SOURCE_IDENTITY_BINDING_PENDING"});contract.current_approval=false;contract.future_activation_base=null;
 for(const row of Object.values(contract.roles)){const local=row.path.slice(P.length+1);C("role body available "+local,typeof F[local]==="string");Object.assign(row,H(F[local]));}
 contract.review_requirements=[...contract.review_requirements.filter(x=>!x.startsWith("Current carry retry:")),"Current carry retry: authenticate six new ordinary cache addresses and exactly three repaired source/current genuine authorities; original audits and all14 types remain literal.","Current carry retry: preserve all28 controller callable bodies/all7 native methods, strict stage5290 and selected124 rows; verify the four changed INPUT_PINS entries and exact target descriptor.","Current carry retry: normalize the actual retired parent frozen scope by exactly the five activation fields before applying the declared current target metadata delta."];
 contract.author_disclosure="Native117 authored this focused metadata/cache retry. Root95 authored the three current Lean repairs; V1 authored the distinct current per-module source/API reviews. Root and a distinct non-author current runtime reviewer must approve this actual source before activation.";
 F["CONTROL_REVIEW_CONTRACT.json"]=pretty(contract);
 const functions={schema:"p196-next-three-carry-retry-function-bindings-v1",baseline_commit:I.baselineSource,baseline_controller:H(controller),current_controller:H(changed),top_level_callables:Object.keys(b).map(name=>({name,before:H(b[name]),after:H(a[name]),literal:b[name]===a[name]})),native_methods:Object.keys(bm).map(name=>({name,before:H(bm[name]),after:H(am[name]),literal:bm[name]===am[name]})),literal_top_level:28,literal_native_methods:7,native_stage:H(am.stage),prepare:H(a.prepare),resources_literal:true,restoration_programs_literal:true};F["FUNCTION_BINDINGS.json"]=pretty(functions);
 const bindingChecks={schema:"p196-three-target-carry-retry-source-api-checks-v1",source_only:true,prior_mathematical_suites_replayed:false,current_source_core:I.authorBindings.source_commit,current_genuine_report:I.reviews[0].origin.commit,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks};F["CURRENT_SOURCE_API_CHECKS.json"]=pretty(bindingChecks);
 F["AUTHOR_CHECKS.json"]=pretty({...bindingChecks,schema:"p196-three-target-carry-retry-core-checks-v1",qualification:"Current source/API identity, exact body inheritance and required pin coupling only; old arithmetic/native/accepted-proof suites are not rerun."});
 F["CHECKPOINT.md"]="# Focused three-source carry-split native retry\n\nThe current immutable source core is identity-pending until its documentary binding successor. This checkpoint replaces only the three measured private-proof source origins, their current per-module genuine reports, six ordinary cache addresses, and dependent metadata/constants. Root owns current controls, activation and every original intake.\n\nThe scope remains Task19 -> Task26 -> Task42: 3 modules,14 endpoints,9 new native stages over the exact124 retained dependency subset, selected prospective127. Task33 remains outside the subset. All28 controller callable bodies,7 native methods,strict5290-byte stage,restorers,workflow,all14 type maps and original audit bodies are literal.\n\nThe prior run52279933600 accepted0; its original/parser are permanently CLOSED. This preparation reads no original, artifact or opaque body and executes no proof/native process. Earlier source/control/author files listed in carry-split-retry/INHERITED_HISTORY.json remain historical evidence. Only the current actual-core binding and future distinct controls can authorize the retry.\n";
 const history={schema:"p196-carry-retry-inherited-documentary-history-v1",baseline_runtime:I.baselineSource,baseline_author_final:I.baselineAuthor,historical_files:["build_runtime.cjs","PROGRAM_DELTA.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","SOURCE_API_CHECKS.json","PROJECT_EDGE_CORRECTION.json","check_current_source_inputs.cjs","author_checks/","binding/"],qualification:"These literal historical construction/reproduction records do not authorize this retry. Current controlled runtime inputs, narrow CONTROL_DELTA, FUNCTION_BINDINGS, CURRENT_SOURCE_API_CHECKS and the forthcoming actual-core binding are authoritative for the changed source. The subsequent binding replaces only the current binding documents.",old_original_latches:{run_id:52279933600,job_id:161677444202,log_closed:1,parser_closed:1,archive_requests:0,accepted:0,body_read_here:false}};
 F["carry-split-retry/INHERITED_HISTORY.json"]=pretty(history);
 const norm={schema:"p196-carry-retry-actual-parent-scope-normalization-v1",actual_parent:I.actualParent,actual_scope_pin:H(I.parentScope),prepared_baseline_scope_pin:H(I.baseline["scope.json"]),frames:U.diffJson(JSON.parse(I.parentScope),oldScope),qualification:"Only the five frozen activation fields reset. The declared current target/source/review delta follows this normalization."};
 C("exact five activation normalization",norm.frames.length===5&&eq(norm.frames.map(x=>x.path.join(".")),["status","source_commit","activation_base","root_control_review","independent_control_review"]));F["carry-split-retry/ACTUAL_PARENT_NORMALIZATION.json"]=pretty(norm);
 F["carry-split-retry/PROGRAM_DELTA.json"]=pretty({schema:"p196-carry-retry-program-delta-v1",baseline_source:I.baselineSource,programs,source_frames:sourceFrames,qualification:"One shared measured source repair per target is supplied by Root/V1 authority; controller/reader executable bodies are literal. No source proof is re-authored here."});
 const sm=JSON.parse(F["SOURCE_MANIFEST.json"]);for(const name of Object.keys(sm.files))sm.files[name]=H(F[name]);F["SOURCE_MANIFEST.json"]=pretty(sm);
 return {files:F,checks,programs,sourceFrames,sourceAPIs,targets,inputPins:pins,inputChanges,targetHash,contract,functions};
}
module.exports={buildCarryRetry};

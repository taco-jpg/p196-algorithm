function buildThreeTenNineConsumer(input, hashText, pythonRegions) {
  const checks=[],files={};
  try {
  const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass){const error=new Error(id);error.executed_checks=checks;throw error;}};
  const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sort=x=>Array.isArray(x)?x.map(sort):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x);
  const canonical=x=>JSON.stringify(sort(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const I=input.inputs,P=input.identity.prefix, counts=input.identity.counts;
  check("actual three source pairs, genuine reviews and measured prior outcome present",Boolean(I.saved_acceptance&&I.ten_peer&&I.ten_source&&I.ten_audit&&I.nine_peer&&I.nine_source&&I.nine_audit&&I.consumer_peer&&I.consumer_source&&I.consumer_audit&&input.identity.inactive_base&&input.identity.base_tree&&input.identity.prior_original_identity));
  check("all pending bindings resolved",Object.values(input.pending||{}).every(x=>x===false));
  const pin=k=>({commit:I[k].commit,path:I[k].path,...I[k].pin});
  const put=(name,text)=>{check("unique generated file "+name,!(name in files));files[name]=text;return hashText(text);};
  for(const [k,v] of Object.entries(I)){
    const h=hashText(v.content);
    check("actual input bytes/SHA/Git "+k,h.bytes===v.pin.bytes&&h.sha256===v.pin.sha256&&h.git_blob===v.pin.git_blob&&(!v.reported_git||h.git_blob===v.reported_git));
  }
  const baseScope=JSON.parse(I["scope.json"].content),baseProject=JSON.parse(I["PROJECT_CLOSURE.json"].content),baseContract=JSON.parse(I["CONTROL_REVIEW_CONTRACT.json"].content);
  const baseLineage=JSON.parse(I["NATIVE_ATTEMPT_LINEAGE.json"].content),result=JSON.parse(I.saved_acceptance.content),peer=JSON.parse(I.baseline_peer.content);
  check("exact actual inactive evidence base",/^[0-9a-f]{40}$/.test(input.identity.inactive_base)&&/^[0-9a-f]{40}$/.test(input.identity.base_tree)&&I.saved_acceptance.commit===input.identity.inactive_base);
  check("exact current FIVE controller baseline",input.identity.baseline_core==="86d5a95bac1b5ca1f0f87df55ad2e5c14c12b885"&&input.identity.baseline_final==="ee2a452e69449b1f39aaa65cf1063e159b0ae76d");
  check("prior genuine control schema/status",peer.schema===baseContract.required_schema&&peer.status===baseContract.required_status&&peer.checks_failed===0&&peer.blockers.length===0);
  check("prior genuine reviewed core",peer.reviewed_commit===input.identity.baseline_core&&peer.source_snapshot===input.identity.baseline_core);
  check("prior genuine fixed scope",peer.new_module_count===5&&peer.new_endpoint_count===9&&peer.new_native_stages===15&&peer.old_module_count===6);
  for(const [role,key] of [["controller","prepare_affine_nine_consumers_gate.py"],["workflow","research-serotine95-affine-nine-consumers.yml.txt"],["project_closure","PROJECT_CLOSURE.json"],["original_graft_bindings","ORIGINAL_GIT_BINDINGS.json"],["additional_original_imports","ADDITIONAL_ORIGINAL_IMPORTS.json"],["additional_original_restorer","restore_original_members.py"]]){
    check("genuine prior role exact "+role,peer[role].bytes===I[key].pin.bytes&&peer[role].sha256===I[key].pin.sha256&&(peer[role].git_blob||peer[role].git_blob_sha1)===I[key].pin.git_blob);
  }
  const baselineRoot=JSON.parse(I.baseline_root.content);
  check("actual prior Root review status and core",baselineRoot.schema===baseContract.required_schema&&baselineRoot.status===baseContract.required_status&&baselineRoot.reviewed_commit===input.identity.baseline_core&&baselineRoot.source_snapshot===input.identity.baseline_core&&baselineRoot.checks_failed===0&&baselineRoot.blockers.length===0);
  for(const [role,declared] of Object.entries(baseContract.roles)){
    const rootRole=baselineRoot[role];
    check("actual prior Root role "+role,rootRole.bytes===declared.bytes&&rootRole.sha256===declared.sha256&&(rootRole.git_blob||rootRole.git_blob_sha1)===declared.git_blob);
  }
  check("saved original final transcript verified",result.transcript_valid===true&&result.checks_failed===0&&["TRANSCRIPT_VALID_FULL_NATIVE_RESULT","TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"].includes(result.status));
  const executedScope=JSON.parse(I.executed_scope.content),executedBindings=JSON.parse(I.executed_source_controls.content);
  check("all actual inactive baseline metadata equalities",input.actual_baseline_equalities.length===14&&input.actual_baseline_equalities.every(x=>x.exact===true));
  check("actual runtime scope retains exactly prior targets",executedScope.status==="FROZEN"&&executedScope.source_commit===input.identity.baseline_core&&eq(executedScope.targets,baseScope.targets));
  check("actual runtime differs only in freeze and review fields",eq(Object.keys(executedScope).filter(k=>!eq(executedScope[k],baseScope[k])),["status","activation_base","root_control_review","independent_control_review"]));
  check("saved runtime scope object hash uses declared insertion order",hashText(JSON.stringify(executedScope)).sha256===result.supplied_scope_compact_json_sha256);
  check("saved complete type object hash uses declared insertion order",hashText(JSON.stringify(JSON.parse(I["FULL_TYPE_INVENTORY.json"].content))).sha256===result.supplied_full_types_compact_json_sha256);
  check("saved executed source/control binding",executedBindings.core===input.identity.baseline_core&&executedBindings.final===input.identity.baseline_final&&eq(executedBindings.scope,executedScope)&&eq(executedBindings.full_types,JSON.parse(I["FULL_TYPE_INVENTORY.json"].content)));
  for(const [role,key]of[["root_review","baseline_root"],["peer_review","baseline_peer"],["ancestry_review","baseline_ancestry"]]){const p=executedBindings[role],v=I[key];check("executed saved genuine review "+role,p.commit===v.commit&&p.path===v.path&&p.bytes===v.pin.bytes&&p.git_blob===v.pin.git_blob&&p.sha256===v.pin.sha256);}
  check("saved original exact current identity",eq(result.identity,input.identity.prior_original_identity)&&result.identity.run_attempt===1&&Number.isSafeInteger(result.identity.run_id)&&Number.isSafeInteger(result.identity.job_id));
  check("actual FIVE outcome without predicted acceptance",result.accepted_module_count===result.accepted.length&&result.accepted.length<=5&&eq(result.partition.accepted,result.accepted.map(x=>x.module)));
  check("actual accepted endpoint count",result.accepted_endpoint_count===result.accepted.reduce((n,x)=>n+x.endpoints.length,0));
  check("all prior FIVE modules have one outcome",eq([...result.partition.accepted,...result.partition.failed,...result.partition.incomplete_unaccepted,...result.partition.unattempted].slice().sort(),baseScope.targets.map(t=>t.module).slice().sort()));
  check("full outcome flag is truthful",result.full_cohort_native_acceptance===(result.accepted.length===5));
  check("actual completed FIVE result is 531 PASS full5 full9 full15",result.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&result.checks_passed===531&&result.accepted_module_count===5&&result.accepted_endpoint_count===9&&result.native_stage_count===15&&result.full_cohort_native_acceptance===true&&input.identity.confirmed_accepted_count===39);
  for(const record of result.accepted){
    const index=baseScope.targets.findIndex(t=>t.module===record.module),target=baseScope.targets[index];
    check("accepted module belongs to actual prior scope "+record.module,index>=0);
    check("accepted source and complete endpoints "+record.module,record.source_sha256===target.source_sha256&&record.source_bytes===target.source_bytes&&eq(record.endpoints,target.endpoints)&&record.explicit_imported_types===target.endpoints.length);
    check("accepted original source core and runtime head "+record.module,record.original_source_packet_commit===input.identity.baseline_core&&record.source_commit===result.identity.head);
    check("accepted three exact PASS stages "+record.module,eq(record.stage_receipts.map(x=>[x.name,x.status]),["compile","replay","audit"].map(x=>[String(index+1).padStart(2,"0")+"-"+x,"PASS"])));
    check("accepted original object pin recorded "+record.module,Number.isSafeInteger(record.object.bytes)&&record.object.bytes>0&&/^[0-9a-f]{64}$/.test(record.object.sha256)&&record.trace===null&&record.canonical_replay_key===null);
  }
  const accepted=clone(baseLineage.known_accepted_targets_excluded).concat(result.partition.accepted);
  check("all confirmed accepted targets excluded",baseLineage.known_accepted_targets_excluded.length===34&&accepted.length===input.identity.confirmed_accepted_count&&new Set(accepted).size===accepted.length);
  check("all three current source-review finals are planned actual ancestors",input.required_source_review_ancestry.length===3&&input.required_source_review_ancestry[0].final==="5c11cff5a48af9d22382f8699f5b65e08028eb7f"&&input.required_source_review_ancestry[1].final==="62f8f688e1d0a423abc957ad3b3fdda1ce951586"&&input.required_source_review_ancestry[2].final===input.identity.consumer_review_final&&input.required_source_review_ancestry.every(x=>/^[0-9a-f]{40}$/.test(x.final)&&input.identity.additional_publication_parents.includes(x.final)));
  check("future current control reviews require activation ancestry",input.activation_ancestry_policy.require_both_current_control_reviews_as_ancestors===true&&input.activation_ancestry_policy.current_root_review===null&&input.activation_ancestry_policy.current_independent_review===null);
  const priorAncestry=JSON.parse(I.baseline_ancestry.content);
  check("actual prior report-ancestry repair binding",priorAncestry.schema==="p196-native-report-ancestry-repair-independent-review-v1"&&priorAncestry.status==="ANCESTRY_AND_FROZEN_BYTES_PASS_NATIVE_PENDING"&&priorAncestry.candidate===result.identity.head&&priorAncestry.unchanged_required_source_core===input.identity.baseline_core&&priorAncestry.checks_failed===0&&priorAncestry.blockers.length===0);
  const targets=[],types=[];
  for(const [index,key] of input.identity.selected_keys.entries()){
    const source=I[key+"_source"],audit=I[key+"_audit"],review=JSON.parse(I[key+"_peer"].content);
    check("genuine source review status "+key,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.blockers.length===0&&review.native_acceptance===false);
    check("genuine paired source origins "+key,review.reviewed_commit===source.commit&&review.source.commit===source.commit&&review.audit.commit===audit.commit);
    check("required complete-type match flag "+key,review.full_expanded_audit_matches_public_type_byte_for_byte===true);
    check("required Git aliases "+key,review.source.git_blob_sha1===source.pin.git_blob&&review.audit.git_blob_sha1===audit.pin.git_blob);
    for(const role of ["source","audit"]){
      const record=I[key+"_"+role],declared=review[role],h=hashText(record.content);
      check("genuine exact "+key+" "+role,record.path===declared.path&&h.bytes===declared.bytes&&h.sha256===declared.sha256&&h.git_blob===(declared.git_blob_sha1||declared.git_blob));
    }
    const module=review.module,short=module.split(".").pop(),endpoints=clone(review.endpoints),imports=[...source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    check("exact expected full endpoint count "+key,endpoints.length===input.identity.selected_endpoint_counts[index]);
    check("no accepted target selected "+key,!accepted.includes(module));
    check("exact peer imports "+key,eq(imports,review.imports||review.direct_imports));
    check("exact audit module import "+key,eq([...audit.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]));
    const sourceCommands=[...source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditCommands=[...audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    check("exact source/audit axiom endpoints "+key,eq(sourceCommands.map(x=>x.includes(".")?x:module+"."+x),endpoints)&&eq(auditCommands,endpoints));
    const ns=source.content.indexOf("namespace "+module+"\n"),end=source.content.lastIndexOf("end "+module);
    check("source prints inside namespace "+key,ns>=0&&end>ns&&[...source.content.matchAll(/^#print axioms (.+)$/gm)].every(x=>x.index>ns&&x.index<end));
    const pub={},rawPub={},expanded={},rawExpanded={};
    for(const m of source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){
      const start=m.index+m[0].length,stop=source.content.indexOf(":=",start),fqn=module+"."+m[1];
      rawPub[fqn]=source.content.slice(start,stop);pub[fqn]=rawPub[fqn].trim();
    }
    const examples=[...audit.content.matchAll(/^example\b/gm)];
    check("complete public/audit endpoint cardinality "+key,Object.keys(pub).length===endpoints.length&&examples.length===endpoints.length);
    for(let i=0;i<examples.length;i++){
      const m=examples[i],start=m.index+m[0].length,stop=audit.content.indexOf(":=",start);
      rawExpanded[endpoints[i]]=audit.content.slice(start,stop);expanded[endpoints[i]]=rawExpanded[endpoints[i]].trim();
    }
    const balanced=text=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of text){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;};
    check("all complete raw headers have balanced ASCII delimiters "+key,Object.values(rawPub).every(balanced)&&Object.values(rawExpanded).every(balanced));
    const argumentNames=raw=>{const groups=[];let depth=0,start=-1;for(let i=0;i<raw.length;i++){if(raw[i]===":"&&depth===0)break;if(raw[i]==="("){if(depth===0)start=i;depth++;}else if(raw[i]===")"){depth--;if(depth===0)groups.push(raw.slice(start+1,i));}}return groups.flatMap(g=>g.slice(0,g.indexOf(":")).trim().split(/\s+/));};
    for(const endpoint of endpoints){const names=argumentNames(rawPub[endpoint]);check("complete caller count and current peer "+endpoint,names.length===input.identity.selected_argument_counts[index]&&review.explicit_argument_counts[endpoint]===names.length&&eq(names,argumentNames(rawExpanded[endpoint])));}
    check("all public types literal audit matches "+key,eq(pub,expanded));
    check("all public types bind actual genuine review "+key,eq(pub,review.full_public_types)&&eq(expanded,review.full_expanded_types));
    check("source has no proof escapes "+key,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(source.content)&&!/^\s*(?:axiom|unsafe|opaque)\b/m.test(source.content));
    const reviewPin={...pin(key+"_peer"),local_file:"reviews/"+short+".COMBINED_REVIEW.json"};
    const target={module,endpoints,source_origin_commit:source.commit,source_origin_path:source.path,source_path:P+"/sources/"+short+".lean.txt",
      source_bytes:source.pin.bytes,source_sha256:source.pin.sha256,source_git_blob:source.pin.git_blob,
      audit_origin_commit:audit.commit,audit_origin_path:audit.path,audit_path:P+"/sources/ImportedAudit"+(index+1)+".lean.txt",
      audit_bytes:audit.pin.bytes,audit_sha256:audit.pin.sha256,audit_git_blob:audit.pin.git_blob,
      imports,source_axiom_commands:sourceCommands,audit_axiom_commands:auditCommands,source_axiom_namespace:module,source_axiom_resolved_endpoints:clone(endpoints),
      explicit_imported_types:endpoints.length,original_source_review:reviewPin,source_or_audit_edited:false};
    targets.push(target);types.push({module,endpoints:clone(endpoints),full_public_types:pub,full_expanded_types:expanded,raw_public_types:rawPub,raw_expanded_types:rawExpanded});
    put("sources/"+short+".lean.txt",source.content);put("sources/ImportedAudit"+(index+1)+".lean.txt",audit.content);put(reviewPin.local_file,I[key+"_peer"].content);
  }
  check("exact bounded selected key order",eq(input.identity.selected_keys,["ten","nine","consumer"]));
  check("exact bounded endpoint vector",eq(input.identity.selected_endpoint_counts,[1,1,1]));
  check("exact bounded caller vector",eq(input.identity.selected_argument_counts,[13,9,13]));
  check("fixed module full-type stage original counts",counts.new_modules===3&&counts.new_endpoints===3&&counts.new_stages===9&&counts.old_imports===6);
  check("three complete selected endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===3);
  check("both providers import Foundation only",targets.slice(0,2).every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
  check("direct consumer imports exactly both preceding providers",eq(targets[2].imports,[targets[0].module,targets[1].module]));
  check("exact corrected TenFourFive source pair",targets[0].source_origin_commit==="ba06d35439e541c9f93c1344960830221da1a52b"&&targets[0].audit_origin_commit===targets[0].source_origin_commit);
  check("exact NineFourteenZero original source pair",targets[1].source_origin_commit==="9cbff7cc9f4e69fb3ae82ee4751a92a47576a385"&&targets[1].audit_origin_commit===targets[1].source_origin_commit);
  check("exact current TenFourFive genuine report",targets[0].original_source_review.commit==="e188bd323d39250d8416d5866d39039ff9ea6f1d");
  check("exact NineFourteenZero genuine report",targets[1].original_source_review.commit==="6c07acabf9ac641262ba7346f503f77390f0957a");
  check("exact direct consumer paired origin",targets[2].source_origin_commit==="72307488c0368e3e12048895bce9ff4f09d4637a"&&targets[2].audit_origin_commit===targets[2].source_origin_commit);
  check("actual direct consumer genuine peer",targets[2].original_source_review.commit===input.identity.consumer_review_commit&&input.identity.consumer_review_commit===input.required_source_review_ancestry[2].report);
  const project=clone(baseProject);
  project.new_module_count=3;project.new_endpoint_count=3;project.new_native_stages=9;project.new_modules=targets.map(t=>({module:t.module,imports:clone(t.imports),endpoints:clone(t.endpoints)}));
  project.project_order=[...project.old_modules.map(x=>x.module),...targets.map(x=>x.module)];
  project.project_edges=Object.fromEntries(project.project_order.map(m=>[m,m==="P196.Foundations.LychrelDigitSums"?[]:clone((project.old_modules.find(x=>x.module===m)||project.new_modules.find(x=>x.module===m)).imports)]));
  check("all six original import records unchanged",eq(project.old_modules,baseProject.old_modules));
  check("old six import order unchanged",eq(project.project_order.slice(0,6),baseProject.project_order.slice(0,6)));
  const seen=new Set();
  for(const module of project.project_order){for(const imp of project.project_edges[module])check("closed topological import "+module+" -> "+imp,seen.has(imp));seen.add(module);}
  check("Foundation Std remains external",eq(project.standard_modules,["Std"])&&eq(project.old_modules[0].imports,["Std"]));
  put("PROJECT_CLOSURE.json",json(project));
  const typeInventory={schema:JSON.parse(I["FULL_TYPE_INVENTORY.json"].content).schema,new_module_count:3,new_endpoint_count:3,modules:types};
  put("FULL_TYPE_INVENTORY.json",json(typeInventory));
  check("new closure uses only original imports or preceding new providers",project.new_modules.every((t,i)=>t.imports.every(x=>project.old_modules.some(o=>o.module===x)||project.new_modules.slice(0,i).some(o=>o.module===x)))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
  const scope=clone(baseScope);
  scope.status="UNFROZEN";scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;
  scope.schema="p196-r95-affine-nine-consumers-fixed-three-scope-v1";scope.targets=targets;scope.new_module_count=3;scope.new_endpoint_count=3;scope.new_native_stages=9;
  check("scope original-six and zero-old-work guards retained",scope.old_module_count===6&&scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false);
  check("scope exact reserved branch retained",scope.activation_branch==="research/serotine95-affine-nine-consumers-r1-native-20261224");
  check("all current review approvals pending",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  put("scope.json",json(scope));
  const descriptor=hashText(canonical(targets)).sha256;
  let controller=I["prepare_affine_nine_consumers_gate.py"].content;
  const cp=[],wp=[];
  function replace(text,before,after,reason,list){
    check("unique exact substitution "+reason,text.split(before).length===2&&before!==after);
    const next=text.replace(before,after);check("individual inverse "+reason,next.replace(after,before)===text);
    list.push({reason,before,after});return next;
  }
  function controllerReplace(before,after,reason){controller=replace(controller,before,after,reason,cp);}
  function literal(name){const m=controller.match(new RegExp("^"+name+"=(\\[[\\s\\S]*?\\n\\]|\\{[\\s\\S]*?\\n\\})","m"));check("one literal region "+name,!!m);return {whole:m[0],value:JSON.parse(m[1])};}
  controllerReplace('"""Inactive five new modules/full-nine successor with six original import-only modules."""','"""Inactive three new modules/full-three successor with six original import-only modules."""',"fixed module and endpoint description");
  controllerReplace('assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-five-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-three-scope-v1"',"fixed three scope schema literal");
  let block=literal("EXPECTED_MODULES");controllerReplace(block.whole,"EXPECTED_MODULES="+JSON.stringify(targets.map(t=>t.module),null,1),"ordered three selected modules");
  block=literal("EXPECTED_ENDPOINTS");controllerReplace(block.whole,"EXPECTED_ENDPOINTS="+JSON.stringify(targets.flatMap(t=>t.endpoints),null,1),"ordered three complete endpoints");
  const oldDescriptor=controller.match(/^TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"$/m)[1];
  controllerReplace('TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"','TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"exact current target descriptor");
  block=literal("INPUT_PINS");const inputPins=clone(block.value);
  for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=hashText(files[name]);inputPins[name]={bytes:p.bytes,sha256:p.sha256};}
  controllerReplace(block.whole,"INPUT_PINS="+JSON.stringify(inputPins,null,1),"project and complete-type pins only");
  for(const key of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
    block=literal(key);const oldReviews=baseScope.targets.map(t=>t.original_source_review.local_file),newReviews=targets.map(t=>t.original_source_review.local_file);
    const first=block.value.indexOf(oldReviews[0]);check("contiguous old source reviews "+key,first>=0&&eq(block.value.slice(first,first+5),oldReviews));
    const changed=clone(block.value);changed.splice(first,5,...newReviews);
    controllerReplace(block.whole,key+"="+JSON.stringify(changed,null,1),"selected genuine reviews "+key);
  }
  for(const [before,after,reason] of [
  [
    "assert scope[\"new_module_count\"]==5 and scope[\"new_endpoint_count\"]==9",
    "assert scope[\"new_module_count\"]==3 and scope[\"new_endpoint_count\"]==3",
    "scope module and endpoint counts"
  ],
  [
    "assert scope[\"old_module_count\"]==6 and scope[\"new_native_stages\"]==15",
    "assert scope[\"old_module_count\"]==6 and scope[\"new_native_stages\"]==9",
    "scope stage count"
  ],
  [
    "assert review[\"new_module_count\"]==5 and review[\"new_endpoint_count\"]==9",
    "assert review[\"new_module_count\"]==3 and review[\"new_endpoint_count\"]==3",
    "genuine control module and endpoint counts"
  ],
  [
    "assert review[\"old_module_count\"]==6 and review[\"new_native_stages\"]==15",
    "assert review[\"old_module_count\"]==6 and review[\"new_native_stages\"]==9",
    "genuine control stage count"
  ],
  [
    "assert project[\"old_module_count\"]==6 and project[\"new_module_count\"]==5",
    "assert project[\"old_module_count\"]==6 and project[\"new_module_count\"]==3",
    "project module count"
  ],
  [
    "assert project[\"new_endpoint_count\"]==9 and project[\"new_native_stages\"]==15",
    "assert project[\"new_endpoint_count\"]==3 and project[\"new_native_stages\"]==9",
    "project endpoint and stage counts"
  ],
  [
    "assert index in (0,1,2,3,4)",
    "assert index in (0,1,2)",
    "exact three current source review positions"
  ],
  [
    "assert len(self.receipts)==15 and len(self.accepted)==5",
    "assert len(self.receipts)==9 and len(self.accepted)==3",
    "complete three-module nine-stage receipts"
  ],
  [
    "\"modules\":self.accepted,\"endpoint_count\":9,\"explicit_imported_types\":9",
    "\"modules\":self.accepted,\"endpoint_count\":3,\"explicit_imported_types\":3",
    "accepted full-three result"
  ],
  [
    "\"strict_compilations\":5,\"official_same_object_replays\":5,\"native_processes\":15",
    "\"strict_compilations\":3,\"official_same_object_replays\":3,\"native_processes\":9",
    "truthful three-compile three-replay nine-stage summary"
  ],
  [
    "for index in range(1,6):",
    "for index in range(1,4):",
    "collect all three imported audit sources"
  ]
])controllerReplace(before,after,reason);
  check("nineteen controller substitutions",cp.length===19);
  let inverse=controller;for(const p of [...cp].reverse())inverse=inverse.replace(p.after,p.before);
  check("complete controller inverse exact",inverse===I["prepare_affine_nine_consumers_gate.py"].content);
  let workflow=I["research-serotine95-affine-nine-consumers.yml.txt"].content;
  for(const [before,after,reason] of [
  [
    "name: Verify Serotine95 five new affine consumers with nine complete endpoints",
    "name: Verify Serotine95 three new affine consumers with three complete endpoints",
    "workflow display title"
  ],
  [
    "Check five reviewed modules, nine endpoints and six original imports",
    "Check three reviewed modules, three endpoints and six original imports",
    "workflow display review step"
  ],
  [
    "Five strict compiles, official same-object replays and nine-type imported audits",
    "Three strict compiles, official same-object replays and three-type imported audits",
    "workflow display audit step"
  ]
])workflow=replace(workflow,before,after,reason,wp);
  inverse=workflow;for(const p of [...wp].reverse())inverse=inverse.replace(p.after,p.before);
  check("complete workflow inverse exact",inverse===I["research-serotine95-affine-nine-consumers.yml.txt"].content&&wp.length===3);
  put("prepare_affine_nine_consumers_gate.py",controller);put("research-serotine95-affine-nine-consumers.yml.txt",workflow);
  const beforeRegions=pythonRegions(I["prepare_affine_nine_consumers_gate.py"].content),afterRegions=pythonRegions(controller);
  check("all thirty-five Python region identities retained",beforeRegions.length===35&&eq(beforeRegions.map(x=>[x.name,x.kind]),afterRegions.map(x=>[x.name,x.kind])));
  const allowedChanged=["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"];
  const regions=beforeRegions.map((b,i)=>{const a=afterRegions[i],unchanged=b.body===a.body;check("region unchanged or literal-bound "+b.name,unchanged||allowedChanged.includes(b.name));return {name:b.name,kind:b.kind,before:hashText(b.body),after:hashText(a.body),unchanged};});
  check("exact changed region set",eq(regions.filter(x=>!x.unchanged).map(x=>x.name).sort(),allowedChanged.slice().sort()));
  const nestedNames=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"]; const callables=regions.filter(x=>x.kind!=="class"&&!nestedNames.includes(x.name)),closures=regions.filter(x=>nestedNames.includes(x.name));
  check("both nested closures unchanged",closures.length===2&&closures.every(x=>x.unchanged));
  check("thirty-two whole callables, twenty-seven unchanged",callables.length===32&&callables.filter(x=>x.unchanged).length===27);
  for(const name of ["NativeGate.stage","NativeGate.replay","restore_original_foundation","NativeGate.require_integrity"]){
    const oldR=beforeRegions.find(x=>x.name===name);
    if(oldR)check("sensitive primitive exact "+name,oldR.body===afterRegions.find(x=>x.name===name).body);
  }
  for(const value of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}','assert len(self.receipts)==9 and len(self.accepted)==3','"strict_compilations":3','"official_same_object_replays":3','"native_processes":9']){
    check("fixed execution policy retained "+value,controller.includes(value));
  }
  check("entire original restorer remains exact",I["restore_original_members.py"].content===input.prior_final_files["restore_original_members.py"]);
  check("entire additional import descriptor remains exact",I["ADDITIONAL_ORIGINAL_IMPORTS.json"].content===input.prior_final_files["ADDITIONAL_ORIGINAL_IMPORTS.json"]);
  check("entire 111-graft descriptor remains exact",I["ORIGINAL_GIT_BINDINGS.json"].content===input.prior_final_files["ORIGINAL_GIT_BINDINGS.json"]);
  check("same original-members subtree at actual inactive base",input.base_original_member_subtree===input.prior_selected_original_metadata.original_member_subtree);
  const grafts=JSON.parse(I["ORIGINAL_GIT_BINDINGS.json"].content).grafts;
  check("all 111 inherited original grafts retained",grafts.length===111);
  const contract=clone(baseContract);contract.reviewed_commit=null;contract.source_snapshot=null;contract.new_module_count=3;contract.new_endpoint_count=3;contract.new_native_stages=9;contract.target_descriptor_sha256=descriptor;
  for(const [role,name] of [["controller","prepare_affine_nine_consumers_gate.py"],["workflow","research-serotine95-affine-nine-consumers.yml.txt"],["project_closure","PROJECT_CLOSURE.json"]])contract.roles[role]={path:P+"/"+name,...hashText(files[name])};
  check("all eight role identities preserved",Object.keys(contract.roles).length===8&&eq(Object.keys(contract.roles),Object.keys(baseContract.roles)));
  for(const role of ["original_provider","original_import_bindings"]){
    const declared=baseContract.roles[role],entry=input.base_directory.find(x=>x.path===declared.path);
    check("unchanged original role metadata "+role,!!entry&&entry.sha===declared.git_blob&&entry.size===declared.bytes&&peer[role].git_blob===declared.git_blob&&peer[role].sha256===declared.sha256);
  }
  check("source review reuse and no edits preserved",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0);
  put("CONTROL_REVIEW_CONTRACT.json",json(contract));
  const delta={schema:"p196-three-ten-nine-consumer-successor-control-delta-v1",baseline:{core:input.identity.baseline_core,final:input.identity.baseline_final,actual_evidence_base:input.identity.inactive_base,genuine_peer:pin("baseline_peer"),genuine_root:pin("baseline_root")},controller:{before:pin("prepare_affine_nine_consumers_gate.py"),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...hashText(controller)},patches:cp,full_forward_exact:true,full_inverse_exact:true},workflow:{before:pin("research-serotine95-affine-nine-consumers.yml.txt"),after:{path:P+"/research-serotine95-affine-nine-consumers.yml.txt",...hashText(workflow)},patches:wp,full_forward_exact:true,full_inverse_exact:true},restorer:{unchanged:true,binding:pin("restore_original_members.py")},counts,source_edits_by_preparer:false};
  put("CONTROL_DELTA.json",json(delta));
  const functions={schema:"p196-three-ten-nine-consumer-successor-function-bindings-v1",controller:{before:pin("prepare_affine_nine_consumers_gate.py"),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...hashText(controller)},regions},callables:32,unchanged_callables:27,nested_closures:2,all_nested_closures_unchanged:true,restorer_unchanged:true};
  put("FUNCTION_BINDINGS.json",json(functions));
  put("RESTORATION_DELTA.json",json({schema:"p196-three-ten-nine-consumer-successor-restoration-delta-v1",baseline_core:input.identity.baseline_core,current_restorer:pin("restore_original_members.py"),substitutions:[],whole_source_unchanged:true,all_six_original_bindings_unchanged:true,grafts_unchanged:111,new_intake:0,new_old_native_calls:0}));
  const authorship={
    preparer:"R126 /root/earlier_witness_source",
    current_control_reviewer_assigned:"Incoming /root/incoming_repair_gate",
    root_control_review_separate:true,
    source_authors:input.identity.selected_keys.map((key,index)=>({
      module:targets[index].module,
      author:key==="ten"?"R134 /root/verification_access":"Root R95 /root",
      genuine_source_peer:pin(key+"_peer"),
      reviewer:JSON.parse(I[key+"_peer"].content).reviewer,
      prior_participation:key==="ten"?"R126 authored two accepted FiveNine donor scalars, reviewed the historical TenFourFive source, and independently reviewed the paired delimiter repair after Root found the missing closing parenthesis. Current control preparation reuses that genuine current review.":key==="nine"?"Root authored NineFourteenZero; R134 supplied genuine independent full source/API review.":"Root authored the direct public consumer; Incoming independently reviewed the complete actual source and API. Its two new providers must finish their full native audits earlier in this cohort."
    })),
    no_source_author_is_substituted_for_the_selected_genuine_source_peer:true,
    mathematical_review_reexecution:false,
    source_edits_by_preparer:false
  };
  check("three actual genuine source reports retained",authorship.source_authors.length===3&&targets.every(t=>!!t.original_source_review.commit));
  put("SOURCE_API_BINDINGS.json",json({schema:"p196-three-ten-nine-consumer-successor-source-api-bindings-v1",targets:targets.map((t,i)=>({module:t.module,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},source_review:t.original_source_review,...types[i]})),authorship,preparer_source_edit:false,mathematical_review_reexecution:false}));
  put("NATIVE_ATTEMPT_LINEAGE.json",json({
    schema:"p196-three-ten-nine-consumer-successor-native-lineage-v1",
    prior:{...pin("saved_acceptance"),identity:result.identity,status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,partition:clone(result.partition),accepted_module_count:result.accepted_module_count,accepted_endpoint_count:result.accepted_endpoint_count,accepted:clone(result.accepted),full_cohort_native_acceptance:result.full_cohort_native_acceptance},
    prior_infrastructure_ancestry_review:pin("baseline_ancestry"),
    known_accepted_targets_excluded:accepted,
    successor:{modules:targets.map(t=>t.module),counts,source_pairs:targets.map(t=>({module:t.module,source:t.source_origin_commit,audit:t.audit_origin_commit})),native_status:"UNATTEMPTED"},
    accepted_proof_reexecutions:0,original_requests:0,native_actions:0
  }));
  put("BASELINE_BINDINGS.json",json({
    schema:"p196-three-ten-nine-consumer-successor-baseline-v1",
    genuine_control:pin("baseline_peer"),genuine_root_control:pin("baseline_root"),
    current_ancestry_review:pin("baseline_ancestry"),
    reviewed_core:input.identity.baseline_core,documentary_final:input.identity.baseline_final,
    actual_base:input.identity.inactive_base,actual_base_tree:input.identity.base_tree,
    actual_base_equalities:input.actual_baseline_equalities,
    original_member_subtree_unchanged:input.base_original_member_subtree,unchanged_grafts:111,
    baseline_native_outcome:{identity:clone(result.identity),status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,partition:clone(result.partition),accepted_module_count:result.accepted_module_count,accepted_endpoint_count:result.accepted_endpoint_count},
    saved_original_acceptance:pin("saved_acceptance"),
    current_source_reviews:targets.map(t=>t.original_source_review),
    acceptance_count_is_measured_not_predicted:true
  }));
  for(const name of ["prepare_affine_nine_consumers_gate.py","research-serotine95-affine-nine-consumers.yml.txt","scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json"])put("three-ten-nine-consumer-baseline/"+name,I[name].content);
  put("three-ten-nine-consumer-baseline/COMBINED_CONTROL_REVIEW.json",I.baseline_peer.content);
  put("three-ten-nine-consumer-baseline/ROOT_CONTROL_REVIEW.json",I.baseline_root.content);
  put("three-ten-nine-consumer-baseline/ORIGINAL_ACCEPTANCE.json",I.saved_acceptance.content);
  put("three-ten-nine-consumer-baseline/SAVED_SUCCESS_SCOPE.json",json({saved_result:pin("saved_acceptance"),status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,partition:clone(result.partition),actual_accepted_module_count:5,actual_accepted_endpoint_count:9,native_stage_count:15,source_error_excerpt_present:false,reason:"The actual saved FIVE result is full success; no failure-diagnostic file is fabricated."}));
  put("three-ten-nine-consumer-baseline/ANCESTRY_CONTROL_REVIEW.json",I.baseline_ancestry.content);
  put("three-ten-nine-consumer-baseline/EXECUTED_SCOPE.json",I.executed_scope.content);
  put("three-ten-nine-consumer-baseline/EXECUTED_SOURCE_AND_CONTROL_BINDINGS.json",I.executed_source_controls.content);
  put("PRESERVED_PREPARER_OBSERVATIONS.json",json(input.preserved_preparer_observations));
  put("REACHABILITY_REQUIREMENTS.json",json({
    schema:"p196-three-ten-nine-consumer-review-ancestry-requirements-v1",
    measured_prior_failure:"The previous FIVE preflight could not fetch unadvertised report ee0c. Root corrected commit ancestry without changing source, controller or workflow bytes.",
    previous_ancestry_review:pin("baseline_ancestry"),
    required_source_review_ancestry:clone(input.required_source_review_ancestry),
    independently_observed_source_ancestry:clone(input.source_ancestry_evidence),
    planned_additional_core_parents:clone(input.identity.additional_publication_parents),
    activation_policy:clone(input.activation_ancestry_policy),
    current_control_review_commits_pending:true,
    source_review_bytes_unchanged:true,no_ref_mutation_by_preparer:true
  }));
  put("READINESS.json",json({
    schema:"p196-three-ten-nine-consumer-successor-readiness-v1",
    status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",
    source_commit:null,counts,target_descriptor_sha256:descriptor,
    source_review_count:3,complete_public_type_count:3,
    old_original_imports:6,old_original_grafts:111,
    measured_accepted_targets_excluded:accepted.length,
    root_control_review:null,independent_control_review:null,activation_base:null,
    activation_allowed:false,original_intake_required:false,new_native_calls:0,
    required_source_review_ancestors:input.required_source_review_ancestry.map(x=>x.final),
    current_control_reviews_must_be_activation_ancestors:true
  }));
  put("CHECKPOINT.md","# Inactive three-module incoming-profile cohort\n\nThe exact engine baseline is FIVE core86d5/finalee2a with genuine Root and Incoming controls. The saved original result at e1e3077818765642cfe56595e5450296efcdcf20 confirms run52008764955/job160805931608/attempt1 at e85:531 checks passed, zero failed, all five modules/nine full endpoints/fifteen stages accepted. All39 confirmed accepted modules are excluded.\n\nThe new ordered cohort is corrected TenFourFive full1/13 callers, NineFourteenZero full1/9 callers, and their direct NonzeroGrowing consumer full1/13 callers. It has three new modules, three complete endpoints and nine stages. The first two source modules import Foundation only. The third imports exactly those two preceding new modules; the unchanged engine requires their completed expanded audits before consuming their exact produced objects.\n\nAll source/audit bytes and genuine source reports are copied exactly. The old 53d296/05d101 TenFour pairing and two-module staging remain historical after the measured unmatched delimiter. Current ba06/e188 has the paired closing-parenthesis correction; no proof body or scalar is changed by this preparation. New preparation-only checks retain balanced full headers and exact caller counts, without claiming Lean parsing.\n\nThe original-six/111 closure, strict parser, fixed resource limits, compile/replay/audit primitive and restoration code remain exact. Nineteen controller literal substitutions and three workflow labels have complete forward/inverse frames. Twenty-seven of32 whole callables and both nested closures are byte-identical.\n\nAll three current source-review finals are required actual additional core ancestors. Eventual activation must descend from both current Root and independent control finals; their approval fields remain null until genuine review. This preserves the measured earlier unadvertised-report ancestry repair without changing runtime primitives.\n\nThe packet is UNFROZEN and cannot activate itself. Root owns native execution, original endpoints, production intake and ref actions. This preparation performs none of those operations and reruns no accepted proof or scalar census.\n");
  const beforeAfterNames=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json","SOURCE_API_BINDINGS.json","NATIVE_ATTEMPT_LINEAGE.json"];
  put("METADATA_DELTA.json",json({schema:"p196-three-ten-nine-consumer-successor-metadata-delta-v1",frames:beforeAfterNames.map(name=>({path:P+"/"+name,before:I[name].content,after:files[name],before_pin:hashText(I[name].content),after_pin:hashText(files[name]),full_forward_replacement:true,full_inverse_replacement:true}))}));
  check("future activation base and current head remain genuinely unfrozen",input.activation_plan.status==="UNFROZEN"&&input.activation_plan.expected_current_native_head===null&&input.identity.activation_expected_head===null);
  check("all forbidden operations remain zero",Object.values(input.operations).every(x=>x===0));
  return {files,checks,targets,types,scope,project,contract,descriptor,counts,accepted,delta,functions,controllerPatches:cp,workflowPatches:wp,authorship,operations:clone(input.operations)};
  } catch(error) { error.executed_checks=checks; throw error; }
}


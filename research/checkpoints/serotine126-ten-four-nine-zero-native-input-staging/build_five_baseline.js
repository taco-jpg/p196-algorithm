function buildFiveOneSevenLintSuccessor(input, hashText, pythonRegions) {
  const checks=[],files={};
  try {
  const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass){const error=new Error(id);error.executed_checks=checks;throw error;}};
  const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sort=x=>Array.isArray(x)?x.map(sort):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x);
  const canonical=x=>JSON.stringify(sort(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const I=input.inputs,P=input.identity.prefix, counts=input.identity.counts;
  check("actual five source pairs, genuine reviews and saved partial result present",Boolean(I.saved_acceptance&&I.one_seven_peer&&I.one_seven_source&&I.one_seven_audit&&input.identity.inactive_base&&input.identity.base_tree&&input.identity.prior_original_identity));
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
  check("exact executed SIX controller baseline",input.identity.baseline_core==="ab773d3ca484abb3397088d36f17b0805d401e65"&&input.identity.baseline_final==="1d3fa2de0366d71bc1127f9f42a751909fc30a8d");
  check("prior genuine control schema/status",peer.schema===baseContract.required_schema&&peer.status===baseContract.required_status&&peer.checks_failed===0&&peer.blockers.length===0);
  check("prior genuine reviewed core",peer.reviewed_commit===input.identity.baseline_core&&peer.source_snapshot===input.identity.baseline_core);
  check("prior genuine fixed scope",peer.new_module_count===6&&peer.new_endpoint_count===10&&peer.new_native_stages===18&&peer.old_module_count===6);
  for(const [role,key] of [["controller","prepare_affine_nine_consumers_gate.py"],["workflow","research-serotine95-affine-nine-consumers.yml.txt"],["project_closure","PROJECT_CLOSURE.json"],["original_graft_bindings","ORIGINAL_GIT_BINDINGS.json"],["additional_original_imports","ADDITIONAL_ORIGINAL_IMPORTS.json"],["additional_original_restorer","restore_original_members.py"]]){
    check("genuine prior role exact "+role,peer[role].bytes===I[key].pin.bytes&&peer[role].sha256===I[key].pin.sha256&&(peer[role].git_blob||peer[role].git_blob_sha1)===I[key].pin.git_blob);
  }
  const baselineRoot=JSON.parse(I.baseline_root.content);
  check("actual prior Root review status and core",baselineRoot.schema===baseContract.required_schema&&baselineRoot.status===baseContract.required_status&&baselineRoot.reviewed_commit===input.identity.baseline_core&&baselineRoot.source_snapshot===input.identity.baseline_core&&baselineRoot.checks_failed===0&&baselineRoot.blockers.length===0);
  for(const [role,declared] of Object.entries(baseContract.roles)){
    const rootRole=baselineRoot[role];
    check("actual prior Root role "+role,rootRole.bytes===declared.bytes&&rootRole.sha256===declared.sha256&&(rootRole.git_blob||rootRole.git_blob_sha1)===declared.git_blob);
  }
  check("saved original partial transcript verified",result.transcript_valid===true&&result.checks_passed===199&&result.checks_failed===0&&result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.full_cohort_native_acceptance===false);
  check("saved original exact identity",eq(result.identity,input.identity.prior_original_identity)&&result.identity.run_id===52002580912&&result.identity.job_id===160786071035&&result.identity.run_attempt===1);
  check("one accepted module one complete endpoint",result.accepted_module_count===1&&result.accepted_endpoint_count===1&&result.accepted.length===1&&eq(result.partition.accepted,[baseScope.targets[0].module]));
  check("OneSeven failed and four later targets unattempted",eq(result.partition.failed,[baseScope.targets[1].module])&&eq(result.partition.unattempted,baseScope.targets.slice(2).map(t=>t.module))&&result.partition.incomplete_unaccepted.length===0);
  const newAccepted=result.accepted[0];
  check("accepted Fourteen exact source and all three receipts",newAccepted.module===baseScope.targets[0].module&&newAccepted.source_sha256===baseScope.targets[0].source_sha256&&newAccepted.source_bytes===baseScope.targets[0].source_bytes&&eq(newAccepted.endpoints,baseScope.targets[0].endpoints)&&newAccepted.explicit_imported_types===1&&eq(newAccepted.stage_receipts.map(x=>[x.name,x.status]),[["01-compile","PASS"],["01-replay","PASS"],["01-audit","PASS"]]));
  check("accepted Fourteen actual object and unsynthesized metadata",newAccepted.object.bytes===695496&&newAccepted.object.sha256==="e45e3f783359fb8361e8e021062be519bbb72b92fc38395332f2eec3dcce9431"&&newAccepted.trace===null&&newAccepted.canonical_replay_key===null);
  const accepted=clone(baseLineage.known_accepted_targets_excluded).concat(result.partition.accepted);
  check("all thirty-four established targets excluded",baseLineage.known_accepted_targets_excluded.length===33&&accepted.length===34&&new Set(accepted).size===34);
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
  check("exact bounded selected key order",eq(input.identity.selected_keys,["one_seven","u9","ten","five","wrap"]));
  check("exact bounded endpoint vector",eq(input.identity.selected_endpoint_counts,[1,1,3,3,1]));
  check("fixed module/full-type/stage/original counts",counts.new_modules===5&&counts.new_endpoints===9&&counts.new_stages===15&&counts.old_imports===6);
  check("nine complete selected endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===9);
  check("first four import Foundation and fifth uses original Boundary",targets.slice(0,4).every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"]))&&eq(targets[4].imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"]));
  const originalOne=baseScope.targets[1],currentOne=targets[0];
  check("OneSeven actual paired correction",currentOne.source_origin_commit===input.identity.repaired_one_seven_pair&&currentOne.audit_origin_commit===currentOne.source_origin_commit);
  check("OneSeven original failed source authenticated",I.failed_one_seven_source.pin.bytes===originalOne.source_bytes&&I.failed_one_seven_source.pin.sha256===originalOne.source_sha256&&I.failed_one_seven_source.pin.git_blob===originalOne.source_git_blob);
  check("OneSeven complete audit unchanged",currentOne.audit_bytes===originalOne.audit_bytes&&currentOne.audit_sha256===originalOne.audit_sha256&&currentOne.audit_git_blob===originalOne.audit_git_blob);
  const oldOne=I.failed_one_seven_source.content,newOne=I.one_seven_source.content;
  const declarationStart=oldOne.indexOf("private theorem one_seven_second_scalar"),headerEnd=oldOne.indexOf(":=",declarationStart);
  check("one identified failed private header",declarationStart>=0&&headerEnd>declarationStart&&oldOne.indexOf("private theorem one_seven_second_scalar",declarationStart+1)<0);
  const beforeHeader=oldOne.slice(declarationStart,headerEnd),afterHeader=beforeHeader.replace("(hx :","(_hx :");
  check("exact private unused binder spelling only",beforeHeader.split("(hx :").length===2&&beforeHeader!==afterHeader);
  const repairFrame={before:beforeHeader,after:afterHeader},repairDelta=JSON.parse(I.one_seven_repair_delta.content);
  check("OneSeven whole source forward one-byte change",newOne.length===oldOne.length+1&&oldOne.replace(beforeHeader,afterHeader)===newOne);
  check("OneSeven whole source inverse one-byte change",newOne.replace(afterHeader,beforeHeader)===oldOne);
  check("OneSeven full public types unchanged",eq(types[0].full_public_types,JSON.parse(I["FULL_TYPE_INVENTORY.json"].content).modules[1].full_public_types));
  for(let i=1;i<targets.length;i++){
    const prior=baseScope.targets[i+1],now=targets[i];
    check("unattempted paired source audit peer unchanged "+now.module,["module","endpoints","source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","audit_origin_commit","audit_origin_path","audit_bytes","audit_sha256","audit_git_blob","imports","original_source_review"].every(k=>eq(now[k],prior[k])));
    check("unattempted whole public types unchanged "+now.module,eq(types[i],JSON.parse(I["FULL_TYPE_INVENTORY.json"].content).modules[i+1]));
  }
  const project=clone(baseProject);
  project.new_module_count=5;project.new_endpoint_count=9;project.new_native_stages=15;project.new_modules=targets.map(t=>({module:t.module,imports:clone(t.imports),endpoints:clone(t.endpoints)}));
  project.project_order=[...project.old_modules.map(x=>x.module),...targets.map(x=>x.module)];
  project.project_edges=Object.fromEntries(project.project_order.map(m=>[m,m==="P196.Foundations.LychrelDigitSums"?[]:clone((project.old_modules.find(x=>x.module===m)||project.new_modules.find(x=>x.module===m)).imports)]));
  check("all six original import records unchanged",eq(project.old_modules,baseProject.old_modules));
  check("old six import order unchanged",eq(project.project_order.slice(0,6),baseProject.project_order.slice(0,6)));
  const seen=new Set();
  for(const module of project.project_order){for(const imp of project.project_edges[module])check("closed topological import "+module+" -> "+imp,seen.has(imp));seen.add(module);}
  check("Foundation Std remains external",eq(project.standard_modules,["Std"])&&eq(project.old_modules[0].imports,["Std"]));
  put("PROJECT_CLOSURE.json",json(project));
  const typeInventory={schema:JSON.parse(I["FULL_TYPE_INVENTORY.json"].content).schema,new_module_count:5,new_endpoint_count:9,modules:types};
  put("FULL_TYPE_INVENTORY.json",json(typeInventory));
  check("new closure excludes the clock and all unselected source imports",project.new_modules.every(t=>t.imports.every(x=>project.old_modules.some(o=>o.module===x)))&&project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
  const scope=clone(baseScope);
  scope.status="UNFROZEN";scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;
  scope.schema="p196-r95-affine-nine-consumers-fixed-five-scope-v1";scope.targets=targets;scope.new_module_count=5;scope.new_endpoint_count=9;scope.new_native_stages=15;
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
  controllerReplace('"""Inactive six new modules/full-ten successor with six original import-only modules."""','"""Inactive five new modules/full-nine successor with six original import-only modules."""',"fixed module and endpoint description");
  controllerReplace('assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-six-scope-v1"','assert scope["schema"]=="p196-r95-affine-nine-consumers-fixed-five-scope-v1"',"fixed five scope schema literal");
  let block=literal("EXPECTED_MODULES");controllerReplace(block.whole,"EXPECTED_MODULES="+JSON.stringify(targets.map(t=>t.module),null,1),"ordered five selected modules");
  block=literal("EXPECTED_ENDPOINTS");controllerReplace(block.whole,"EXPECTED_ENDPOINTS="+JSON.stringify(targets.flatMap(t=>t.endpoints),null,1),"ordered nine complete endpoints");
  const oldDescriptor=controller.match(/^TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"$/m)[1];
  controllerReplace('TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"','TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"exact current target descriptor");
  block=literal("INPUT_PINS");const inputPins=clone(block.value);
  for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=hashText(files[name]);inputPins[name]={bytes:p.bytes,sha256:p.sha256};}
  controllerReplace(block.whole,"INPUT_PINS="+JSON.stringify(inputPins,null,1),"project and complete-type pins only");
  for(const key of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
    block=literal(key);const oldReviews=baseScope.targets.map(t=>t.original_source_review.local_file),newReviews=targets.map(t=>t.original_source_review.local_file);
    const first=block.value.indexOf(oldReviews[0]);check("contiguous old source reviews "+key,first>=0&&eq(block.value.slice(first,first+6),oldReviews));
    const changed=clone(block.value);changed.splice(first,6,...newReviews);
    controllerReplace(block.whole,key+"="+JSON.stringify(changed,null,1),"selected genuine reviews "+key);
  }
  for(const [before,after,reason] of [
  [
    "assert scope[\"new_module_count\"]==6 and scope[\"new_endpoint_count\"]==10",
    "assert scope[\"new_module_count\"]==5 and scope[\"new_endpoint_count\"]==9",
    "scope module and endpoint counts"
  ],
  [
    "assert scope[\"old_module_count\"]==6 and scope[\"new_native_stages\"]==18",
    "assert scope[\"old_module_count\"]==6 and scope[\"new_native_stages\"]==15",
    "scope stage count"
  ],
  [
    "assert review[\"new_module_count\"]==6 and review[\"new_endpoint_count\"]==10",
    "assert review[\"new_module_count\"]==5 and review[\"new_endpoint_count\"]==9",
    "genuine control module and endpoint counts"
  ],
  [
    "assert review[\"old_module_count\"]==6 and review[\"new_native_stages\"]==18",
    "assert review[\"old_module_count\"]==6 and review[\"new_native_stages\"]==15",
    "genuine control stage count"
  ],
  [
    "assert project[\"old_module_count\"]==6 and project[\"new_module_count\"]==6",
    "assert project[\"old_module_count\"]==6 and project[\"new_module_count\"]==5",
    "project module count"
  ],
  [
    "assert project[\"new_endpoint_count\"]==10 and project[\"new_native_stages\"]==18",
    "assert project[\"new_endpoint_count\"]==9 and project[\"new_native_stages\"]==15",
    "project endpoint and stage counts"
  ],
  [
    "assert index in (0,1,2,3,4,5)",
    "assert index in (0,1,2,3,4)",
    "exact five source review positions"
  ],
  [
    "assert len(self.receipts)==18 and len(self.accepted)==6",
    "assert len(self.receipts)==15 and len(self.accepted)==5",
    "complete five-module fifteen-stage receipts"
  ],
  [
    "\"modules\":self.accepted,\"endpoint_count\":10,\"explicit_imported_types\":10",
    "\"modules\":self.accepted,\"endpoint_count\":9,\"explicit_imported_types\":9",
    "accepted full-nine result"
  ],
  [
    "\"strict_compilations\":6,\"official_same_object_replays\":6,\"native_processes\":18",
    "\"strict_compilations\":5,\"official_same_object_replays\":5,\"native_processes\":15",
    "truthful five-compile five-replay fifteen-stage summary"
  ],
  [
    "for index in range(1,7):",
    "for index in range(1,6):",
    "collect all five imported audit sources"
  ]
])controllerReplace(before,after,reason);
  check("nineteen controller substitutions",cp.length===19);
  let inverse=controller;for(const p of [...cp].reverse())inverse=inverse.replace(p.after,p.before);
  check("complete controller inverse exact",inverse===I["prepare_affine_nine_consumers_gate.py"].content);
  let workflow=I["research-serotine95-affine-nine-consumers.yml.txt"].content;
  for(const [before,after,reason] of [
  [
    "name: Verify Serotine95 six new affine consumers with ten complete endpoints",
    "name: Verify Serotine95 five new affine consumers with nine complete endpoints",
    "workflow display title"
  ],
  [
    "Check six reviewed modules, ten endpoints and six original imports",
    "Check five reviewed modules, nine endpoints and six original imports",
    "workflow display review step"
  ],
  [
    "Six strict compiles, official same-object replays and ten-type imported audits",
    "Five strict compiles, official same-object replays and nine-type imported audits",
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
  for(const value of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}','assert len(self.receipts)==15 and len(self.accepted)==5','"strict_compilations":5','"official_same_object_replays":5','"native_processes":15']){
    check("fixed execution policy retained "+value,controller.includes(value));
  }
  check("entire original restorer remains exact",I["restore_original_members.py"].content===input.prior_final_files["restore_original_members.py"]);
  check("entire additional import descriptor remains exact",I["ADDITIONAL_ORIGINAL_IMPORTS.json"].content===input.prior_final_files["ADDITIONAL_ORIGINAL_IMPORTS.json"]);
  check("entire 111-graft descriptor remains exact",I["ORIGINAL_GIT_BINDINGS.json"].content===input.prior_final_files["ORIGINAL_GIT_BINDINGS.json"]);
  check("same original-members subtree at actual inactive base",input.base_original_member_subtree===input.prior_selected_original_metadata.original_member_subtree);
  const grafts=JSON.parse(I["ORIGINAL_GIT_BINDINGS.json"].content).grafts;
  check("all 111 inherited original grafts retained",grafts.length===111);
  const contract=clone(baseContract);contract.reviewed_commit=null;contract.source_snapshot=null;contract.new_module_count=5;contract.new_endpoint_count=9;contract.new_native_stages=15;contract.target_descriptor_sha256=descriptor;
  for(const [role,name] of [["controller","prepare_affine_nine_consumers_gate.py"],["workflow","research-serotine95-affine-nine-consumers.yml.txt"],["project_closure","PROJECT_CLOSURE.json"]])contract.roles[role]={path:P+"/"+name,...hashText(files[name])};
  check("all eight role identities preserved",Object.keys(contract.roles).length===8&&eq(Object.keys(contract.roles),Object.keys(baseContract.roles)));
  for(const role of ["original_provider","original_import_bindings"]){
    const declared=baseContract.roles[role],entry=input.base_directory.find(x=>x.path===declared.path);
    check("unchanged original role metadata "+role,!!entry&&entry.sha===declared.git_blob&&entry.size===declared.bytes&&peer[role].git_blob===declared.git_blob&&peer[role].sha256===declared.sha256);
  }
  check("source review reuse and no edits preserved",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0);
  put("CONTROL_REVIEW_CONTRACT.json",json(contract));
  const delta={schema:"p196-five-one-seven-lint-successor-control-delta-v1",baseline:{core:input.identity.baseline_core,final:input.identity.baseline_final,actual_evidence_base:input.identity.inactive_base,genuine_peer:pin("baseline_peer"),genuine_root:pin("baseline_root")},controller:{before:pin("prepare_affine_nine_consumers_gate.py"),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...hashText(controller)},patches:cp,full_forward_exact:true,full_inverse_exact:true},workflow:{before:pin("research-serotine95-affine-nine-consumers.yml.txt"),after:{path:P+"/research-serotine95-affine-nine-consumers.yml.txt",...hashText(workflow)},patches:wp,full_forward_exact:true,full_inverse_exact:true},restorer:{unchanged:true,binding:pin("restore_original_members.py")},counts,source_edits_by_preparer:false};
  put("CONTROL_DELTA.json",json(delta));
  const functions={schema:"p196-five-one-seven-lint-successor-function-bindings-v1",controller:{before:pin("prepare_affine_nine_consumers_gate.py"),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...hashText(controller)},regions},callables:32,unchanged_callables:27,nested_closures:2,all_nested_closures_unchanged:true,restorer_unchanged:true};
  put("FUNCTION_BINDINGS.json",json(functions));
  put("RESTORATION_DELTA.json",json({schema:"p196-five-one-seven-lint-successor-restoration-delta-v1",baseline_core:input.identity.baseline_core,current_restorer:pin("restore_original_members.py"),substitutions:[],whole_source_unchanged:true,all_six_original_bindings_unchanged:true,grafts_unchanged:111,new_intake:0,new_old_native_calls:0}));
  const authorship={preparer:"R126 /root/earlier_witness_source",current_control_reviewer_assigned:"Incoming /root/incoming_repair_gate",root_control_review_separate:true,source_authors:input.identity.selected_keys.map((key,index)=>({module:targets[index].module,author:key==="one_seven"?"R126 original source; Incoming exact unused-binder repair":key==="u9"?"Root95/Bowen":"R134 /root/verification_access",genuine_source_peer:pin(key+"_peer"),reviewer:JSON.parse(I[key+"_peer"].content).reviewer,prior_participation:key==="one_seven"?"R126 authored the original mathematical source. Incoming authored the one-byte private binder correction after Root's measured strict compile failure. The selected genuine repair/source report is independently authored by R134.":key==="u9"?"Root authored the source; Incoming supplied genuine full source/API review.":key==="ten"?"R134 authored the source; Root supplied genuine source/API review and documentary native-format alignment.":key==="five"?"R134 authored the source; Incoming supplied genuine full3 review; R126's prior symbolic feedback remains distinct.":"R134 authored the direct-public wrap obstruction; Root supplied the genuine source/API report. Only existing original Boundary is imported."})),no_source_author_is_substituted_for_the_selected_genuine_source_peer:true,mathematical_review_reexecution:false,source_edits_by_preparer:false};
  check("five actual genuine source reports retained",authorship.source_authors.length===5&&targets.every(t=>!!t.original_source_review.commit));
  put("SOURCE_API_BINDINGS.json",json({schema:"p196-five-one-seven-lint-successor-source-api-bindings-v1",targets:targets.map((t,i)=>({module:t.module,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},source_review:t.original_source_review,...types[i]})),authorship,preparer_source_edit:false,mathematical_review_reexecution:false}));
  put("NATIVE_ATTEMPT_LINEAGE.json",json({schema:"p196-five-one-seven-lint-successor-native-lineage-v1",prior:{...pin("saved_acceptance"),identity:result.identity,status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,partition:result.partition,accepted_module_count:1,accepted_endpoint_count:1,accepted:clone(result.accepted),full_cohort_native_acceptance:false},known_accepted_targets_excluded:accepted,successor:{modules:targets.map(t=>t.module),counts,source_pairs:targets.map(t=>({module:t.module,source:t.source_origin_commit,audit:t.audit_origin_commit})),native_status:"UNATTEMPTED"},accepted_proof_reexecutions:0,original_requests:0,native_actions:0}));
  put("BASELINE_BINDINGS.json",json({schema:"p196-five-one-seven-lint-successor-baseline-v1",genuine_control:pin("baseline_peer"),genuine_root_control:pin("baseline_root"),reviewed_core:input.identity.baseline_core,documentary_final:input.identity.baseline_final,actual_base:input.identity.inactive_base,actual_base_tree:input.identity.base_tree,actual_base_equalities:input.actual_baseline_equalities,original_member_subtree_unchanged:input.base_original_member_subtree,unchanged_grafts:111,baseline_native_outcome:"Actual original run52002580912/job160786071035 accepted FourteenThirteen full1 through all three stages; OneSeven failed strict compilation on one unused binder; u9, Ten, Five and Wrap remained unattempted; saved transcript review199 PASS/0.",saved_original_acceptance:pin("saved_acceptance"),current_source_reviews:targets.map(t=>t.original_source_review)}));
  for(const name of ["prepare_affine_nine_consumers_gate.py","research-serotine95-affine-nine-consumers.yml.txt","scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json"])put("five-one-seven-lint-baseline/"+name,I[name].content);
  put("five-one-seven-lint-baseline/COMBINED_CONTROL_REVIEW.json",I.baseline_peer.content);
  put("five-one-seven-lint-baseline/ROOT_CONTROL_REVIEW.json",I.baseline_root.content);
  put("five-one-seven-lint-baseline/ORIGINAL_ACCEPTANCE.json",I.saved_acceptance.content);
  put("five-one-seven-lint-baseline/LEAN_ERRORS.txt",I.saved_diagnostics.content);
  put("ONE_SEVEN_UNUSED_BINDER_REPAIR_BINDING.json",json({schema:"p196-one-seven-unused-binder-native-repair-binding-v1",paired_source:pin("one_seven_source"),paired_audit:pin("one_seven_audit"),genuine_source_peer:pin("one_seven_peer"),actual_saved_failure:pin("saved_acceptance"),diagnostic:pin("saved_diagnostics"),original_source:pin("failed_one_seven_source"),complete_private_header_frame:repairFrame,bytes_delta:1,author_delta:repairDelta,author_delta_pin:pin("one_seven_repair_delta"),author_final_readback:pin("one_seven_repair_receipt"),native_acceptance:false,source_changed_by_preparer:false}));
  put("READINESS.json",json({schema:"p196-five-one-seven-lint-successor-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:descriptor,source_review_count:5,complete_public_type_count:9,old_original_imports:6,old_original_grafts:111,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0}));
  put("CHECKPOINT.md","# Inactive five remaining incoming profiles after one unused-binder correction\n\nThe actual reviewed engine baseline is ab773/1d3fa, with genuine Root and Incoming reports. Original run 52002580912/job160786071035 accepted FourteenThirteen full1 through all three stages, failed OneSeven's strict compile on unused hx, and left u9, Ten, Five and Wrap unattempted. All 34 accepted targets are excluded.\n\nThis distinct successor selects repaired OneSeven full1, unchanged u9 full1, Ten full3, Five full3 and Wrap full1: five modules, nine complete endpoints and fifteen stages. The historical unactivated FIVE6a29/3ba is not a current baseline or approval. The current source correction is exactly one ASCII underscore in one private binder; public types, complete audit and all proof bodies remain unchanged. R134's genuine source peer is bound separately from preparer/source authorship.\n\nThe same original-six/111 closure, strict parser, fixed limits, native execution, official replay and all original restoration mechanisms are preserved. Nineteen controller literals and three workflow labels carry complete forward/inverse frames; twenty-seven of32 callables and both nested closures remain byte-exact.\n\nThis source core is inactive and UNFROZEN. Current Root/independent approvals and activation-base fields remain null until genuine control review. Root alone chooses any activation and owns original endpoints, native execution and production intake. No source edit, original/binary/intake/native/accepted-proof/ref action is performed by this preparation.\n");
  const beforeAfterNames=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json","SOURCE_API_BINDINGS.json","NATIVE_ATTEMPT_LINEAGE.json"];
  put("METADATA_DELTA.json",json({schema:"p196-five-one-seven-lint-successor-metadata-delta-v1",frames:beforeAfterNames.map(name=>({path:P+"/"+name,before:I[name].content,after:files[name],before_pin:hashText(I[name].content),after_pin:hashText(files[name]),full_forward_replacement:true,full_inverse_replacement:true}))}));
  check("future activation base and current head remain genuinely unfrozen",input.activation_plan.status==="UNFROZEN"&&input.activation_plan.expected_current_native_head===null&&input.identity.activation_expected_head===null);
  check("all forbidden operations remain zero",Object.values(input.operations).every(x=>x===0));
  return {files,checks,targets,types,scope,project,contract,descriptor,counts,accepted,delta,functions,controllerPatches:cp,workflowPatches:wp,authorship,operations:clone(input.operations)};
  } catch(error) { error.executed_checks=checks; throw error; }
}



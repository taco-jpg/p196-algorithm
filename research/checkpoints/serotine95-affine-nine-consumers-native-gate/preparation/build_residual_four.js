function buildResidualFourSuccessor(input, hashText, pythonRegions) {
  const checks=[],files={};
  const check=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
  const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sort=x=>Array.isArray(x)?x.map(sort):(x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x);
  const canonical=x=>JSON.stringify(sort(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const I=input.inputs,P=input.identity.prefix, counts=input.identity.counts;
  const pin=k=>({commit:I[k].commit,path:I[k].path,...I[k].pin});
  const put=(name,text)=>{check("unique generated file "+name,!(name in files));files[name]=text;return hashText(text);};
  for(const [k,v] of Object.entries(I)){
    const h=hashText(v.content);
    check("actual input bytes/SHA/Git "+k,eq(h,v.pin)&&(!v.reported_git||h.git_blob===v.reported_git));
  }
  const baseScope=JSON.parse(I["scope.json"].content),baseProject=JSON.parse(I["PROJECT_CLOSURE.json"].content),baseContract=JSON.parse(I["CONTROL_REVIEW_CONTRACT.json"].content);
  const baseLineage=JSON.parse(I["NATIVE_ATTEMPT_LINEAGE.json"].content),result=JSON.parse(I.saved_acceptance.content),peer=JSON.parse(I.baseline_peer.content);
  check("exact inactive evidence base",input.identity.inactive_base==="4078b4b1fd7f201e4f17e866ab87f764bcd04a74");
  check("prior genuine control schema/status",peer.schema===baseContract.required_schema&&peer.status===baseContract.required_status&&peer.checks_failed===0&&peer.blockers.length===0);
  check("prior genuine reviewed core",peer.reviewed_commit===input.identity.baseline_core&&peer.source_snapshot===input.identity.baseline_core);
  check("prior genuine fixed scope",peer.new_module_count===3&&peer.new_endpoint_count===4&&peer.new_native_stages===9&&peer.old_module_count===6);
  for(const [role,key] of [["controller","prepare_affine_nine_consumers_gate.py"],["workflow","research-serotine95-affine-nine-consumers.yml.txt"],["project_closure","PROJECT_CLOSURE.json"],["original_graft_bindings","ORIGINAL_GIT_BINDINGS.json"],["additional_original_imports","ADDITIONAL_ORIGINAL_IMPORTS.json"],["additional_original_restorer","restore_original_members.py"]]){
    check("genuine prior role exact "+role,peer[role].bytes===I[key].pin.bytes&&peer[role].sha256===I[key].pin.sha256&&(peer[role].git_blob||peer[role].git_blob_sha1)===I[key].pin.git_blob);
  }
  check("saved partial original truth",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.partial_acceptance_verified===true&&result.full_cohort_native_acceptance===false&&result.checks_passed===257&&result.checks_failed===0);
  check("saved original exact identity",result.identity.run_id===51973942418&&result.identity.job_id===160694916550&&result.identity.head==="aa4818a6696893faee5a1cfa507018c1ed2da15b");
  check("two accepted and one failed",result.partition.accepted.length===2&&result.partition.failed.length===1&&result.partition.unattempted.length===0);
  const accepted=[...baseLineage.known_accepted_targets_excluded,...result.partition.accepted];
  check("twenty-two distinct accepted targets excluded",accepted.length===22&&new Set(accepted).size===22);
  const targets=[],types=[];
  for(const [index,key] of ["fourth","six_three_nine","six_three_fourteen","five"].entries()){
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
    check("exact expected full endpoint count "+key,endpoints.length===[1,1,1,2][index]);
    check("no accepted target selected "+key,!accepted.includes(module));
    check("exact peer imports "+key,eq(imports,review.imports));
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
  check("fixed new module/full-type/stage/old-import counts",counts.new_modules===4&&counts.new_endpoints===5&&counts.new_stages===12&&counts.old_imports===6);
  check("five complete selected endpoints",targets.reduce((n,t)=>n+t.endpoints.length,0)===5);
  const project=clone(baseProject);
  project.new_module_count=4;project.new_endpoint_count=5;project.new_native_stages=12;project.new_modules=targets.map(t=>({module:t.module,imports:clone(t.imports),endpoints:clone(t.endpoints)}));
  project.project_order=[...project.old_modules.map(x=>x.module),...targets.map(x=>x.module)];
  project.project_edges=Object.fromEntries(project.project_order.map(m=>[m,m==="P196.Foundations.LychrelDigitSums"?[]:clone((project.old_modules.find(x=>x.module===m)||project.new_modules.find(x=>x.module===m)).imports)]));
  check("all six original import records unchanged",eq(project.old_modules,baseProject.old_modules));
  check("old six import order unchanged",eq(project.project_order.slice(0,6),baseProject.project_order.slice(0,6)));
  const seen=new Set();
  for(const module of project.project_order){for(const imp of project.project_edges[module])check("closed topological import "+module+" -> "+imp,seen.has(imp));seen.add(module);}
  check("Foundation Std remains external",eq(project.standard_modules,["Std"])&&eq(project.old_modules[0].imports,["Std"]));
  put("PROJECT_CLOSURE.json",json(project));
  const typeInventory={schema:JSON.parse(I["FULL_TYPE_INVENTORY.json"].content).schema,new_module_count:4,new_endpoint_count:5,modules:types};
  put("FULL_TYPE_INVENTORY.json",json(typeInventory));
  const scope=clone(baseScope);
  scope.status="UNFROZEN";scope.source_commit=null;scope.activation_base=null;scope.root_control_review=null;scope.independent_control_review=null;
  scope.targets=targets;scope.new_module_count=4;scope.new_endpoint_count=5;scope.new_native_stages=12;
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
  controllerReplace('"""Inactive three new modules/full-four successor with six original import-only modules."""','"""Inactive four new modules/full-five successor with six original import-only modules."""',"fixed module and endpoint description");
  let block=literal("EXPECTED_MODULES");controllerReplace(block.whole,"EXPECTED_MODULES="+JSON.stringify(targets.map(t=>t.module),null,1),"ordered four selected modules");
  block=literal("EXPECTED_ENDPOINTS");controllerReplace(block.whole,"EXPECTED_ENDPOINTS="+JSON.stringify(targets.flatMap(t=>t.endpoints),null,1),"ordered five complete endpoints");
  const oldDescriptor=controller.match(/^TARGET_DESCRIPTOR_SHA="([0-9a-f]{64})"$/m)[1];
  controllerReplace('TARGET_DESCRIPTOR_SHA="'+oldDescriptor+'"','TARGET_DESCRIPTOR_SHA="'+descriptor+'"',"exact current target descriptor");
  block=literal("INPUT_PINS");const inputPins=clone(block.value);
  for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"]){const p=hashText(files[name]);inputPins[name]={bytes:p.bytes,sha256:p.sha256};}
  controllerReplace(block.whole,"INPUT_PINS="+JSON.stringify(inputPins,null,1),"project and complete-type pins only");
  for(const key of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
    block=literal(key);const oldReviews=baseScope.targets.map(t=>t.original_source_review.local_file),newReviews=targets.map(t=>t.original_source_review.local_file);
    const first=block.value.indexOf(oldReviews[0]);check("contiguous old source reviews "+key,first>=0&&eq(block.value.slice(first,first+3),oldReviews));
    const changed=clone(block.value);changed.splice(first,3,...newReviews);
    controllerReplace(block.whole,key+"="+JSON.stringify(changed,null,1),"selected genuine reviews "+key);
  }
  for(const [before,after,reason]of [
    ['assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==4','assert scope["new_module_count"]==4 and scope["new_endpoint_count"]==5',"scope module and endpoint counts"],
    ['assert scope["old_module_count"]==6 and scope["new_native_stages"]==9','assert scope["old_module_count"]==6 and scope["new_native_stages"]==12',"scope stage count"],
    ['assert review["new_module_count"]==3 and review["new_endpoint_count"]==4','assert review["new_module_count"]==4 and review["new_endpoint_count"]==5',"genuine control module and endpoint counts"],
    ['assert review["old_module_count"]==6 and review["new_native_stages"]==9','assert review["old_module_count"]==6 and review["new_native_stages"]==12',"genuine control stage count"],
    ['assert project["old_module_count"]==6 and project["new_module_count"]==3','assert project["old_module_count"]==6 and project["new_module_count"]==4',"project module count"],
    ['assert project["new_endpoint_count"]==4 and project["new_native_stages"]==9','assert project["new_endpoint_count"]==5 and project["new_native_stages"]==12',"project endpoint and stage counts"],
    ['assert index in (0,1,2)','assert index in (0,1,2,3)',"exact four source review positions"],
    ['assert len(self.receipts)==9 and len(self.accepted)==3','assert len(self.receipts)==12 and len(self.accepted)==4',"complete four-module twelve-stage receipts"],
    ['"modules":self.accepted,"endpoint_count":4,"explicit_imported_types":4','"modules":self.accepted,"endpoint_count":5,"explicit_imported_types":5',"accepted full-five result"],
    ['"strict_compilations":3,"official_same_object_replays":3,"native_processes":9','"strict_compilations":4,"official_same_object_replays":4,"native_processes":12',"truthful four-compile four-replay twelve-stage summary"],
    ['for index in range(1,4):','for index in range(1,5):',"collect all four imported audit sources"]
  ])controllerReplace(before,after,reason);
  check("eighteen controller substitutions",cp.length===18);
  let inverse=controller;for(const p of [...cp].reverse())inverse=inverse.replace(p.after,p.before);
  check("complete controller inverse exact",inverse===I["prepare_affine_nine_consumers_gate.py"].content);
  let workflow=I["research-serotine95-affine-nine-consumers.yml.txt"].content;
  for(const [before,after,reason]of [
    ["name: Verify Serotine95 three new affine consumers with four complete endpoints","name: Verify Serotine95 four new affine consumers with five complete endpoints","workflow display title"],
    ["Check three reviewed modules, four endpoints and six original imports","Check four reviewed modules, five endpoints and six original imports","workflow display review step"],
    ["Three strict compiles, official same-object replays and four-type imported audits","Four strict compiles, official same-object replays and five-type imported audits","workflow display audit step"]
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
  for(const value of ['FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','CAP=8*1024**3','BUDGET=1200','ALLOWED={"propext","Classical.choice","Quot.sound"}','assert len(self.receipts)==12 and len(self.accepted)==4','"strict_compilations":4','"official_same_object_replays":4','"native_processes":12']){
    check("fixed execution policy retained "+value,controller.includes(value));
  }
  check("entire original restorer remains exact",I["restore_original_members.py"].content===input.prior_final_files["restore_original_members.py"]);
  check("entire additional import descriptor remains exact",I["ADDITIONAL_ORIGINAL_IMPORTS.json"].content===input.prior_final_files["ADDITIONAL_ORIGINAL_IMPORTS.json"]);
  check("entire 111-graft descriptor remains exact",I["ORIGINAL_GIT_BINDINGS.json"].content===input.prior_final_files["ORIGINAL_GIT_BINDINGS.json"]);
  check("same original-members subtree at actual inactive base",input.base_original_member_subtree===input.prior_selected_original_metadata.original_member_subtree);
  const grafts=JSON.parse(I["ORIGINAL_GIT_BINDINGS.json"].content).grafts;
  check("all 111 inherited original grafts retained",grafts.length===111);
  const contract=clone(baseContract);contract.reviewed_commit=null;contract.source_snapshot=null;contract.new_module_count=4;contract.new_endpoint_count=5;contract.new_native_stages=12;contract.target_descriptor_sha256=descriptor;
  for(const [role,name] of [["controller","prepare_affine_nine_consumers_gate.py"],["workflow","research-serotine95-affine-nine-consumers.yml.txt"],["project_closure","PROJECT_CLOSURE.json"]])contract.roles[role]={path:P+"/"+name,...hashText(files[name])};
  check("all eight role identities preserved",Object.keys(contract.roles).length===8&&eq(Object.keys(contract.roles),Object.keys(baseContract.roles)));
  for(const role of ["original_provider","original_import_bindings"]){
    const declared=baseContract.roles[role],entry=input.base_directory.find(x=>x.path===declared.path);
    check("unchanged original role metadata "+role,!!entry&&entry.sha===declared.git_blob&&entry.size===declared.bytes&&peer[role].git_blob===declared.git_blob&&peer[role].sha256===declared.sha256);
  }
  check("source review reuse and no edits preserved",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0);
  put("CONTROL_REVIEW_CONTRACT.json",json(contract));
  const delta={schema:"p196-residual-four-control-delta-v1",baseline:{core:input.identity.baseline_core,final:input.identity.baseline_final,actual_evidence_base:input.identity.inactive_base,genuine_peer:pin("baseline_peer")},controller:{before:pin("prepare_affine_nine_consumers_gate.py"),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...hashText(controller)},patches:cp,full_forward_exact:true,full_inverse_exact:true},workflow:{before:pin("research-serotine95-affine-nine-consumers.yml.txt"),after:{path:P+"/research-serotine95-affine-nine-consumers.yml.txt",...hashText(workflow)},patches:wp,full_forward_exact:true,full_inverse_exact:true},restorer:{unchanged:true,binding:pin("restore_original_members.py")},counts,source_edits_by_preparer:false};
  put("CONTROL_DELTA.json",json(delta));
  const functions={schema:"p196-residual-four-function-bindings-v1",controller:{before:pin("prepare_affine_nine_consumers_gate.py"),after:{path:P+"/prepare_affine_nine_consumers_gate.py",...hashText(controller)},regions},callables:32,unchanged_callables:27,nested_closures:2,all_nested_closures_unchanged:true,restorer_unchanged:true};
  put("FUNCTION_BINDINGS.json",json(functions));
  put("RESTORATION_DELTA.json",json({schema:"p196-residual-four-restoration-delta-v1",baseline_core:input.identity.baseline_core,current_restorer:pin("restore_original_members.py"),substitutions:[],whole_source_unchanged:true,all_six_original_bindings_unchanged:true,grafts_unchanged:111,new_intake:0,new_old_native_calls:0}));
  put("SOURCE_API_BINDINGS.json",json({schema:"p196-residual-four-source-api-bindings-v1",targets:targets.map((t,i)=>({module:t.module,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},source_review:t.original_source_review,...types[i]})),fourth_original_source_author:"R134 /root/verification_access",fourth_current_repair_author:"Root",fourth_current_independent_reviewer:"Incoming, actual 7005bbc source review",five_current_source_author:"R126",five_current_independent_reviewer:"R134, actual 2d7fe760 source review",preparer_source_edit:false,mathematical_review_reexecution:false}));
  put("NATIVE_ATTEMPT_LINEAGE.json",json({schema:"p196-residual-four-native-lineage-v1",prior:{...pin("saved_acceptance"),identity:result.identity,status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,partition:result.partition,accepted_module_count:2,accepted_endpoint_count:3},known_accepted_targets_excluded:accepted,successor:{modules:targets.map(t=>t.module),counts,FourthPredecessor_repaired_pair:I.fourth_source.commit,SixThreeNine_first_attempt_pair:I.six_three_nine_source.commit,SixThreeFourteen_first_attempt_pair:I.six_three_fourteen_source.commit,FiveNineNine_corrected_first_attempt_pair:I.five_source.commit},accepted_proof_reexecutions:0,original_requests:0,native_actions:0}));
  put("BASELINE_BINDINGS.json",json({schema:"p196-residual-four-baseline-v1",genuine_control:pin("baseline_peer"),reviewed_core:input.identity.baseline_core,documentary_final:input.identity.baseline_final,actual_base:input.identity.inactive_base,actual_base_tree:input.identity.base_tree,actual_base_equalities:input.actual_baseline_equalities,original_member_subtree_unchanged:input.base_original_member_subtree,unchanged_grafts:111,fourth_repair_peer:pin("fourth_peer"),five_correction_peer:pin("five_peer")}));
  for(const name of ["prepare_affine_nine_consumers_gate.py","research-serotine95-affine-nine-consumers.yml.txt","scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json"])put("residual-four-baseline/"+name,I[name].content);
  put("residual-four-baseline/COMBINED_CONTROL_REVIEW.json",I.baseline_peer.content);
  put("READINESS.json",json({schema:"p196-residual-four-readiness-v1",status:"SOURCE_AND_ORIGINAL_CUSTODY_BOUND_CONTROLS_PENDING",source_commit:null,counts,target_descriptor_sha256:descriptor,source_review_count:4,complete_public_type_count:5,old_original_imports:6,old_original_grafts:111,root_control_review:null,independent_control_review:null,activation_base:null,activation_allowed:false,original_intake_required:false,new_native_calls:0}));
  put("CHECKPOINT.md","# Inactive FourthPredecessor / SixThreeNine / SixThreeFourteen / FiveNineNine successor\n\nExact scope: four new modules, five complete endpoints, twelve stages, six original imports. Base "+input.identity.inactive_base+".\n\nSaved original run51973942418 accepted OneNineSeven/full1 and TenSeventeenNine/full2, then failed FourthPredecessor. All twenty-two accepted targets are excluded. The current Root-authored Fourth repair has genuine Incoming review; both residual profiles and corrected FiveNineNine have genuine source/API reviews.\n\nController changes are eighteen complete reversible substitutions; workflow changes are three display labels. The strict stage, parser, resource limits, restoration implementation, old-six bindings and111 grafts remain unchanged. Five count/identity-bearing callables change, with twenty-seven whole callables and both closures exact.\n\nCurrent root/independent controls and activation remain pending. No ref, original endpoint, binary, production validator, intake or native action was performed.\n");
  const beforeAfterNames=["scope.json","PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","CONTROL_REVIEW_CONTRACT.json","SOURCE_API_BINDINGS.json","NATIVE_ATTEMPT_LINEAGE.json"];
  put("METADATA_DELTA.json",json({schema:"p196-residual-four-metadata-delta-v1",frames:beforeAfterNames.map(name=>({path:P+"/"+name,before:I[name].content,after:files[name],before_pin:hashText(I[name].content),after_pin:hashText(files[name]),full_forward_replacement:true,full_inverse_replacement:true}))}));
  check("all forbidden operations remain zero",Object.values(input.operations).every(x=>x===0));
  return {files,checks,targets,types,scope,project,contract,descriptor,counts,accepted,delta,functions,controllerPatches:cp,workflowPatches:wp,operations:clone(input.operations)};
}

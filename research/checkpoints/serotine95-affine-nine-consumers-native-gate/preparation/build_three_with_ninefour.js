function buildNextThree(input, hashText, pythonRegions) {
  const checks=[];
  function check(id,condition,detail){checks.push({id,pass:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw Error(id);}
  const clone=v=>JSON.parse(JSON.stringify(v));
  const json=v=>JSON.stringify(v,null,2)+"\n";
  const sorted=v=>Array.isArray(v)?v.map(sorted):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v);
  const canonical=v=>JSON.stringify(sorted(v)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const I=input.inputs, P=input.identity.prefix, files={}, grafts=[];
  const pin=k=>({commit:I[k].commit,path:I[k].path,...I[k].pin});
  function put(path,text){check("unique output "+path,!(path in files));files[path]=text;return hashText(text);}
  const baseScope=JSON.parse(I.scope.content),baseProject=JSON.parse(I.project.content),baseTypes=JSON.parse(I.full_types.content);
  const baseAdditional=JSON.parse(I.additional.content),baseGrafts=JSON.parse(I["baseline_ORIGINAL_GIT_BINDINGS.json"].content);
  const baseContract=JSON.parse(I.contract.content);
  const ready=JSON.parse(I.ready_descriptor.content), intake=JSON.parse(I.intake.content);
  const expected=input.nine_four_original_metadata.expected, metadata=input.nine_four_original_metadata.input_metadata;
  const fileManifest=JSON.parse(metadata.fileManifestFile.content);
  const acceptedSix=JSON.parse(I.accepted_six_receipt.content);
  check("accepted six receipt full eleven",acceptedSix.checks_failed===0&&acceptedSix.checks_passed===633&&acceptedSix.accepted_module_count===6&&acceptedSix.accepted_endpoint_count===11&&acceptedSix.native_stage_count===18&&acceptedSix.full_cohort_native_acceptance===true);
  check("accepted six actual identity",acceptedSix.identity.run_id===51965385590&&acceptedSix.identity.job_id===160667835078&&acceptedSix.identity.head==="bda6834349bca46fe73503262309820cd64a463d");
  const knownAccepted=[...JSON.parse(I["baseline_NATIVE_ATTEMPT_LINEAGE.json"].content).successor.known_accepted_targets_excluded,...acceptedSix.partition.accepted];
  check("nineteen distinct accepted targets",knownAccepted.length===19&&new Set(knownAccepted).size===19);
  const targets=[], typeModules=[];
  for(const [index,key] of ["eleven_nine","one_nine_seven","fourth"].entries()){
    const review=JSON.parse(I[key+"_peer"].content),source=I[key+"_source"],audit=I[key+"_audit"];
    check("peer status "+key,review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.blockers.length===0&&review.native_acceptance===false&&review.full_expanded_audit_matches_public_type_byte_for_byte===true);
    check("peer origin "+key,review.reviewed_commit===source.commit&&review.source.commit===source.commit&&review.audit.commit===audit.commit);
    for(const role of ["source","audit"]){
      const f=I[key+"_"+role], r=review[role], h=hashText(f.content);
      check("exact "+key+" "+role,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===(r.git_blob_sha1||r.git_blob)&&r.path===f.path&&eq(h,f.pin));
    }
    const module=review.module, short=module.split(".").pop(),endpoints=review.endpoints;
    check("single full endpoint "+key,endpoints.length===1);
    check("new target excluded from historical accepted "+key,!knownAccepted.includes(module));
    const imports=[...source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    check("source import peer "+key,eq(imports,review.imports));
    check("audit exact import "+key,eq([...audit.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]));
    const sourceCommands=[...source.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    const auditCommands=[...audit.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
    const namespaceStart=source.content.indexOf("namespace "+module+"\n"),namespaceEnd=source.content.lastIndexOf("end "+module);
    check("namespace and print order "+key,namespaceStart>=0&&namespaceEnd>namespaceStart&&[...source.content.matchAll(/^#print axioms (.+)$/gm)].every(m=>m.index>namespaceStart&&m.index<namespaceEnd));
    check("resolved axiom endpoints "+key,eq(sourceCommands.map(c=>c.includes(".")?c:module+"."+c),endpoints)&&eq(auditCommands,endpoints));
    const pub={},rawPub={},exp={},rawExp={};
    for(const m of source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){
      const name=module+"."+m[1],start=m.index+m[0].length,end=source.content.indexOf(":=",start);
      rawPub[name]=source.content.slice(start,end);pub[name]=rawPub[name].trim();
    }
    const examples=[...audit.content.matchAll(/^example\b/gm)];
    check("full public and audit cardinality "+key,Object.keys(pub).length===1&&examples.length===1);
    examples.forEach((m,i)=>{const start=m.index+m[0].length,end=audit.content.indexOf(":=",start);rawExp[endpoints[i]]=audit.content.slice(start,end);exp[endpoints[i]]=rawExp[endpoints[i]].trim();});
    check("literal expanded types "+key,eq(pub,exp)&&eq(pub,review.full_public_types)&&eq(exp,review.full_expanded_types));
    check("source exact paired import controls "+key,!/^\s*(axiom|unsafe|opaque)\b/m.test(source.content)&&!/\b(sorry|admit|native_decide)\b/.test(source.content));
    const reviewPin={...pin(key+"_peer"),local_file:"reviews/"+short+".COMBINED_REVIEW.json"};
    const target={module,endpoints:clone(endpoints),
      source_origin_commit:source.commit,source_origin_path:source.path,source_path:P+"/sources/"+short+".lean.txt",source_bytes:source.pin.bytes,source_sha256:source.pin.sha256,source_git_blob:source.pin.git_blob,
      audit_origin_commit:audit.commit,audit_origin_path:audit.path,audit_path:P+"/sources/ImportedAudit"+(index+1)+".lean.txt",audit_bytes:audit.pin.bytes,audit_sha256:audit.pin.sha256,audit_git_blob:audit.pin.git_blob,
      imports,source_axiom_commands:sourceCommands,audit_axiom_commands:auditCommands,source_axiom_namespace:module,source_axiom_resolved_endpoints:clone(endpoints),explicit_imported_types:1,original_source_review:reviewPin,source_or_audit_edited:false};
    targets.push(target);
    typeModules.push({module,endpoints:clone(endpoints),full_public_types:pub,full_expanded_types:exp,raw_public_types:rawPub,raw_expanded_types:rawExp});
    put("sources/"+short+".lean.txt",source.content);put("sources/ImportedAudit"+(index+1)+".lean.txt",audit.content);put(reviewPin.local_file,I[key+"_peer"].content);
  }
  const oldModule=ready.module;
  check("exact added original module",oldModule==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile");
  check("ready actual intake",ready.readiness===true&&intake.restoration_ready===true&&intake.checks_passed===739&&intake.checks_failed===0&&intake.blockers.length===0);
  check("ready report exact pin",eq(ready.intake_review,pin("intake")));
  check("ready original partial identity",eq(ready.original,intake.original)&&ready.original.run_id===51948507121&&ready.original.job_id===160614847057&&ready.original.conclusion==="failure");
  check("ready actual partial partition",eq(ready.original_partition,intake.original_partition)&&intake.accepted_module_count===1&&intake.accepted_endpoint_count===1&&intake.original_cohort_status==="FAILED_FIRST_MODULE_ACCEPTED"&&intake.cohort_receipt===null);
  check("ready carrier exact",eq(ready.actual_carrier,intake.carrier)&&eq(ready.archive.original_artifact_acquisitions,{prior:0,current:1,total:1}));
  check("ready no new native or intake",intake.core_invocation.core_invocation===1&&intake.core_invocation.proof_native_commands===0&&intake.core_invocation.original_artifact_endpoint_requests===0&&intake.core_invocation.original_job_log_endpoint_requests===0);
  const localPrefix="original-members/nine-fourteen/";
  function originRecord(v,local){return {commit:v.commit,path:v.path,bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob,local_file:local};}
  function member(name){
    const v=fileManifest.files["members/"+name];
    check("intaken manifest member "+name,!!v&&v.role==="unchanged-original-zip-member");
    return {member:name,commit:ready.actual_carrier.commit,path:ready.actual_carrier.prefix+"/members/"+name,bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob,local_file:localPrefix+name};
  }
  const members=expected.required_members.map(member);
  check("fixed prior intake selected members",members.length===27&&new Set(members.map(x=>x.member)).size===27);
  const byMember=Object.fromEntries(members.map(x=>[x.member,x]));
  const convert=v=>{check("intake member crossbind "+v.member,!!byMember[v.member]);const x=byMember[v.member];check("intake member pins "+v.member,x.bytes===v.bytes&&x.sha256===v.sha256&&x.git_blob===v.git_blob&&x.commit===v.carrier_commit&&x.path===v.carrier_path);return clone(x);};
  const originalModule=intake.modules[0];
  check("selected actual original module",originalModule.module===oldModule&&originalModule.target_index===1);
  const intakeBinding={...pin("intake"),local_file:localPrefix+"INTAKE_REVIEW.json"};
  const manifestBinding=originRecord(ready.archive.file_manifest,localPrefix+"FILE_MANIFEST.json");
  const transportBinding=originRecord(ready.archive.transport_receipt,localPrefix+"TRANSPORT_RECEIPT.json");
  const readyBinding={...pin("ready_descriptor"),local_file:localPrefix+"RESTORATION_DESCRIPTOR.json"};
  for(const [name,v] of [["fileManifestFile",manifestBinding],["transportReceiptFile",transportBinding]]){
    const actual=metadata[name],h=hashText(actual.content);check("metadata exact hash "+name,h.bytes===v.bytes&&h.sha256===v.sha256&&h.git_blob===v.git_blob&&actual.commit===v.commit&&actual.path===v.path);
  }
  const assertionPaths=[
    ["schema"],["status"],["checks_passed"],["checks_failed"],["blockers"],["original"],["carrier"],
    ["archive","bytes"],["archive","sha256"],["archive","computed_git_blob"],["archive","whole_blob_status"],
    ["accepted_module_count"],["accepted_endpoint_count"],["modules",0],["cohort_receipt"],["failed_second_compile"],
    ["dependency_context"],["run_identity"],["native_result"],["manifest"],["original_cohort_status"],["original_partition"],
    ["unattempted_modules"],["restoration_ready"],["core_invocation"],["original_artifact_acquisitions"],
    ["original_artifact_endpoint_requests_by_intake"],["original_job_log_endpoint_requests_by_intake"],["new_native_calls"],
    ["accepted_proof_reexecutions"],["new_mathematical_credit"],["trace"],["canonical_replay_key"]
  ];
  const intakeAssertions=assertionPaths.map(path=>{let v=intake;for(const k of path)v=v[k];check("actual intake assertion exists "+path.join("."),v!==undefined);return {path,value:clone(v)};});
  const spec={
    expected:{module:oldModule,run_id:ready.original.run_id,run_attempt:1,source_commit:ready.original.head_sha,original_source_packet_commit:expected.scope_expected.source_commit,target_index:1,
      source:{bytes:ready.source.bytes,sha256:ready.source.sha256,git_blob:ready.source.git_blob},audit:{bytes:ready.audit.bytes,sha256:ready.audit.sha256,git_blob:ready.audit.git_blob},
      imports:clone(expected.targets[0].imports),source_imports:clone(expected.targets[0].imports),endpoints:clone(ready.endpoints)},
    original:clone(ready.original),original_cohort_status:"FAILED",carrier:clone(ready.actual_carrier),
    archive:{bytes:ready.archive.bytes,sha256:ready.archive.sha256,computed_git_blob:ready.archive.computed_git_blob,whole_blob_stored:false,original_artifact_acquisitions:clone(ready.archive.original_artifact_acquisitions)},
    intake_review:intakeBinding,intake_assertions:intakeAssertions,file_manifest:manifestBinding,transport_receipt:transportBinding,members,
    source_member:convert(originalModule.source),object:convert(originalModule.object),audit_member:convert(originalModule.audit),accepted_module:convert(originalModule.accepted_module),
    manifest:convert(intake.manifest),dependency_context:convert(intake.dependency_context),run_identity:convert(intake.run_identity),native_result:convert(intake.native_result),cohort_receipt:null,
    stage_receipts:originalModule.stage_receipts.map(convert),stage_started:originalModule.stage_started.map(convert),stage_logs:originalModule.stage_logs.map(convert),trace:null,canonical_replay_key:null,
    ready_descriptor:readyBinding,original_partition:clone(intake.original_partition),failed_original_stage_members:Object.fromEntries(Object.entries(intake.failed_second_compile).filter(([k,v])=>v&&typeof v==="object"&&v.member).map(([k,v])=>[k,convert(v)])),
    original_target_map_keys:expected.scope_expected.targets.map(t=>t.module),prior_intake_selected_members:27,
    no_current_archive_reconstruction:true,no_current_intake_invocation:true
  };
  check("accepted packet origin is actual controller core",spec.expected.original_source_packet_commit==="1d7f384753219723dd947e719b671cc6ddb43937");
  check("accepted object exact original",spec.object.bytes===2243912&&spec.object.git_blob==="03e364d6f965b2a0d3af84a42bef00894f199ecb"&&spec.object.sha256==="4376289a0e18ae89c58cee3fbad275356301737885e1f8baf788f3c1f2f9a273");
  check("original four map keys retained",spec.original_target_map_keys.length===4&&eq(spec.original_target_map_keys,[oldModule,"P196.Actual196NongrowthAdjacency.TenTwelveElevenNineIncomingProfile","P196.Actual196NongrowthAdjacency.FourElevenThirteenAffineIncomingProfile","P196.Actual196NongrowthAdjacency.Source35FifthColumnConstraint"]));
  const additional=clone(baseAdditional);additional.selected_modules.push(oldModule);additional.modules.push(spec);
  check("old four additional descriptors exact",eq(additional.modules.slice(0,4),baseAdditional.modules)&&eq(additional.selected_modules.slice(0,4),baseAdditional.selected_modules));
  const originalBindings=clone(baseGrafts);
  for(const x of [...members,intakeBinding,manifestBinding,transportBinding,readyBinding]){
    const g={path:x.local_file,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob,origin_commit:x.commit,origin_path:x.path,role:"previously-intaken-original-member-or-evidence"};
    check("new graft unique "+g.path,!originalBindings.grafts.some(q=>q.path===g.path));
    originalBindings.grafts.push(g);grafts.push({path:P+"/"+g.path,mode:"100644",type:"blob",sha:g.git_blob,bytes:g.bytes,origin_commit:g.origin_commit,origin_path:g.origin_path});
  }
  check("old eighty grafts exact",eq(originalBindings.grafts.slice(0,80),baseGrafts.grafts));
  check("new thirty one grafts",grafts.length===31&&originalBindings.grafts.length===111);
  const oldProject=clone(baseProject.old_modules);
  oldProject.push({module:oldModule,imports:clone(spec.expected.imports),source_bytes:spec.source_member.bytes,source_sha256:spec.source_member.sha256,object_bytes:spec.object.bytes,object_sha256:spec.object.sha256,
    status:"EXISTING_ORIGINAL_ACCEPTED_CONTEXT",provenance:"Actual 739-check saved-byte intake and three original PASS receipts; the original cohort failed on its second module. Restore this one accepted module only.",carrier:clone(spec.carrier),intake_review:clone(intakeBinding),ready_descriptor:clone(readyBinding),trace:null,canonical_replay_key:null,new_native_calls:0});
  const oldNames=oldProject.map(x=>x.module),newNames=targets.map(t=>t.module),endpoints=targets.flatMap(t=>t.endpoints);
  check("original dependency order",spec.expected.imports.every(m=>oldNames.indexOf(m)>=0&&oldNames.indexOf(m)<oldNames.indexOf(oldModule)));
  const project=clone(baseProject);
  Object.assign(project,{status:"REVIEWED_SOURCES_AND_SIX_ORIGINAL_IMPORTS_BOUND_NATIVE_PENDING",old_module_count:6,new_module_count:3,new_endpoint_count:3,new_native_stages:9,old_modules:oldProject,new_modules:targets.map(t=>({module:t.module,imports:clone(t.imports),endpoints:clone(t.endpoints)})),project_order:[...oldNames,...newNames]});
  project.project_edges=Object.fromEntries([...project.old_modules,...project.new_modules].map(t=>[t.module,t.imports.filter(n=>n.startsWith("P196."))]));
  project.qualification="Foundation uses the unchanged original92 restorer. Five additional modules use already-intaken original Git members and receipts, including the accepted first module of the failed NineFourteen cohort. No old compilation, replay, new intake, archive reconstruction or original endpoint request.";
  let seen=new Set();for(const node of [...project.old_modules,...project.new_modules]){check("topological imports "+node.module,project.project_edges[node.module].every(m=>seen.has(m)));seen.add(node.module);}
  check("old five project nodes exact",eq(project.old_modules.slice(0,5),baseProject.old_modules));
  const scope=clone(baseScope);Object.assign(scope,{status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null,targets,new_module_count:3,new_endpoint_count:3,old_module_count:6,new_native_stages:9});
  const fullTypes={schema:baseTypes.schema,new_module_count:3,new_endpoint_count:3,modules:typeModules};
  const descriptorSHA=hashText(canonical(targets)).sha256;
  const restorerPatches=[],controllerPatches=[],workflowPatches=[];
  function replaceUnique(text,before,after,patches,label){check("unique replacement "+label,before!==after&&text.split(before).length===2);const out=text.replace(before,after);patches.push({label,before,after});return out;}
  let restorer=I.restorer.content;
  restorer=replaceUnique(restorer,'"""Restore four already-intaken original modules from immutable Git members; no proof commands."""','"""Restore five already-intaken original modules from immutable Git members; no proof commands."""',restorerPatches,"additional restore docstring");
  const additionalBlock=restorer.match(/ADDITIONAL_MODULES=\[[\s\S]*?\n\]/)[0];
  restorer=replaceUnique(restorer,additionalBlock,"ADDITIONAL_MODULES="+JSON.stringify(additional.selected_modules,null,1),restorerPatches,"append original NineFourteen module");
  restorer=replaceUnique(restorer,'record("original-four-additional-dependencies.json",{\n        "status":"REUSED_FOUR_PREVIOUSLY_INTAKEN_ORIGINAL_OBJECTS",','record("original-five-additional-dependencies.json",{\n        "status":"REUSED_FIVE_PREVIOUSLY_INTAKEN_ORIGINAL_OBJECTS",',restorerPatches,"additional receipt cardinality");
  const sourceFiles={"PROJECT_CLOSURE.json":json(project),"FULL_TYPE_INVENTORY.json":json(fullTypes),"ADDITIONAL_ORIGINAL_IMPORTS.json":json(additional),"ORIGINAL_GIT_BINDINGS.json":json(originalBindings),"restore_original_members.py":restorer};
  let controller=I.controller.content;
  const replaceController=(b,a,label)=>{controller=replaceUnique(controller,b,a,controllerPatches,label);};
  replaceController('"""Inactive six remaining/new modules/full-eleven successor with five original import-only modules."""','"""Inactive three new modules/full-three successor with six original import-only modules."""',"fixed scope docstring");
  for(const [name,value] of [["EXPECTED_MODULES",newNames],["EXPECTED_ENDPOINTS",endpoints],["EXPECTED_OLD_MODULES",oldNames]]){
    const b=controller.match(new RegExp(name+"=\\[[\\s\\S]*?\\n\\]"))[0];replaceController(b,name+"="+JSON.stringify(value,null,1),name);
  }
  replaceController(controller.match(/TARGET_DESCRIPTOR_SHA="[0-9a-f]{64}"/)[0],'TARGET_DESCRIPTOR_SHA="'+descriptorSHA+'"',"target descriptor");
  const oldInputBlock=controller.match(/INPUT_PINS=\{[\s\S]*?\n\}/)[0],inputPins=JSON.parse(oldInputBlock.slice("INPUT_PINS=".length));
  for(const [k,text] of Object.entries(sourceFiles)){const h=hashText(text);inputPins[k]={bytes:h.bytes,sha256:h.sha256};}
  replaceController(oldInputBlock,"INPUT_PINS="+JSON.stringify(inputPins,null,1),"bound executable inputs");
  const oldReviews=baseScope.targets.map(t=>t.original_source_review.local_file);
  for(const name of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
    const b=controller.match(new RegExp(name+"=\\[[\\s\\S]*?\\n\\]"))[0],list=JSON.parse(b.slice(name.length+1)),first=list.indexOf(oldReviews[0]);
    check("old contiguous source review list "+name,eq(list.slice(first,first+oldReviews.length),oldReviews));list.splice(first,oldReviews.length,...targets.map(t=>t.original_source_review.local_file));
    replaceController(b,name+"="+JSON.stringify(list,null,1),name+" selected source reviews");
  }
  const edits=[
    ['assert scope["new_module_count"]==6 and scope["new_endpoint_count"]==11','assert scope["new_module_count"]==3 and scope["new_endpoint_count"]==3',"scope new counts"],
    ['assert scope["old_module_count"]==5 and scope["new_native_stages"]==18','assert scope["old_module_count"]==6 and scope["new_native_stages"]==9',"scope old and stages"],
    ['assert review["new_module_count"]==6 and review["new_endpoint_count"]==11','assert review["new_module_count"]==3 and review["new_endpoint_count"]==3',"review new counts"],
    ['assert review["old_module_count"]==5 and review["new_native_stages"]==18','assert review["old_module_count"]==6 and review["new_native_stages"]==9',"review old and stages"],
    ['assert project["old_module_count"]==5 and project["new_module_count"]==6','assert project["old_module_count"]==6 and project["new_module_count"]==3',"project modules"],
    ['assert project["new_endpoint_count"]==11 and project["new_native_stages"]==18','assert project["new_endpoint_count"]==3 and project["new_native_stages"]==9',"project endpoints and stages"],
    ['assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==80','assert bindings["original_payload_downloads"]==0 and len(bindings["grafts"])==111',"exact prior-member graft count"],
    ['assert index in (0,1,2,3,4,5)','assert index in (0,1,2)',"source review index"],
    ['assert len(dependencies)==5 and set(dependencies)==set(EXPECTED_OLD_MODULES)','assert len(dependencies)==6 and set(dependencies)==set(EXPECTED_OLD_MODULES)',"prepared old import count"],
    ['"old_module_count":5,"old_builds":0,"old_replays":0,"new_tool_builds":0,','"old_module_count":6,"old_builds":0,"old_replays":0,"new_tool_builds":0,',"prepared receipt old count"],
    ['"source_object_files":10,"lake_trace_synthesized":False,"ledger_written":False','"source_object_files":12,"lake_trace_synthesized":False,"ledger_written":False',"prepared source and object count"],
    ['assert self.bound["old_module_count"]==5 and len(self.bound["dependencies"])==5','assert self.bound["old_module_count"]==6 and len(self.bound["dependencies"])==6',"native old context count"],
    ['assert len(self.receipts)==18 and len(self.accepted)==6','assert len(self.receipts)==9 and len(self.accepted)==3',"final stage count"],
    ['"modules":self.accepted,"endpoint_count":11,"explicit_imported_types":11,','"modules":self.accepted,"endpoint_count":3,"explicit_imported_types":3,',"final endpoint count"],
    ['"old_source_object_files_unchanged":10,"old_module_builds":0,"old_module_replays":0,','"old_source_object_files_unchanged":12,"old_module_builds":0,"old_module_replays":0,',"final old source object count"],
    ['"strict_compilations":6,"official_same_object_replays":6,"native_processes":18,','"strict_compilations":3,"official_same_object_replays":3,"native_processes":9,',"final native action count"],
    ['for index in range(1,7):','for index in range(1,4):',"selected audit collection range"]
  ];
  for(const [b,a,l] of edits)replaceController(b,a,l);
  let workflow=I.workflow.content;
  const wfEdits=[
    ["name: Verify Serotine95 six remaining and new affine consumers with eleven complete endpoints","name: Verify Serotine95 three new affine consumers with three complete endpoints","workflow title"],
    ["Check six reviewed modules, eleven endpoints and five original imports","Check three reviewed modules, three endpoints and six original imports","workflow preflight label"],
    ["Restore five accepted original modules and original official runtime","Restore six accepted original modules and original official runtime","workflow restoration label"],
    ["Six strict compiles, official same-object replays and eleven-type imported audits","Three strict compiles, official same-object replays and three-type imported audits","workflow native label"]
  ];
  for(const [b,a,l] of wfEdits)workflow=replaceUnique(workflow,b,a,workflowPatches,l);
  function inverse(text,patches){for(const p of [...patches].reverse()){check("inverse unique "+p.label,text.split(p.after).length===2);text=text.replace(p.after,p.before);}return text;}
  check("whole controller inverse",inverse(controller,controllerPatches)===I.controller.content);
  check("whole restorer inverse",inverse(restorer,restorerPatches)===I.restorer.content);
  check("whole workflow inverse",inverse(workflow,workflowPatches)===I.workflow.content);
  const beforeC=pythonRegions(I.controller.content),afterC=pythonRegions(controller),beforeR=pythonRegions(I.restorer.content),afterR=pythonRegions(restorer);
  const functions=afterC.map((r,i)=>{check("controller region identity "+r.name,r.name===beforeC[i].name&&r.kind===beforeC[i].kind);return {name:r.name,kind:r.kind,before:hashText(beforeC[i].body),after:hashText(r.body),unchanged:r.body===beforeC[i].body};});
  const restoreFunctions=afterR.map((r,i)=>({name:r.name,kind:r.kind,before:hashText(beforeR[i].body),after:hashText(r.body),unchanged:r.body===beforeR[i].body}));
  const changed=functions.filter(r=>!r.unchanged).map(r=>r.name);
  check("only expected count-bearing regions change",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate","NativeGate.__init__","NativeGate.execute","collect"]));
  for(const name of ["native_limits","child_limits","observed_axioms","NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt","restore_original_imports","provider_module","execute","main"]){
    check("unchanged runtime primitive "+name,functions.find(f=>f.name===name).unchanged);
  }
  check("five original restoration functions unchanged",restoreFunctions.filter(f=>f.name!=="restore").every(f=>f.unchanged));
  check("only restoration final label changes",restoreFunctions.filter(f=>!f.unchanged).length===1&&restoreFunctions.find(f=>f.name==="restore").unchanged===false);
  check("workflow executable lines unchanged",eq(I.workflow.content.split("\n").filter(l=>!l.startsWith("name:")&&!l.includes("- name:")),workflow.split("\n").filter(l=>!l.startsWith("name:")&&!l.includes("- name:"))));
  for(const [name,text] of Object.entries(sourceFiles))put(name,text);
  put("scope.json",json(scope));put("prepare_affine_nine_consumers_gate.py",controller);put("research-serotine95-affine-nine-consumers.yml.txt",workflow);
  const roles=clone(baseContract.roles);
  for(const [name,value] of Object.entries(roles)){const rel=value.path.slice(P.length+1);if(files[rel])Object.assign(value,hashText(files[rel]));}
  const contract=clone(baseContract);Object.assign(contract,{reviewed_commit:null,source_snapshot:null,new_module_count:3,new_endpoint_count:3,new_native_stages:9,old_module_count:6,target_descriptor_sha256:descriptorSHA,roles});
  put("CONTROL_REVIEW_CONTRACT.json",json(contract));
  const delta={schema:"p196-ninefour-import-three-control-delta-v1",baseline:{core:input.baseline_control_core,complete:input.baseline_control_final,executed_activation:input.identity.accepted_activation,controller:pin("controller"),workflow:pin("workflow"),genuine_peer:pin("baseline_peer"),root:pin("baseline_root")},
    controller:{before:hashText(I.controller.content),after:hashText(controller),replacements:controllerPatches,whole_inverse_exact:true},
    workflow:{before:hashText(I.workflow.content),after:hashText(workflow),replacements:workflowPatches,whole_inverse_exact:true},
    changed_function_regions:changed,unchanged_runtime_and_parsers:true,source_or_audit_changes:false};
  put("CONTROL_DELTA.json",json(delta));
  const restorationDelta={schema:"p196-ninefour-original-restoration-delta-v1",baseline_restorer:pin("restorer"),restorer:{before:hashText(I.restorer.content),after:hashText(restorer),replacements:restorerPatches,whole_inverse_exact:true},
    functions:restoreFunctions,old_four_specs_exact:true,old_eighty_grafts_exact:true,
    additional_descriptor:{before:I.additional.content,after:sourceFiles["ADDITIONAL_ORIGINAL_IMPORTS.json"],whole_inverse:"Remove the final module/spec only; the first four arrays and all other keys are byte-order exact under JSON serialization."},
    graft_descriptor:{before:I["baseline_ORIGINAL_GIT_BINDINGS.json"].content,after:sourceFiles["ORIGINAL_GIT_BINDINGS.json"],appended_grafts:31},
    new_original:readyBinding,new_genuine_intake:intakeBinding,partial_cohort_status:"FAILED",selected_original_members:27,original_target_map_keys:spec.original_target_map_keys,production_validator_invocations:0,binary_reads:0,original_requests:0};
  put("RESTORATION_DELTA.json",json(restorationDelta));
  put("FUNCTION_BINDINGS.json",json({schema:"p196-ninefour-import-three-function-bindings-v1",controller:{before:pin("controller"),after:hashText(controller),regions:functions},restorer:{before:pin("restorer"),after:hashText(restorer),regions:restoreFunctions},callables:32,unchanged_callables:functions.filter(x=>x.kind==="def"&&!x.name.includes(".kill_group")&&!x.name.includes(".interrupt")&&x.unchanged).length,nested_closures:2}));
  put("RESTORATION_CONTRACT.json",json({schema:"p196-ninefour-import-three-restoration-contract-v1",status:"BOUND_ACTUAL_PREVIOUSLY_INTAKEN_ORIGINAL_BYTES",old_modules:oldNames,old_module_count:6,original_foundation_unchanged:true,old_four_additional_specs_unchanged:true,old_eighty_grafts_unchanged:true,additional_original_module:spec.expected,ready_descriptor:readyBinding,genuine_intake:intakeBinding,checks_passed:739,checks_failed:0,original_partition:spec.original_partition,partial_original_stage_count:4,accepted_original_stages:3,accepted_original_endpoints:1,selected_intake_members:27,appended_graft_count:31,original_objects_restored:6,new_proof_commands:0,new_intake_invocations:0,original_endpoint_requests:0,archive_reconstruction:false,restoration_algorithms_unchanged:true,canonical_replay_key:null,trace:null}));
  put("SOURCE_API_BINDINGS.json",json({schema:"p196-ninefour-import-three-source-api-bindings-v1",targets:targets.map((t,i)=>({module:t.module,source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},source_review:t.original_source_review,...typeModules[i]})),fourth_source_author:"R134 /root/verification_access",fourth_source_independent_reviewer:"Root; actual 7b1f8c report, not the preparation author",source_changes:false,mathematical_review_reexecution:false}));
  const lineage={schema:"p196-ninefour-import-three-native-lineage-v1",prior:{...pin("accepted_six_receipt"),identity:acceptedSix.identity,checks_passed:acceptedSix.checks_passed,checks_failed:0,partition:acceptedSix.partition,accepted_module_count:6,accepted_endpoint_count:11,native_stage_count:18},known_accepted_targets_excluded:knownAccepted,successor:{modules:newNames,counts:{new_modules:3,new_endpoints:3,new_native_stages:9,old_modules:6},original_NineFourteen_intake:intakeBinding,original_NineFourteen_partial_partition:spec.original_partition},accepted_proof_reexecutions:0,original_requests:0,native_actions:0};
  put("NATIVE_ATTEMPT_LINEAGE.json",json(lineage));
  put("BASELINE_BINDINGS.json",json({schema:"p196-ninefour-import-three-baseline-v1",actual_base:input.publication.base_commit,actual_tree:input.publication.base_tree,accepted_engine:{core:input.baseline_control_core,final:input.baseline_control_final,executed_activation:input.identity.accepted_activation},independent_peer:pin("baseline_peer"),root_review:pin("baseline_root"),source_files:{controller:pin("controller"),workflow:pin("workflow"),restorer:pin("restorer"),additional:pin("additional"),grafts:pin("baseline_ORIGINAL_GIT_BINDINGS.json")},current_source_preservation:true}));
  const baseCopies={"three-with-ninefour-baseline/prepare_affine_nine_consumers_gate.py":I.controller.content,"three-with-ninefour-baseline/research-serotine95-affine-nine-consumers.yml.txt":I.workflow.content,"three-with-ninefour-baseline/restore_original_members.py":I.restorer.content,"three-with-ninefour-baseline/COMBINED_CONTROL_REVIEW.json":I.baseline_peer.content,"three-with-ninefour-baseline/ROOT_CONTROL_REVIEW.json":I.baseline_root.content,"three-with-ninefour-baseline/ADDITIONAL_ORIGINAL_IMPORTS.json":I.additional.content,"three-with-ninefour-baseline/ORIGINAL_GIT_BINDINGS.json":I["baseline_ORIGINAL_GIT_BINDINGS.json"].content,"three-with-ninefour-baseline/scope.json":I.scope.content};
  for(const [k,v] of Object.entries(baseCopies))put(k,v);
  put("READINESS.json",json({schema:"p196-ninefour-import-three-readiness-v1",status:"SOURCE_AND_INACTIVE_CONTROLS_PREPARED_REVIEWS_PENDING",source_snapshot:null,source_api_reviews_complete:true,root_control_review:null,independent_control_review:null,original_custody_ready:true,original_restoration_algorithms_unchanged:true,counts:{new_modules:3,full_endpoints:3,native_stages:9,old_modules:6},activation_branch:scope.activation_branch,activation_performed:false,new_native_actions:0,accepted_native_reexecutions:0,original_endpoint_requests:0,workflow_commands_and_resources_identical:true,workflow_label_substitutions:workflowPatches.length}));
  put("CHECKPOINT.md","# Three new profiles with six original imports\n\nThis inactive packet selects ElevenFourteenNineIncomingProfile, OneNineSevenIncomingProfile and NineFourteenTenTwoFourthPredecessorProfile, in that order: three new modules, three complete imported endpoint types and nine native stages. All 19 previously accepted targets are excluded from the new target list.\n\nThe existing five accepted imports remain exact. The sixth import is the original accepted NineFourteenTenTwoIncomingProfile object from run 51948507121, restored from immutable Git members authenticated by Root's completed 739-check saved-byte intake. That original cohort failed during TenTwelve; only NineFourteen was accepted. Its 27 selected members, all four original target-map keys, three accepted receipts and failed second compile remain bound. No old module is compiled or replayed.\n\nThe controller keeps the established strict compile, official same-object replay, expanded imported audit, axiom parser, limits and acquisition policy. Counts, selected source pins, original import lists and receipt cardinalities are the only controller adaptations. The member-restoration algorithms are unchanged; the restorer adds one module name and updates the final additional-import receipt label. Complete reversible substitutions and immutable baseline copies accompany this packet.\n\nR134 authored the fourth-predecessor source; Root's independent source/API report is the sole source approval for that target. This preparation does not approve its own mathematical source. Incoming and Root own the two current control reviews. All approvals and activation base remain null until those actual reviews and Root's final freeze.\n\nNo original endpoint, binary member, archive reconstruction, byte-intake validator, native command, ref mutation or active workflow creation occurred during preparation. The existing repository catalog/native maintenance commands are reserved to Root's explicitly assigned execution lane; this immutable proposal is not a native acceptance claim.\n");
  check("target full count exact",targets.length===3&&endpoints.length===3&&scope.new_native_stages===9);
  check("eight roles exact",Object.keys(roles).length===8);
  check("all new imports available",targets.every(t=>t.imports.every(m=>oldNames.includes(m))));
  check("no active workflow output",!Object.keys(files).some(p=>p.startsWith(".github/")));
  return {files,grafts,checks,targets,typeModules,scope,project,additional,originalBindings,contract,delta,restorationDelta,functions,restoreFunctions,descriptorSHA,knownAccepted,controllerPatches,workflowPatches,restorerPatches,counts:{new_modules:3,new_endpoints:3,new_stages:9,old_imports:6},operations:{original_endpoints:0,binary_reads:0,native:0,validators:0,ref_mutations:0}};
}

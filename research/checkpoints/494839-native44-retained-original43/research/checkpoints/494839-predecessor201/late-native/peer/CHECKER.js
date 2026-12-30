function reviewLatePrefixControls(H, packet, closedBaseline) {
  const checks=[],stable=x=>x&&typeof x==="object"?(Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}"):JSON.stringify(x),same=(a,b)=>stable(a)===stable(b);
  const test=(name,pass)=>checks.push({name,pass:!!pass}),docs=new Map(packet.documents.map(d=>[d.path,d]));
  const get=p=>{if(!docs.has(p))throw Error("Missing exact file "+p);return docs.get(p);},raw=p=>get(p).text,json=p=>JSON.parse(raw(p)),pin=p=>H.pin(raw(p));
  const currentPin=f=>({git_blob:f.git_blob,bytes:f.bytes,sha256:f.sha256});
  for(const f of packet.index.files){test("exact full physical file "+f.path,same(pin(f.path),currentPin(f)));test("complete readback "+f.path,get(f.path).remote_readback===true);}
  test("complete79 author paths",packet.index.files.length===79&&docs.size===79);
  test("closed526 baseline exact subject/control",closedBaseline.report.value.checks===526&&closedBaseline.report.value.failures===0&&closedBaseline.report.value.status==="CLOSED_SOURCE_CONTROL_METADATA_PEER_EXECUTION_PENDING");
  test("baseline controller peer binding",same(closedBaseline.report.value.current.controller,pin("history/head25/gate/controller.py")));
  test("baseline fixture peer binding",same(closedBaseline.report.value.current.fixture,pin("history/head25/gate/tests.py")));
  test("baseline restoration peer binding",same(closedBaseline.report.value.current.restoration,pin("history/head25/gate/RESTORATION.json")));
  const inverseRecords=[];
  function textInverse(label,oldPath,newPath,invPath,opsKey,n){
    const inv=json(invPath),ops=inv[opsKey],old=raw(oldPath),cur=raw(newPath);
    test(label+" operation count",ops.length===n);
    if(inv.baseline)test(label+" predecessor pin",same(inv.baseline,pin(oldPath)));
    if(inv.current)test(label+" successor pin",same(inv.current,pin(newPath)));
    let f=old;for(let i=0;i<ops.length;i++){const o=ops[i];test(label+" forward count "+i,f.split(o.before).length-1===o.count);f=f.split(o.before).join(o.after);}
    test(label+" complete forward text",f===cur);
    let r=cur;for(let i=ops.length-1;i>=0;i--){const o=ops[i];test(label+" reverse count "+i,r.split(o.after).length-1===o.count);r=r.split(o.after).join(o.before);}
    test(label+" complete reverse text",r===old);
    inverseRecords.push({label,baseline:pin(oldPath),current:pin(newPath),operations:ops,whole_forward:f===cur,whole_inverse:r===old});
  }
  function fieldInverse(label,oldPath,newPath,invPath,key,n){
    const inv=json(invPath),ops=inv[key],v=json(oldPath);test(label+" exact field count",ops.length===n);
    if(inv.baseline)test(label+" predecessor pin",same(inv.baseline,pin(oldPath)));
    if(inv.current)test(label+" successor pin",same(inv.current,pin(newPath)));
    for(const o of ops){test(label+" before field "+o.field,same(v[o.field],o.before));v[o.field]=o.after;}
    test(label+" complete serialized forward",JSON.stringify(v,null,2)+"\n"===raw(newPath));
    for(const o of ops.slice().reverse()){test(label+" after field "+o.field,same(v[o.field],o.after));v[o.field]=o.before;}
    test(label+" complete serialized inverse",JSON.stringify(v,null,2)+"\n"===raw(oldPath));
    inverseRecords.push({label,baseline:pin(oldPath),current:pin(newPath),operations:ops,whole_source_reconstruction:true});
  }
  textInverse("controller","history/head25/gate/controller.py","gate/controller.py","CONTROLLER_INVERSE.json","operations",9);
  textInverse("fixture","history/head25/gate/tests.py","gate/tests.py","FIXTURE_INVERSE.json","operations",6);
  fieldInverse("restoration","history/head25/gate/RESTORATION.json","gate/RESTORATION.json","RESTORATION_INVERSE.json","operations",14);
  fieldInverse("contract","history/head25/gate/CONTRACT.json","CONTRACT.json","CONTRACT_INVERSE.json","operations",20);
  fieldInverse("inputs","history/head25/gate/INPUTS.inert.json","gate/INPUTS.inert.json","CONTROLS_INVERSE.json","inputs_operations",15);
  textInverse("workflow","history/head25/gate/WORKFLOW.inert.yml","WORKFLOW.inert.yml","CONTROLS_INVERSE.json","workflow_operations",6);
  const controls=json("CONTROLS_INVERSE.json");
  for(const [field,path] of [["baseline_inputs","history/head25/gate/INPUTS.inert.json"],["current_inputs","gate/INPUTS.inert.json"],["baseline_workflow","history/head25/gate/WORKFLOW.inert.yml"],["current_workflow","WORKFLOW.inert.yml"]])test("controls whole pin "+field,same(controls[field],pin(path)));
  const sourceBlocks={};
  function parseBlocks(s,fixture){
    const rx=fixture?/^(?:    def|def) ([A-Za-z_][A-Za-z0-9_]*)\(/gm:/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm,hits=Array.from(s.matchAll(rx));
    return hits.map((m,i)=>{const start=m.index,end=i+1<hits.length?hits[i+1].index:s.length,t=s.slice(start,end);return{name:m[1],start_byte:H.utf8(s.slice(0,start)).length,end_byte:H.utf8(s.slice(0,end)).length,text:t,pin:H.pin(t)};});
  }
  const controller=raw("gate/controller.py"),fixture=raw("gate/tests.py"),oldController=raw("history/head25/gate/controller.py"),oldFixture=raw("history/head25/gate/tests.py");
  const cOld=parseBlocks(oldController,false),cNow=parseBlocks(controller,false),fOld=parseBlocks(oldFixture,true),fNow=parseBlocks(fixture,true);
  for(const [label,before,after,changedNames] of [
    ["controller",cOld,cNow,["validate_scope","select_official_originals","emit_retained_text","main"]],
    ["fixture",fOld,fNow,["test_10_","test_21_","test_34_","test_35_"]]
  ]){
    test(label+" declaration names/order",same(before.map(x=>x.name),after.map(x=>x.name)));
    sourceBlocks[label]=after.map((x,i)=>{const changed=x.text!==before[i].text,expected=changedNames.some(n=>label==="fixture"?x.name.startsWith(n):x.name===n);test(label+" exact complete block "+x.name,changed===expected);return{name:x.name,before:before[i],after:x,changed};});
  }
  test("34 controller30 unchanged",cNow.length===34&&sourceBlocks.controller.filter(x=>!x.changed).length===30);
  test("43 fixture39 unchanged",fNow.length===43&&sourceBlocks.fixture.filter(x=>!x.changed).length===39);
  const cb=n=>cNow.find(x=>x.name===n).text,fb=p=>fNow.find(x=>x.name.startsWith(p)).text;
  const testNames=fNow.filter(x=>x.name.startsWith("test_")).map(x=>x.name);
  test("fixed35 exact numbered cases",same(testNames.map(n=>n.match(/^test_(\d\d)_/)[1]),Array.from({length:35},(_,i)=>String(i+1).padStart(2,"0"))));
  const callNames=Array.from(new Set(Array.from(fixture.matchAll(/\bC\.([A-Za-z_][A-Za-z0-9_]*)\(/g),m=>m[1]))).sort(),calledAPI=callNames.map(name=>{const r=cNow.find(x=>x.name===name);test("complete fixture helper "+name,!!r);return r;});
  test("all23 called helpers retained",calledAPI.length===23);
  const author=json("AUTHOR_COMPARISON.json");
  for(const label of ["controller","fixture"]){
    test("author "+label+" body map reproduced",same(author[label+"API"],sourceBlocks[label].map(x=>({name:x.name,before:x.before.text,after:x.after.text,unchanged:!x.changed}))));
  }
  test("author complete called map reproduced",same(author.calledAPI,calledAPI.map(x=>({name:x.name,source:x.text}))));
  const m=json("gate/RESTORATION.json"),om=json("history/head25/gate/RESTORATION.json"),cfg=json("gate/INPUTS.inert.json"),ocfg=json("history/head25/gate/INPUTS.inert.json"),contract=json("CONTRACT.json"),readiness=json("READINESS.json"),sourceIndex=json("SOURCE_INDEX.json");
  const expectedScope={subjects:1,original_dependencies:24,accepted191_dependencies:23,other_original_dependencies:1,total_modules:25,new_source_axiom_commands:3,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false};
  for(const [label,obj] of [["manifest",m],["inputs",cfg],["contract",contract],["readiness",readiness]])test(label+" exact unchanged scope",same(obj.scope,expectedScope));
  for(const key of ["foundation_bundle","original_objects","prior_official","limits","qualified_forward_original","official_success_authentication_basis","selected_official_modules","external"])test("whole original field "+key,same(m[key],om[key]));
  const oldRows=[...om.foundation_bundle.selected,...om.original_objects],rows=[...m.foundation_bundle.selected,...m.original_objects];
  test("exact23 foundation plus1 qualified Forward",m.foundation_bundle.selected.length===23&&m.original_objects.length===1&&same(rows,oldRows));
  for(const r of rows){test("whole original record "+r.module,same(r,oldRows.find(o=>o.module===r.module)));test("whole original direct imports "+r.module,same(m.imports[r.module],om.imports[r.module]));}
  for(const key of ["scope","toolchain","limits","actions","selected_official_modules","import_layout_verification"])test("operative unchanged field "+key,same(cfg[key],ocfg[key]));
  test("whole prior history retained",same(m.history.complete_previous_history,om.history)&&same(m.history.previous_source_packet,om.source_packet)&&same(m.history.previous_source_checkpoint_provenance,om.source_checkpoint_provenance)&&same(m.history.previous_qualification,om.qualification));
  test("old selector empty with complete history",same(m.selected_official_modules,[])&&same(cfg.selected_official_modules,[])&&Object.keys(m.prior_official).length===Object.keys(om.prior_official).length);
  const sourcePath="source/P196/W20ScalarT240/LatePrefixTransport.lean.txt",source=raw(sourcePath),sub=m.subjects[0],namespace=source.match(/^namespace (\S+)$/m)[1],imports=Array.from(source.matchAll(/^import (.+)$/gm),x=>x[1]),prints=Array.from(source.matchAll(/^#print axioms (\S+)/gm),x=>namespace+"."+x[1]);
  test("current standalone source pin",m.subjects.length===1&&sub.module==="P196.W20ScalarT240.LatePrefixTransport"&&same(sub.source,H.pin(source)));
  test("direct import and3 prints exact",same(sub.imports,imports)&&same(imports,["P196.W20ScalarT240.ActualPrefixForward"])&&same(sub.axiom_commands,prints)&&prints.length===3);
  test("all source states uninvoked",sub.status==="NOT_INVOKED"&&sub.prior_status==="NOT_INVOKED"&&sub.current_verification_status==="NOT_INVOKED");
  test("current single source peer exact flat record",same(m.source_reviews,[pin("source_peer/INDEPENDENT_REVIEW.md")])&&same(sub.source_peer,pin("source_peer/INDEPENDENT_REVIEW.md")));
  test("source index subject exact",same(sourceIndex.sources,[sub])&&sourceIndex.source_count===1&&sourceIndex.axiom_prints===3&&same(sourceIndex.full_source_api,pin("SOURCE_FULL_API.json")));
  test("readiness source/prints exact",same(readiness.subject,sub)&&same(readiness.compile_order,[sub.module]));
  test("closed1062 mathematical peer reused",raw("source_peer/INDEPENDENT_REVIEW.md").includes("1062")&&raw("source_peer/INDEPENDENT_REVIEW.md").includes(sub.source.git_blob));
  const ownRecords=readiness.source_api_own_records,completeAPI=json("SOURCE_FULL_API.json");
  test("six exact own declaration identities retained",ownRecords.length===6&&ownRecords.every(r=>same(r.source,sub.source)&&source.includes(r.name)));
  const visited=new Set(),active=new Set(),topological=[];
  function visit(n){if(n==="Std")return;if(visited.has(n))return;test("known transitive node "+n,Object.hasOwn(m.imports,n));if(!Object.hasOwn(m.imports,n))return;test("acyclic transitive node "+n,!active.has(n));if(active.has(n))return;active.add(n);for(const d of m.imports[n])visit(d);active.delete(n);visited.add(n);topological.push(n);}
  visit(sub.module);
  test("exact25-node closure",visited.size===25&&Object.keys(m.imports).length===25&&rows.every(r=>visited.has(r.module)));
  test("readiness complete topology and originals exact",same(readiness.complete_topological_order,topological)&&same(readiness.original_modules,topological.filter(x=>x!==sub.module)));
  test("contract graph exact",same(contract.imports,m.imports)&&same(contract.subjects,m.subjects)&&same(readiness.imports,m.imports));
  test("source checkpoint current base only",m.source_checkpoint==="43f3bbd641c0aaa0b2e7e5c7fe204be60f1f8231"&&cfg.source_checkpoint===m.source_checkpoint&&m.source_checkpoint_provenance.role==="BASE_ONLY"&&m.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSERTED");
  test("operative controller literal current checkpoint",controller.includes('cfg["source_checkpoint"] == "'+m.source_checkpoint+'"'));
  test("readiness remains false and stage absent",cfg.ready===false&&m.ready===false&&readiness.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null);
  test("independent controls bindings still pending",cfg.controller_review===null&&cfg.controller_comparison===null&&cfg.restoration_review===null&&cfg.restoration_comparison===null);
  for(const [key,path] of [["controller","gate/controller.py"],["tests","gate/tests.py"],["restoration","gate/RESTORATION.json"]])test("operative current pin "+key,same(cfg[key],pin(path)));
  test("fixed35 all operative scopes",cfg.required_synthetic_tests===35&&m.required_synthetic_cases===35&&readiness.required_synthetic_cases===35&&contract.required_synthetic_cases===35);
  test("foundation total predicate exactly baseline",cb("restore_foundation")===cOld.find(x=>x.name==="restore_foundation").text&&cb("restore_foundation").includes('inventory["selected_object_files"] == 23')&&cb("restore_foundation").includes('status="EXACT_23_ORIGINALS_RESTORED", selected_objects=23'));
  for(const n of ["authenticate_qualified_forward","authenticate_reused_official","authenticate_current_official","decode_object","copy_original","audit_axioms","run_process","validate_activation","restore_foundation","prepare_shared_import_root"])test("critical complete helper unchanged "+n,cb(n)===cOld.find(x=>x.name===n).text);
  for(const id of ["test_06_","test_12_","test_18_","test_22_","test_32_"])test("critical complete fixture unchanged "+id,fb(id)===fOld.find(x=>x.name.startsWith(id)).text);
  test("fixture current exact print names",prints.every(x=>fb("test_21_").includes(x))&&fb("test_10_").includes(sub.module));
  test("current scope literal subject pin",controller.includes('SUBJECTS = (("'+sub.module+'", "'+sub.source.git_blob+'"),)'));
  const main=cb("main");
  test("original raw verification order retained",main.indexOf("authenticate_qualified_forward(")<main.indexOf("decode_object(")&&main.indexOf("decode_object(")<main.indexOf("copy_original("));
  test("successful audit chmod precedes passed",main.indexOf("object_path.chmod(0o444)")<main.indexOf("passed.add(module)")&&main.includes("passed.discard(module)")&&main.includes('row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED"'));
  test("current qualified Forward unupgraded",m.qualified_forward_original.original_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&m.qualified_forward_original.raw_decode_and_identity_verification==="REQUIRED_BEFORE_INSTALL"&&m.qualified_forward_original.official_acceptance===false&&m.qualified_forward_original.canonical_acceptance===false);
  const wf=raw("WORKFLOW.inert.yml");
  test("workflow exact config SHA",wf.includes(pin("gate/INPUTS.inert.json").sha256));
  test("dedicated consistent routes",wf.includes(cfg.branch)&&wf.includes(cfg.workflow.split("/").pop())&&controller.includes(cfg.branch)&&controller.includes(cfg.workflow)&&cfg.branch==="ci/494839-late-prefix-transport-source-verification");
  test("workflow AST before35 before native",wf.indexOf("ast.parse(")<wf.indexOf("timeout --signal=TERM --kill-after=5s 120s")&&wf.indexOf('exit "$fixture_rc"')<wf.indexOf("Restore24 exact original imports"));
  for(const s of ["contents: read","cancel-in-progress: false","ref: ${{ github.sha }}","fetch-depth: 3","persist-credentials: false","timeout-minutes: 200","185m","PIPESTATUS","if: always()","retention-days: 90","compression-level: 0","overwrite: false"])test("operative workflow retained "+s,wf.includes(s));
  test("push only no additional dispatch",wf.includes("  push:")&&!wf.includes("workflow_dispatch:")&&!wf.includes("schedule:"));
  test("actual hosted syntax/35 not claimed",cfg.author_validation.Python_AST_invocations===0&&cfg.author_validation.fixture_invocations===0&&cfg.author_validation.subject_invocations===0&&cfg.author_validation.mandatory_hosted_cases===35);
  const pi=json("PARSER_INVERSE.json"),parser=raw("INTAKE_PARSER.js"),oldParser=raw("history/head25/intake/parser.js");
  test("parser old and current full pins",same(pi.baseline,H.pin(oldParser))&&same(pi.current,H.pin(parser)));
  test("single128-byte parser addition only",H.utf8(pi.addition).length===128&&parser.split(pi.addition).length-1===1&&parser.replace(pi.addition,"")===oldParser&&oldParser.replace(pi.anchor,pi.anchor+pi.addition)===parser);
  test("current parser exact emitter grammar",pi.addition.includes('prefix: "P196_LATE_PREFIX_TRANSPORT"')&&controller.includes("P196_LATE_PREFIX_TRANSPORT_SOURCE_RESULT_BASE64=")&&controller.includes("P196_LATE_PREFIX_TRANSPORT_RETAINED_BEGIN_BASE64=")&&fixture.includes("P196_LATE_PREFIX_TRANSPORT_RETAINED_PART_BASE64="));
  const recovery=json("RESET_RECOVERY_COMPLETE.json");
  test("eight recovered metadata identities complete",recovery.records.length===8);
  for(const r of recovery.records){const physical=packet.documents.find(d=>d.pin.git_blob===r.current.git_blob);test("recovered exact published identity "+r.key,same(r.expected,r.current)&&r.status==="REMOTE_FULL_READBACK"&&!!physical&&same(H.pin(physical.text),r.current));}
  test("reset kept code and fixture exact",same(recovery.original_control_source_pin,pin("gate/controller.py"))&&same(recovery.original_fixture_source_pin,pin("gate/tests.py"))&&recovery.source_or_fixture_or_controller_or_original_endpoint_invocations===0);
  test("reset recovery history retained",same(recovery.prior_recovery,pin("RESET_RECOVERY.json")));
  return {
    schema:"p196-late-prefix-independent-inert-controls-comparison-v1",
    status:checks.every(c=>c.pass)?"ALL_STATIC_DELTA_CHECKS_PASS_EXECUTION_PENDING":"FINDINGS_RETAINED",
    checks,count:checks.length,failed:checks.filter(c=>!c.pass),
    baseline_peer:closedBaseline.report.pin,baseline_peer_index:closedBaseline.index.pin,
    sourceBlocks,calledAPI,inverseRecords,
    current_subject:sub,original_records:rows,topological_import_order:topological,
    scope:expectedScope,fixed_cases:35,
    parser:{baseline:pi.baseline,current:pi.current,exact_added_bytes:128,all_previous_bytes_unchanged:true},
    recovery:recovery.records,
    source_peer:pin("source_peer/INDEPENDENT_REVIEW.md"),
    qualification:"Current LatePrefix source, fixture, controller and parser remain NOT_INVOKED. Existing1062 source/math peer and526 purehead control peer are reused. All24 original qualifications remain exact; bounded Forward raw verification is mandatory before installation.",
    invocations:{Python_AST:0,fixture:0,controller:0,parser:0,source:0,Lean:0,original_payload_or_endpoint:0,host_probe:0,ref:0}
  };
}

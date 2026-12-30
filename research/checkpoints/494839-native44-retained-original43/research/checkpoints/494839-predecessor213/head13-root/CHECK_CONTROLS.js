function reviewHead13Controls(H,D) {
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(label,passed,detail)=>checks.push({label,passed:!!passed,...(detail===undefined?{}:{detail})}),samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const obj=k=>D[k].value,txt=k=>D[k].text;
  for(const [k,o] of Object.entries(D))check("complete artifact "+k,samePin(H.pin(o.text),o.pin));
  function inverseStrings(label,before,after,ops) {
    let f=before;
    for(const [i,o] of ops.entries()){const n=o.count??o.occurrences??1,c=f.split(o.before).length-1;check(label+" forward region "+i,c===n);f=f.split(o.before).join(o.after);}
    check(label+" complete forward",f===after);
    let r=after;
    for(const [i,o] of [...ops].reverse().entries()){const n=o.count??o.occurrences??1,c=r.split(o.after).length-1;check(label+" reverse region "+i,c===n);r=r.split(o.after).join(o.before);}
    check(label+" complete inverse",r===before);
  }
  function inverseFields(label,oldText,newText,inv,kind) {
    const a=JSON.parse(oldText),b=JSON.parse(newText),ops=inv.operations,mentioned=new Set();
    check(label+" baseline key order",eq(Object.keys(a),inv.baseline_key_order));
    check(label+" current key order",eq(Object.keys(b),inv.current_key_order));
    for(const [i,o] of ops.entries()){
      const key=kind==="restoration"?o.field:o.key,bp=kind==="restoration"?o.before_present:o.had_before,ap=kind==="restoration"?o.after_present:o.had_after;
      check(label+" field "+i,Object.prototype.hasOwnProperty.call(a,key)===bp&&Object.prototype.hasOwnProperty.call(b,key)===ap&&(!bp||eq(a[key],o.before))&&(!ap||eq(b[key],o.after)),key);
      mentioned.add(key);
    }
    for(const key of new Set([...Object.keys(a),...Object.keys(b)]))if(!mentioned.has(key))check(label+" untouched "+key,Object.prototype.hasOwnProperty.call(a,key)===Object.prototype.hasOwnProperty.call(b,key)&&eq(a[key],b[key]));
    const restored={};for(const key of inv.baseline_key_order){const op=ops.find(o=>(kind==="restoration"?o.field:o.key)===key);restored[key]=op?op.before:b[key];}
    const forward={};for(const key of inv.current_key_order){const op=ops.find(o=>(kind==="restoration"?o.field:o.key)===key);forward[key]=op?op.after:a[key];}
    check(label+" whole inverse text",JSON.stringify(restored,null,2)+"\n"===oldText);
    check(label+" whole forward text",JSON.stringify(forward,null,2)+"\n"===newText);
  }
  const api=obj("api"),controller=txt("controller"),baseline=txt("baseline_controller"),inverse=obj("inverse");
  inverseStrings("controller",baseline,controller,inverse.operations);
  check("sixteen whole controller regions",inverse.operations.length===16);
  const blocks=s=>{const re=/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm,starts=[...s.matchAll(re)];return starts.map((m,i)=>({name:m[1],source:s.slice(m.index,i+1<starts.length?starts[i+1].index:s.length).trimEnd()}));};
  const oldBlocks=blocks(baseline),newBlocks=blocks(controller);
  check("complete top-level block counts",oldBlocks.length===39&&newBlocks.length===40&&api.functions.length===39);
  for(const f of api.functions){
    const ob=oldBlocks.find(x=>x.name===f.name),nb=newBlocks.find(x=>x.name===f.name);
    check("full block "+f.name,!!ob&&!!nb&&ob.source===f.before.source.trimEnd()&&nb.source===f.after.source.trimEnd()&&samePin(H.pin(f.before.source),f.before.pin)&&samePin(H.pin(f.after.source),f.after.pin));
    check("block change classification "+f.name,(f.kind==="BYTE_EXACT")=== (f.before.source===f.after.source));
  }
  check("exact four changed blocks",eq(api.functions.filter(f=>f.kind==="CHANGED").map(f=>f.name),["validate_scope","authenticate_subject_history","emit_retained_text","main"]));
  const added=api.added_function,donor=txt("donor_controller"),hi=obj("helper_inverse");
  check("complete added helper",newBlocks.find(x=>x.name===added.name)?.source===added.source.trimEnd()&&samePin(H.pin(added.source),added.pin));
  check("complete original helper in donor",donor.includes(added.donor_full_source)&&samePin(H.pin(added.donor_full_source),hi.baseline_function_pin));
  inverseStrings("separate Forward helper",added.donor_full_source,added.source,hi.operations);
  const main=api.functions.find(f=>f.name==="main");
  inverseStrings("main internal edits",main.before.source,main.after.source,api.main_internal_operations);
  for(const name of ["decode_object","copy_original","audit_axioms","run_process","authenticate_native33_originals","authenticate_recent_originals","validate_activation"])check("critical inherited body "+name,api.functions.find(f=>f.name===name)?.kind==="BYTE_EXACT");
  const nativePos=main.after.source.indexOf('process = run_process([str(lean)');
  for(const phrase of ['selected official Forward raw identity mandatory before any subject invocation','both selected Native33 raw original identities verified','result["toolchain"] = toolchain','verify_bytes(source.read_bytes(), subject["source"], "pre-invocation source")'])check("pre-native gate "+phrase,main.after.source.indexOf(phrase)>-1&&main.after.source.indexOf(phrase)<nativePos);
  check("both exact sources independently bounded",main.after.source.includes("1200, 6442450944, 67108864, 33554432")&&main.after.source.includes('if not prerequisites <= passed:')&&main.after.source.includes('BLOCKED_BY_FAILED_SUBJECT'));
  const m=obj("restoration"),old=obj("baseline_restoration"),contract=obj("contract"),cfg=obj("inputs"),oldCfg=obj("baseline_inputs"),native=obj("native33_api"),forward=obj("forward_api");
  inverseFields("restoration",txt("baseline_restoration"),txt("restoration"),obj("restoration_inverse"),"restoration");
  inverseFields("inputs",txt("baseline_inputs"),txt("inputs"),obj("inputs_inverse"),"inputs");
  inverseStrings("workflow",txt("baseline_workflow"),txt("workflow"),obj("workflow_inverse").operations);
  inverseStrings("parser",txt("baseline_parser"),txt("parser"),obj("parser_inverse").operations.map(o=>({...o,before:o.anchor+o.before,after:o.anchor+o.after,count:1})));
  check("fixed inverse sizes",obj("restoration_inverse").operations.length===30&&obj("inputs_inverse").operations.length===33&&obj("workflow_inverse").operations.length===8&&obj("parser_inverse").operations.length===1);
  check("parser sole136-byte addition",H.utf8(txt("parser")).length-H.utf8(txt("baseline_parser")).length===136&&obj("parser_inverse").unchanged_inner_functions===9&&obj("parser_inverse").unchanged_prior_protocols===20);
  const foundations=m.foundation_bundle.selected,oldFoundation=new Map(old.foundation_bundle.selected.map(r=>[r.module,r]));
  check("exact50 original foundation records",foundations.length===50&&oldFoundation.size===50);
  for(const row of foundations)check("unchanged foundation "+row.module,eq(row,oldFoundation.get(row.module)));
  const currentOriginals=new Map(m.original_objects.map(r=>[r.module,r])),oldOriginals=new Map(old.original_objects.map(r=>[r.module,r]));
  check("exact7 nonfoundation originals",m.original_objects.length===7&&currentOriginals.size===7&&old.original_objects.length===5);
  for(const row of old.original_objects)if(row.module!=="P196.W20ScalarT240.ActualPrefixForward")check("unchanged non-Forward original "+row.module,eq(row,currentOriginals.get(row.module)));
  const fwd=currentOriginals.get("P196.W20ScalarT240.ActualPrefixForward"),prior=oldOriginals.get(fwd.module);
  check("Forward same source and same raw object",samePin(fwd.source,prior.source)&&samePin(fwd.object,prior.object));
  check("historical Forward descriptor retained",eq(m.qualified_forward_original,old.qualified_forward_original)&&eq(forward.historical_original_row,prior));
  check("current Forward exact separate original",forward.original_objects.length===1&&eq(fwd,forward.original_objects[0])&&eq(m.forward_official_originals,forward.original_objects)&&samePin(m.forward_official_originals_api,D.forward_api.pin));
  check("Native33 API unchanged",samePin(m.recent_originals_api,D.native33_api.pin)&&eq(m.recent_originals_api,old.recent_originals_api)&&eq(m.recent_metadata_bindings,old.recent_metadata_bindings)&&eq(m.prior_recent_verifications,old.prior_recent_verifications));
  check("exact two Native33 copied originals",native.selected_modules.length===2&&native.original_objects.length===2&&native.original_objects.every(r=>eq(r,currentOriginals.get(r.module)))&&m.selected_recent_modules.length===2);
  const subjects=m.subjects.map(r=>r.module),restored=[...foundations,...m.original_objects].map(r=>r.module),all=[...restored,...subjects],order=m.dependency_order,pos=new Map(order.map((x,i)=>[x,i]));
  check("fixed2/57/59 universe",subjects.length===2&&restored.length===57&&new Set(all).size===59&&order.length===59&&pos.size===59&&all.every(x=>pos.has(x)));
  check("full59 import records",Object.keys(m.imports).length===59&&Object.keys(m.imports).every(x=>pos.has(x)));
  for(const module of order)check("topological source dependencies "+module,m.imports[module].every(d=>m.external.includes(d)||pos.has(d)&&pos.get(d)<pos.get(module)));
  check("exact standard external imports",eq(m.external,["Lean.Elab.ElabRules","Std"]));
  check("exact original installation order",eq(m.original_order,order.filter(x=>restored.includes(x))));
  check("fixed source and printed-axiom scope",eq(m.scope,contract.scope)&&eq(cfg.scope,m.scope)&&m.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===6&&m.scope.old_source_compiles===0&&m.scope.old_proof_replays===0&&m.scope.canonical_acceptance===false);
  check("subject complete source history",eq(m.subject_history,obj("subject_history"))&&m.subjects.every(s=>s.prior_status==="NOT_INVOKED"&&s.verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION"&&eq(s.source,s.previous_source)&&!restored.includes(s.module)));
  check("both exact ordered source pins",eq(m.subjects.map(x=>x.source.git_blob),["aae0c901180388357bd8b121e9a3e6ca0e0172a5","264253b7588b9f458950a9e7e0db65d7d444795d"]));
  check("current restoration and controller bindings",samePin(cfg.controller,D.controller.pin)&&samePin(cfg.restoration,D.restoration.pin)&&samePin(cfg.recent_originals_api,D.native33_api.pin)&&samePin(cfg.forward_official_originals_api,D.forward_api.pin));
  for(const field of ["limits","actions","toolchain","official_success_authentication_basis"])check("inherited input field "+field,eq(cfg[field],oldCfg[field]));
  check("current templates remain inert",cfg.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null&&cfg.tests===null);
  check("fixed37 fixture count",cfg.required_synthetic_tests===37&&m.required_synthetic_cases===37&&contract.required_synthetic_cases===37);
  const w=txt("workflow");
  check("workflow binds full INPUTS digest",w.includes("P196_INPUTS_SHA256: "+D.inputs.pin.sha256));
  check("workflow attempt1 and ready gates",w.includes('cfg["ready"] is not True or os.environ["GITHUB_RUN_ATTEMPT"] != "1"'));
  check("workflow AST and fixtures precede controller",w.indexOf('ast.parse(data.decode("utf-8")')>0&&w.indexOf('ast.parse(data.decode("utf-8")')<w.indexOf('timeout --signal=TERM --kill-after=5s 120s')&&w.indexOf('timeout --signal=TERM --kill-after=5s 120s')<w.indexOf('timeout --signal=TERM --kill-after=15s 185m'));
  check("workflow retains failure artifacts",w.includes("if: always()")&&w.includes("overwrite: false")&&w.includes("cancel-in-progress: false"));
  const aliases=obj("metadata_aliases"),bindings=cfg.staged_metadata_bindings;
  check("exact22 staged aliases with two separately bound roots",Object.keys(aliases).length===22&&Object.keys(bindings).length===20&&Object.entries(aliases).every(([k,p])=>k==="RESTORATION.json"?samePin(p,D.restoration.pin):k==="OFFICIAL_AUTHENTICATION_BASIS.json"?samePin(p,cfg.official_success_authentication_basis):samePin(p,bindings[k])));
  return {schema:"p196-head13-root-independent-controls-review-v1",status:checks.every(x=>x.passed)?"INERT_CORE_REVIEW_PASS_FIXTURE_AND_FINAL_STAGE_PENDING":"REVIEW_FAILED",pins:Object.fromEntries(Object.entries(D).map(([k,o])=>[k,o.pin])),checks,failed:checks.filter(x=>!x.passed),scope:{subjects:2,originals:57,modules:59,prints:6,synthetic_cases:37},qualification:"Static complete-source and retained-metadata comparison. Inherited source/object qualifications stay explicit. Hosted Python AST, all37 fixtures, concrete final stage, raw identity gates and original native outcomes remain pending.",invocations:{host_probe:0,controller:0,fixtures:0,parser:0,native:0,original_payload_access:0},release:false};
}

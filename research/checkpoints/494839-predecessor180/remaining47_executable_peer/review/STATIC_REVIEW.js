function native47IndependentStaticReview(I,H) {
  const checks=[], comparisons={source_inverses:[], json_inverses:[], controller_blocks:[], fixture_blocks:[], fixture_called_api:[], bindings:[], parser:[]};
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const same=(a,b)=>stable(a)===stable(b), clone=x=>JSON.parse(JSON.stringify(x));
  function check(label,ok,detail){checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});}
  function count(text,part){return part ? text.split(part).length-1 : 0;}
  function sourceInverse(label,old,current,receipt){
    check(label+":baseline pin",same(H.pin(old.text),receipt.baseline));check(label+":current pin",same(H.pin(current.text),receipt.current));
    let forward=old.text; const operations=[];
    for(const [i,op] of receipt.operations.entries()){
      const wanted=op.occurrences??1,n=count(forward,op.before);check(label+":forward occurrence:"+i,n===wanted,{actual:n,expected:wanted});
      forward=forward.split(op.before).join(op.after);operations.push({index:i,label:op.label??null,before:op.before,after:op.after,before_pin:H.pin(op.before),after_pin:H.pin(op.after),occurrences:wanted});
    }
    check(label+":whole forward bytes",forward===current.text);
    let backward=current.text;
    for(const [i,op] of [...receipt.operations].reverse().entries()){
      const wanted=op.occurrences??1,n=count(backward,op.after);check(label+":inverse occurrence:"+i,n===wanted,{actual:n,expected:wanted});
      backward=backward.split(op.after).join(op.before);
    }
    check(label+":whole inverse bytes",backward===old.text);
    comparisons.source_inverses.push({label,baseline:H.pin(old.text),current:H.pin(current.text),operations,forward_pin:H.pin(forward),inverse_pin:H.pin(backward)});
  }
  function getAt(obj,path){let n=obj;for(const k of path.slice(0,-1)){if(!n||!Object.hasOwn(n,k))return {exists:false};n=n[k];}return n&&Object.hasOwn(n,path.at(-1))?{exists:true,value:n[path.at(-1)]}:{exists:false};}
  function setAt(obj,path,exists,value){let n=obj;for(const k of path.slice(0,-1)){if(!n[k])n[k]={};n=n[k];}if(exists)n[path.at(-1)]=clone(value);else delete n[path.at(-1)];}
  function jsonInverse(label,old,current,receipt){
    const oldObj=JSON.parse(old.text),curObj=JSON.parse(current.text),f=clone(oldObj),b=clone(curObj),ops=[];
    check(label+":baseline pin",same(H.pin(old.text),receipt.baseline));check(label+":current pin",same(H.pin(current.text),receipt.current));
    for(const [i,op] of receipt.operations.entries()){
      const path=op.path||[op.field],v=getAt(f,path);
      check(label+":before field:"+i,v.exists===op.before_exists&&(!v.exists||same(v.value,op.before)),{path});
      setAt(f,path,op.after_exists,op.after);ops.push({...op,path});
    }
    for(const [i,op] of [...receipt.operations].reverse().entries()){
      const path=op.path||[op.field],v=getAt(b,path);
      check(label+":after field:"+i,v.exists===op.after_exists&&(!v.exists||same(v.value,op.after)),{path});
      setAt(b,path,op.before_exists,op.before);
    }
    check(label+":full forward data",same(f,curObj));check(label+":full inverse data",same(b,oldObj));
    check(label+":full forward bytes",JSON.stringify(f,null,2)+"\n"===current.text);
    check(label+":full inverse bytes",JSON.stringify(b,null,2)+"\n"===old.text);
    comparisons.json_inverses.push({label,baseline:old.pin,current:current.pin,operations:ops,forward:H.pin(JSON.stringify(f,null,2)+"\n"),inverse:H.pin(JSON.stringify(b,null,2)+"\n")});
  }
  function blocks(text,pattern) {
    const matches=[...text.matchAll(pattern)];return Object.fromEntries(matches.map((m,i)=>{const end=matches[i+1]?.index??text.length,full=text.slice(m.index,end),signature=full.slice(0,full.indexOf(":\n")+1);return [m[1],{start:m.index,end,full,signature,pin:H.pin(full),signature_pin:H.pin(signature)}];}));
  }
  function literal(text,name) {
    const at=text.indexOf(name+" = ");if(at<0)throw Error("missing literal "+name);
    const start=at+name.length+3,open=text[start],close=open==="{"?"}":open==="["?"]":")";let depth=0,quoted=false,escaped=false;
    for(let i=start;i<text.length;i++){const c=text[i];if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c===open)depth++;else if(c===close&&!--depth)return text.slice(start,i+1);}
    throw Error("unclosed literal "+name);
  }
  for(const [name,row] of Object.entries(I.records)){check("whole input pin:"+name,same(H.pin(row.text),row.pin));}
  sourceInverse("controller",I.records.baseline_controller,I.records.controller,I.records.controller_inverse.value);
  sourceInverse("fixture",I.records.baseline_fixture,I.records.fixture,I.records.fixture_inverse.value);
  sourceInverse("workflow cohort",I.records.baseline_workflow,I.records.intermediate_workflow,I.records.workflow_inverse.value);
  sourceInverse("workflow final binding",I.records.intermediate_workflow,I.records.workflow,I.records.workflow_final_inverse.value);
  jsonInverse("configuration cohort",I.records.baseline_inputs,I.records.intermediate_inputs,I.records.inputs_inverse.value);
  jsonInverse("configuration final binding",I.records.intermediate_inputs,I.records.inputs,I.records.inputs_final_inverse.value);
  const controller=I.records.controller.text,fixture=I.records.fixture.text,cfg=JSON.parse(I.records.inputs.text),manifest=JSON.parse(I.records.restoration.text);
  const cb=blocks(controller,/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm),oldcb=blocks(I.records.baseline_controller.text,/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm);
  const changed=["validate_scope","select_official_originals","emit_retained_text","main"],unchanged=[];
  for(const [name,row] of Object.entries(oldcb)){
    check("controller signature:"+name,cb[name]&&row.signature===cb[name].signature);
    const exact=cb[name]&&row.full===cb[name].full;check("controller complete block:"+name,exact===!changed.includes(name));
    if(exact)unchanged.push(name);
    comparisons.controller_blocks.push({name,expected_status:changed.includes(name)?"CHANGED_FULLY_REVIEWED":"EXACT_INHERITED",before:row,after:cb[name]});
  }
  check("controller exact old/new blocks",Object.keys(oldcb).length===33&&Object.keys(cb).length===34&&unchanged.length===29);
  check("controller only new authenticator",same(Object.keys(cb).filter(k=>!oldcb[k]),["authenticate_native65_originals"]));
  comparisons.controller_blocks.push({name:"authenticate_native65_originals",expected_status:"NEW_FULLY_REVIEWED",after:cb.authenticate_native65_originals});
  const fb=blocks(fixture,/^(?:    def|def) ([A-Za-z_]\w*)[^\n]*/gm),oldfb=blocks(I.records.baseline_fixture.text,/^(?:    def|def) ([A-Za-z_]\w*)[^\n]*/gm);
  const changedTests=new Set([6,10,11,21,32,34,35]),testNums=[];
  for(const [oldname,before]of Object.entries(oldfb)){
    const name=oldname.replace("test_32_only_65_","test_32_only_47_"),after=fb[name],m=/^test_(\d+)_/.exec(name),num=m?Number(m[1]):null;
    if(num!==null)testNums.push(num);
    check("fixture signature:"+name,!!after&&before.signature.replace("test_32_only_65_","test_32_only_47_")===after.signature);
    check("fixture complete block:"+name,!!after&&((before.full===after.full)===!(num!==null&&changedTests.has(num))));
    comparisons.fixture_blocks.push({name,expected_status:num!==null&&changedTests.has(num)?"CHANGED_FULLY_REVIEWED":"EXACT_INHERITED",before,after});
  }
  check("fixture exact35 cases",same(testNums.sort((a,b)=>a-b),Array.from({length:35},(_,i)=>i+1)));
  check("fixture seven helpers plus main unchanged",Object.keys(oldfb).filter(k=>!k.startsWith("test_")).length===8);
  check("fixture no extra declarations",Object.keys(fb).length===Object.keys(oldfb).length);
  const api=I.records.fixture_api.value;
  for(const r of api.complete_controller_functions){
    check("fixture called API full:"+r.name,controller.slice(r.start,r.end)===r.full);
    check("fixture called API pin:"+r.name,same(H.pin(r.full),r.pin));
    check("fixture called API signature:"+r.name,same(H.pin(r.signature),r.signature_pin));
    check("fixture called API body:"+r.name,same(H.pin(r.body),r.body_pin));
    check("fixture called API assembly:"+r.name,r.signature+r.body===r.full);
    comparisons.fixture_called_api.push(r);
  }
  for(const r of api.retained_fixture_helpers){check("fixture helper API:"+r.name,fb[r.name]?.full===r.full&&same(H.pin(r.full),r.pin));}
  const subjects=[...literal(controller,"SUBJECTS").matchAll(/\("([^"]+)", "([a-f0-9]{40})"\)/g)].map(m=>[m[1],m[2]]);
  check("controller exact47 source order",same(subjects,manifest.subjects.map(r=>[r.module,r.source.git_blob])));
  check("controller config subject scope",subjects.length===47&&cfg.scope.subjects===47);
  for(const r of manifest.subjects){check("subject frozen source:"+r.module,subjects.some(p=>p[0]===r.module&&p[1]===r.source.git_blob));}
  const previous=JSON.parse(literal(controller,"PREVIOUS_SOURCE_PINS")),statuses=JSON.parse(literal(controller,"SUBJECT_PRIOR_STATUS")),segments=JSON.parse(literal(controller,"SUBJECT_SEGMENTS"));
  for(const r of manifest.subjects){
    check("subject prior pin:"+r.module,previous[r.module]===r.previous_source.git_blob);
    check("subject prior status:"+r.module,statuses[r.module]===r.prior_status);
    check("subject segment:"+r.module,segments[r.module]===r.segment);
  }
  const selected=[...literal(controller,"SELECTED_NATIVE65_MODULES").matchAll(/"([^"]+)"/g)].map(m=>m[1]);
  check("selected18 exact metadata",same(selected,cfg.selected_native65_modules)&&same(selected,manifest.selected_native65_modules)&&selected.length===18);
  check("18 excluded from47",subjects.every(([m])=>!selected.includes(m)));
  check("historical selector empty",literal(controller,"SELECTED_OFFICIAL_MODULES")==="()");
  check("full fixed scope",same(cfg.scope,manifest.scope)&&same(cfg.scope,{subjects:47,original_dependencies:73,accepted191_dependencies:50,other_original_dependencies:23,total_modules:120,new_source_axiom_commands:313,old_source_compiles:0,old_proof_replays:0,old_object_keys_recomputed:0,diagnostic_object_adoption:0,ledger_adoption:false,canonical_acceptance:false}));
  check("fixed35 fixture contract",cfg.required_synthetic_tests===35&&manifest.required_synthetic_cases===35&&fixture.includes("EXPECTED_TESTS = 35"));
  check("scope unchanged qualification",cfg.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null&&cfg.controller_review===null&&cfg.controller_comparison===null);
  for(const [field,key]of [["controller","controller"],["tests","fixture"],["restoration","restoration"]])check("current config binding:"+field,same(cfg[field],I.records[key].pin));
  for(const field of ["limits","toolchain","actions"])check("configuration inherited:"+field,same(cfg[field],I.records.baseline_inputs.value[field]));
  check("Native103 UNKNOWN history exact",same(cfg.prior_native103_unknown,I.records.baseline_inputs.value.prior_native103_unknown));
  const bindings=JSON.parse(literal(controller,"NATIVE65_METADATA_BINDINGS"));
  const required=JSON.parse(literal(controller,"NATIVE65_PRIOR_REQUIRED"));
  check("seven staged metadata bindings",bindings.length===7&&same(bindings,cfg.native65_metadata_bindings)&&same(bindings,manifest.native65_metadata_bindings));
  for(const binding of bindings){
    const record=I.metadata[binding.name];check("actual staged metadata pin:"+binding.name,!!record&&same(record.pin,binding.pin)&&same(H.pin(record.text),binding.pin));
    comparisons.bindings.push({name:binding.name,path:binding.path,expected:binding.pin,observed:record.pin});
  }
  for(const [key,val]of Object.entries(required))check("original fixed provenance:"+key,same(cfg.prior_native65_verification[key],val)&&same(manifest.prior_native65_verification[key],val));
  const p=I.records.parser_inverse.value,ps=I.records.parser.text,oldps=I.records.baseline_parser.text;
  check("parser exact113 insertion",H.pin(p.inserted).bytes===113&&count(oldps,p.anchor)===1&&oldps.replace(p.anchor,p.anchor+p.inserted)===ps);
  check("parser whole inverse",count(ps,p.inserted)===1&&ps.replace(p.inserted,"")===oldps);
  check("parser old12 protocols",([...oldps.matchAll(/^    \w+: \{prefix:/gm)]).length===12&&([...ps.matchAll(/^    \w+: \{prefix:/gm)]).length===13);
  for(const marker of p.markers)check("parser/controller emitter marker:"+marker,controller.includes('"'+marker+'"'));
  check("parser exact source schema",ps.includes('schema: "p196-native65-remaining47-retained-text-parts-v1"')&&controller.includes('"schema": "p196-native65-remaining47-retained-text-parts-v1"'));
  comparisons.parser.push({baseline:I.records.baseline_parser.pin,current:I.records.parser.pin,anchor:p.anchor,inserted:p.inserted,all_old_bytes:oldps});
  const wf=I.records.workflow.text;
  check("workflow unique exact INPUTS hash",count(wf,I.records.inputs.pin.sha256)===1);
  check("workflow hosted fixture before controller",wf.indexOf("exit \"$fixture_rc\"")>0&&wf.indexOf("exit \"$fixture_rc\"")<wf.indexOf("185m python3 -u")&&wf.includes('cfg["required_synthetic_tests"] != 35')&&fixture.includes("result.wasSuccessful() and result.testsRun == EXPECTED_TESTS and not result.skipped"));
  const aliases=I.records.aliases.value.aliases,index=I.records.control_index.value,physical=new Map(index.files.map(r=>[r.path,r]));
  check("current141 physical/212 logical aliases",index.files.length===141&&aliases.length===212);
  for(const a of aliases){const row=physical.get(a.path);check("complete packet alias:"+a.packet+":"+a.logical_path,!!row&&same({git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256},{git_blob:a.git_blob,bytes:a.bytes,sha256:a.sha256}));}
  return {schema:"p196-native47-independent-executable-static-review-v1",status:checks.every(r=>r.pass)?"PASS":"FAILED_CHECKS",checks,check_count:checks.length,failed_checks:checks.filter(r=>!r.pass),comparisons,qualification:{method:"Complete source reading and JavaScript string/JSON identity comparisons only; no controller, Python AST, fixture, parser factory, compiler, payload, or native action invoked.",fixture_execution:"PENDING_REQUIRED_HOSTED_35",controller_execution:"NOT_INVOKED",subject_execution:"NOT_INVOKED",canonical_acceptance:false}};
}

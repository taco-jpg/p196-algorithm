function checkNative43CompleteCallClosureRepair(input,H){
  if(input.schema!=="P196_NATIVE43_COMPLETE_CALL_CLOSURE_STATIC_INPUT_V1")throw Error("schema");
  const d=input.documents,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(label,v)=>checks.push({label,pass:!!v});
  for(const [k,w] of Object.entries(d))add("whole input "+k,eq(H.textPin(w.raw),w.pin));
  function inverse(before,after,x,label){add(label+" prior identity",eq(H.textPin(before),x.before));add(label+" successor identity",eq(H.textPin(after),x.after));let y=before;for(const [i,r] of x.regions.entries()){add(label+" forward region "+i,y.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);y=y.slice(0,r.start_utf16)+r.after+y.slice(r.start_utf16+r.before.length);}add(label+" whole forward",y===after);y=after;for(let i=x.regions.length-1;i>=0;i--){const r=x.regions[i];add(label+" reverse region "+i,y.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);y=y.slice(0,r.start_utf16)+r.before+y.slice(r.start_utf16+r.after.length);}add(label+" whole reverse",y===before);}
  const old=d.old_checker.raw,now=d.checker.raw,iv=JSON.parse(d.checker_inverse.raw),wiv=JSON.parse(d.workflow_inverse.raw);
  inverse(old,now,iv,"checker");inverse(d.old_workflow.raw,d.workflow.raw,wiv,"workflow");
  add("sole checker edit",iv.regions.length===1&&now===old.replace('FUNCTIONS = ("require", "sha", "blobsha", "check", "save",','FUNCTIONS = ("require", "sha", "blobsha", "identity", "check", "save",'));
  add("workflow routing/pin edits only",wiv.regions.length===4);
  const fn=(s,name)=>{const a=s.indexOf("\ndef "+name+"(");if(a<0)throw Error(name);const b=s.indexOf("\ndef ",a+1);return s.slice(a,b<0?s.length:b);};
  for(const n of ["identity","pinned","assertion","literal_metadata","exact_prior_validation_index_call","verify_exact_prior_validation_index_guard","check_function_calls","function_segment","compare_nested","execute_case","main"])add("whole retained harness function "+n,fn(old,n)===fn(now,n));
  add("global methods unchanged",old.slice(old.indexOf("ALLOWED_METHODS ="),old.indexOf("\ndef identity("))===now.slice(now.indexOf("ALLOWED_METHODS ="),now.indexOf("\ndef identity(")));
  add("global index remains forbidden",!now.slice(now.indexOf("ALLOWED_METHODS ="),now.indexOf("\ndef identity(")).includes('"index"'));
  add("name allowlist derived through guarded FUNCTIONS",now.includes('ALLOWED_NAME_CALLS = set(BUILTINS) | set(FUNCTIONS) | {"api_json"}'));
  add("identity not a separately bypassed call",!now.includes('"api_json", "identity"')&&!now.includes('item.func.id == "identity"'));
  add("every extracted function is guarded",fn(now,"execute_case").includes("check_function_calls(node)\n            selected[node.name] = node"));
  add("all ten functions mandatory",fn(now,"execute_case").includes('assertion(set(selected) == set(FUNCTIONS), "Every exact data-validation helper")'));
  add("forbidden native routes still absent",fn(now,"execute_case").includes("all(name not in env for name in FORBIDDEN_ENTRIES)"));
  const identity='def identity(raw):\n    return {"git_blob": blobsha(raw), "bytes": len(raw), "sha256": sha(raw)}';
  add("exact controller identity function",d.controller.raw.includes("\n"+identity+"\n"));
  add("whole identity recorded literally",iv.identity_function_literal===identity&&eq(iv.identity_function_pin,H.textPin(identity)));
  const expectedFunctions=["require","sha","blobsha","identity","check","save","imports_of","get_blob","select_path","validate_inputs"];
  const scan=Function(d.call_scanner.raw+";return scanNative43SelectedCallClosure;")()(d.controller.raw,now,H);
  const compact={...scan,rows:scan.rows.map(({calls,...row})=>({...row,call_sequence_sha256:H.textPin(JSON.stringify(calls)).sha256}))};
  add("complete lexical report exactly reproduced",eq(compact,JSON.parse(d.call_closure.raw)));
  add("all ten selected functions whole scanned",eq(scan.selected_functions,expectedFunctions)&&scan.function_count===10);
  add("all4469 call sites enumerated",scan.call_count===4469);
  add("no unapproved lexical name or method",scan.unapproved.length===0);
  add("no formatted strings in selected functions",scan.selected_formatted_strings===0);
  add("no same-line indirect call shape",scan.indirect_call_shapes.length===0);
  const ir=scan.rows.find(r=>r.name==="identity");
  add("identity delegates exactly blobsha len sha",eq(ir.name_calls,["blobsha","len","sha"])&&ir.method_calls.length===0&&ir.call_count===3);
  for(const row of scan.rows){add("whole source text pin "+row.name,row.source_pin.bytes>0);add("name closure "+row.name,row.name_calls.every(n=>scan.allowed_name_calls.includes(n)));add("method closure "+row.name,row.method_calls.every(n=>scan.allowed_methods.includes(n)||n==="index"));}
  const indexCalls=scan.rows.flatMap(r=>r.calls).filter(r=>r.kind==="method"&&r.name==="index");
  add("exact six retained bounded index occurrences",indexCalls.length===6&&indexCalls.every(r=>r.qualification==="REQUIRES_EXACT_FOUR_SHAPE_AST_GUARD")&&eq([...new Set(indexCalls.map(r=>r.line))],[6102,6103]));
  const currentIndex=JSON.parse(d.index_inverse.raw);
  add("prior four AST shapes retained",currentIndex.allowed_AST_dumps.length===4&&currentIndex.positive_expressions.length===4&&currentIndex.negative_expressions.length===12);
  const spec=JSON.parse(d.input.raw),manifest=JSON.parse(d.manifest.raw),w=d.workflow.raw;
  add("same frozen input",d.input.pin.git_blob==="21d5652b90b4e7709ccfc61455e7d7d38bda32aa"&&eq(iv.input_unchanged,d.input.pin));
  add("same frozen controller",d.controller.pin.git_blob==="67f5e99acd5317d7edef41e274bafe11582d9927"&&eq(iv.controller_unchanged,d.controller.pin));
  add("same frozen manifest",d.manifest.pin.git_blob==="342de7517188d1db1ce2ddbd2a469d2962df06d6"&&eq(iv.manifest_unchanged,d.manifest.pin));
  add("same complete486 catalog",spec.document_count===486&&spec.documents.length===486&&spec.document_bytes===65971800&&spec.documents.reduce((a,r)=>a+r.pin.bytes,0)===65971800);
  add("case subject and9/23 counts",spec.cases.length===1&&eq(spec.cases[0].controller,d.controller.pin)&&eq(spec.cases[0].manifest,d.manifest.pin)&&eq(spec.cases[0].expected_counts,manifest.counts)&&manifest.counts.new_sources===9&&manifest.counts.public_types===23);
  add("fresh complete workflow route",wiv.new_workflow_path===".github/workflows/research-494839-native43-data-validation-complete-once.yml");
  add("fresh complete trigger only",w.includes("'research/checkpoints/494839-native43-data-validation-complete/ACTIVATE.json'")&&!w.includes("'research/checkpoints/494839-native43-data-validation-index/ACTIVATE.json'"));
  add("exact successor checker pin",w.includes("CHECKER_PIN = "+JSON.stringify(d.checker.pin)));
  add("exact unchanged input pin",w.includes("INPUT_PIN = "+JSON.stringify(d.input.pin)));
  add("single attempt first run",w.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&w.includes('os.environ["GITHUB_RUN_NUMBER"] == "1"'));
  add("one exact checker subprocess",w.split("completed = subprocess.run(").length-1===1);
  add("full PASS remains required",w.includes('result["status"] == "PASS_COMPLETE_PINNED_VALIDATION"'));
  for(const [label,en,err,expectedRun,expectedError] of [["first",d.first_failure,d.first_stderr,53299364280,"Unapproved selected-function method: index"],["second",d.second_failure,d.second_stderr,53300538252,"Unapproved selected-function call: identity"]]){
    const e=JSON.parse(en.raw);add(label+" original origin",e.origin.run_id===expectedRun&&e.origin.attempt===1&&e.origin.run_number===1);
    add(label+" literal input and whole stderr",eq(e.input,d.input.pin)&&eq(e.stderr,err.pin));
    add(label+" exact pre-validation error",err.raw.includes(expectedError)&&!err.raw.includes("in validate_inputs"));
    add(label+" complete acquisition/no result",e.documents===486&&e.document_bytes===65971800&&e.result===null&&e.exit_code===1);
    add(label+" zero subject entries",["controller_main","source","type","provider_restore","runtime_install","git_ref_changes"].every(k=>e.execution[k]===0));
  }
  const findings=checks.filter(x=>!x.pass);
  return{schema:"P196_NATIVE43_COMPLETE_CALL_CLOSURE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_PENDING_ROOT_ACTUAL_GATE",subject:{checker:d.checker.pin,workflow:d.workflow.pin,input:d.input.pin,controller:d.controller.pin,manifest:d.manifest.pin},comparisons:checks.length,checks,findings,call_closure:d.call_closure.pin,qualification:"Text/identity/inverse and complete lexical call-closure inspection only. The actual Python job must independently parse and guard all ten exact functions, execute the16 AST controls, and complete all validate_inputs predicates. No native source/type/helper execution occurred in this static preparation.",actual_invocations:0};
}

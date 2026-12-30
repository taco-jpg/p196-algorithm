function compareRecovery47Fixture(docs,blocks,variants,H) {
  const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinSame=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const check=(label,pass,detail=null)=>{checks.push({label,pass,detail});if(!pass)throw Error(label);};
  for(const [name,d] of Object.entries(docs))check("pin:"+name,pinSame(H.pin(d.text),d.pin),d.pin);
  let reverse=docs.source.text;
  for(const op of [...docs.inverse.value.operations].reverse()){
    check("inverse:"+op.label,reverse.slice(op.at,op.at+op.after.length)===op.after);
    reverse=reverse.slice(0,op.at)+op.before+reverse.slice(op.at+op.after.length);
  }
  check("whole_original",reverse===docs.baseline.text);
  const old=blocks.baseline,current=blocks.current;
  const tests=current.filter(r=>r.name.startsWith("test_"));
  check("12_test_definitions",tests.length===12);
  for(const r of tests)check("retained_test:"+r.name,old.some(x=>x.name===r.name));
  const exactTests=[1,4,5,6,7,8,9,11,12].map(n=>"test_"+String(n).padStart(2,"0")+"_");
  for(const p of exactTests){
    const r=tests.find(r=>r.name.startsWith(p));check("exact_test_body:"+r.name,r.full===old.find(x=>x.name===r.name).full);
  }
  const normalizedTen=tests.find(r=>r.name.startsWith("test_10_")).full.replaceAll("native47","native195");
  check("case10_only_protocol",normalizedTen===old.find(r=>r.name.startsWith("test_10_")).full);
  check("main_only_report_schema",current.find(r=>r.name==="main").full.replaceAll("native47","native195")===old.find(r=>r.name==="main").full);
  for(const name of ["require","pins","json_bytes","rejects","forbidden","deny_external_io","Response","SequenceClock","BrokenResponse","load_context","history_gate"])
    check("exact_helper:"+name,current.find(r=>r.name===name).full===old.find(r=>r.name===name).full);
  for(const [label,records,doc]of [["baseline",old,docs.baseline],["fixture",current,docs.source],["reader",blocks.reader,docs.reader]]){
    const bytes=H.utf8(doc.text);
    for(const r of records){
      const part=bytes.slice(r.start_byte,r.end_byte);
      check("block_interval:"+label+":"+r.name,part.length===r.full_pin.bytes&&H.sha256(part)===r.full_pin.sha256);
      check("block_full:"+label+":"+r.name,pinSame(H.pin(r.full),r.full_pin));
      check("block_reconstruct:"+label+":"+r.name,r.header+r.body===r.full);
    }
  }
  const terminal=docs.terminal.value,first=docs.first_failure.value,intent=docs.first_intent.value;
  const cfg=docs.config.value;
  check("historical_summary_omissions",terminal.jobs.length===1&&!Object.hasOwn(terminal.jobs[0],"head_sha")&&!Object.hasOwn(terminal.jobs[0],"run_attempt")&&!Object.hasOwn(terminal,"job"));
  check("current_reader_binding",pinSame(cfg.reader,docs.reader.pin));
  for(const[k,d]of [["terminal_metadata",docs.terminal],["first_request_failure",docs.first_failure],["first_request_latch",docs.first_intent]])
    check("history_binding:"+k,pinSame(cfg.bindings[k],d.pin));
  check("terminal_join",pinSame(first.terminal_metadata,docs.terminal.pin)&&pinSame(intent.terminal_metadata,docs.terminal.pin));
  check("intent_join",pinSame(first.intent,docs.first_intent.pin)&&pinSame(first.request.intent,docs.first_intent.pin));
  check("exact12_in_cfg",cfg.required_synthetic_tests===12&&cfg.original_log_acquisition_attempt===2);
  check("fixed_source_PIN",docs.source.text.includes('"git_blob": "'+docs.reader.pin.git_blob+'"'));
  const byLabel={terminal_metadata:terminal,first_request_failure:first,first_request_latch:intent};
  const validator=blocks.reader.find(r=>r.name==="validate_frozen").full;
  check("56_semantic_variants",variants.length===56);
  for(const[label,path,wrong,fragment]of variants){
    let value=byLabel[label];for(const key of path)value=value[key];
    check("negative_value:"+label+":"+path.join("."),!same(value,wrong));
    check("negative_API_category:"+label+":"+path.join("."),validator.includes(fragment));
  }
  const test03=tests.find(r=>r.name.startsWith("test_03_")).full;
  check("missing_live_fields",test03.includes('for field in ["head_sha", "run_attempt"]')&&test03.includes("KeyError"));
  check("retained_summary_rejected_as_live",test03.includes('{"total_count": 1, "jobs": terminal["jobs"]}'));
  check("explicit_mock_live_constructor",current.find(r=>r.name==="invented_live_original").full.includes("Invent full live metadata"));
  const mockMain=current.find(r=>r.name==="mock_main").full;
  check("main_receives_live_mock",mockMain.includes("live_run, live_job = invented_live_original(ctx)")&&mockMain.includes('"jobs": [live_job]'));
  check("main_actual_history_retained",mockMain.includes("history_gate(ctx, gate)"));
  check("same_TESTS_table",docs.source.text.slice(docs.source.text.indexOf("TESTS = ("),docs.source.text.indexOf("\n\ndef main"))===docs.baseline.text.slice(docs.baseline.text.indexOf("TESTS = ("),docs.baseline.text.indexOf("\n\ndef main")));
  check("required_report_cli",docs.source.text.includes('parser.add_argument("--report", required=True, type=Path)'));
  check("main_exclusive_report",docs.source.text.includes('with options.report.open("xb") as handle:'));
  check("workflow_requires12",docs.workflow.text.includes("12")&&cfg.required_synthetic_tests===12);
  return {schema:"p196-native47-recovery2-synthetic12-static-comparison-v1",status:"PASS",count:checks.length,checks,
    fixtures:12,unchanged_test_bodies:9,case10:"Only current output prefix",new_semantic_negative_variants:56,
    full_blocks:{fixture:current.length,reader:blocks.reader.length,baseline:old.length},
    synthetic_outcome:"NOT_OBSERVED",fixture_invocations:0,reader_invocations:0,Python_AST:"NOT_INVOKED_HOST_OFFLINE"};
}

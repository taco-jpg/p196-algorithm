function inspectHead13Fixture(inputs, pin) {
  const checks = [];
  function same(id, actual, expected) {
    const pass = JSON.stringify(actual) === JSON.stringify(expected);
    checks.push({id, pass, actual, expected});
    if (!pass) throw new Error(id);
  }
  function yes(id, value) { same(id, !!value, true); }
  function defs(text) {
    const matches = [...text.matchAll(/^(    )?def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)];
    const tail = text.lastIndexOf('\nif __name__ == "__main__":') + 1;
    return matches.map((m, i) => ({name:m[2], start:m.index,
      full:text.slice(m.index, i+1<matches.length?matches[i+1].index:tail)}));
  }
  const {baseline, current, oldController, controller, restoration, inverse,
         controllerInverse, api, recent, official, history} = inputs;
  same("baseline fixture pin", pin(baseline), inverse.baseline);
  same("current fixture pin", pin(current), inverse.current);
  same("current controller pin", pin(controller), inverse.controller);
  let rebuilt = baseline;
  for (const op of inverse.operations) {
    same("forward before "+op.index, pin(rebuilt), op.before_pin);
    same("unique old region "+op.index, rebuilt.split(op.old).length-1, 1);
    rebuilt = rebuilt.replace(op.old, op.new);
    same("forward after "+op.index, pin(rebuilt), op.after_pin);
  }
  same("whole fixture forward", rebuilt, current);
  for (const op of inverse.operations.slice().reverse()) {
    same("unique new region "+op.index, rebuilt.split(op.new).length-1, 1);
    rebuilt = rebuilt.replace(op.new, op.old);
    same("inverse intermediate "+op.index, pin(rebuilt), op.before_pin);
  }
  same("whole fixture inverse", rebuilt, baseline);
  let recoveredController = oldController;
  for (const op of controllerInverse.operations) {
    same("controller source occurrence "+op.reason, recoveredController.split(op.before).length-1, op.count);
    recoveredController = recoveredController.replace(op.before, op.after);
  }
  same("whole current controller binding", recoveredController, controller);
  for (const op of controllerInverse.operations.slice().reverse())
    recoveredController = recoveredController.replace(op.after, op.before);
  same("whole controller inverse", recoveredController, oldController);
  const before = defs(baseline), after = defs(current);
  const oldCases=before.filter(x=>/^test_\d\d_/.test(x.name));
  const newCases=after.filter(x=>/^test_\d\d_/.test(x.name));
  same("old36",oldCases.length,36); same("current37",newCases.length,37);
  same("fixed ordinal set",newCases.map(x=>Number(x.name.slice(5,7))),
       Array.from({length:37},(_,i)=>i+1));
  yes("declared fixed37", current.includes("EXPECTED_TESTS = 37"));
  yes("report argument preserved", current.includes('parser.add_argument("--report", required=True)'));
  const changed=[];
  for (const old of oldCases) {
    const n=Number(old.name.slice(5,7));
    const next=newCases.find(x=>Number(x.name.slice(5,7))===n);
    yes("prior case retained "+n,!!next);
    if(next.full!==old.full) changed.push(n);
    if(![10,21,32,35,36].includes(n)) same("exact prior case "+n,next.full,old.full);
  }
  same("only five adapted prior cases",changed,[10,21,32,35,36]);
  for (const n of [6,12,18,22,23,31,33,34])
    same("protected regression "+n,newCases.find(x=>Number(x.name.slice(5,7))===n).full,
         oldCases.find(x=>Number(x.name.slice(5,7))===n).full);
  const c36=newCases.find(x=>x.name.startsWith("test_36")).full;
  const old36=oldCases.find(x=>x.name.startsWith("test_36")).full;
  function labels(body,name) {
    const m=body.match(new RegExp("            "+name+" = \\(([\\s\\S]*?)\\)\\n"));
    if(!m) throw new Error("labels "+name);
    return [...m[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
  }
  for (const name of ["wrapper_changes","history_changes","changes"])
    same("retained negative variants "+name,labels(c36,name),labels(old36,name));
  same("new projection negative count",labels(c36,"projection_changes").length,17);
  yes("current wrapper called",c36.includes("C.authenticate_head13_native33_originals("));
  yes("direct full57 old-auth misuse removed",!c36.includes("C.authenticate_native33_originals(") &&
                                             !c36.includes("C.authenticate_recent_originals("));
  const c37=newCases.find(x=>x.name.startsWith("test_37")).full;
  same("official semantic negative count",labels(c37,"variants").length,74);
  yes("raw-pin corruption case",c37.includes('corrupt_file=auth_name'));
  yes("actual subject-overlap case",c37.includes('"subject-overlap", overlap=True'));
  yes("positive real pin gate",c37.includes('C.verify_bytes(raw, pin, "fixture exact official Forward metadata "'));
  for(const helper of ["git_blob","api_json","bounded_gzip","decode_object","copy_original",
                      "read_foundation_tar","run_process","download_toolchain"])
    yes("denied helper "+helper,c37.includes('"'+helper+'"'));
  yes("network denied",c37.includes('C.urllib.request, "urlopen"'));
  yes("subprocess denied",c37.includes('C.subprocess, "Popen"'));
  yes("pending raw expected",c37.includes('"raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"'));
  same("restoration synthetic count",restoration.required_synthetic_cases,37);
  same("scope subjects",restoration.subjects.length,2);
  same("scope foundations",restoration.foundation_bundle.selected.length,50);
  same("scope other originals",restoration.original_objects.length,7);
  same("scope total modules",restoration.dependency_order.length,59);
  same("scope prints",restoration.subjects.map(x=>x.axiom_commands.length),[0,6]);
  for(const command of restoration.subjects[1].axiom_commands)
    yes("exact current print "+command,current.includes(JSON.stringify(command)));
  same("recent Native33 metadata files",Object.keys(recent.metadata_bindings).length,10);
  same("official metadata files",Object.keys(official.metadata_bindings).length,5);
  same("official selected module",official.selected_modules,["P196.W20ScalarT240.ActualPrefixForward"]);
  same("subject first invocation count",history.counts.current_source_first_invocations,2);
  same("no observed failure claimed",history.counts.observed_failure_repair_invocations,0);
  same("api own count",api.own.length,45);
  same("api called count",api.called.length,39);
  for(const record of [...api.own,...api.called]) {
    const source=record.source_file==="tests.py"?current:controller;
    same("full reconstruction "+record.qualified_name,record.signature+record.separator+record.body,record.full);
    same("full pin "+record.qualified_name,pin(record.full),record.full_pin);
    same("signature pin "+record.qualified_name,pin(record.signature),record.signature_pin);
    same("body pin "+record.qualified_name,pin(record.body),record.body_pin);
    same("exact ASCII source interval "+record.qualified_name,
         source.slice(record.start_byte,record.end_byte),record.full);
  }
  yes("fixture ASCII source",[...current].every(c=>c.charCodeAt(0)<128));
  yes("controller ASCII source",[...controller].every(c=>c.charCodeAt(0)<128));
  return {schema:"p196-head13-fixed37-static-source-comparison-v1",
    status:"STATIC_SOURCE_BINDINGS_PASS_EXECUTION_NOT_INVOKED",checks,
    counts:{checks:checks.length,passed:checks.length,failed:0,old_cases:36,new_cases:37,
      byte_exact_prior_cases:31,adapted_prior_cases:5,own_declarations:45,called_declarations:39,
      old_native33_negatives:95,old_history_negatives:30,old_outer_negatives:11,
      new_projection_negatives:17,new_official_semantic_negatives:74},
    fixture:pin(current),controller:pin(controller),baseline:pin(baseline),
    fixture_invocations:0,controller_invocations:0,ast_invocations:0,
    native_invocations:0,original_payload_actions:0,network_calls_by_fixture:0,
    limits:"Existing bounded fixture and controller limits unchanged; hosted AST and fixed37 are pending."};
}
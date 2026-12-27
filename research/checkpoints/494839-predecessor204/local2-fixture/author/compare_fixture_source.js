function compareFixtureSource(input, integrity) {
  const checks = [];
  function check(name, value, evidence) {
    checks.push({name, pass: value === true, evidence});
  }
  function equal(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
  function methods(text) {
    const positions = [...text.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)];
    const main = text.indexOf("\ndef main():") + 1;
    return positions.map((m,i) => ({name:m[1],start:m.index,
      end:i+1<positions.length?positions[i+1].index:main,
      full:text.slice(m.index,i+1<positions.length?positions[i+1].index:main)}));
  }
  const old=input.baseline.text,current=input.source.text;
  for (const d of input.references)
    check("three-pin reference " + d.path,equal(integrity.pin(d.text),d.pin),d.pin);
  check("current source three pins",equal(integrity.pin(current),input.source.pin),input.source.pin);
  let forward="",pos=0;
  for (const x of input.operations) {
    check("old interval " + x.label,old.slice(x.before_start,x.before_end)===x.before,
      {start:x.before_start,end:x.before_end,pin:x.before_pin});
    check("old block pin " + x.label,equal(integrity.pin(x.before),x.before_pin),x.before_pin);
    check("new block pin " + x.label,equal(integrity.pin(x.after),x.after_pin),x.after_pin);
    check("new interval " + x.label,current.slice(x.after_start,x.after_end)===x.after,
      {start:x.after_start,end:x.after_end});
    forward+=old.slice(pos,x.before_start)+x.after;pos=x.before_end;
  }
  forward+=old.slice(pos);
  check("whole exact forward",forward===current,input.source.pin);
  let inverse=current;
  for (const x of [...input.operations].reverse())
    inverse=inverse.slice(0,x.after_start)+x.before+inverse.slice(x.after_end);
  check("whole exact inverse",inverse===old,input.baseline.pin);
  check("seven exact source changes",input.operations.length===7,input.operations.map(x=>x.label));
  const oldMethods=methods(old),newMethods=methods(current);
  const byNew=new Map(newMethods.map(x=>[x.name,x]));
  const changed=new Set(["test_10_frozen_metadata_scope","test_21_axiom_identity_and_private_names",
    "test_32_only_one_new_output_in_shared_25_module_root",
    "test_34_only_selected_official_originals_preserve_complete_metadata",
    "test_35_retained_text_roundtrip_caps_and_rejections"]);
  for(const m of oldMethods) {
    const nextName=m.name==="test_32_only_one_new_output_in_shared_25_module_root"?
      "test_32_two_new_outputs_in_shared_27_module_root":m.name;
    const n=byNew.get(nextName);
    check("old method retained " + m.name,!!n,{old:m.name,current:nextName});
    if(!changed.has(m.name)) check("unchanged whole method " + m.name,
      n&&n.full===m.full,integrity.pin(m.full));
  }
  const tests=newMethods.filter(x=>/^test_/.test(x.name));
  check("exact ordered tests 01 through 36",
    equal(tests.map(x=>Number(x.name.slice(5,7))),Array.from({length:36},(_,i)=>i+1)),tests.map(x=>x.name));
  check("fixed count constant",/^EXPECTED_TESTS = 36$/m.test(current),36);
  const main=old.slice(old.indexOf("\ndef main():")+1);
  check("whole original report runner unchanged",current.endsWith(main),integrity.pin(main));
  for(const name of ["test_06_all_seven_envelope_schemas","test_12_one_selective_tar_stream",
    "test_18_process_nonzero_is_preserved","test_22_axiom_rejections",
    "test_31_two_original_successes_authenticated_without_replay",
    "test_33_four_original_successes_preserve_both_batches_and_current_failures"]) {
    const a=oldMethods.find(x=>x.name===name),b=byNew.get(name);
    check("complete required regression " + name,a.full===b.full,integrity.pin(a.full));
  }
  const own=newMethods.map(m=>({name:m.name,source:input.source.pin,
    start_byte:integrity.utf8(current.slice(0,m.start)).length,
    end_byte:integrity.utf8(current.slice(0,m.end)).length,
    full:m.full,pin:integrity.pin(m.full)}));
  const controller=input.references.find(d=>d.path==="CONTROLLER.py");
  const controllerAPI=JSON.parse(input.references.find(d=>d.path==="CONTROLLER_API.json").text);
  const called=[];
  for(const b of controllerAPI.blocks) {
    const full=b.after.source,start=controller.text.indexOf(full);
    check("controller whole API " + b.name,start>=0&&controller.text.indexOf(full,start+1)<0,
      {name:b.name,pin:b.after.pin});
    check("controller API pin " + b.name,equal(integrity.pin(full),b.after.pin),b.after.pin);
    called.push({name:b.name,source:controller.pin,start_byte:integrity.utf8(controller.text.slice(0,start)).length,
      end_byte:integrity.utf8(controller.text.slice(0,start+full.length)).length,full,pin:b.after.pin});
  }
  const direct=[...new Set([...current.matchAll(/\bC\.([A-Za-z_]\w*)\(/g)].map(m=>m[1]))].sort();
  for(const name of direct)
    check("direct called API available " + name,called.some(x=>x.name===name),name);
  const contract=JSON.parse(input.references.find(d=>d.path==="CONTRACT.json").text);
  const manifest=JSON.parse(input.references.find(d=>d.path==="RESTORATION.json").text);
  check("scope equality",equal(contract.scope,manifest.scope),manifest.scope);
  check("two subjects twenty-five imports twenty-seven closure six prints",
    manifest.scope.subjects===2&&manifest.scope.original_dependencies===25&&
    manifest.scope.accepted191_dependencies===23&&manifest.scope.other_original_dependencies===2&&
    manifest.scope.total_modules===27&&manifest.scope.new_source_axiom_commands===6,manifest.scope);
  check("fixed36 contract and restoration",contract.required_synthetic_cases===36&&manifest.required_synthetic_cases===36,36);
  check("selected Late and eight exact metadata pins",equal(contract.late_metadata_bindings,manifest.late_metadata_bindings)&&
    Object.keys(manifest.late_metadata_bindings).length===8&&
    equal(manifest.selected_late_modules,["P196.W20ScalarT240.LatePrefixTransport"]),manifest.late_metadata_bindings);
  check("complete Late prior binding",equal(contract.prior_late_verification,manifest.prior_late_verification),
    manifest.prior_late_verification);
  const currentCase=byNew.get("test_36_exact_late_original_metadata_authentication").full;
  for(const name of Object.keys(manifest.late_metadata_bindings))
    check("case36 exact staged filename " + name,currentCase.includes('"'+name+'"'),name);
  for(const name of ["git_blob","api_json","run_process","download_toolchain","decode_object",
    "bounded_gzip","copy_original","restore_foundation"])
    check("case36 external helper denied " + name,
      currentCase.includes('mock.patch.object(C, "'+name+'", side_effect=denied)'),name);
  for(const target of ['C.urllib.request, "urlopen"','C.subprocess, "Popen"','C.subprocess, "run"',
      'C.gzip, "decompress"','C.tarfile, "open"','C.zipfile, "ZipFile"'])
    check("case36 underlying entry denied " + target,currentCase.includes("mock.patch.object("+target+", side_effect=denied)"),target);
  check("actual auth is called not mocked",currentCase.includes("C.authenticate_late_original(manifest, gate, output)")&&
    !currentCase.includes('mock.patch.object(C, "authenticate_late_original"'),true);
  for(const token of ["REQUIRED_BEFORE_INSTALL","QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
    "PENDING_BOUNDED_GZIP_DECODE_BEFORE_REUSE","PENDING_REQUIRED_BEFORE_INSTALL",
    "MANDATORY_PENDING_BEFORE_REUSE","metadata-duplicate-json","subject-overlap",
    'operation.assert_not_called()','self.assertRaises(error)','FileNotFoundError'])
    check("case36 boundary coverage " + token,currentCase.includes(token),token);
  check("75 unique semantic/pin negative variants",input.negative_inventory.semantic_pin_variants===75, input.negative_inventory);
  check("no current fixture source execution",input.mode==="SOURCE_TEXT_COMPARISON_ONLY",input.mode);
  return {schema:"p196-live118-obstruction-two-fixture36-author-static-comparison-v1",
    status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_COMPARISON_PASS_NOT_EXECUTED":"AUTHOR_SOURCE_COMPARISON_FAIL",
    checks,check_count:checks.length,failures:checks.filter(x=>!x.pass),own,called,direct,
    source:input.source.pin,baseline:input.baseline.pin,controller:controller.pin,
    execution:{fixture:0,controller:0,Python_AST:0,Python_parse:0,native:0,original_payload:0,network:0}};
}
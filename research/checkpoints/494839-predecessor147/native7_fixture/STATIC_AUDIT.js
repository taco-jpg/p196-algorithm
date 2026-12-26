function auditNative7Fixture(records, H) {
  const checks = [];
  function check(name, pass, details) {
    checks.push({name, pass: !!pass, ...(details || {})});
    if (!pass) throw new Error(name);
  }
  const baseline = records.baseline.text, current = records.current.text;
  check("baseline pin", JSON.stringify(H.pin(baseline)) === JSON.stringify(records.baseline.pin));
  check("current pin", JSON.stringify(H.pin(current)) === JSON.stringify(records.current.pin));
  let forward = baseline;
  for (const op of records.inverse.operations) {
    check("forward unique " + op.label, forward.split(op.before).length === 2);
    check("before pin " + op.label, JSON.stringify(H.pin(op.before)) === JSON.stringify(op.before_pin));
    check("after pin " + op.label, JSON.stringify(H.pin(op.after)) === JSON.stringify(op.after_pin));
    forward = forward.replace(op.before, op.after);
  }
  check("whole forward", forward === current);
  let backward = current;
  for (const op of records.inverse.operations.slice().reverse()) {
    check("inverse unique " + op.label, backward.split(op.after).length === 2);
    backward = backward.replace(op.after, op.before);
  }
  check("whole inverse", backward === baseline);
  const blocks = function pyBlocks(source){const lines=source.split("\n"),offsets=[];let o=0;for(const l of lines){offsets.push(o);o+=l.length+1;}const out=[];for(let i=0;i<lines.length;i++){const m=/^( {0}| {4})def (\w+)\(/.exec(lines[i]);if(!m)continue;const indent=m[1].length;let j=i+1;while(j<lines.length){const l=lines[j];if(l.trim()&&!l.trim().startsWith("#")&&l.match(/^ */)[0].length<=indent)break;j++;}let end=offsets[j]??source.length;while(end>offsets[i]&&source[end-1]==="\n")end--;const full=source.slice(offsets[i],end)+"\n",p=full.indexOf("\n");out.push({name:m[2],indent,signature:full.slice(0,p),body:full.slice(p+1),full,pin:H.pin(full),signature_pin:H.pin(full.slice(0,p)),body_pin:H.pin(full.slice(p+1))});}return out;};
  const old = blocks(baseline), now = blocks(current);
  const byName = Object.fromEntries(now.map(x => [x.name, x]));
  const changed = new Set(["test_10_frozen_metadata_scope",
    "test_32_only_103_new_outputs_in_shared_240_module_root",
    "test_34_only_selected_official_originals_preserve_complete_metadata",
    "test_35_retained_text_roundtrip_caps_and_rejections"]);
  check("old43", old.length === 43);
  check("new44", now.length === 44);
  for (const entry of old) {
    const name = entry.name === "test_32_only_103_new_outputs_in_shared_240_module_root"
      ? "test_32_only_seven_new_outputs_in_shared_94_module_root" : entry.name;
    check("prior function retained " + entry.name, !!byName[name]);
    if (!changed.has(entry.name)) check("whole function exact " + entry.name, byName[name].full === entry.full);
  }
  const nums = now.filter(x => /^test_/.test(x.name)).map(x => Number(x.name.slice(5,7)));
  check("36 consecutive cases", JSON.stringify(nums) === JSON.stringify(Array.from({length:36},(_,i)=>i+1)));
  check("required36", current.includes("EXPECTED_TESTS = 36"));
  check("no stale schema", !current.includes("p196-thirteen-103"));
  check("no stale marker", !current.includes("P196_THIRTEEN103"));
  check("empty selector no index", !current.includes("C.SELECTED_OFFICIAL_MODULES[0]"));
  const controller = records.controller.text;
  for (const literal of [
    "p196-clock-boundary-seven-zero-selected-historical-originals-v1",
    "ZERO_SELECTED_HISTORICAL_ORIGINALS_AUTHENTICATED",
    "p196-clock-boundary-seven-std2-original-authentication-v1",
    "EXACT_SELECTED_STD2_ORIGINAL_METADATA_AUTHENTICATED_RAW_DECODE_PENDING",
    "p196-clock-boundary-seven-retained-text-parts-v1",
    "P196_CLOCK_BOUNDARY7_RETAINED_BEGIN_BASE64=",
    "P196_CLOCK_BOUNDARY7_RETAINED_PART_BASE64=",
    "P196_CLOCK_BOUNDARY7_RETAINED_END_BASE64="])
    check("producer literal " + literal, controller.includes(literal) && current.includes(literal));
  const case36 = byName.test_36_std2_original_metadata_preserves_pending_raw_gate.full;
  const a = case36.indexOf("changes = ("), b = case36.indexOf("\n            for change", a);
  const negatives = [...case36.slice(a,b).matchAll(/"([^"]+)"/g)].map(m=>m[1]);
  check("50 distinct Std2 mutations", negatives.length === 50 && new Set(negatives).size === 50);
  for (const helper of ["git_blob","api_json","bounded_gzip","decode_object","copy_original","run_process"])
    check("forbidden side effect mocked " + helper, case36.includes('mock.patch.object(C, "' + helper + '"'));
  const manifest = records.restoration.value, api = records.std2["STD2_CONSUMER_API.json"].value;
  check("scope", JSON.stringify([manifest.scope.subjects,manifest.scope.original_dependencies,
    manifest.scope.accepted191_dependencies,manifest.scope.other_original_dependencies,
    manifest.scope.total_modules,manifest.scope.new_source_axiom_commands]) === "[7,87,50,37,94,16]");
  check("empty old selector", manifest.selected_official_modules.length === 0 && api.selected_official_modules.length === 0);
  check("same full Std2 prior", JSON.stringify(manifest.prior_std2_verification) === JSON.stringify(api.prior_std2_verification));
  check("same appended row", JSON.stringify(manifest.original_objects.find(x=>x.module==="P196.W20ScalarT240.ClockZeroThreeRowCellFinite")) === JSON.stringify(api.appended_original_object));
  for (const [name, record] of Object.entries(records.std2)) {
    check("Std2 full pin " + name, JSON.stringify(H.pin(record.text)) === JSON.stringify(record.pin));
    check("Std2 source pin " + name, controller.includes(record.pin.git_blob) && controller.includes(record.pin.sha256));
  }
  return {status:"PASS_STATIC_COMPARISON_ONLY",checks,passed:checks.length,failed:0,
    old_functions:old.length,new_functions:now.length,negative_names:negatives,
    fixture_invocations:0,controller_invocations:0,python_invocations:0,payload_reads:0};
}

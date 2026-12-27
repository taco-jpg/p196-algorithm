function authorRemaining47(baseline, controller, restoration, addition, pin) {
  function method(text, name) {
    const needle = "    def " + name + "(";
    const start = text.indexOf(needle);
    if (start < 0 || text.indexOf(needle, start + 1) >= 0) throw Error("unique method " + name);
    const tail = text.slice(start + needle.length);
    const next = /^(?:    def |def main\()/m.exec(tail);
    return text.slice(start, next ? start + needle.length + next.index : text.length);
  }
  const operations = [];
  let source = baseline;
  function replaceMethod(name, after, reason) {
    const before = method(source, name);
    if (before === after) throw Error("empty change " + name);
    const offset = source.indexOf(before);
    if (source.indexOf(before, offset + 1) >= 0) throw Error("ambiguous replacement");
    source = source.slice(0, offset) + after + source.slice(offset + before.length);
    operations.push({label:name, reason, offset_before:offset, before, after,
                     before_pin:pin(before), after_pin:pin(after)});
  }
  const c06 = method(source, "test_06_all_seven_envelope_schemas");
  replaceMethod("test_06_all_seven_envelope_schemas", c06.trimEnd() + "\n" + addition + "\n",
    "Retain all seven existing decoder schemas; add seven-file metadata authentication, exact successful receipts, three raw-input rejection cases and 30 invented semantic-negative subcases.");
  replaceMethod("test_10_frozen_metadata_scope",
'    def test_10_frozen_metadata_scope(self):\n' +
'        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())\n' +
'        self.assertEqual(len(C.validate_scope(manifest)), 73)\n' +
'        self.assertEqual(len(manifest["subjects"]), 47)\n' +
'        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 313)\n' +
'        self.assertEqual(manifest["selected_official_modules"], [])\n' +
'        self.assertEqual(tuple(C.SELECTED_OFFICIAL_MODULES), ())\n' +
'        self.assertEqual(manifest["selected_native65_modules"], list(C.SELECTED_NATIVE65_MODULES))\n' +
'        self.assertEqual(len(C.SELECTED_NATIVE65_MODULES), 18)\n' +
'        self.assertFalse(set(C.SELECTED_NATIVE65_MODULES).intersection(dict(C.SUBJECTS)))\n' +
'        self.assertEqual(manifest["prior_native103_unknown"], C.PRIOR_NATIVE103_UNKNOWN)\n' +
'        prior = {row["module"]: row["prior_status"] for row in manifest["subjects"]}\n' +
'        self.assertEqual(prior, C.SUBJECT_PRIOR_STATUS)\n' +
'        self.assertEqual(sum(status == "OFFICIAL_COMPILE_FAILED" for status in prior.values()), 33)\n' +
'        self.assertEqual(sum(status == "BLOCKED_BY_FAILED_SUBJECT" for status in prior.values()), 14)\n' +
'        self.assertFalse({"UNKNOWN", "NOT_INVOKED"}.intersection(prior.values()))\n' +
'        segments = {row["module"]: row["segment"] for row in manifest["subjects"]}\n' +
'        self.assertEqual(segments, C.SUBJECT_SEGMENTS)\n' +
'        self.assertEqual(sum(value == "DIAGNOSED_PROOF_ONLY_REPAIR" for value in segments.values()), 33)\n' +
'        self.assertEqual(sum(value == "SOURCE_INFERRED_NOT_ORIGINALLY_INVOKED"\n' +
'                             for value in segments.values()), 5)\n' +
'        self.assertEqual(sum(value == "UNCHANGED_BLOCKED_DEPENDENT" for value in segments.values()), 9)\n' +
'        self.assertEqual({row["module"]: row["status"] for row in manifest["subjects"]},\n' +
'                         C.SUBJECT_METADATA_STATUS)\n' +
'        self.assertEqual(manifest["prior_native103_unknown"]["original_outcome"], "UNKNOWN")\n' +
'        self.assertIs(manifest["prior_native103_unknown"]["original_outcome_reclassified"], False)\n\n',
    "Bind exact remaining47 scope, original33/14 outcome partition, three repair segments and18 reused originals, retaining earlier UNKNOWN history.");
  let c11 = method(source,"test_11_scope_changes_refused");
  c11 = c11.replace('("source", "count", "missing_import", "unknown_status", "unknown_history")',
                    '("source", "count", "missing_import", "unknown_status", "unknown_history",\n                      "segment", "metadata_status", "source_changed", "selected_native65")');
  c11 = c11.replace('            else:\n                changed["imports"].pop(changed["original_objects"][0]["module"])',
'            elif field == "segment":\n' +
'                changed["subjects"][0]["segment"] = "UNCHANGED_BLOCKED_DEPENDENT"\n' +
'            elif field == "metadata_status":\n' +
'                changed["subjects"][0]["status"] = "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"\n' +
'            elif field == "source_changed":\n' +
'                changed["subjects"][0]["source_changed"] = not changed["subjects"][0]["source_changed"]\n' +
'            elif field == "selected_native65":\n' +
'                changed["selected_native65_modules"].pop()\n' +
'            else:\n' +
'                changed["imports"].pop(changed["original_objects"][0]["module"])');
  replaceMethod("test_11_scope_changes_refused",c11,
    "Retain scope/source/import/history negatives and reject current segment/status/source-change/selected-original mutations.");
  const c21 = method(source,"test_21_axiom_identity_and_private_names")
    .replace('self.assertEqual(total, 323)','self.assertEqual(total, 313)')
    .replace('self.assertEqual(shared_namespace, 321)','self.assertEqual(shared_namespace, 313)');
  replaceMethod("test_21_axiom_identity_and_private_names",c21,
    "Use exact313 current fully qualified commands, all sharing the LateCut namespace; preserve private-name auditing.");
  let c32 = method(source,"test_32_only_65_new_outputs_in_shared_120_module_root")
    .replace('test_32_only_65_new_outputs_in_shared_120_module_root','test_32_only_47_new_outputs_in_shared_120_module_root')
    .replace('self.assertEqual(len(restored), 55)','self.assertEqual(len(restored), 73)')
    .replace('self.assertEqual(len(selected), 65)','self.assertEqual(len(selected), 47)')
    .replace('self.assertEqual(receipt["original_imports"], 55)','self.assertEqual(receipt["original_imports"], 73)')
    .replace('self.assertEqual(receipt["new_subject_destinations"], 65)','self.assertEqual(receipt["new_subject_destinations"], 47)')
    .replace('        old, new, shared =',
      '        self.assertTrue(set(C.SELECTED_NATIVE65_MODULES) <= restored)\n' +
      '        self.assertFalse(set(C.SELECTED_NATIVE65_MODULES) & selected)\n' +
      '        old, new, shared =')
    .replace('        for module in C.SELECTED_OFFICIAL_MODULES:\n',
             '        for module in C.SELECTED_NATIVE65_MODULES:\n');
  replaceMethod("test_32_only_65_new_outputs_in_shared_120_module_root",c32,
    "Verify73 existing imports and47 new destinations in the same120-node root, including all18 original Native65 successes as read-only imports.");
  const c34 = method(source,"test_34_only_selected_official_originals_preserve_complete_metadata")
    .replace('p196-terminal53-65-empty-selected-official-originals-v1',
             'p196-native65-remaining47-empty-selected-official-originals-v1');
  replaceMethod("test_34_only_selected_official_originals_preserve_complete_metadata",c34,
    "Change only the empty historical-selector receipt schema; preserve both complete historical authenticators and all14 selector negatives.");
  const c35 = method(source,"test_35_retained_text_roundtrip_caps_and_rejections")
    .replaceAll('P196_TERMINAL5365_RETAINED_','P196_NATIVE65_REMAINING47_RETAINED_')
    .replaceAll('p196-terminal53-65-retained-text-parts-v1','p196-native65-remaining47-retained-text-parts-v1');
  replaceMethod("test_35_retained_text_roundtrip_caps_and_rejections",c35,
    "Use the current retained-text protocol; preserve all byte, part, cap, fallback and path tests.");
  let inverse = source;
  for(const op of [...operations].reverse()) {
    const start=inverse.indexOf(op.after);
    if(start<0||inverse.indexOf(op.after,start+1)>=0)throw Error("nonunique inverse "+op.label);
    inverse=inverse.slice(0,start)+op.before+inverse.slice(start+op.after.length);
  }
  if(inverse!==baseline)throw Error("whole inverse mismatch");
  const names = text => [...text.matchAll(/^    def (test_\d\d_[A-Za-z_0-9]+)\(/gm)].map(m=>m[1]);
  const oldNames=names(baseline),newNames=names(source);
  if(oldNames.length!==35||newNames.length!==35)throw Error("case count");
  const comparisons=oldNames.map((name,i)=>{
    const oldBlock=method(baseline,name),newBlock=method(source,newNames[i]);
    return {case:i+1,before_name:name,after_name:newNames[i],unchanged:oldBlock===newBlock,
            before:oldBlock,after:newBlock,before_pin:pin(oldBlock),after_pin:pin(newBlock)};
  });
  if(comparisons.filter(x=>x.unchanged).length!==28)throw Error("expected28 exact cases");
  if(![18,22].every(i=>comparisons[i-1].unchanged))throw Error("regression coverage changed");
  if(restoration.subjects.length!==47||restoration.original_objects.length!==23||
     restoration.foundation_bundle.selected.length!==50||
     restoration.subjects.reduce((n,r)=>n+r.axiom_commands.length,0)!==313)throw Error("metadata scope");
  for(const symbol of [...new Set([...source.matchAll(/\bC\.([A-Za-z_]\w*)/g)].map(x=>x[1]))]) {
    if(symbol === "__file__") {
      if(!baseline.includes("C.__file__")) throw Error("new unbound module metadata access");
      continue; // importlib supplies the retained controller module location.
    }
    if(!new RegExp("^(?:def "+symbol+"\\(|"+symbol+"\\s*=)","m").test(controller))
      throw Error("missing actual controller API "+symbol);
  }
  return {source,operations,comparisons,baseline_pin:pin(baseline),source_pin:pin(source),
          case_count:35,unchanged_cases:28,changed_cases:comparisons.filter(x=>!x.unchanged).map(x=>x.case),
          whole_inverse:inverse===baseline,python_ast_status:"NOT_RUN_HOST_OFFLINE",
          fixture_invocations:0,controller_invocations:0,native_invocations:0};
}

function pyMethod(text,name){const re=new RegExp("^    def "+name+"\\(","m"),m=re.exec(text);if(!m)throw Error("method "+name);const next=/^(?:    def |def |if __name__)/gm;next.lastIndex=m.index+1;const e=next.exec(text);return text.slice(m.index,e?e.index:text.length).trimEnd();}function pyTop(text,name){const re=new RegExp("^(?:def|class) "+name+"(?=\\s|\\(|:)","m"),m=re.exec(text);if(!m)throw Error("block "+name);const next=/^(?:def |class |if __name__)/gm;next.lastIndex=m.index+1;const e=next.exec(text);return text.slice(m.index,e?e.index:text.length).trimEnd();}
function buildCore1Fixture36(baseline, oldCase, recentExtension, historyExtension){
  function once(s,a,b){if(s.split(a).length!==2)throw Error("nonunique exact replacement: "+a.slice(0,100));return s.replace(a,b);}
  const operations=[];
  let source=baseline;
  function edit(label,a,b){const pos=source.indexOf(a);source=once(source,a,b);operations.push({label,position_before_edit:pos,old:a,new:b});}
  edit("fixed_case_count","EXPECTED_TESTS = 35","EXPECTED_TESTS = 36");
  let name="test_10_frozen_metadata_scope",old=pyMethod(baseline,name),cur=old;
  cur=once(cur,'len(C.validate_scope(manifest)), 24','len(C.validate_scope(manifest)), 55');
  cur=once(cur,'len(manifest["foundation_bundle"]["selected"]), 23','len(manifest["foundation_bundle"]["selected"]), 50');
  cur=once(cur,'len(manifest["original_objects"]), 1','len(manifest["original_objects"]), 5');
  cur=once(cur,'sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 2','sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 3');
  cur=once(cur,'P196.W20ScalarT240.SavedPathLiftCertificate','P196.W20ScalarT240.Terminal22Selected16CodeOneHeadObstruction');
  cur=once(cur,'        self.assertEqual(manifest["original_objects"][0]["module"],\n                         "P196.W20ScalarT240.ActualPrefixForward")',
'        originals = {row["module"]: row for row in manifest["original_objects"]}\n        self.assertIn("P196.W20ScalarT240.ActualPrefixForward", originals)\n        self.assertEqual(manifest["selected_std2_modules"], [])\n        self.assertEqual(manifest["selected_recent_modules"], C.NATIVE33_SELECTED_MODULES)\n        self.assertEqual(len(C.NATIVE33_SELECTED_MODULES), 2)');
  edit("case10_current_scope",old,cur);
  name="test_21_axiom_identity_and_private_names";old=pyMethod(baseline,name);cur=old;
  cur=once(cur,'self.assertEqual(total, 2)','self.assertEqual(total, 3)');
  cur=once(cur,'self.assertEqual(shared_namespace, 0)','self.assertEqual(shared_namespace, 3)');
  cur=once(cur,'self.assertEqual(actual["module"], "P196.W20ScalarT240.SavedPathLiftCertificate")',
'self.assertEqual(actual["module"], "P196.W20ScalarT240.Terminal22Selected16CodeOneHeadObstruction")');
  cur=once(cur,'            "W20ScalarT240.SavedPathLiftCertificate.step_mem",\n            "W20ScalarT240.SavedPathLiftCertificate.check_excludes"])',
'            "W20ScalarT240.Terminal22Selected16CodeOnePendingTwoExclusion.head_gate_forces_one",\n            "W20ScalarT240.Terminal22Selected16CodeOnePendingTwoExclusion.head_forward",\n            "W20ScalarT240.Terminal22Selected16CodeOnePendingTwoExclusion.caps_code_one_head_excluded"])');
  edit("case21_exact_three_shared_namespace_prints",old,cur);
  name="test_32_only_one_new_output_in_shared_25_module_root";old=pyMethod(baseline,name);cur=old;
  cur=once(cur,name,"test_32_only_one_new_output_in_shared_56_module_root");
  cur=once(cur,'self.assertEqual(len(restored), 24)','self.assertEqual(len(restored), 55)');
  cur=once(cur,'self.assertEqual(receipt["original_imports"], 24)','self.assertEqual(receipt["original_imports"], 55)');
  cur=once(cur,'self.assertEqual(len(receipt["links"]), 25)','self.assertEqual(len(receipt["links"]), 56)');
  edit("case32_current_shared_root",old,cur);
  name="test_34_only_selected_official_originals_preserve_complete_metadata";old=pyMethod(baseline,name);cur=old;
  cur=once(cur,"p196-saved-path-kernel-empty-selected-official-originals-v1","p196-through36-light-selected-official-originals-v1");
  cur=once(cur,"EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED","EXACT_TWO_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED");
  edit("case34_exact_frozen_selector_receipt_labels",old,cur);
  name="test_35_retained_text_roundtrip_caps_and_rejections";old=pyMethod(baseline,name);
  cur=old.replaceAll("P196_SAVED_PATH_KERNEL_","P196_CODE1_HEAD_CORE_")
         .replaceAll("p196-saved-path-kernel-retained-text-parts-v1","p196-code1-head-core-retained-text-parts-v1");
  edit("case35_current_protocol",old,cur);
  let c=oldCase;
  c=once(c,"test_38_native33_complete_custody_and_fourteen_originals","test_36_native33_selected_two_complete_history");
  c=once(c,"fixture current24 original API","fixture current2 original API");
  c=once(c,"self.assertEqual(len(metadata), 23)","self.assertEqual(len(metadata), 10)");
  c=once(c,"self.assertEqual(len(C.NATIVE33_SELECTED_MODULES), 14)","self.assertEqual(len(C.NATIVE33_SELECTED_MODULES), 2)");
  c=once(c,'        self.assertEqual(len(old_rows), 153)\n        self.assertTrue(all(current_rows[r["module"]] == r for r in old_rows))',
'        old_by_module = {row["module"]: row for row in old_rows}\n        selected_prior = {module: row for module, row in current_rows.items()\n                          if module not in C.NATIVE33_SELECTED_MODULES}\n        self.assertEqual(len(old_rows), 153)\n        self.assertEqual(len(current_rows), 55)\n        self.assertEqual(len(selected_prior), 53)\n        self.assertTrue(all(old_by_module.get(module) == row for module, row in selected_prior.items()))');
  c=once(c,'        before = copy.deepcopy((manifest, api, metadata))',
'        history_raw = (HERE / "SUBJECT_HISTORY.json").read_bytes()\n        C.verify_bytes(history_raw, C.SUBJECT_HISTORY_PIN, "fixture first-invocation history")\n        history = C.strict_json(history_raw)\n        self.assertEqual(manifest["subject_history"], history)\n        before_history = copy.deepcopy(history)\n        before = copy.deepcopy((manifest, api, metadata))');
  c=c.replaceAll('"earlier_batch"','"extra_current_original"').replaceAll('"earlier_row"','"selected_prior_changed"');
  c=once(c,'                    ba["batches"]["native7"]["fixture_changed_history"] = True',
'                    bm["original_objects"].append({"module": "P196.Synthetic.Unexpected"})');
  c=once(c,'                    next(r for r in ba["original_objects"]\n                         if r["module"] == ba["batches"]["native7"]["modules"][0])["qualification"] = "changed"',
'                    prior_module = sorted(selected_prior)[0]\n                    next(r for r in bm["original_objects"] + bm["foundation_bundle"]["selected"]\n                         if r["module"] == prior_module)["fixture_changed_history"] = True');
  c=once(c,'                    old_restoration["original_objects"][0]["qualification"] = "changed"',
'                    prior_module = sorted(selected_prior)[0]\n                    next(r for r in old_restoration["original_objects"] + old_restoration["foundation_bundle"]["selected"]\n                         if r["module"] == prior_module)["fixture_changed_history"] = True');
  const hook='            changes = (\n                "legacy_identity"';
  c=once(c,hook,recentExtension+historyExtension+hook);
  const overlap='                    C.authenticate_native33_originals(manifest, api, metadata)\n        self.assertEqual((manifest, api, metadata), before)';
  c=once(c,overlap,'                    C.authenticate_native33_originals(manifest, api, metadata)\n                with self.assertRaises(RuntimeError):\n                    C.authenticate_recent_originals(manifest, api, metadata)\n        self.assertEqual((manifest, api, metadata), before)\n        self.assertEqual(history, before_history)');
  edit("add_case36_current_selected_two_and_full_historical_native33",'\ndef main():','\n'+c+'\n\ndef main():');
  let restored=source;
  for(let i=operations.length-1;i>=0;i--)restored=once(restored,operations[i].new,operations[i].old);
  if(restored!==baseline)throw Error("whole inverse mismatch");
  return {source,operations,new_case36:c,old_case38:oldCase};
}

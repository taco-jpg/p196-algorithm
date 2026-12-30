// Source construction/comparison only. Supply the pinned integrity helper as H.
// Integrity helper: 1ebd84ae81299219fea7e7bff27531a869190d82.
export function authorStandaloneFixtures(old,controller,manifest,H){
  const spec=[
    ["scope_originals","self.assertEqual(len(C.validate_scope(manifest)), 171)","self.assertEqual(len(C.validate_scope(manifest)), 57)"],
    ["scope_subjects",'self.assertEqual(len(manifest["subjects"]), 21)','self.assertEqual(len(manifest["subjects"]), 3)'],
    ["scope_axioms",'self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 46)','self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 16)'],
    ["shared_case_name","def test_32_only_twenty_one_new_outputs_in_shared_192_module_root(self):","def test_32_only_three_new_outputs_in_shared_60_module_root(self):"],
    ["shared_originals","self.assertEqual(len(restored), 171)","self.assertEqual(len(restored), 57)"],
    ["shared_subjects","self.assertEqual(len(selected), 21)","self.assertEqual(len(selected), 3)"],
    ["shared_original_imports",'self.assertEqual(receipt["original_imports"], 171)','self.assertEqual(receipt["original_imports"], 57)'],
    ["shared_destinations",'self.assertEqual(receipt["new_subject_destinations"], 21)','self.assertEqual(receipt["new_subject_destinations"], 3)'],
    ["shared_links",'self.assertEqual(len(receipt["links"]), 192)','self.assertEqual(len(receipt["links"]), 60)'],
    ["selected_receipt_schema","p196-z3-width14-two-selected-official-originals-v1","p196-selected13-global96-one-selected-official-original-v1"],
    ["selected_receipt_status","TWO_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED","ONE_SELECTED_OFFICIAL_ORIGINAL_AUTHENTICATED"],
    ["single_selection_negative_name",'"selection_reordered"','"selection_replaced"',2],
    ["single_selection_negative_mutation",'bad_manifest["selected_official_modules"].reverse()','bad_manifest["selected_official_modules"][:] = [extra]'],
    ["emitter_markers","P196_Z3_WIDTH14_RETAINED_","P196_SELECTED13_GLOBAL96_RETAINED_",3],
    ["emitter_schema","p196-z3-width14-retained-text-parts-v1","p196-selected13-global96-retained-text-parts-v1"]
  ].map(([id,before,after,count=1])=>({id,before,after,count}));
  let next=old;
  for(const s of spec){if(next.split(s.before).length-1!==s.count)throw Error(s.id+" occurrence");next=next.split(s.before).join(s.after);}
  let inverse=next;
  for(const s of [...spec].reverse()){if(inverse.split(s.after).length-1!==s.count)throw Error(s.id+" inverse occurrence");inverse=inverse.split(s.after).join(s.before);}
  if(inverse!==old)throw Error("whole inverse");
  function blocks(source){
    const matches=[...source.matchAll(/^    def ([A-Za-z0-9_]+)\(/gm)];
    const main=source.indexOf("\ndef main():");
    return matches.map((m,i)=>({name:m[1],full:source.slice(m.index,matches[i+1]?.index??main+1)}));
  }
  const oldBlocks=blocks(old),newBlocks=blocks(next);
  const records=oldBlocks.map((o,i)=>({old_name:o.name,new_name:newBlocks[i].name,old:H.pin(o.full),current:H.pin(newBlocks[i].full),exact:o.full===newBlocks[i].full}));
  const oldTests=oldBlocks.filter(r=>r.name.startsWith("test_"));
  const newTests=newBlocks.filter(r=>r.name.startsWith("test_"));
  if(oldTests.length!==35||newTests.length!==35)throw Error("35 tests");
  for(let i=0;i<35;i++)if(oldTests[i].name.slice(0,7)!==newTests[i].name.slice(0,7))throw Error("test identity");
  const checks=[];
  const ck=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name)};
  ck("whole inverse",inverse===old);
  ck("35 numbered cases unchanged",newTests.length===35&&oldTests.length===35);
  ck("all seven helpers byte exact",records.filter(r=>!r.old_name.startsWith("test_")).length===7&&records.filter(r=>!r.old_name.startsWith("test_")).every(r=>r.exact));
  ck("31 complete prior test bodies exact",records.filter(r=>r.old_name.startsWith("test_")&&r.exact).length===31);
  ck("only cases10/32/34/35 changed",records.filter(r=>!r.exact).map(r=>r.old_name.slice(5,7)).join(",")==="10,32,34,35");
  ck("main control exact",old.slice(old.indexOf("\ndef main():"))===next.slice(next.indexOf("\ndef main():")));
  ck("preamble exact",old.slice(0,old.indexOf("class ControllerTests"))===next.slice(0,next.indexOf("class ControllerTests")));
  for(const r of records)ck("method "+r.old_name+" full comparison",r.exact||/^test_(10|32|34|35)_/.test(r.old_name));
  for(const s of spec)ck(s.id+" before and after cardinality",old.split(s.before).length-1===s.count&&next.split(s.after).length-1===s.count);
  ck("singleton selector negative is a replacement",next.includes('bad_manifest["selected_official_modules"][:] = [extra]')&&!next.includes('"selection_reordered"'));
  ck("singleton selector literal",controller.includes('"ONE_SELECTED_OFFICIAL_ORIGINAL_AUTHENTICATED"')&&next.includes('"ONE_SELECTED_OFFICIAL_ORIGINAL_AUTHENTICATED"'));
  ck("selector schema exact",controller.includes('"p196-selected13-global96-one-selected-official-original-v1"')&&next.includes('"p196-selected13-global96-one-selected-official-original-v1"'));
  ck("emitter schema exact",controller.includes('"p196-selected13-global96-retained-text-parts-v1"')&&next.includes('"p196-selected13-global96-retained-text-parts-v1"'));
  for(const token of ["BEGIN","PART","END"])ck("emitter marker "+token,controller.includes("P196_SELECTED13_GLOBAL96_RETAINED_"+token+"_BASE64=")&&next.includes("P196_SELECTED13_GLOBAL96_RETAINED_"+token+"_BASE64="));
  ck("current source scope",manifest.subjects.length===3&&manifest.original_objects.length===5&&manifest.foundation_bundle.selected.length===52&&Object.keys(manifest.imports).length===60);
  ck("current axiom commands",manifest.subjects.reduce((n,r)=>n+r.axiom_commands.length,0)===16);
  ck("one selected official module",JSON.stringify(manifest.selected_official_modules)===JSON.stringify(["P196.W20ScalarT240.Terminal45TenNineCut"]));
  ck("historical four-original basis retained",manifest.official_success_authentication_basis.git_blob==="94bde0aed28def17d7f73a6892972297475c6bfc"&&next.includes('self.assertEqual(receipt["historical_originals_authenticated"], 4)'));
  ck("source-only expected35",next.includes("EXPECTED_TESTS = 35"));
  return {next,spec,records,checks,old_tests:oldTests.map(r=>r.name),new_tests:newTests.map(r=>r.name)};
}

function reviewFixed38(p,H) {
 const checks=[],ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {fixture,baseline,inverse,api,controller}=p;
 ck("fixture pin",eq(H.pin(fixture),inverse.current));
 ck("baseline pin",eq(H.pin(baseline),inverse.baseline));
 ck("whole before",inverse.whole_before===baseline);ck("whole after",inverse.whole_after===fixture);
 let f=baseline;
 for(const [i,r] of inverse.regions.entries()){
  ck("forward unique "+i,f.split(r.before).length===2,r.label);
  ck("forward position "+i,f.indexOf(r.before)===r.start_char);
  ck("region pins "+i,eq(H.pin(r.before),r.before_pin)&&eq(H.pin(r.after),r.after_pin));
  f=f.replace(r.before,r.after);
 }
 ck("whole forward",f===fixture);let rev=fixture;
 for(const [i,r] of [...inverse.regions].reverse().entries()){
  ck("reverse unique "+i,rev.split(r.after).length===2);rev=rev.replace(r.after,r.before);
 }
 ck("whole reverse",rev===baseline);ck("API source",eq(api.source,H.pin(fixture)));
 ck("API controller",eq(api.controller,H.pin(controller)));
 ck("ASCII spans",H.utf8(fixture).length===fixture.length&&H.utf8(controller).length===controller.length);
 const parse=s=>{
  const ls=[...s.matchAll(/^(?:    )?def ([A-Za-z_0-9]+)\([^\n]*\):[ \t]*$/gm)];
  return ls.map((m,i)=>{const end=i+1<ls.length?ls[i+1].index:s.indexOf('\nif __name__ == "__main__":',m.index);
   return{name:m[1],start:m.index,end,full:s.slice(m.index,end)};});
 };
 const own=parse(fixture),old=parse(baseline);ck("46 own blocks",own.length===46);
 ck("own names",eq(own.map(r=>r.name),api.own.map(r=>r.name)));
 for(const r of api.own){
  const x=own.find(q=>q.name===r.name);
  ck("own full "+r.name,x&&x.full===r.full&&x.start===r.span.start_byte&&x.end===r.span.end_byte);
  ck("own parts "+r.name,r.full===r.signature+r.separator+r.body&&eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.signature),r.signature_pin)&&eq(H.pin(r.body),r.body_pin));
 }
 ck("header tail",fixture.startsWith(api.header)&&fixture.endsWith(api.tail));
 ck("API reconstruction",api.header+api.own.map(r=>r.full).join("")+api.tail===fixture);
 const cases=own.filter(r=>/^test_/.test(r.name)),ids=cases.map(r=>Number(r.name.slice(5,7)));
 ck("38 unique ordered IDs",eq(ids,Array.from({length:38},(_,i)=>i+1)));
 const changed=[],unchanged=[];
 for(const r of cases.filter(r=>Number(r.name.slice(5,7))<=37)){
  const id=Number(r.name.slice(5,7)),prior=old.find(x=>x.name.startsWith("test_"+String(id).padStart(2,"0")+"_"));
  ck("prior case "+id,!!prior);(prior&&r.full===prior.full?unchanged:changed).push(id);
 }
 ck("five adapted cases",eq(changed,[10,12,21,32,35]),changed);ck("32 exact cases",unchanged.length===32);
 for(const n of ["setUp","tearDown","make_tar","tar_records","activation","prior_official_metadata","current_official_metadata","main"])
  ck("old helper "+n,own.find(r=>r.name===n).full===old.find(r=>r.name===n).full);
 for(const r of api.called)
  ck("called full "+r.name,controller.slice(r.span.start_byte,r.span.end_byte)===r.full&&eq(H.pin(r.full),r.full_pin)&&eq(r.source,H.pin(controller)));
 ck("34 called blocks",api.called.length===34);
 const test=n=>cases.find(r=>r.name.startsWith("test_"+String(n).padStart(2,"0")+"_")).full;
 const t10=test(10),t12=test(12),t21=test(21),t32=test(32),t35=test(35),t38=test(38);
 for(const x of ['len(C.validate_scope(manifest)), 45','len(manifest["subjects"]), 2','len(manifest["foundation_bundle"]["selected"]), 37','len(manifest["original_objects"]), 8','sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 4','manifest["required_synthetic_cases"], 38','if row["module"] == "P196.W20ScalarT240.ActualPrefixForward"','len(manifest["current_recent_selection"]["current_modules"]), 5','len(manifest["current_recent_selection"]["metadata_only_modules"]), 2'])
  ck("scope "+x,t10.includes(x));
 ck("no first-row assumption",!t10.includes('manifest["original_objects"][0]["module"]'));
 for(const x of ['(37, 321, True)','(36, 321, False)','(38, 321, False)','"EXACT_37_ORIGINALS_RESTORED"'])ck("foundation "+x,t12.includes(x));
 for(const n of ["window_members","caps_window57_mem","caps_endpoint69","caps_empty69_excluded"])ck("print "+n,t21.includes("W20ScalarT240.Terminal22Selected16Remaining97Late."+n));
 for(const x of ['len(restored), 45','len(selected), 2','len(receipt["links"]), 47'])ck("shared root "+x,t32.includes(x));
 for(const n of ["BEGIN","PART","END"])ck("retained marker "+n,t35.includes("P196_REMAINING97_CORE_TWO_RETAINED_"+n+"_BASE64="));

 for(const x of ["frozen_manifest = C.strict_json",'C.verify_bytes(api_raw, C.CORE97_ADDITIONAL_ORIGINALS_API','C.verify_bytes(data, C.CORE97_ADDITIONAL_METADATA_BINDINGS[name]','"complete_historical_subjects": 15','"failed_originals": 2','"blocked_originals": 7','C.authenticate_core97_originals if wrapper else C.authenticate_core97_additions','state = replace_exact(state, C.CORE97_ADDITIONAL_METADATA_BINDINGS[name], pin)','self.assertEqual(values, before)','self.assertEqual(list(output.rglob("*.olean")), [])','self.assertEqual(list(output.rglob("*.gz")), [])','self.assertFalse(receipt_path.exists())','for index, change in enumerate(valid["rejects"])','for index, name in enumerate((api_name, *names))','self.assertEqual(len(valid["rejects"]), len(set(valid["rejects"])))','self.assertEqual(current["selected_originals"], 5)','self.assertIs(current["historical_only_payloads_restored"], False)','"REQUIRED_BEFORE_INSTALL"','"wrapper-inherited-order"','"wrapper-inherited-source"','"wrapper-inherited-raw"','"wrapper-historical-selection"','"wrapper-history-restoration"','"wrapper-current-order"'])
  ck("actual fixture "+x,t38.includes(x));
 for(const n of ["git_blob","api_json","run_process","download_toolchain","decode_object","bounded_gzip","copy_original","restore_foundation"])
  ck("denied helper "+n,t38.includes('mock.patch.object(C, "'+n+'", side_effect=denied)'));
 for(const n of ["urlopen","Popen","run","decompress","open","ZipFile"])
  ck("denied library "+n,new RegExp('mock.patch.object\\(C\\.[^\\n]+, "'+n+'", side_effect=denied\\)').test(t38));
 ck("fixed count and skips enforced",fixture.includes("suite.countTestCases() != EXPECTED_TESTS")&&fixture.includes("result.testsRun == EXPECTED_TESTS and not result.skipped"));
 ck("real test outcome",fixture.includes('"status": "PASS" if result.wasSuccessful() else "FAIL"')&&fixture.includes('"tests_run": result.testsRun'));
 return{schema:"p196-core97-fixed38-independent-source-comparison-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_FIXTURE_NOT_INVOKED":"FAILED_REVIEW",inputs:{fixture:H.pin(fixture),baseline:H.pin(baseline),api_source:api.source,controller:H.pin(controller)},counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failures:checks.filter(c=>!c.pass).length,retained_tests:37,unchanged_tests:32,adapted_tests:5,new_tests:1},checks,failures:checks.filter(c=>!c.pass),action_counts:{fixture:0,python:0,controller:0,native:0,payload:0,original_endpoint:0}};
}
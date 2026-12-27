function reviewFixed39(p,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(label,pass)=>checks.push({label,pass:!!pass});
 const i=p.inverse,a=p.api;ck("baseline exact",eq(H.pin(p.baseline),i.baseline));ck("fixture exact",eq(H.pin(p.fixture),i.current));
 ck("controller exact",eq(H.pin(p.controller),i.controller));ck("exact eight replacements",i.operations.length===8);
 let f=p.baseline;for(const [j,o]of i.operations.entries()){ck("unique edit "+j,f.split(o.before).length-1===1&&o.count===1);f=f.replace(o.before,o.after);}ck("whole forward equality",f===p.fixture);
 let r=p.fixture;for(const [j,o]of [...i.operations].reverse().entries()){ck("unique inverse "+j,r.split(o.after).length-1===1);r=r.replace(o.after,o.before);}ck("whole inverse equality",r===p.baseline);
 ck("47 complete fixture definitions",a.fixture_definitions.length===47&&[...p.fixture.matchAll(/^(?:    )?def ([A-Za-z0-9_]+)\(/gm)].length===47);
 for(const d of a.fixture_definitions)ck("fixture body "+d.name,p.fixture.includes(d.text)&&eq(H.pin(d.text),d.pin)&&d.text.startsWith(d.signature));
 ck("30 retained called controller bodies",a.called_controller_definitions.length===30);
 for(const d of a.called_controller_definitions)ck("called controller "+d.name,p.controller.includes(d.text)&&eq(H.pin(d.text),d.pin)&&d.text.startsWith(d.signature));
 const caseIds=a.case_map.map(x=>x.id);ck("all39 case IDs exact",eq(caseIds,Array.from({length:39},(_,i)=>String(i+1).padStart(2,"0"))));
 const lookup=Object.fromEntries(a.fixture_definitions.map(x=>[x.name,x]));
 for(const c of a.case_map){ck("case body pin "+c.id,lookup[c.name]&&eq(c.pin,lookup[c.name].pin));if(c.body_unchanged)ck("old case unchanged "+c.id,p.baseline.includes(lookup[c.name].text)&&eq(c.pin,c.baseline));}
 ck("32 old case bodies unchanged",a.case_map.filter(x=>x.body_unchanged).length===32);
 ck("exact six old case changes",eq(a.case_map.filter(x=>!x.body_unchanged&&x.baseline).map(x=>Number(x.id)),[9,10,21,32,35,38]));
 for(const d of a.unchanged_helpers_and_main)ck("unchanged helper "+d.name,p.baseline.includes(lookup[d.name].text)&&eq(d.pin,d.baseline)&&eq(d.pin,lookup[d.name].pin));
 ck("fixed39 runtime assertion",p.fixture.includes("EXPECTED_TESTS = 39"));
 const c9=lookup.test_09_subject_dependency_order.text,c39=lookup.test_39_finite97_three_current_originals_and_full_projection.text;
 ck("case09 retains actual dependency gate",c9.includes("ast.parse(Path(C.__file__).read_text())")&&c9.includes("selected.body = selected.body[:4]")&&c9.includes('exec(exact_gate, environment)'));
 ck("case09 compiler excluded",c9.includes('mock.patch.object(\n                    C, "run_process", side_effect=AssertionError("no fixture compiler"))')&&c9.includes("process.assert_not_called()"));
 const subjects=p.restoration.subjects.map(x=>x.module),set=new Set(subjects),src=subjects.find(x=>x.endsWith("LateSource")),sup=subjects.find(x=>x.endsWith("LateFiniteSupport"));
 for(const [failed,attempts,passes]of [[[],36,36],[[src],5,4],[[sup],30,29],[[src,sup],5,3]]){
  const passed=new Set(),tried=[];for(const m of subjects){if(p.restoration.imports[m].filter(x=>set.has(x)).every(x=>passed.has(x))){tried.push(m);if(!failed.includes(m))passed.add(m);}}
  ck("dependency scenario "+failed.join("+"),tried.length===attempts&&passed.size===passes);
 }
 ck("case39 verifies13 actual metadata files",c39.includes('C.verify_bytes(api_raw, C.FINITE97_CURRENT_ORIGINALS_API')&&c39.includes('C.verify_bytes(data, expected, "fixture finite97 staged "')&&c39.includes('self.assertEqual(len(frozen_raw), 13)'));
 ck("case39 retains positive exact and coherent variants",c39.includes("enumerate((False, True))")&&c39.includes("replace_exact(state, mapping[name], pin)"));
 ck("case39 invokes exact current wrapper",c39.includes('receipt = C.authenticate_finite97_originals(values["manifest"], gate, output)'));
 ck("case39 strict inherited projection",c39.includes('expected["original_objects"] = list(values["constants"]["EXPECTED_ORIGINAL_ROWS"])')&&c39.includes("self.assertEqual(manifest, expected)")&&c39.includes("inherited_auth.assert_called_once()"));
 const ops=["fetch_blob","fetch_api","urlopen","process","popen","subprocess_run","toolchain","decode","bounded_gzip","decompress","tar_open","zip_open","install","restore"];
 ck("case39 external/payload operations denied",ops.every(x=>c39.includes("as "+x))&&c39.includes("operation.assert_not_called()"));
 ck("case39 records raw gate and no installation",c39.includes('self.assertEqual(list(output.rglob("*.olean")), [])')&&c39.includes('self.assertEqual(list(output.rglob("*.gz")), [])')&&c39.includes('self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")'));
 ck("case39 negative coverage",["coherent-disallowed-axiom","coherent-current-raw-verified","coherent-process-excess-cost","publication-force","publication-raw-gate","current-duplicate","current-missing","subject-overlap","guard-data-audit","duplicate-json","inherited-history-installed"].every(x=>c39.includes('"'+x+'"')));
 ck("case39 missing and corrupted exact files",c39.includes('values["raw"][name] += b" "')&&c39.includes('invoke(prepared(), "missing-" + str(index), FileNotFoundError, name)'));
 ck("case39 no evidence mutation",c39.includes("before = copy.deepcopy(values)")&&c39.includes("self.assertEqual(values, before)"));
 ck("case38 retains full prior helper history",lookup.test_38_core97_additions_and_current_original_projection.text.includes('frozen_manifest["original_objects"] = copy.deepcopy(C.EXPECTED_ORIGINAL_ROWS)'));
 return {schema:"p196-root-finite36-fixed39-source-review-v1",status:checks.every(x=>x.pass)?"EXACT_FIXED39_SOURCE_REVIEW_PASS_HOSTED_GATES_PENDING":"REVIEW_FAILURE",checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,execution:{python_ast:0,fixture:0,controller:0,lean:0,raw_decode:0,original_endpoint:0}};
}

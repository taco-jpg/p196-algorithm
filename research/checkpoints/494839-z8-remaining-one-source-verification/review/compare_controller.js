(function(I,H){
const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=x=>x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])),equal=(a,b)=>same(canon(a),canon(b)),ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);},occ=(s,x)=>s.split(x).length-1;
const rewrite=(text,edits,inverse,label)=>{let s=text;for(const[e,o]of (inverse?edits.slice().reverse():edits).entries()){const a=inverse?o.after:o.before,b=inverse?o.before:o.after;ck(label+" region "+e+" occurrences",occ(s,a)===o.count);s=s.split(a).join(b);}return s;};
const c=I.controller,w=I.workflow,f=I.fixture,oldc=I.old_controller,oldw=I.old_workflow,oldf=I.old_fixture,d=I.controller_delta,fd=I.fixture_delta;
ck("controller25 whole forward",rewrite(oldc,d.controller_edits,false,"controller forward")===c);
ck("controller25 whole inverse",rewrite(c,d.controller_edits,true,"controller inverse")===oldc);
ck("workflow10 whole forward",rewrite(oldw,d.workflow_edits,false,"workflow forward")===w);
ck("workflow10 whole inverse",rewrite(w,d.workflow_edits,true,"workflow inverse")===oldw);
const feds=fd.specifications.map(x=>({before:x.old,after:x.new,count:x.count}));
const pendingFixture=rewrite(oldf,feds,false,"fixture14 forward");
ck("fixture14 predecessor exact",pendingFixture===I.previous_fixture);
ck("fixture14 whole inverse",rewrite(I.previous_fixture,feds,true,"fixture14 inverse")===oldf);
ck("fixture final schema-only successor",I.previous_fixture.replace('self.assertEqual(receipt["schema"], "p196-z8-two-selected-official-originals-v1")','self.assertEqual(receipt["schema"], "p196-z8-remaining-one-two-selected-official-originals-v1")')===f);
ck("fixture schema-only inverse",f.replace('self.assertEqual(receipt["schema"], "p196-z8-remaining-one-two-selected-official-originals-v1")','self.assertEqual(receipt["schema"], "p196-z8-two-selected-official-originals-v1")')===I.previous_fixture);
const blocks=s=>{const a=[...s.matchAll(/^(?:def |class )([A-Za-z0-9_]+)[^\n]*/gm)];return a.map((m,i)=>({name:m[1],signature:m[0],text:s.slice(m.index,a[i+1]?.index??s.length)}));};
const ob=blocks(oldc),nb=blocks(c),records=[];ck("33 old and34 current controller blocks",ob.length===33&&nb.length===34);
const changes=["validate_scope","select_official_originals","emit_retained_text","main"];
for(const b of ob){const n=nb.find(x=>x.name===b.name);ck("old signature "+b.name,n&&n.signature===b.signature);ck("old block identity "+b.name,(n.text===b.text)===!changes.includes(b.name));records.push({name:b.name,signature:b.signature,unchanged:n.text===b.text,original:H.pin(b.text),current:H.pin(n.text),original_text:b.text,current_text:n.text});}
ck("sole added controller function",same(nb.filter(b=>!ob.some(o=>o.name===b.name)).map(b=>b.name),["authenticate_z8_original"]));
const current=Object.fromEntries(nb.map(b=>[b.name,b.text]));
for(const name of ["authenticate_reused_official","authenticate_current_official","decode_object","bounded_gzip","prepare_shared_import_root","validate_activation","run_process","copy_original","restore_foundation","read_foundation_tar","audit_axioms","original_envelope"])ck("critical complete old body "+name,current[name]===ob.find(x=>x.name===name).text);
const methods=s=>{const a=[...s.matchAll(/^    def ([A-Za-z0-9_]+)\([^\n]*/gm)];return a.map((m,i)=>({name:m[1],signature:m[0],text:s.slice(m.index,a[i+1]?.index??s.indexOf("\ndef main():",m.index))}));};
const om=methods(oldf),nm=methods(f),fm=[];ck("fixture42→43 methods",om.length===42&&nm.length===43);ck("fixture35→36 cases",om.filter(m=>m.name.startsWith("test_")).length===35&&nm.filter(m=>m.name.startsWith("test_")).length===36);
const changedTests=["test_10_frozen_metadata_scope","test_32_only_two_new_outputs_in_shared_173_module_root","test_34_only_selected_official_originals_preserve_complete_metadata","test_35_retained_text_roundtrip_caps_and_rejections"];
for(const m of om){const name=m.name==="test_32_only_two_new_outputs_in_shared_173_module_root"?"test_32_only_one_new_output_in_shared_173_module_root":m.name;const n=nm.find(x=>x.name===name);ck("old fixture method retained "+m.name,!!n);ck("complete fixture body "+m.name,(m.text===n.text)===!changedTests.includes(m.name));fm.push({name:m.name,current_name:name,unchanged:m.text===n.text,original:H.pin(m.text),current:H.pin(n.text),original_text:m.text,current_text:n.text});}
ck("fixture7 helpers exact",om.filter(m=>!m.name.startsWith("test_")).length===7&&fm.filter(m=>!m.name.startsWith("test_")).every(m=>m.unchanged));
ck("fixture main and entrypoint exact",oldf.slice(oldf.indexOf("\ndef main():"))===f.slice(f.indexOf("\ndef main():")));
ck("fixed36 discovery assertion",f.includes("EXPECTED_TESTS = 36")&&f.includes('if suite.countTestCases() != EXPECTED_TESTS:'));
const test34=nm.find(m=>m.name.startsWith("test_34")).text,retSchema=current.select_official_originals.match(/return \{"schema": "([^"]+)"/)[1],assertSchema=test34.match(/self.assertEqual\(receipt\["schema"\], "([^"]+)"/)[1];
ck("actual selector schema matches case34",retSchema===assertSchema&&retSchema==="p196-z8-remaining-one-two-selected-official-originals-v1");

const js=Object.fromEntries([...c.matchAll(/^([A-Z][A-Z0-9_]+) = json\.loads\(r'''([\s\S]*?)'''\)/gm)].map(m=>[m[1],JSON.parse(m[2])]));
const m=I.restoration,r=I.original_result,a=I.authentication,t=I.retention,pub=I.publication,finite=m.original_objects.at(-1),prior=m.prior_z8_verification;
const expected={Z8_ORIGINAL_RESULT:prior.result,Z8_ORIGINAL_AUTHENTICATION:prior.authentication,Z8_ORIGINAL_RETENTION:prior.custody.manifest,Z8_CUSTODY_PUBLICATION:prior.custody.reference_publication,Z8_ORIGINAL_IDENTITY:prior.original,Z8_FINITE_SOURCE:finite.source,Z8_FINITE_OBJECT:finite.object,Z8_FINITE_GZIP:finite.transport.pin,Z8_FINITE_AXIOM_COMMANDS:finite.printed_axioms.map(x=>x.declaration),Z8_FINITE_TRANSPORT:finite.transport,Z8_FAILED_SOURCE:prior.failed_original.source,Z8_PRIOR_VERIFICATION:prior};
ck("12 full JSON constants",Object.keys(js).length===12);
for(const[k,v]of Object.entries(expected))ck("complete actual JSON constant "+k,equal(js[k],v));
const primitive={Z8_FINITE_MODULE:finite.module,Z8_FINITE_ORIGINAL_COST:finite.original_execution.elapsed_seconds,Z8_FAILED_ORIGINAL_COST:prior.failed_original.execution.elapsed_seconds,Z8_CUSTODY_COMMIT:prior.custody.commit,Z8_CUSTODY_PREFIX:prior.custody.owned_prefix};
for(const[k,v]of Object.entries(primitive)){const literal=c.match(new RegExp("^"+k+" = ([^\\n]+)$","m"));ck("actual primitive constant "+k,!!literal&&equal(JSON.parse(literal[1]),v));}
ck("source tuple only corrected actual",c.includes('SUBJECTS = (\n    ("P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut", "e821c20da6c394f4289320fbd4f18f055dbcc7be"),\n)'));
ck("correct previous failed source identity",c.includes('"P196.W20ScalarT240.Terminal20TwelveTwelfthEightCut":\n        "bf0a2d12b215332d467b9e9d0534b73f0a2a119c"'));
ck("baseline peer identities",equal(I.baseline_peer.current.controller,H.pin(oldc))&&equal(I.baseline_peer.current.tests,H.pin(oldf))&&equal(I.baseline_peer.current.workflow_template,H.pin(oldw)));
ck("actual original result schema",r.schema==="p196-z8-source-verification-result-v1"&&r.status==="SUBJECT_FAILURES_PRESERVED");
ck("exact original first-attempt identity",r.activation.commit===js.Z8_ORIGINAL_IDENTITY.head_sha&&String(r.activation.run_id)===String(js.Z8_ORIGINAL_IDENTITY.run_id)&&r.activation.run_attempt===1&&r.activation.ready_only_inverse===true&&r.activation.workflow_hash_only_inverse===true);
ck("exact original success/failure metadata",equal(a.successful_original,r.subjects[0])&&equal(a.failed_original,r.subjects[1])&&equal(prior.successful_original,r.subjects[0])&&equal(prior.failed_original,r.subjects[1]));
ck("actual authentication schema/status",a.schema==="p196-z8-original-output-authentication-v1"&&a.status==="PASS_ORIGINAL_COMPRESSED_OBJECT_AND_FAILURE_TEXT_CUSTODY");
ck("actual original custody schema/count",t.schema==="p196-z8-original-output-permanent-custody-v1"&&t.files.length===29&&t.manifest_member_count===29&&t.actual_owned_files_including_this_manifest===30);
ck("actual published immutable commit",pub.schema==="p196-z8-original-custody-reference-publication-v1"&&pub.status==="PUBLISHED_EXACT_FULL_READBACK"&&pub.commit===prior.custody.commit);
ck("success original exact axioms and cost",equal(finite.original_execution,r.subjects[0].execution)&&equal(finite.printed_axioms,r.subjects[0].axioms)&&finite.printed_axioms.length===18);
ck("success qualifier preserved",finite.new_compile_requested===false&&finite.proof_replay_requested===false&&finite.original_execution.returncode===0);
ck("failed cost/rc/source preserved",prior.failed_original.execution.elapsed_seconds===1.2567103300000042&&prior.failed_original.execution.returncode===1&&prior.failed_original.source.git_blob==="bf0a2d12b215332d467b9e9d0534b73f0a2a119c");
const auth=current.authenticate_z8_original,main=current.main,decode=current.decode_object,gzip=current.bounded_gzip,emit=current.emit_retained_text;
ck("authenticator no network/payload/decoder calls",!/\b(?:git_blob|api_json|decode_object|bounded_gzip|copy_original|run_process)\(/.test(auth));
ck("authenticator explicit pending-decode receipt",auth.includes('"status": "METADATA_AUTHENTICATED_BOUNDED_RAW_DECODE_REQUIRED"')&&auth.includes('"bounded_raw_decode_verified": False'));
ck("authenticator preserves complete pinned prior history",auth.includes('manifest["prior_z8_verification"] == Z8_PRIOR_VERIFICATION'));
ck("authenticator compares complete success execution/axioms",auth.includes('finite[0]["original_execution"] == success["execution"]')&&auth.includes('finite[0]["printed_axioms"] == success["axioms"]'));
ck("authenticator forbids finite invocation",auth.includes('Z8_FINITE_MODULE not in dict(SUBJECTS)'));
ck("gzip verifier exact bound before return",gzip.includes('stream.read(expected["bytes"] + 1)')&&gzip.includes('require(len(raw) == expected["bytes"]')&&gzip.includes('require(stream.read(1) == b""')&&gzip.includes('verify_bytes(raw, expected, "decompressed original")'));
ck("compressed bytes verified before decoding",decode.indexOf('verify_bytes(data, transport["pin"]')<decode.indexOf('raw = bounded_gzip(data, expected)'));
ck("decoded bytes verified before decoder return",decode.lastIndexOf('verify_bytes(raw, expected, "original object")')<decode.lastIndexOf('return raw'));
const ordered=[
'result["reused_z8_original"] = authenticate_z8_original(',
'original = decode_object(row["transport"], data, row["module"], row["object"], row["source"])',
'require(pin_bytes(original) == Z8_FINITE_OBJECT and',
'copy_original(original, old_library / module_file(row["module"], ".olean"), row["object"])',
'status="EXACT_ORIGINAL_FINITE_OBJECT_RESTORED_WITHOUT_RECOMPILE"',
'require(result["reused_z8_original"]["bounded_raw_decode_verified"] is True',
'result["shared_import_root"] = prepare_shared_import_root(',
'env["LEAN_PATH"] = str(import_library)',
'process = run_process([str(lean), "-j1", "-o", str(object_path), relative.as_posix()]'
];
let last=-1;for(const token of ordered){const at=main.indexOf(token);ck("required order "+token,at>last&&at>=0);last=at;}
ck("same shared import root only",occ(main,'env["LEAN_PATH"] =')===1&&main.includes('env["LEAN_PATH"] = str(import_library)'));
ck("subject limits unchanged",main.includes("1200, 6442450944, 67108864, 33554432)"));
ck("old imports not compiled",occ(main,"process = run_process([str(lean)")==1&&main.includes('for index, subject in enumerate(manifest["subjects"]):'));
ck("process result saved immediately",main.indexOf('atomic_json(directory / "PROCESS.json", process)')<main.indexOf('"post-invocation source"'));
ck("raw successful object retained before audit",main.indexOf('shutil.copyfile(object_path, retained_object)')<main.indexOf('audit = audit_axioms(')&&main.indexOf('retained_object.chmod(0o444)')<main.indexOf('audit = audit_axioms('));
ck("failed partial output retained distinctly",main.includes('"PARTIAL_UNACCEPTED.olean.bin"')&&main.includes('row["status"] = "OFFICIAL_COMPILE_FAILED"'));
ck("success requires one audited subject",main.includes('if len(passed) == 1 else "SUBJECT_FAILURES_PRESERVED"')&&main.includes('exit_code = 0 if len(passed) == 1 else 1'));
ck("original finite reuse counted separately",main.includes('result["restored_z8_success_count"] = 1')&&main.includes('result["restored_prior_official_success_count"] = 2')&&main.includes('result["restored_original_count"] = 172'));
ck("all error paths retain final result",main.includes('except BaseException as error:')&&main.includes('finally:')&&main.includes('atomic_json(output / "RESULT.json", result)'));

ck("workflow dedicated branch and read-only permissions",w.includes("      - ci/494839-z8-remaining-one-source-verification")&&w.includes("permissions:\n  contents: read")&&!w.includes("contents: write"));
ck("workflow four steps/one checkout",occ(w,"      - name: ")===4&&occ(w,"uses: actions/checkout@")===1&&w.includes("ref: \${{ github.sha }}")&&w.includes("fetch-depth: 3")&&w.includes("persist-credentials: false"));
ck("workflow gate before payload/subject step",w.indexOf("Verify frozen files and run 36 synthetic")<w.indexOf("Restore exact original imports and verify only"));
ck("workflow36 case/attempt/ready gate",w.includes('if cfg["required_synthetic_tests"] != 36:')&&w.includes('cfg["ready"] is not True')&&w.includes('os.environ["GITHUB_RUN_ATTEMPT"] != "1"'));
ck("workflow120s2GiB fixture budget",w.includes("120s python3")&&w.includes("(2147483648, 2147483648)"));
ck("workflow185/200min budgets",w.includes("timeout-minutes: 200")&&w.includes("185m python3"));
ck("workflow fixture failure prevents controller",w.includes('exit "$fixture_rc"'));
ck("workflow always retains all four directories",w.includes("if: always()")&&w.includes("p196-z8-remaining-one-source-fixtures/")&&w.includes("p196-z8-remaining-one-source-control/")&&w.includes("p196-z8-remaining-one-source-evidence/")&&w.includes("p196-z8-remaining-one-source-work/new-lib/"));
ck("workflow immutable artifact retention",w.includes("retention-days: 90")&&w.includes("compression-level: 0")&&w.includes("overwrite: false"));
for(const[file,field]of [["Z8_PRIOR_RESULT.json","z8_prior_result"],["Z8_PRIOR_AUTHENTICATION.json","z8_prior_authentication"],["Z8_PRIOR_RETENTION.json","z8_prior_retention"],["Z8_PRIOR_PUBLICATION.json","z8_prior_publication"]])ck("workflow staged exact metadata "+file,w.includes('("'+file+'", "'+field+'")'));
ck("workflow final digest deliberately pending",w.includes("P196_INPUTS_SHA256: PENDING_Z8_REMAINING_ONE_INPUTS_SHA256"));
const v=nm.find(m=>m.name==="test_36_retained_z8_finite_metadata_requires_bounded_decode").text;
ck("fixture36 no-payload positive call",["git_blob","api_json","decode_object","bounded_gzip","copy_original"].every(x=>v.includes('mock.patch.object(C, "'+x+'"'))&&v.includes('receipt = C.authenticate_z8_original(*inputs)'));
ck("fixture36 full return/pending status",v.includes('self.assertEqual(receipt, {')&&v.includes('"status": "METADATA_AUTHENTICATED_BOUNDED_RAW_DECODE_REQUIRED"')&&v.includes('self.assertIs(receipt["bounded_raw_decode_verified"], False)'));
ck("fixture36 compares both original costs",v.includes('C.Z8_FINITE_ORIGINAL_COST')&&v.includes('C.Z8_FAILED_ORIGINAL_COST'));
ck("fixture36 validates staged metadata before parse",v.includes('C.verify_bytes(raw, pin, "fixture original z8 metadata " + filename)')&&v.includes('documents.append(C.strict_json(raw))'));

const mutationText=v.match(/        changes = \(([\s\S]*?)        \)/)[1],mutations=[...mutationText.matchAll(/"([^"]+)"/g)].map(m=>m[1]);
ck("51 distinct mutation labels",mutations.length===51&&new Set(mutations).size===51);
for(const label of mutations)ck("explicit rejection branch "+label,v.includes('change == "'+label+'"'));
ck("fixture36 negative errors required",v.includes('with self.subTest(change=change), self.assertRaises(RuntimeError):'));
ck("fixture36 explicit finite-subject overlap refusal",v.includes('C.SUBJECTS + ((C.Z8_FINITE_MODULE, "0"*40),)'));
ck("fixture32 retained finite not a subject",nm.find(m=>m.name.startsWith("test_32")).text.includes('self.assertNotIn(C.Z8_FINITE_MODULE, selected)'));
const test35=nm.find(m=>m.name.startsWith("test_35")).text;
for(const label of ["BEGIN","PART","END"])ck("retained text "+label+" marker agreement",emit.includes("P196_Z8_REMAINING_ONE_RETAINED_"+label+"_BASE64=")&&test35.includes("P196_Z8_REMAINING_ONE_RETAINED_"+label+"_BASE64="));
ck("retained text schema agrees fixture35",emit.includes('"p196-z8-remaining-one-retained-text-parts-v1"')&&test35.includes('"p196-z8-remaining-one-retained-text-parts-v1"'));
ck("log fallback does not discard complete artifacts",emit.includes('"COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY"')&&emit.includes('"log_emitted": False')&&test35.includes('side_effect=AssertionError("over-limit read")'));
return {checks,counts:{checks:checks.length,controller_regions:25,workflow_regions:10,fixture_regions:14,fixture_schema_correction:1,old_controller_blocks:33,unchanged_old_controller_blocks:29,new_controller_functions:1,fixture_methods:43,fixture_cases:36,unchanged_old_case_bodies:31,unchanged_helpers:7,new_case36_mutations:51},controller_blocks:records,new_authenticator:current.authenticate_z8_original,fixture_methods:fm,new_fixture:v,actual_constant_bindings:expected,mutation_labels:mutations};
})

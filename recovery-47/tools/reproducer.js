return function(H, sourceRaw, rawByRole) {
"use strict";
const checks=[];
function need(id,condition,detail){checks.push({id,pass:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw Error(id);}
function stable(value){if(Array.isArray(value))return "["+value.map(stable).join(",")+"]";if(value&&typeof value==="object")return "{"+Object.keys(value).sort().map(key=>JSON.stringify(key)+":"+stable(value[key])).join(",")+"}";if(typeof value==="number"&&!Number.isFinite(value))throw Error("nonfinite JSON");return JSON.stringify(value);}
const equal=(left,right)=>stable(left)===stable(right);
const S=JSON.parse(sourceRaw),R={},identities={};
need("source-schema",S.schema==="p196.fixed51.additive-source.v1");
need("source-record-array",Array.isArray(S.records)&&S.records.length===42);
for(const rec of S.records){
 need("unique-role/"+rec.role,typeof rec.role==="string"&&!(rec.role in R));
 const raw=rec.complete_utf8===undefined?rawByRole[rec.role]:rec.complete_utf8;
 need("complete-role/"+rec.role,typeof raw==="string");
 need("whole-role/"+rec.role,equal(H.pin(raw),rec.identity));
 if(rawByRole[rec.role]!==undefined)need("provided-role/"+rec.role,rawByRole[rec.role]===raw);
 R[rec.role]=raw;identities[rec.role]=rec.identity;
}
need("no-extra-role",Object.keys(rawByRole).every(role=>role in R));
const expected=[
"before-helper.py","after-helper.py","before-dispatcher.py","after-dispatcher.py",
"old22-bindings.json","old66-tests.py","earlier-helper.py","earlier-bindings.json","earlier56-tests.py",
"r627.py","checkpoint-discovery.py","new-bindings.json","new40-tests.py","destinations.json",
"original-guard17-cache.json","original-guard18-cache.json","original-guard19-manifest.json",
"original-guard19-selection.json","original-status-classification.json","bindings-builder.js",
"bindings-result.json","new-fixtures.json","origin20.json","origin24.json","origin-builder.js",
"origin-result.json","correspondence.json","test-map.json","old-fixture-delivery.json",
"old-fixture-assembler.py","old-case-verifier.py","original-failed-log.txt","original-full-stderr.txt",
"failure-observation.json","executor-observation.json","interface.json","accounting.py","reproducer.js","preseal-failed-SOURCE.json","preseal-failure.json","preseal-correction.json","fixed51-physical-adoption.json"
];
need("exact-role-domain",equal(Object.keys(R).sort(),expected.sort()));
const I=JSON.parse(R["interface.json"]),P=JSON.parse(R["correspondence.json"]);
need("interface-schema",I.schema==="p196.fixed51.additive-inspection-interface.v1");
need("source-only-status",I.status==="SOURCE_ONLY_PENDING_ROOT_REVIEW_AND_ACTUAL_PYTHON");
need("all-authority-slots-null",Object.entries(I.execution).filter(([k])=>!["original_endpoint_requests","ref_mutations"].includes(k)).every(([,v])=>v===null));
need("no-endpoint-or-ref-actions",I.execution.original_endpoint_requests===0&&I.execution.ref_mutations===0);
need("proposed-2M2A",I.delta.modified.length===2&&I.delta.added.length===2&&I.delta.deleted.length===0);
const pathRoles={"tools/audit_fixed_interval_manifests.py":"after-helper.py","tools/audit_checkpoints.py":"after-dispatcher.py","tools/fixed51_manifest_bindings.json":"new-bindings.json","tools/tests/test_audit_fixed51_manifests.py":"new40-tests.py"};
for(const row of I.delta.modified)need("modified-interface/"+row.path,equal(row.after,identities[pathRoles[row.path]])&&equal(row.before,identities[row.path.endsWith("audit_checkpoints.py")?"before-dispatcher.py":"before-helper.py"]));
for(const row of I.delta.added)need("added-interface/"+row.path,equal(row.identity,identities[pathRoles[row.path]]));
need("two-whole-pairs",P.pairs.length===2&&P.pairs.reduce((n,p)=>n+p.spans.length,0)===3);
for(const pair of P.pairs){
 const beforeRole=pair.role.endsWith("audit_checkpoints.py")?"before-dispatcher.py":"before-helper.py";
 const afterRole=pathRoles[pair.role],before=R[beforeRole],after=R[afterRole];
 need("pair-pins/"+pair.role,equal(pair.before,identities[beforeRole])&&equal(pair.after,identities[afterRole]));
 for(const [i,s]of pair.spans.entries()){
  need("span-preimage/"+pair.role+"/"+i,before.slice(s.before_utf16_start,s.before_utf16_start+s.before.length)===s.before&&after.slice(s.after_utf16_start,s.after_utf16_start+s.after.length)===s.after);
  need("span-byte-offset/"+pair.role+"/"+i,H.utf8(before.slice(0,s.before_utf16_start)).length===s.before_byte_start&&H.utf8(after.slice(0,s.after_utf16_start)).length===s.after_byte_start);
 }
 let f=before,r=after;
 for(const s of [...pair.spans].sort((a,b)=>b.before_utf16_start-a.before_utf16_start))f=f.slice(0,s.before_utf16_start)+s.after+f.slice(s.before_utf16_start+s.before.length);
 for(const s of [...pair.spans].sort((a,b)=>b.after_utf16_start-a.after_utf16_start))r=r.slice(0,s.after_utf16_start)+s.before+r.slice(s.after_utf16_start+s.after.length);
 need("whole-forward/"+pair.role,f===after);need("whole-inverse/"+pair.role,r===before);
}
const helperPair=P.pairs.find(p=>p.role==="tools/audit_fixed_interval_manifests.py");
const delegate="    extra = inspect_fixed51(name, value, rows, root=root, validator_role=validator_role)\n    if extra is not None:\n        return extra\n";
need("only-delegation-plus-append",helperPair.spans.every(s=>s.before==="")&&helperPair.spans[0].after===delegate&&helperPair.spans[1].before_utf16_start===R["before-helper.py"].length);
const extension=helperPair.spans[1].after;
const defs=raw=>[...raw.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].map(m=>m[1]);
need("fifteen-prior-functions",defs(R["before-helper.py"]).length===15);
need("ten-appended-functions",equal(defs(extension),["fixed51_json","fixed51_equal","fixed51_bindings","fixed51_primary_sources","fixed51_native_rows","fixed51_external_rows","verify_fixed51_cache","verify_fixed51_guard19","verify_fixed51_metadata","inspect_fixed51"]));
need("no-new-process-network-import",!/(?:^|\n)(?:import |from )|\b(?:subprocess|urllib|requests)\b|\bexec\s*\(|\beval\s*\(/.test(extension));
need("typed-json-join",extension.includes('json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)')&&extension.includes('fixed51_equal(json.loads(raw), value)'));
need("whole-value-bind",extension.includes('B.identity(fixed51_json(value)) == binding["canonical_json_identity"]'));
need("old-role-delegation-first",extension.indexOf("if original_role in prior_roles:")<extension.indexOf("table = fixed51_bindings()",extension.indexOf("def inspect_fixed51(")));
const dispatchPair=P.pairs.find(p=>p.role==="tools/audit_checkpoints.py");
need("dispatcher-eight-spaces",dispatchPair.spans.length===1&&dispatchPair.spans[0].before===""&&dispatchPair.spans[0].after==="        "&&identities["after-dispatcher.py"].bytes-identities["before-dispatcher.py"].bytes===8);
need("dispatcher-exact-line",R["before-dispatcher.py"].split("\n")[3017]==="from audit_fixed_original_manifests import inspect as inspect_fixed_original_manifests"&&R["after-dispatcher.py"].split("\n")[3017]==="        from audit_fixed_original_manifests import inspect as inspect_fixed_original_manifests");

const originals={};
for(const role of ["original-guard17-cache.json","original-guard18-cache.json","original-guard19-manifest.json","original-guard19-selection.json"])originals[identities[role].git_blob]=R[role];
const rebuilt=new Function(R["bindings-builder.js"])()(H,R["destinations.json"],originals,R["old22-bindings.json"],R["earlier-bindings.json"],R["original-status-classification.json"]);
need("exact-sidecar-generation",rebuilt.table_raw===R["new-bindings.json"]);
need("exact-fixture-generation",rebuilt.fixtures_raw===R["new-fixtures.json"]);
need("exact-binding-result",JSON.stringify(rebuilt.result,null,2)+"\n"===R["bindings-result.json"]);
need("binding-generation-4875",rebuilt.result.conditions===4875&&rebuilt.result.checks.every(x=>x.pass===true));
const origin=new Function(R["origin-builder.js"])()(H,R["origin20.json"],R["destinations.json"],R["new-bindings.json"]);
need("exact-origin24-generation",origin.raw===R["origin24.json"]);
need("exact-origin-result",JSON.stringify(origin.result,null,2)+"\n"===R["origin-result.json"]);
need("origin-generation-18",origin.result.conditions===18&&origin.result.checks.every(x=>x.pass===true));
const table=JSON.parse(R["new-bindings.json"]),old=JSON.parse(R["old22-bindings.json"]),earlier=JSON.parse(R["earlier-bindings.json"]),D=JSON.parse(R["destinations.json"]),O=JSON.parse(R["origin24.json"]);
need("old22-and31",Object.keys(old).length===22&&Object.values(old).flatMap(x=>x.original_roles).length===31);
need("earlier18-and27",Object.keys(earlier).length===18&&Object.values(earlier).flatMap(x=>x.original_roles).length===27);
need("four-new-bodies-five-roles",Object.keys(table).length===4&&Object.values(table).flatMap(x=>x.original_roles).length===5);
need("sidecar-fixed-pin",extension.includes("FIXED51_DATA_PIN = "+JSON.stringify(identities["new-bindings.json"])));
need("old-tables-literal",equal(I.unchanged.old22_bindings,identities["old22-bindings.json"])&&equal(I.unchanged.earlier18_bindings,identities["earlier-bindings.json"])&&equal(I.unchanged.earlier18_helper,identities["earlier-helper.py"]));
need("four-original-whole-byte-total",Object.values(originals).reduce((n,raw)=>n+H.pin(raw).bytes,0)===676751);
for(const [blob,row]of Object.entries(table)){
 const value=JSON.parse(originals[blob]);
 need("body-schema/"+blob,value.schema===row.schema);
 need("canonical-complete-value/"+blob,equal(H.pin(stable(value)),row.canonical_json_identity));
 need("source-canonical-no-NaN/"+blob,!/\bNaN\b|\bInfinity\b/.test(stable(value)));
 need("complete-nested-domain/"+blob,row.incomplete_identity_fields.length===0&&Number.isSafeInteger(row.complete_nested_identity_fields));
 need("no-new-execution/"+blob,row.historical_qualification.current_source_or_object_execution===false&&row.historical_qualification.separate_current_official_replay_credit===0);
 need("unchanged-body-cap/"+blob,row.identity.bytes<=1270677);
}
need("unchanged-table-cap",identities["new-bindings.json"].bytes<=540582);
const c17=JSON.parse(R["original-guard17-cache.json"]),c18=JSON.parse(R["original-guard18-cache.json"]),g19=JSON.parse(R["original-guard19-manifest.json"]),s19=JSON.parse(R["original-guard19-selection.json"]);
for(const [generation,v,count,indices,freshBytes]of [[17,c17,59,[0,1,3],1136304],[18,c18,83,[1,2,4],865944]]){
 need("recorded-cache-count/"+generation,v.restored_rows.length===count&&v.copied_dependency_count===count&&v.prior_ready_object_count===count&&v.rows.length===0);
 need("recorded-fresh-positions/"+generation,equal(v.verified_new_guard_objects.map(x=>x.fresh.index),indices)&&v.verified_new_guard_objects.length===3);
 need("recorded-fresh-byte-census/"+generation,v.verified_new_guard_objects.reduce((n,x)=>n+x.fresh.object.bytes,0)===freshBytes);
 const native=generation===17?v.restored_rows:v.native_restored_rows;
 const split=native.filter(x=>x.module==="P196.OriginalArithmeticGuard.SaturatedCanonicalReturn");
 need("one-split-source-type/"+generation,split.length===1&&split[0].original_source_run.run_id!==split[0].original_type_run.run_id&&split[0].historical_rejected_qualification&&equal(split[0].qualified_receipt,v.historical_guard15_same_object_qualification));
 for(const row of native)need("copied-native-zero/"+generation+"/"+row.module,row.provider_compiler_invocations===0&&row.source_compiler_invocations===0);
}
need("native-plus-external-whole-inverse",equal(c18.restored_rows,[...c18.native_restored_rows,...c18.root361_restored_rows])&&c18.native_restored_rows.length===62&&c18.root361_restored_rows.length===21);
const externalClaims=c18.root361_restored_rows.filter(x=>x.origin.official_checker_claim);
need("all18-original-checker-claims-retained",externalClaims.length===18);
for(const row of externalClaims){
 const claim=row.origin.official_checker_claim;
 need("qualified-original-external/"+row.module,row.origin.no_compile===true&&row.origin.no_replay===true&&row.origin.full_public_type_audits_granted===0);
 if(typeof claim==="string")need("original-scalar-claim/"+row.module,claim==="ORIGINAL_EXACT_SAME_OBJECT_CHECKER_EXIT0_PRESERVED");
 else need("original-structured-claim/"+row.module,claim.checker_invocations===1&&claim.compile_invocations===1&&claim.imported_audit_invocations===1&&equal(claim.receipt,row.origin.receipt)&&claim.kind===(row.origin.verification_scope==="EXISTING_CANONICAL_SOURCE_VALIDATION"?"ORIGINAL_SAME_OBJECT_OFFICIAL_CHECKER_AND_INDEPENDENT_IMPORTED_API_AUDIT_PASS":"ORIGINAL_SAME_OBJECT_OFFICIAL_CHECKER_AND_INDEPENDENT_IMPORTED_AUDIT_PASS"));
}
need("exact8scalar10structured",externalClaims.filter(x=>typeof x.origin.official_checker_claim==="string").length===8&&externalClaims.filter(x=>typeof x.origin.official_checker_claim==="object").length===10);
const apiRows=externalClaims.filter(x=>x.origin.verification_scope==="EXISTING_CANONICAL_SOURCE_VALIDATION");
need("three-original-API-scopes17labels",apiRows.length===3&&apiRows.reduce((n,x)=>n+x.origin.imported_api_type_checks.length,0)===17&&externalClaims.filter(x=>x.origin.verification_scope==="PUBLIC_THEOREM_AUDITS").length===15);

need("three-original-accepted-pairs",c18.root361_restored_rows.filter(x=>x.origin.kind==="UNCHANGED_ACCEPTED_PAIR").length===3);
need("original-checker-claims-not-current-credit",extension.includes('"recorded_external_checker_claims_verified_here": False')&&extension.includes('"separate_official_object_checker_executed_here": False')&&extension.includes('"current_official_replay_credit": 0'));
const common=v=>Object.fromEntries(Object.entries(v).filter(([k])=>!["schema","status","selection"].includes(k)));
need("guard19-whole-selection-pin",equal(g19.selection,identities["original-guard19-selection.json"]));
need("guard19-common-whole-value",equal(common(g19),common(s19))&&extension.includes("FIXED51_GUARD19_COMMON_PIN = "+JSON.stringify(H.pin(stable(common(g19))))));
need("guard19-disabled-not-replayed",s19.status==="FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY"&&g19.separate_official_object_checker===false&&g19.automatic_retry_allowed===false);
need("guard19-5-uncompiled-sources",g19.build_order.length===5&&g19.build_order.every((x,i)=>x.index===i&&x.new_subject_index===i&&x.status===(i<3?"FRESH_NEW_SOURCE_UNCOMPILED":"FRESH_MEASURED_SOURCE_REPAIR_UNCOMPILED")));
need("guard19-planned74types52axioms",g19.build_order.reduce((n,x)=>n+x.public_type_count,0)===74&&g19.build_order.reduce((n,x)=>n+x.audits.length,0)===52);
need("guard19-original-failed-slots",equal(g19.build_order.slice(3).map(x=>x.historical_original_guard18_index),[0,3])&&g19.build_order.slice(3).every(x=>x.original_failed_evidence));
need("guard19-subset-not-global",g19.global_qualification_policy.registry_replacement===false&&g19.counts.restored_qualified_objects===58&&g19.global_qualification_policy.prior_native_pool+g19.global_qualification_policy.prior_external_pool===86);
need("guard19-literal-limits",equal(g19.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
need("origin-old20-preserved",equal(O.bindings.slice(0,20),JSON.parse(R["origin20.json"]).bindings)&&O.existing_bound===20&&O.requested_bound===24&&O.actual_new_tree_membership===null&&O.current_core24_adoption===null);
const automatic=D.rows.flatMap(x=>x.original_versions.map(v=>v.path)).filter(path=>path.toLowerCase().endsWith(".json")&&path.split("/").at(-1).toLowerCase().includes("manifest"));
need("four-auto-manifest-roles-selection-separate",automatic.length===4&&I.discovery.automatic_manifest_roles===4&&I.discovery.pinned_selection_companion_roles===1);
need("unchanged-current-discovery",R["checkpoint-discovery.py"].includes('return name.lower().endswith(".json") and "manifest" in Path(name).name.lower()'));
need("no-accounting-pin-change-required",!R["accounting.py"].slice(R["accounting.py"].indexOf("CONTROL_PINS ="),R["accounting.py"].indexOf("\n\n\ndef need(")).includes("audit_fixed_interval_manifests")&&equal(I.unchanged.accounting,identities["accounting.py"]));

const methods=raw=>[...raw.matchAll(/^    def (test[A-Za-z0-9_]+)\(self(?:[,)]|$)/gm)].map(m=>m[1]);
const oldMethods=methods(R["old66-tests.py"]),earlyMethods=methods(R["earlier56-tests.py"]),newMethods=methods(R["new40-tests.py"]);
need("old66-methods-literal",oldMethods.length===66&&new Set(oldMethods).size===66&&equal(I.unchanged.old66_tests,identities["old66-tests.py"]));
need("earlier56-methods-literal",earlyMethods.length===56&&new Set(earlyMethods).size===56&&equal(I.unchanged.earlier56_tests,identities["earlier56-tests.py"]));
need("new40-exact-method-order",newMethods.length===40&&newMethods.every((name,i)=>name.startsWith("test"+String(i+1).padStart(2,"0")+"_")));
for(const [id,token]of [
["public-dispatch","A.inspect(path, self.values[blob] if value is None else value"],
["old58-role-delegation","self.assertEqual(count, 58)"],
["typed-false-float-nan",'for value in (True, 83.0, float("nan")):'],
["key-order-positive",'dict(reversed(list(copy.deepcopy(original).items())))'],
["recorded-checker-claim","def test26_original_external_checker_claims_are_preserved_not_recredited"],
["whole-inverse","self.assertEqual(A.B.identity(original), DISPATCHER_BEFORE)"],
["actual-full-parse",'ast.parse(raw.decode("utf-8"), filename="tools/audit_checkpoints.py")'],
["actual-full-compile",'compile(parsed, "tools/audit_checkpoints.py", "exec")'],
["actual-full-import","spec.loader.exec_module(module)"],
["literal-dependency-import","dep_spec.loader.exec_module(dep)"],
["no-import-process",'mock.patch("subprocess.run", side_effect=AssertionError("Import cannot execute a process"))'],
["complete-case-display",'print("FIXED51_ACTUAL_CASES "'],
["actual-no-skip",'result.testsRun == 40 and len(names) == 40 and not result.skipped']
])need("fixture-mechanism/"+id,R["new40-tests.py"].includes(token));
need("whole-dispatcher-fixture-pin",R["new40-tests.py"].includes("DISPATCHER_AFTER = "+JSON.stringify(identities["after-dispatcher.py"]))&&R["new40-tests.py"].includes("R627_PIN = "+JSON.stringify(identities["r627.py"])));
need("retained-body-table-caps",R["after-helper.py"].includes("MAX_BODY = 1270677\nMAX_TABLE = 540582\n")&&I.bounds.manifest_publication_cap===100663296&&I.bounds.origin_default_bound===20);
const M=JSON.parse(R["test-map.json"]),DL=JSON.parse(R["old-fixture-delivery.json"]);
need("27-fixture-files",M.files.length===27&&M.file_count===27&&new Set(M.files.map(x=>x.path)).size===27);
need("whole-fixture-total",M.total_bytes===9065259&&M.total_bytes===M.files.reduce((n,x)=>n+x.identity.bytes,0));
need("exact106-case-domain",M.unchanged_old_case_count===66&&M.new_case_count===40&&M.required_total_cases===106&&M.qualifications.all_python_cases==="UNRUN");
const paths={
"tools/audit_fixed_interval_manifests.py":"after-helper.py",
"tools/fixed51_manifest_bindings.json":"new-bindings.json",
"tools/fixed_interval_manifest_bindings.json":"old22-bindings.json",
"tools/audit_fixed_original_manifests.py":"earlier-helper.py",
"tools/fixed_original_manifest_bindings.json":"earlier-bindings.json",
"tools/tests/test_audit_fixed_interval_manifests.py":"old66-tests.py",
"tools/tests/test_audit_fixed51_manifests.py":"new40-tests.py",
"tools/audit_checkpoints.py":"after-dispatcher.py",
"tools/audit_r627_checkpoint.py":"r627.py",
"fixtures/fixed51-manifests.json":"new-fixtures.json",
"fixtures/interval-delivery.json":"old-fixture-delivery.json",
"fixtures/assemble-interval.py":"old-fixture-assembler.py",
"fixtures/verify66.py":"old-case-verifier.py"
};
for(const [path,role]of Object.entries(paths)){
 const rows=M.files.filter(x=>x.path===path);
 need("fixture-control/"+path,rows.length===1&&rows[0].mode==="100644"&&rows[0].type==="blob"&&equal(rows[0].identity,identities[role]));
}
need("literal14-part-old-fixture-domain",DL.parts.length===14&&DL.whole.bytes===6841393&&DL.whole_hosted===false&&DL.complete_partition_inverse===true);
let offset=0;
for(const [i,part]of DL.parts.entries()){
 need("part-offset/"+i,part.sequence===i+1&&part.byte_offset===offset&&part.identity.bytes>0&&part.identity.bytes<=DL.maximum_part_bytes);
 const rows=M.files.filter(x=>x.path==="fixtures/"+part.role);
 need("part-test-map/"+i,rows.length===1&&equal(rows[0].identity,part.identity));offset+=part.identity.bytes;
}
need("old-fixture-complete-byte-coverage",offset===DL.whole.bytes);
need("old-fixture-literal-assembler-and-verifier",identities["old-fixture-assembler.py"].git_blob==="e2a37072b4ff494d891a6f0728d93ea93f6fb9d0"&&identities["old-case-verifier.py"].git_blob==="b74bb3da04a0fa061de9dd9034f10f40f26ee423");
need("exact-fixture-commands",equal(M.commands,[
["python3","-B","fixtures/assemble-interval.py","--index","fixtures/interval-delivery.json","--output","{OUT}/interval-fixtures.json"],
["python3","-B","tools/tests/test_audit_fixed_interval_manifests.py","--fixtures","{OUT}/interval-fixtures.json","--evidence","{OUT}/old66.json"],
["python3","-B","fixtures/verify66.py","--result","{OUT}/old66.json","--test-source","tools/tests/test_audit_fixed_interval_manifests.py"],
["python3","-B","tools/tests/test_audit_fixed51_manifests.py","--fixtures","fixtures/fixed51-manifests.json","--evidence","{OUT}/fixed51-40.json"]
]));
need("test-input-and-tree-rechecks",M.runtime_requirements.source_tree_unchanged_required===true&&M.runtime_requirements.no_skips===true&&M.runtime_requirements.old_66_case_verifier_required===true&&M.runtime_requirements.new_40_whole_dispatcher_parse_import_required===true);
const objects=[];
for(const line of R["original-failed-log.txt"].split("\n")){
 const at=line.indexOf("{");if(at<0)continue;
 try{const value=JSON.parse(line.slice(at));if(value&&typeof value==="object")objects.push(value);}catch(e){}
}
const phase="006-repository-unittest-discovery";
const frames=objects.filter(x=>x.phase===phase&&x.stream==="stderr"&&typeof x.text==="string").sort((a,b)=>a.offset-b.offset);
const streamRows=objects.filter(x=>x.phase===phase&&x.stream==="stderr"&&x.identity);
need("complete-original-stderr-frames",frames.length===24&&streamRows.length===1);
let decoded="",cursor=0;
for(const [i,frame]of frames.entries()){
 const p=H.pin(frame.text);
 need("original-frame/"+i,frame.offset===cursor&&frame.bytes===p.bytes&&frame.chunk_sha256===p.sha256);
 decoded+=frame.text;cursor+=p.bytes;
}
need("whole-original-stderr-inverse",decoded===R["original-full-stderr.txt"]&&cursor===196207);
need("original-advertised-whole-pin",equal(streamRows[0].identity,identities["original-full-stderr.txt"])&&streamRows[0].omitted_bytes===0&&streamRows[0].complete_captured_stream_authenticated===true&&equal(streamRows[0].ranges,[[0,196207]]));
need("original14-errors-retained",(decoded.match(/IndentationError: unexpected indent/g)||[]).length===14&&decoded.includes("Ran 1118 tests in 34.033s")&&decoded.includes("FAILED (errors=14)"));
const failure=JSON.parse(R["failure-observation.json"]);
need("failure-whole-inputs",equal(failure.source_log,identities["original-failed-log.txt"])&&equal(failure.stderr,identities["original-full-stderr.txt"])&&equal(failure.source_dispatcher,identities["before-dispatcher.py"])&&equal(failure.after_dispatcher,identities["after-dispatcher.py"]));
const executor=JSON.parse(R["executor-observation.json"]);
need("no-author-python-credit",executor.status==="UNAVAILABLE"&&executor.python_executed===false&&I.required_actual_cases.actual===null);
need("no-physical-selection",S.qualifications.actual_candidate===null&&S.qualifications.root_adoption===null&&S.qualifications.actual_python===null&&S.qualifications.current_native_acceptance===null);
const failedSource=JSON.parse(R["preseal-failed-SOURCE.json"]),correction=JSON.parse(R["preseal-correction.json"]),observation=JSON.parse(R["preseal-failure.json"]);
need("preseal-failure-retained",equal(observation.source,identities["preseal-failed-SOURCE.json"])&&observation.message==="Error: qualified-original-external/P196.CarrySwitchOriginalBoundary"&&observation.python_executed===false);
need("preseal-correction-binding",equal(correction.failed_source,identities["preseal-failed-SOURCE.json"])&&equal(correction.failure,identities["preseal-failure.json"])&&correction.pairs.length===2);
for(const pair of correction.pairs){
 const role=pair.role==="preseal-helper"?"after-helper.py":"new40-tests.py";
 const prior=failedSource.records.find(x=>x.role===role).complete_utf8,current=R[role];
 need("preseal-pair-pins/"+role,equal(H.pin(prior),pair.before)&&equal(H.pin(current),pair.after));
 let f=prior,r=current;
 for(const s of [...pair.spans].sort((a,b)=>b.before_utf16_start-a.before_utf16_start)){
  need("preseal-before-span/"+role+"/"+s.before_utf16_start,f.slice(s.before_utf16_start,s.before_utf16_start+s.before.length)===s.before);
  f=f.slice(0,s.before_utf16_start)+s.after+f.slice(s.before_utf16_start+s.before.length);
 }
 for(const s of [...pair.spans].sort((a,b)=>b.after_utf16_start-a.after_utf16_start)){
  need("preseal-after-span/"+role+"/"+s.after_utf16_start,r.slice(s.after_utf16_start,s.after_utf16_start+s.after.length)===s.after);
  r=r.slice(0,s.after_utf16_start)+s.before+r.slice(s.after_utf16_start+s.after.length);
 }
 need("preseal-whole-forward/"+role,f===current);need("preseal-whole-inverse/"+role,r===prior);
}
const adoption=JSON.parse(R["fixed51-physical-adoption.json"]);
need("genuine-separate-intake-adoption",adoption.schema==="p196.Root.fixed51.physical-adoption.v1"&&adoption.target.commit==="cc80c4ad93b1c8caf73617f57ea7c84035bee68d"&&adoption.target.files===112008&&adoption.native_acceptance===false&&adoption.main_publication===false);
for(const key of ["independent_Root_actual_commit","independent_Root_actual_root"])need("retained-Root-provider/"+key,equal(H.pin(adoption[key].complete_provider_utf8),adoption[key].identity));
need("literal-tools-intake-scope",adoption.independent_Root_actual_root.parsed.tree.find(x=>x.path==="tools").sha==="9d07c66fb87aa7ccb50c4a424ee238daa08f6889");
return{schema:"p196.fixed51.additive-source-replay.v1",status:"PASS_SOURCE_DATA_ONLY",source:H.pin(sourceRaw),records:S.records.length,external_roles:S.records.filter(x=>x.complete_utf8===undefined).length,whole_source_pairs:2,source_spans:3,package_conditions:checks.length,checks,bindings_generation:{conditions:rebuilt.result.conditions,result:identities["bindings-result.json"]},origin_generation:{conditions:origin.result.conditions,result:identities["origin-result.json"]},domains:{old_bodies:22,old_roles:31,earlier_bodies:18,earlier_roles:27,new_bodies:4,new_roles:5,old_methods:66,new_methods:40,required_actual_cases:106},original_failure:{tests:1118,errors:14,whole_stderr:identities["original-full-stderr.txt"]},qualifications:{source_analysis_only:true,python_executed:false,python_parser_executed:false,old_fixture_parts_reacquired:false,original_endpoint_requests:0,actual_tree_membership:null,origin24_approval:null,current_native_acceptance:null,ref_mutation:false}};
};

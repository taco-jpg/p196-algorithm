function reviewGuard4Fixture(E,H){
"use strict";
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const p=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),pinEq=(a,b)=>eq(p(a),p(b));
const F=E.files,A=F.api.value,I=F.inverse.value,M=F.restoration.value,C=F.controller.text,S=F.source.text,B=F.baseline.text;
for(const [k,f]of Object.entries(F))check("whole_identity."+k,pinEq(H.pin(f.text),f.pin)&&f.remote_full_readback===true,f.pin);
check("source.identity_frozen",F.source.pin.git_blob==="079f8a91eadfdf8aab44deda48b18c8a27c9c43e");
check("controller.identity_closed926",F.controller.pin.git_blob==="95bf74478884ae69a42efd6aead395064e026563");
check("restoration.identity_closed926",F.restoration.pin.git_blob==="11683c6ff93aee6d59889ea0b5d32d0ba33de57f");
check("inverse.baseline_pin",pinEq(I.baseline,F.baseline.pin));
check("inverse.current_pin",pinEq(I.current,F.source.pin));
check("inverse.exact6",I.regions.length===6);
const changedNames=["test_09_subject_dependency_order","test_10_frozen_metadata_scope","test_21_axiom_identity_and_private_names","test_32_only_one_new_output_in_shared_ten_module_root","test_34_only_selected_official_originals_preserve_complete_metadata","test_35_retained_text_roundtrip_caps_and_rejections"];
check("inverse.exact_names",eq(I.regions.map(x=>x.name),changedNames));
check("sources.ascii_offsets",H.utf8(S).length===S.length&&H.utf8(B).length===B.length&&H.utf8(C).length===C.length);
let forward=B,reverse=S;
for(const r of [...I.regions].sort((a,b)=>b.original_start-a.original_start)){
 check("inverse.old_span."+r.name,B.slice(r.original_start,r.original_start+r.before.length)===r.before);
 check("inverse.before_pin."+r.name,pinEq(H.pin(r.before),r.before_pin));
 check("inverse.after_pin."+r.name,pinEq(H.pin(r.after),r.after_pin));
 forward=forward.slice(0,r.original_start)+r.after+forward.slice(r.original_start+r.before.length);
}
for(const r of [...I.regions].sort((a,b)=>b.current_start-a.current_start)){
 check("inverse.new_span."+r.name,S.slice(r.current_start,r.current_start+r.after.length)===r.after);
 reverse=reverse.slice(0,r.current_start)+r.before+reverse.slice(r.current_start+r.after.length);
}
check("inverse.whole_forward",forward===S);
check("inverse.whole_reverse",reverse===B);
function blocks(text,fixture){
 const pattern=fixture?/^(?:    )?def ([A-Za-z_][A-Za-z0-9_]*)\(/gm:/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm;
 const starts=[...text.matchAll(pattern)].map(m=>({name:m[1],start:m.index}));
 const footer=text.lastIndexOf('if __name__ == "__main__":');
 return {prefix:text.slice(0,starts[0].start),footer:text.slice(footer),rows:starts.map((x,i)=>({...x,end:i+1<starts.length?starts[i+1].start:footer,full:text.slice(x.start,i+1<starts.length?starts[i+1].start:footer)}))};
}
const own=blocks(S,true),old=blocks(B,true),called=blocks(C,false);
check("fixture.complete43_blocks",own.rows.length===43&&A.own.length===43);
check("controller.complete31_blocks",called.rows.length===31&&A.called.length===31);
check("fixture.complete_block_names",eq(own.rows.map(x=>x.name),A.own.map(x=>x.name)));
check("controller.complete_block_names",eq(called.rows.map(x=>x.name),A.called.map(x=>x.name)));
const oldMap=new Map(old.rows.map(x=>[x.name,x]));
check("fixture.old_same43_names",eq(old.rows.map(x=>x.name),own.rows.map(x=>x.name)));
const changed=own.rows.filter(x=>oldMap.get(x.name).full!==x.full).map(x=>x.name);
check("fixture.only6_full_blocks_changed",eq(changed,changedNames));
for(const x of own.rows)if(!changedNames.includes(x.name))check("unchanged_complete_block."+x.name,x.full===oldMap.get(x.name).full);
check("fixture.preamble_unchanged",own.prefix===old.prefix);
check("fixture.footer_unchanged",own.footer===old.footer);
const ids=own.rows.filter(x=>/^test_/.test(x.name)).map(x=>Number(x.name.slice(5,7)));
check("fixture.exact35_ids",eq(ids,Array.from({length:35},(_,i)=>i+1)));
check("fixture.exact35_constant",own.prefix.includes("EXPECTED_TESTS = 35\n"));
for(const [kind,records,parsed,source]of [["own",A.own,own.rows,F.source],["called",A.called,called.rows,F.controller]]){
 for(let i=0;i<records.length;i++){
  const x=records[i],y=parsed[i],tag=kind+"."+x.name;
  check(tag+".source_pin",pinEq(x.source,source.pin));
  check(tag+".full_body_boundary",x.start_byte===y.start&&x.end_byte===y.end&&x.full===y.full);
  check(tag+".whole_reconstruction",x.type+x.separator+x.body===x.full);
  check(tag+".full_pin",pinEq(H.pin(x.full),x.full_pin));
  check(tag+".type_pin",pinEq(H.pin(x.type),x.type_pin));
  check(tag+".body_pin",pinEq(H.pin(x.body),x.body_pin));
  check(tag+".exact_source_slice",source.text.slice(x.start_byte,x.end_byte)===x.full);
 }
}
check("api.fixture_preamble",pinEq(A.module_preambles[0].source,F.source.pin)&&A.module_preambles[0].full===own.prefix);
check("api.controller_preamble",pinEq(A.module_preambles[1].source,F.controller.pin)&&A.module_preambles[1].full===called.prefix);
check("api.fixture_footer",A.fixture_footer===own.footer);
check("api.complete_fixture",A.module_preambles[0].full+A.own.map(x=>x.full).join("")+A.fixture_footer===S);
check("api.complete_controller",A.module_preambles[1].full+A.called.map(x=>x.full).join("")+called.footer===C);
check("api.current_bindings",pinEq(A.source,F.source.pin)&&pinEq(A.controller,F.controller.pin)&&pinEq(A.baseline,F.baseline.pin)&&pinEq(A.binding.restoration,F.restoration.pin)&&pinEq(A.binding.contract,F.contract.pin)&&pinEq(A.binding.closed_core_peer,F.core_peer.pin));
const methods=new Map(own.rows.map(x=>[x.name,x.full])),funcs=new Map(called.rows.map(x=>[x.name,x.full]));
const main=funcs.get("main"),gateStart=main.indexOf('        for index, subject in enumerate(manifest["subjects"]):\n'),gateEnd=main.indexOf('            relative = module_file(module, ".lean")\n',gateStart);
check("actual_gate.complete_exact",gateStart>=0&&gateEnd>gateStart&&main.slice(gateStart,gateEnd)===A.actual_dependency_gate);
check("actual_gate.unique_subject_loop",main.split('for index, subject in enumerate(manifest["subjects"]):').length===2);
check("scope.four_subjects",M.subjects.length===4);
check("scope.25_foundations_no_other_originals",M.foundation_bundle.selected.length===25&&M.original_objects.length===0&&M.selected_official_modules.length===0);
check("scope.29_imports",Object.keys(M.imports).length===29);
check("scope.print_counts",eq(M.subjects.map(x=>x.axiom_commands.length),[4,8,0,6]));
check("scope.not_invoked_all4",M.subjects.every(x=>x.prior_status==="NOT_INVOKED"));
check("scope.1200seconds_6GiB",M.limits.per_subject_wall_seconds===1200&&M.limits.per_subject_address_space_bytes===6442450944);
const modules=M.subjects.map(x=>x.module),[guard,carry,data,context]=modules,selected=new Set(modules);
const deps=Object.fromEntries(modules.map(m=>[m,M.imports[m].filter(x=>selected.has(x)).sort()]));
check("scope.actual_dependency_graph",eq(deps,{[guard]:[],[carry]:[],[data]:[],[context]:[carry,data].sort()}));
for(const subject of M.subjects){
 const source=E.sources[subject.source.git_blob];
 check("subject.full_source."+subject.module,!!source&&pinEq(H.pin(source.text),subject.source));
 const matches=[...source.text.matchAll(/^#print axioms ([^\n]+)$/gm)];
 const namespaceMatch=source.text.match(/^namespace (W20ScalarT240\.[^\n]+)$/m);
 const namespace=namespaceMatch?.[1],ending=namespace?source.text.lastIndexOf("\nend "+namespace):-1;
 check("subject.print_namespace_scope."+subject.module,!!namespace&&ending>namespaceMatch.index&&matches.every(x=>x.index>namespaceMatch.index&&x.index<ending));
 const prints=matches.map(x=>x[1].startsWith("W20ScalarT240.")?x[1]:namespace+"."+x[1]);
 check("subject.exact_print_selectors."+subject.module,eq(prints,subject.axiom_commands)&&eq(A.exact_print_map[subject.module],subject.axiom_commands));
}

function includes(label,text,needles){for(let i=0;i<needles.length;i++)check(label+"."+i,text.includes(needles[i]));}
const t9=methods.get("test_09_subject_dependency_order");
const named=Object.fromEntries([...t9.matchAll(/^        (guard|carry|data|context) = "([^"]+)"$/gm)].map(x=>[x[1],x[2]]));
check("case09.exact_subject_names",eq(named,{guard,carry,data,context}));
includes("case09.actual_ast_selection",t9,[
'syntax = ast.parse(Path(C.__file__).read_text())','and node.name == "main"',
'node.iter.func.id == "enumerate"','node.iter.args[0].slice.value == "subjects"',
'self.assertEqual(len(loops), 1)','["row", "module", "prerequisites"]',
'self.assertIsInstance(original_loop.body[3], ast.If)',
'self.assertTrue(any(isinstance(node, ast.Continue)',
'isolated_loop.body = copy.deepcopy(original_loop.body[:4]) + ast.parse(',
'compile(isolated, str(Path(C.__file__)) + ":synthetic-prerequisite-gate", "exec")',
'independent = [guard, carry, data]','for mask in range(8):',
'retained = mock.Mock()','"atomic_json": retained','exec(exact_gate, environment)',
'blocked = bool(failed.intersection({carry, data}))',
'self.assertEqual(executed, independent + ([] if blocked else [context]))',
'self.assertEqual(retained.call_count, 1 if blocked else 0)',
'"status": "BLOCKED_BY_FAILED_SUBJECT"',
'"unmet_dependencies": sorted(failed.intersection({carry, data}))'
]);
const t10=methods.get("test_10_frozen_metadata_scope");
includes("case10.fixed_scope",t10,[
'self.assertEqual(len(C.validate_scope(manifest)), 25)',
'self.assertEqual(len(manifest["subjects"]), 4)',
'self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 18)',
'self.assertEqual(manifest["selected_official_modules"], [])',
'self.assertEqual(len(manifest["foundation_bundle"]["selected"]), 25)',
'self.assertEqual(manifest["original_objects"], [])',
'self.assertEqual(len(manifest["imports"]), 29)',
'self.assertEqual(sum(status == "NOT_INVOKED" for status in prior.values()), 4)'
]);
const t21=methods.get("test_21_axiom_identity_and_private_names");
const a=t21.indexOf("        expected = "),b=t21.indexOf("\n        self.assertEqual({row",a);
const literal=JSON.parse(t21.slice(a+"        expected = ".length,b));
check("case21.literal_print_map_exact",eq(literal,A.exact_print_map));
includes("case21.zero_and_qualified_prints",t21,[
'self.assertEqual(total, 18)','self.assertEqual(shared_namespace, 0)',
'[4, 8, 0, 6]','self.assertEqual(C.audit_axioms("", data_module, []), [])',
'with self.assertRaises(RuntimeError):',
'W20ScalarT240.Synthetic.unexpected',
'private_name = "_private." + module + ".0." + command',
'[{\"declaration\": private_name, \"axioms\": []}]'
]);
const t32=methods.get("test_32_only_one_new_output_in_shared_ten_module_root");
includes("case32.shared_import_scope",t32,[
'self.assertEqual(len(restored), 25)','self.assertEqual(len(selected), 4)',
'self.assertEqual(receipt["original_imports"], 25)',
'self.assertEqual(receipt["new_subject_destinations"], 4)',
'self.assertEqual(len(receipt["links"]), 29)',
'for module in set(C.ALL_REUSED_OFFICIAL_OBJECTS) - set(C.SELECTED_OFFICIAL_MODULES):',
'self.assertFalse((old / C.module_file(module, ".olean")).exists())',
'self.assertFalse((shared / C.module_file(module, ".olean")).exists())'
]);
const t34=methods.get("test_34_only_selected_official_originals_preserve_complete_metadata"),selector=funcs.get("select_official_originals");
const selectionSchema="p196-phase53-actual-guards-four-empty-selected-official-originals-v1";
check("case34.exact_selector_protocol",t34.includes(selectionSchema)&&selector.includes(selectionSchema));
includes("case34.zero_selected_full_history",t34,[
'self.assertEqual(receipt["status"], "EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED")',
'self.assertEqual(receipt["historical_originals_authenticated"], 4)',
'self.assertEqual(list(C.SELECTED_OFFICIAL_MODULES), [])','self.assertEqual(receipt["objects"], [])',
'self.assertEqual(manifest["prior_official"], basis["prior_official"])',
'"basis_pin", "selection_widened", "installed_extra", "installed_duplicate"',
'"receipt_duplicate", "receipt_unknown_module", "receipt_compile"',
'"receipt_replay", "receipt_canonical", "receipt_ledger"'
]);
const t35=methods.get("test_35_retained_text_roundtrip_caps_and_rejections"),emit=funcs.get("emit_retained_text");
for(const suffix of ["BEGIN","PART","END"]){
 const marker="P196_PHASE53_ACTUAL_GUARDS_FOUR_RETAINED_"+suffix+"_BASE64=";
 check("case35.exact_marker."+suffix,t35.includes(marker)&&emit.includes(marker));
}
const textSchema="p196-phase53-actual-guards-four-retained-text-parts-v1";
check("case35.exact_schema",t35.includes(textSchema)&&emit.includes(textSchema));
includes("case35.bounds_and_custody",t35,[
'2*1024*1024','8*1024*1024','262144','base64.b64decode',
'self.assertEqual(b"".join(pieces), payload)',
'self.assertEqual(path.read_bytes(), payload)',
'"EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"',
'"COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY"',
'side_effect=AssertionError("over-limit read")',
'linked.symlink_to(regular)','emitted.assert_not_called()',
'("stdout", "../escape", regular, 2*1024*1024)',
'("stdout", "P196..Invalid", regular, 2*1024*1024)'
]);
includes("main.fixed_complete_fixture_result",methods.get("main"),[
'if suite.countTestCases() != EXPECTED_TESTS:',
'result = unittest.TextTestRunner(verbosity=2).run(suite)',
'"required_tests": EXPECTED_TESTS',
'"original_payloads_read": 0, "original_archives_opened": 0',
'"network_requests": 0, "Lean_invocations": 0',
'not result.skipped'
]);
for(const name of ["test_12_one_selective_tar_stream","test_18_process_nonzero_is_preserved","test_19_process_wall_timeout","test_20_fast_log_limit_is_not_missed","test_22_axiom_rejections","test_23_exact_activation_inverse","test_24_inert_wrong_branch_and_repeat_refused","test_25_extra_mutation_and_parent_refused","test_27_original_object_envelope_is_lossless","test_28_restoration_deadline_before_inner_payload","test_29_invalid_git_pin_before_network","test_31_two_original_successes_authenticated_without_replay","test_33_four_original_successes_preserve_both_batches_and_current_failures"])check("critical_regression_full_body_unchanged."+name,methods.get(name)===oldMap.get(name).full);
check("fixture.imports_do_not_call_controller_main",own.prefix.includes('spec_from_file_location("cp114_controller"')&&!own.prefix.includes("C.main("));
check("fixture.footer_exact",own.footer==='if __name__ == "__main__":\n    raise SystemExit(main())\n');
check("index.20_author_files",F.index.value.files.length===20);
for(const [path,f]of Object.entries({"tests.py":F.source,"FIXTURE_INVERSE.json":F.inverse,"COMPLETE_API.json":F.api,"reference/controller.py":F.controller,"reference/RESTORATION.json":F.restoration,"reference/CONTRACT.json":F.contract,"reference/baseline_tests.py":F.baseline})){
 const row=F.index.value.files.find(x=>x.path===path);
 check("index.input_binding."+path,pinEq(row,f.pin));
}
check("review.no_execution",Object.values(E.operation_counts).every(x=>x===0));
return {schema:"p196-guard4-fixed35-independent-source-api-comparison-v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,source:F.source.pin,controller:F.controller.pin,restoration:F.restoration.pin,inverse:F.inverse.pin,api:F.api.pin,scope:{subjects:4,original_dependencies:25,total_modules:29,printed_endpoints:18,fixture_cases:35},complete_own_blocks:43,complete_called_blocks:31,changed_cases:[9,10,21,32,34,35],unchanged_cases:29,unchanged_complete_blocks:37,actual_dependency_gate_exact:true,dependency_masks_in_source:8,operation_counts:E.operation_counts,rows};
}

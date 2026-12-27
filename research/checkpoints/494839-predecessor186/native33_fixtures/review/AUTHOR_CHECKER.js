function auditNative33Fixture(I,H) {
  const checks=[]; function ck(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error("STATIC_CHECK_FAILED "+name);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  for(const [role,v] of Object.entries(I)) if(v&&typeof v.text==="string"&&v.pin) ck("input_pin:"+role,eq(H.pin(v.text),v.pin),v.pin);
  const old=I.baseline.text,cur=I.source.text,controller=I.controller.text,prior=I.prior195.text,inv=I.inverse.value;
  function once(t,a,b,label){const p=t.indexOf(a);ck(label+":unique",p>=0&&t.indexOf(a,p+a.length)<0);return t.slice(0,p)+b+t.slice(p+a.length);}
  let f=old;for(const [i,o]of inv.operations.entries())f=once(f,o.old,o.new,"forward:"+i+":"+o.label);
  ck("whole_forward",f===cur);
  let r=cur;for(const [i,o]of [...inv.operations].reverse().entries())r=once(r,o.new,o.old,"inverse:"+i+":"+o.label);
  ck("whole_inverse",r===old);ck("nine_regions",inv.operations.length===9);
  function fixtureBlocks(t) {
    const a=[...t.matchAll(/^    def (\w+)\(/gm)].map(m=>({name:m[1],start:m.index}));
    const main=t.indexOf("\ndef main():")+1;ck("main_found:"+H.pin(t).git_blob,main>0);
    const out=a.map((m,i)=>({...m,end:a[i+1]?.start??main,full:t.slice(m.start,a[i+1]?.start??main)}));
    const end=t.indexOf('\nif __name__ == "__main__":',main);ck("main_guard_found:"+H.pin(t).git_blob,end>main);
    out.push({name:"main",start:main,end,full:t.slice(main,end)});return out;
  }
  const ob=fixtureBlocks(old),nb=fixtureBlocks(cur),pb=fixtureBlocks(prior);
  const id=x=>/^test_(\d\d)_/.exec(x.name)?.[1]??x.name;
  const om=new Map(ob.map(x=>[id(x),x])),nm=new Map(nb.map(x=>[id(x),x]));
  const tests=nb.filter(x=>/^test_/.test(x.name)),ids=tests.map(id);
  ck("fixed37_ids",eq(ids,Array.from({length:37},(_,i)=>String(i+1).padStart(2,"0"))),ids);
  ck("no_duplicate_methods",new Set(nb.map(x=>x.name)).size===nb.length);
  ck("44_methods_plus_main",nb.length===45,nb.length);
  ck("fixed37_constant",cur.includes("EXPECTED_TESTS = 37\n")&&!cur.includes("EXPECTED_TESTS = 35\n"));
  const changed=new Set(["09","10","21","32","34","35"]),oldComparisons=[];
  for(const [k,b] of om){const n=nm.get(k);ck("old_block_retained:"+k,!!n);
    const unchanged=b.full===n.full;ck("old_block_delta_class:"+k,unchanged===!changed.has(k),{unchanged,old_name:b.name,current_name:n.name});
    oldComparisons.push({id:k,baseline_name:b.name,current_name:n.name,baseline_pin:H.pin(b.full),current_pin:H.pin(n.full),unchanged,baseline_full:b.full,current_full:n.full});
  }
  for(const k of ["06","18","22","31","33","main"]) ck("critical_whole_exact:"+k,om.get(k).full===nm.get(k).full);
  const old36=pb.find(x=>id(x)==="36");ck("case36_complete_old195_block_preserved",nm.get("36").full===old36.full+"\n",{old:H.pin(old36.full),current:H.pin(nm.get("36").full),added_inter_method_separator:"\\n"});
  ck("case36_saved_source_exact",old36.full===I.added36.text&&nm.get("36").full===I.added36.text+"\n");
  ck("case37_saved_source_exact",nm.get("37").full===I.added37.text+"\n");
  const cdefs=[...controller.matchAll(/^(def|class) (\w+)\(/gm)].map(m=>({declaration_kind:m[1],name:m[2],start:m.index}));
  const cb=cdefs.map((x,i)=>({...x,end:cdefs[i+1]?.start??controller.indexOf('\nif __name__ == "__main__":',x.start),
    full:controller.slice(x.start,cdefs[i+1]?.start??controller.indexOf('\nif __name__ == "__main__":',x.start))}));
  const calls=[...new Set([...cur.matchAll(/\bC\.([A-Za-z_]\w*)\s*\(/g)].map(m=>m[1]))].sort();
  for(const name of calls) ck("called_controller_exists:"+name,cb.some(x=>x.name===name));
  ck("all36_controller_functions_plus_two_classes",cb.length===38&&cb.filter(x=>x.declaration_kind==="def").length===36,cb.length);
  for(const name of ["authenticate_forest_originals","authenticate_subject_history","main","authenticate_qualified_forward"])ck("indirect_or_ast_reference:"+name,cb.some(x=>x.name===name));
  function apiRecord(b,pin,kind,qualifier) {
    const d=b.full.indexOf(":\n");ck("header_boundary:"+kind+":"+b.name,d>=0);
    const type=b.full.slice(0,d),separator=":\n",body=b.full.slice(d+2);
    ck("full_reconstruction:"+kind+":"+b.name,type+separator+body===b.full);
    return {name:b.name,qualified_name:qualifier+b.name,kind,source:pin,start_byte:b.start,end_byte:b.end,full:b.full,type,separator,body,full_pin:H.pin(b.full),type_pin:H.pin(type),body_pin:H.pin(body)};
  }
  ck("ascii_offsets_source",/^[\x00-\x7F]*$/.test(cur));ck("ascii_offsets_controller",/^[\x00-\x7F]*$/.test(controller));
  const fixture_api=nb.map(b=>apiRecord(b,I.source.pin,"fixture",b.name==="main"?"":"ControllerTests."));
  const controller_api=cb.map(b=>apiRecord(b,I.controller.pin,"controller",""));
  for(const b of fixture_api)ck("fixture_interval:"+b.name,cur.slice(b.start_byte,b.end_byte)===b.full);
  for(const b of controller_api)ck("controller_interval:"+b.name,controller.slice(b.start_byte,b.end_byte)===b.full);
  const m=I.restoration.value,a=I.recent_API.value,h=I.subject_history.value;
  ck("scope33_153_104_49_186_200",eq([m.subjects.length,m.original_objects.length+m.foundation_bundle.selected.length,m.foundation_bundle.selected.length,m.original_objects.length,Object.keys(m.imports).length,m.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)],[33,153,104,49,186,200]));
  ck("required37",m.required_synthetic_cases===37);
  ck("historical_two_exact",eq(m.selected_official_modules,["P196.W20ScalarT240.Terminal45TenNineCut","P196.W20ScalarT240.Terminal45TwelveFourteenCut"]));
  ck("std2_singleton",eq(m.selected_std2_modules,["P196.W20ScalarT240.ClockZeroThreeRowCellFinite"]));
  ck("recent10_13bindings",a.original_objects.length===10&&Object.keys(a.metadata_bindings).length===13);
  ck("recent_manifest_rows_exact",eq(m.recent_originals,a.original_objects)&&eq(m.prior_recent_verifications,a.batches));
  ck("recent_selection_exact",eq(m.selected_recent_modules,a.selected_modules));
  ck("history_complete_exact",eq(m.subject_history,h));
  ck("history33_3gaps",h.subjects.length===33&&h.qualification_gap_modules.length===3);
  ck("history30_3_0",eq(h.counts,{current_source_first_invocations:30,qualification_gap_reverifications:3,accepted_original_recompiles:0}));
  const originals=new Set([...m.original_objects,...m.foundation_bundle.selected].map(x=>x.module)),subjects=m.subjects.map(x=>x.module),subjectSet=new Set(subjects);
  ck("original_unique153",originals.size===153);
  ck("subjects_unique33",subjectSet.size===33);
  ck("subject_original_disjoint",subjects.every(x=>!originals.has(x)));
  ck("gap_objects_unrestored",h.qualification_gap_modules.every(x=>!originals.has(x)));
  const byStatus={};for(const x of m.subjects)byStatus[x.prior_status]=(byStatus[x.prior_status]??0)+1;
  ck("exact_subject_status_counts",byStatus.CURRENT_SOURCE_NOT_INVOKED===29&&byStatus.PROOF_ONLY_SUCCESSOR_OF_DIAGNOSED_NATIVE195_SOURCE===1&&byStatus.NATIVE195_ORIGINAL_PROCESS_PASS_GLOBAL_RECEIPTS_MISSING_NOT_ACCEPTED===3,byStatus);
  const passed=new Set(),blocked=[];for(const module of subjects.slice(1)){const need=m.imports[module].filter(x=>subjectSet.has(x));if(need.every(x=>passed.has(x)))passed.add(module);else blocked.push(module);}
  const expectedIndependent=["P196.W20ScalarT240.Terminal22N12OneCoefficientRestrictionGuards","P196.W20ScalarT240.Terminal22TenOneTwoSevenCutGuards","P196.W20ScalarT240.Terminal22TenOneEightEighteenNextColumnGuards","P196.W20ScalarT240.Terminal22ThirteenPrefixScaffold","P196.W20ScalarT240.PersistentColumnActualGuards","P196.W20ScalarT240.Terminal22Selected16ResidualHeads"];
  ck("case09_exact_blocked_cone",blocked.length===26&&eq([...passed],expectedIndependent));
  for(const x of expectedIndependent)ck("case09_expected_module_literal:"+x,nm.get("09").full.includes(JSON.stringify(x)));
  const total=m.subjects.flatMap(x=>x.axiom_commands),shared=m.subjects.reduce((n,x)=>n+x.axiom_commands.filter(y=>!y.startsWith(x.module.replace(/^P196\./,"")+".")).length,0);
  ck("200_full_qualified_prints",total.length===200&&total.every(x=>x.startsWith("W20ScalarT240.")));
  ck("187_shared_namespace_prints",shared===187);
  for(const x of m.subjects.at(-1).axiom_commands)ck("case21_last_endpoint_literal:"+x,nm.get("21").full.includes(JSON.stringify(x)));
  const case37=nm.get("37").full;
  const negative_groups={};
  for(const group of ["changes","forest_changes","history_changes"]){const re=new RegExp("\\b"+group+" = \\(([\\s\\S]*?)\\)\\n            for change in "+group+":");const match=re.exec(case37);ck("negative_group_found:"+group,!!match);const labels=[...match[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);ck("negative_group_unique:"+group,new Set(labels).size===labels.length);negative_groups[group]=labels;}
  ck("negative_group_counts",eq(Object.values(negative_groups).map(x=>x.length),[57,42,22]),Object.fromEntries(Object.entries(negative_groups).map(([k,v])=>[k,v.length])));
  for(const [group,labels]of Object.entries(negative_groups))for(const label of labels)ck("negative_case_static_branch:"+group+":"+label,case37.slice(case37.indexOf("for change in "+group+":")).includes('"'+label+'"')||label===labels.at(-1),{last_else:label===labels.at(-1)});
  const requiredMocks=["git_blob","api_json","bounded_gzip","decode_object","copy_original","run_process"];
  for(const name of requiredMocks)ck("case37_mocked_side_effect:"+name,case37.includes('mock.patch.object(C, "'+name+'", side_effect=AssertionError('));
  ck("complete_forest7_indirect_auth_used",cb.find(x=>x.name==="authenticate_recent_originals").full.includes("forest = authenticate_forest_originals(manifest, api, metadata)"));
  ck("forest7_not_stubbed",!case37.includes('mock.patch.object(C, "authenticate_forest_originals"'));
  ck("unselected_forest_history_negatives",case37.includes('if row["module"] not in C.FOREST7_SELECTED_MODULES'));
  ck("three_copies_mutated_together",case37.includes('(ba["original_objects"], bm["recent_originals"], bm["original_objects"])'));
  ck("history_full_copy_coupled",case37.includes('bm["subject_history"] = bh'));
  ck("case37_final_inputs_unchanged",case37.trimEnd().endsWith('self.assertEqual((manifest, api, metadata), before)'));
  ck("report_cli_retained",nm.get("main").full===om.get("main").full&&cur.includes('parser.add_argument("--report", required=True)'));
  for(const suffix of ["BEGIN","PART","END"])ck("retained_marker:"+suffix,nm.get("35").full.includes("P196_THROUGH36_LIGHT_RETAINED_"+suffix+"_BASE64="));
  ck("retained_schema",nm.get("35").full.includes("p196-through36-light-retained-text-parts-v1"));
  ck("std2_positive_and_negatives_unchanged",nm.get("36").full.includes('C.authenticate_std2_original')&&nm.get("36").full===old36.full+"\n");
  return {schema:"p196-native33-fixture-author-static-comparison-v1",status:"SOURCE_ONLY_STATIC_COMPARISONS_PASS_NOT_EXECUTED",sources:Object.fromEntries(Object.entries(I).filter(([k,v])=>v?.pin).map(([k,v])=>[k,v.pin])),counts:{checks:checks.length,tests:37,own_complete_blocks:fixture_api.length,controller_complete_blocks:controller_api.length,direct_called_functions:calls.length,unchanged_old_blocks:oldComparisons.filter(x=>x.unchanged).length,changed_old_blocks:oldComparisons.filter(x=>!x.unchanged).length},checks,old_comparisons:oldComparisons,fixture_api,controller_api,direct_called_functions:calls,case36_exact_prior_body:old36.full,case37_negative_groups:negative_groups,subject_dependency_cone:{blocked,passed:[...passed]},scope:m.scope,qualifications:{fixture_executions:0,controller_executions:0,host_calls:0,Python_AST_parse:"NOT_RUN_HOST_OFFLINE",native_invocations:0,original_payload_decodes:0,network_requests_from_fixture:0,static_comparison_only:true}};
}

function buildPrefixNineNativeComponent(input,U){
 const clone=x=>JSON.parse(JSON.stringify(x)), need=(p,m)=>{if(!p)throw Error(m);};
 const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
 const artifact=value=>{const body=JSON.stringify(value,null,2)+"\n";return {value,body,record:id(body)};};
 const oldScope=JSON.parse(input.old_scope.body),handoff=JSON.parse(input.handoff.body),comparison=JSON.parse(input.comparison.body),reconciliation=JSON.parse(input.reconciliation.body);
 const dir="research/checkpoints/serotine90-zero-gap-predecessor/prefix-nine-complete-closure-native-component";
 const counts={fresh_modules:10,new_full_endpoints:27,explicit_arguments:175,source_compiles:10,same_object_replays:10,full_audit_files:10,native_stages:30,
 retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:20,initial_context_objects:1,initial_context_files:22,final_context_objects:11,final_context_files:32,
 accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,
 primary_explicit_arguments:175,supplemental_explicit_arguments:0,full_audit_examples:27,fresh_context_modules:5,fresh_context_endpoints:17,fresh_context_arguments:106,
 fresh_target_modules:5,fresh_target_endpoints:10,fresh_target_arguments:69,semantic_modules_including_foundation:11};
 const s=clone(oldScope);
 s.schema="p196-prefix-nine-complete-closure-strict-foundation-spec-v1";
 s.status="SOURCE_ONLY_TEN_FRESH_MODULES_NO_CURRENT_CONTEXT_OR_EXECUTION";
 s.counts=counts;s.targets=clone(reconciliation.rows);
 for(const r of s.targets)r.source_authority={handoff:clone(input.handoff.record),full_header_comparison:clone(input.comparison.record),
   statement_reconciliation:clone(input.reconciliation.record),historical_review_status:clone(handoff.source_reviews),
   current_native_acceptance:null,mathematical_source_changes:0,imported_audit_changes:0,
   native_scope_qualification:"Only Foundation is copied; all five context and five target sources receive fresh compile, same-object replay and complete imported-audit stages."};
 s.exporter_limits.raw_export_max_files=193;
 s.authority_files=[...clone(oldScope.authority_files.slice(0,3)),
   {path:"authority/prefix-nine-handoff.original.json",record:pin(input.handoff.record)},
   {path:"authority/prefix-nine-full-header-comparison.original.json",record:pin(input.comparison.record)}];
 s.paths={foundation_context:"foundation-context",foundation_copy_receipt:"foundation-copy.original.json",
  work_directory:"p196-prefix-nine-complete-closure",controller:"prefix_nine_complete_closure.py"};
 const modules=s.targets.map(r=>r.module),nodes=[s.foundation.module,...modules];
 s.dependency_closure={nodes,edges:s.targets.flatMap(r=>r.imports.filter(x=>x!=="Std").map(to=>({from:r.module,to}))),
  runtime_imports:s.targets.flatMap(r=>r.imports.filter(x=>x==="Std").map(to=>({from:r.module,to,relative_path:"runtime/toolchain/lib/lean/Std.olean"}))),
  new_context_modules:modules.slice(0,5),new_target_modules:modules.slice(5),handoff_topological_order:clone(handoff.topological_import_order),
  native_topological_order:nodes,old_native_stages:0,old_project_modules_installed:1,other24_parent_objects_installed:0,unbound_context_objects_restored:0,
  initial_context_paths:[...Object.keys(s.foundation_context),...s.targets.flatMap(r=>[r.context_source,r.context_audit])],
  final_object_paths:[s.foundation.context_object,...s.targets.map(r=>r.context_object)],current_context_authority:null};
 s.fixed_input_files=s.targets.flatMap(r=>[{path:r.source.path,...pin(r.source)},{path:r.audit.path,...pin(r.audit)}]);
 s.source_control={handoff_record:pin(input.handoff.record),full_header_comparison:pin(input.comparison.record),
   statement_reconciliation:pin(input.reconciliation.record),historical_source_reviews:clone(handoff.source_reviews),
   historical_context_audits:clone(handoff.context_audits),author_and_peer_reviews_reused:true,mathematical_source_changes:0,audit_source_changes:0,
   old_review_or_proof_reexecutions:0,donor_component:pin(input.old_controller.record),donor_scope:pin(input.old_scope.record),
   superseded_for_this_queue:{old_component:clone(input.old_index.record),uninvoked_actual_controls_draft:clone(input.old_controls_checkpoint.record),
      qualification:"Old complete source and intermediate claims are preserved; the new cohort does not restate every old detailed intermediate theorem."},
   scope_change:"COPY_ONLY_ONE_ACCEPTED_FOUNDATION_THEN_FIVE_CONTEXT_AND_FIVE_TARGET_FRESH_TRIPLES",
   full15_caller_preserved:true,full15_old_bound:"cut < 13",full15_selected_bound:"cut < 9",
   excluded_modules:clone(handoff.excluded_from_this_scope),no_whole25_or31_context_restoration:true,no_existing_context_object_equivalence_claim:true};
 const prefixes=Array.from({length:30},(_,i)=>String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][i%3]);
 s.output_contract={success_raw_members:193,native_stage_prefixes:prefixes,
   extra_native_members:["prefix-nine-foundation-validation.json","prefix-nine-complete-closure-acceptance.json","attempt-result.json"],
   partial_failure_preserves_completed_prefix:true,partial_batch_success:false,context_and_target_admissions_reported_separately:true};
 s.qualification="Only the exact accepted R95 Foundation source/object pair is copied. All five unbound context sources and five selected target sources require new compile, same-object replay and complete imported-audit triples. The selected full15 caller retains every premise and strengthens the conditional cut bound from thirteen to nine. No old detailed intermediate equivalence, universal P196 result, actual occurrence or current native acceptance is asserted. The full24 attachment is excluded.";
 const scope=artifact(s),journal=[];let body=input.old_controller.body;
 function edit(label,before,after,expected=1){
  need(before!==after,"Empty edit "+label);
  const positions=[];let at=0;
  while((at=body.indexOf(before,at))>=0){positions.push({offset_utf16:at,offset_utf8:U.utf8Encode(body.slice(0,at),33554432).length,before,after});at+=before.length;}
  need(positions.length===expected,"Edit count "+label+" "+positions.length+" expected "+expected);
  const previous=id(body);for(const p of [...positions].reverse())body=body.slice(0,p.offset_utf16)+after+body.slice(p.offset_utf16+before.length);
  journal.push({label,before_record:previous,after_record:id(body),positions});
 }
 function all(label,before,after){edit(label,before,after,body.split(before).length-1);}
 all("component snake namespace","long_nine_complete_closure","prefix_nine_complete_closure");
 all("component kebab namespace","long-nine-complete-closure","prefix-nine-complete-closure");
 all("foundation receipt name and schema","long-nine-foundation","prefix-nine-foundation");
 all("component class","LongNineCompleteClosure","PrefixNineCompleteClosure");
 all("component uppercase namespace","LONG_NINE_COMPLETE_CLOSURE","PREFIX_NINE_COMPLETE_CLOSURE");
 all("copy-only active binding state","ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_LONG_NINE_CLOSURE","ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_PREFIX_NINE_CLOSURE");
 all("copy-only supplier mode","COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_SIX_TARGETS","COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_FIVE_TARGETS");
 all("source-only description","long-nine complete closure","prefix-nine complete closure");
 all("budget label","Long-nine complete closure","Prefix-nine complete closure");
 edit("module description",'"""Inactive long-nine closure; one copied Foundation, five fresh context modules and six fresh targets."""',
  '"""Inactive prefix-nine closure; one copied Foundation, five fresh context modules and five fresh targets."""');
 edit("scope pin","SPEC = "+JSON.stringify(pin(input.old_scope.record)),"SPEC = "+JSON.stringify(pin(scope.record)));
 edit("exact counters","COUNTS = "+JSON.stringify(oldScope.counts),"COUNTS = "+JSON.stringify(counts));
 const oldOrder='    require([r["module"] for r in spec["targets"]] == [\n'+oldScope.targets.map(r=>'        "'+r.module+'"').join(",\n")+'],\n        "Changed five-context then six-target long-nine dependency order")';
 const newOrder='    require([r["module"] for r in spec["targets"]] == [\n'+s.targets.map(r=>'        "'+r.module+'"').join(",\n")+'],\n        "Changed five-context then five-target prefix-nine dependency order")';
 edit("exact ten-module dependency order",oldOrder,newOrder);
 all("exact endpoint arities",JSON.stringify(oldScope.targets.map(r=>r.audit_example_arities)),JSON.stringify(s.targets.map(r=>r.audit_example_arities)));
 edit("ten empty supplemental lists",'== [[],[],[],[],[],[],[],[],[],[],[]]','== [[],[],[],[],[],[],[],[],[],[]]');
 edit("complete caller count","Changed thirty complete full callers","Changed twenty-seven complete full callers");
 edit("context count label","Changed strict1/2 ->1/24 ->12/35 scope","Changed strict1/2 ->1/22 ->11/32 scope");
 edit("current handoff pin",input.old_handoff.record.computed_git_blob,input.handoff.record.computed_git_blob);
 edit("bounded raw export count",'spec["exporter_limits"]["raw_export_max_files"] == 211','spec["exporter_limits"]["raw_export_max_files"] == 193');
 edit("raw count contract",'spec["output_contract"]["success_raw_members"] == 211','spec["output_contract"]["success_raw_members"] == 193');
 edit("raw count description","Changed bounded211 original export contract","Changed bounded193 original export contract");
 edit("literal handoff path",'authorities["authority/long-nine-handoff.original.json"]','authorities["authority/prefix-nine-handoff.original.json"]');
 const start=body.indexOf('        require(handoff["schema"] == "p196-long-nine-complete-native-handoff-v1"');
 const end=body.indexOf('\n        expected_inputs = ',start);
 need(start>=0&&end>start,"Handoff and amendment boundary");
 const newHandoff=[
 '        require(handoff["schema"] == "p196-nine-column-f-literal-native-handoff-v1"',
 '                and handoff["status"] == "SOURCE_ONLY_UNCOMPILED_CURRENT_EXECUTION_BINDINGS_UNBOUND"',
 '                and handoff["scope"] == '+JSON.stringify(handoff.scope)+',',
 '                "Changed exact source-only prefix-nine handoff")',
 '        original_rows = handoff["preexisting_context"] + handoff["modules"]',
 '        originals = {r["module"]: r for r in original_rows}',
 '        require(len(originals) == len(original_rows) == 10',
 '                and set(originals) == {r["module"] for r in s["targets"]}',
 '                and [r["module"] for r in handoff["preexisting_context"]] ==',
 '                    s["dependency_closure"]["new_context_modules"]',
 '                and [r["module"] for r in handoff["modules"]] ==',
 '                    s["dependency_closure"]["new_target_modules"]',
 '                and handoff["topological_import_order"] ==',
 '                    s["dependency_closure"]["native_topological_order"],',
 '                "Missing or conflated five-context/five-target source rows")',
 '        comparison = authorities["authority/prefix-nine-full-header-comparison.original.json"]',
 '        require(comparison["schema"] == "P196_PREFIX9_NATIVE_COHORT_COMPARISON_V1"',
 '                and comparison["status"] == "SOURCE_ONLY_UNCOMPILED"',
 '                and comparison["new_core"] == handoff["modules"][-1],',
 '                "Wrong full-header source comparison")',
 '        old15, new15 = comparison["old_core"]["endpoints"][-1], comparison["new_core"]["endpoints"][-1]',
 '        require(old15["arity"] == new15["arity"] == 15',
 '                and old15["arguments"] == new15["arguments"]',
 '                and old15["header"].replace("actual_precenter_six_palindrome_cut_lt_thirteen",',
 '                    "actual_precenter_six_palindrome_cut_lt_nine").replace("cut < 13", "cut < 9") == new15["header"],',
 '                "Full15 caller changed instead of only the conditional bound")',
 ''
 ].join("\n");
 edit("literal new handoff and unchanged full15 caller; old amendment historical only",body.slice(start,end),newHandoff);
 edit("literal audit with no new repair",'            expected_audit = (new_audit if row["module"] == amendment["module"]\n                              else original["imported_audit"]["raw"])',
 '            expected_audit = original["imported_audit"]["raw"]');
 edit("initial22 files",'and len(initial) == 24 and len(self.objects) == 1,','and len(initial) == 22 and len(self.objects) == 1,');
 edit("initial context message","Wrong strict initial1-object/24-file context","Wrong strict initial1-object/22-file context");
 edit("twenty new source-audit files",'"new_source_audit_files": 22,','"new_source_audit_files": 20,');
 edit("five fresh target validation",'"fresh_context_modules": 5, "fresh_target_modules": 6,','"fresh_context_modules": 5, "fresh_target_modules": 5,');
 edit("ready status","READY_FOR_ELEVEN_ORDERED_LONG_NINE_TRIPLES","READY_FOR_TEN_ORDERED_PREFIX_NINE_TRIPLES");
 edit("complete native acceptance cardinalities",'require(len(self.accepted) == 11 and len(self.objects) == 12 and len(final) == 35\n                and len(self.stage_records) == 33',
 'require(len(self.accepted) == 10 and len(self.objects) == 11 and len(final) == 32\n                and len(self.stage_records) == 30');
 edit("success state","LONG_NINE_ELEVEN_MODULES_THIRTY_FULL_ENDPOINTS193_ACCEPTED","PREFIX_NINE_TEN_MODULES_TWENTY_SEVEN_FULL_ENDPOINTS175_ACCEPTED");
 edit("ten fresh modules twenty-seven endpoints",'"fresh_modules": self.accepted, "fresh_module_count": 11, "fresh_full_endpoint_count": 30,',
 '"fresh_modules": self.accepted, "fresh_module_count": 10, "fresh_full_endpoint_count": 27,');
 edit("fresh argument totals",'"fresh_explicit_arguments": 193, "fresh_primary_explicit_arguments": 193,','"fresh_explicit_arguments": 175, "fresh_primary_explicit_arguments": 175,');
 edit("twenty-seven complete examples",'"fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 30,','"fresh_supplemental_explicit_arguments": 0, "fresh_full_audit_examples": 27,');
 edit("ten compile-replay pairs",'"fresh_source_compilations": 11, "fresh_same_object_replays": 11,','"fresh_source_compilations": 10, "fresh_same_object_replays": 10,');
 edit("ten audit invocations",'"fresh_full_imported_audits": 11,','"fresh_full_imported_audits": 10,');
 edit("five-target ten-endpoint69 split",'"target_module_count": 6, "target_full_endpoint_count": 13, "target_explicit_arguments": 87,','"target_module_count": 5, "target_full_endpoint_count": 10, "target_explicit_arguments": 69,');
 edit("final11/32 counts",'"final_context_objects": 12, "final_context_files": 35,','"final_context_objects": 11, "final_context_files": 32,');
 edit("conditional mathematical claim limit","Only thirty exact context/target endpoints, including conditional actual long-nine exclusion; no universal P196 or occurrence conclusion.",
 "Only twenty-seven exact context/target endpoints, including conditional SAME full15 cut < 9; no universal P196, occurrence or old-intermediate equivalence conclusion.");
 edit("partial failure state","FAILED_NO_FULL_LONG_NINE_CLOSURE_ACCEPTANCE","FAILED_NO_FULL_PREFIX_NINE_CLOSURE_ACCEPTANCE");
 edit("complete193 raw originals","len(self.raw_exporter.completed) == 211,","len(self.raw_exporter.completed) == 193,");
 edit("complete193 message","Successful native original export is not complete211","Successful native original export is not complete193");
 const controller={body,record:id(body)};
 const b=JSON.parse(input.old_inactive.body);
 b.schema="p196-prefix-nine-complete-closure-run-binding-v1";
 b.supplier_mode="COPY_ONE_FOUNDATION_BUILD_FIVE_CONTEXT_FIVE_TARGETS";
 b.controller_record=pin(controller.record);b.scope_record=pin(scope.record);
 const inactive=artifact(b);
 const allRuntime=[{path:s.paths.controller,body:controller.body,record:controller.record,role:"controller"},
 {path:"scope.json",body:scope.body,record:scope.record,role:"scope"},
 {path:"run-binding.inactive.json",body:inactive.body,record:inactive.record,role:"inactive_binding"}];
 for(const [i,m]of[...handoff.preexisting_context,...handoff.modules].entries()){
  allRuntime.push({path:s.targets[i].source.path,body:m.source.raw,record:id(m.source.raw),role:"literal_source"});
  allRuntime.push({path:s.targets[i].audit.path,body:m.imported_audit.raw,record:id(m.imported_audit.raw),role:"literal_full_audit"});
 }
 const oldInverse=JSON.parse(input.old_inverse.body);
 for(const r of [...s.helpers,...s.authority_files.slice(0,3)]){
  const rec=pin(r.record),held=oldInverse.pool[rec.git_blob];need(held,"Missing literal donor "+r.path);
  allRuntime.push({path:r.path,body:held.body,record:id(held.body),role:r.path.startsWith("helpers/")?"literal_helper":"literal_foundation_authority"});
 }
 allRuntime.push({path:s.authority_files[3].path,body:input.handoff.body,record:input.handoff.record,role:"literal_owner_handoff"});
 allRuntime.push({path:s.authority_files[4].path,body:input.comparison.body,record:input.comparison.record,role:"literal_owner_comparison"});
 need(allRuntime.length===30&&new Set(allRuntime.map(x=>x.path)).size===30,"Exact30 runtime files");
 return {schema:"p196-prefix-nine-component-construction-v1",status:"SOURCE_ONLY_INACTIVE_NO_CURRENT_NATIVE",
  directory:dir,controller,scope,inactive,controller_stages:journal,runtime_files:allRuntime,
  superseded_for_this_queue:{component:input.old_index.record,uninvoked_controls:input.old_controls_checkpoint.record},
  current_execution:null,current_carrier:null,current_context:null,current_output:null,
  operations:{native_runs:0,actual_or_synthetic_invocations:0,provider_requests:0,workflow_activations:0,ref_mutations:0,old_gate_reruns:0}};
}
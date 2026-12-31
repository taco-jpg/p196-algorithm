function verify(I,H) {
 const checks=[];
 function need(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});}
 function pin(s){return H.pin(s);}
 function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const D=JSON.parse(I.delta),C=JSON.parse(I.config),oldC=JSON.parse(I.original_config);
 need("selected_adapter_pin",same(pin(I.adapter),D.selected_adapter));
 need("selected_configuration_pin",same(pin(I.config),D.selected_config));
 need("selected_finalizer_pin",same(pin(I.finalizer),D.selected_finalize));
 need("selected_test_pin",same(pin(I.tests),D.selected_tests));
 need("original_adapter_pin",same(pin(I.original_adapter),D.original_adapter));
 need("original_config_pin",same(pin(I.original_config),D.original_config));
 let forward=I.original_adapter;
 for(const [n,e]of D.adapter_edits.entries()){
  need("unique_forward_edit_"+n,forward.split(e.old).length===2);
  forward=forward.replace(e.old,e.new);
 }
 need("complete_adapter_forward",forward===I.adapter);
 let inverse=I.adapter;
 for(const [n,e]of [...D.adapter_edits].reverse().entries()){
  need("unique_inverse_edit_"+n,inverse.split(e.new).length===2);
  inverse=inverse.replace(e.new,e.old);
 }
 need("complete_adapter_inverse",inverse===I.original_adapter);
 need("exact_six_adapter_edits",D.adapter_edits.length===6);
 const lines=I.original_driver.split("\n");
 const s=lines.findIndex(x=>/^    def finalize\(/.test(x));
 let e=s+1;while(e<lines.length&&(!lines[e].trim()||/^ {8}/.test(lines[e])))e++;
 const method=lines.slice(s,e).join("\n")+"\n";
 need("whole_original_method_from_immutable_driver",method===I.original_method);
 need("original_driver_identity",pin(I.original_driver).git_blob==="a0c243df19181b5181d8979930b752c1b494b375");
 let body=method.split("\n").map(x=>x.startsWith("    ")?x.slice(4):x).join("\n");
 need("unique_original_method_name",body.split("def finalize(self):").length===2);
 need("unique_original_provider_count",body.split("== 124)").length===2);
 body=body.replace("def finalize(self):","def finalize_125(self):").replace("== 124)","== 125)");
 need("literal_original_body_except_name_and_count",I.finalizer===D.helper_header+body);
 const restored=body.replace("def finalize_125(self):","def finalize(self):").replace("== 125)","== 124)")
 .split("\n").map((x,n)=>method.split("\n")[n].startsWith("    ")?"    "+x:x).join("\n");
 need("whole_finalizer_inverse",restored===method);
 const back=JSON.parse(I.config);back.adapter_pin=oldC.adapter_pin;
 delete back.provider_finalizer;
 for(const [i,m]of D.local_root.changes.entries()){
  let p=back;for(const k of m.path.slice(0,-1))p=p[k];
  const k=m.path.at(-1);need("exact_owned_location_"+i,p[k]===m.new);
  p[k]=m.old;
 }
 need("config_inverse_only_pin_finalizer_and_five_locations",same(back,oldC));
 need("new_root_preserves_original_folder",D.local_root.original!==D.local_root.selected&&D.local_root.changes.length===5);
 need("historical_manifest124_unchanged",I.adapter.includes('M["provider_count"]==T["providers"]'));
 need("historical_provider124_unchanged",I.adapter.includes('need(len(providers)==T["providers"],"Wrong provider count")'));
 need("effective_context_exact125",I.adapter.includes('need(len(providers)==125,"Wrong effective provider count")'));
 need("ready_effective_count",I.adapter.includes('R["provider_count"]==len(providers),"Prepared singleton differs")'));
 need("ready_effective_objects",I.adapter.includes('len(R["restored_accepted_objects"])==len(providers),'));
 need("pinned_finalizer_before_import",I.adapter.includes('F["pin"]["git_blob"]==FINALIZER_125')&&I.adapter.indexOf('exact(safe(ROOT,F["path"]),F["pin"])')<I.adapter.indexOf('FS.loader.exec_module(F)'));
 need("literal_support_globals",I.adapter.includes('types.FunctionType(F.finalize_125.__code__,O.__dict__,"finalize_125")'));
 need("no_finalizer_closure",I.adapter.includes('F.finalize_125.__code__.co_freevars==()'));
 need("effective_finalizer_call",I.adapter.includes('original_ok=self.support.LOCAL_FINALIZE_125(self)'));
 need("complete_125_records_not_hidden",I.adapter.includes('"restored_accepted_objects":R["restored_accepted_objects"]'));
 need("no_canonical_admission",I.finalizer.includes('self.report["canonical_pool_admission"] = False'));
 need("same_stage_order",I.adapter.includes('STAGES = ["compile","default_replay","imported_axiom_audit","full_literal_audit"]'));
 need("unchanged_provider_helper",I.adapter.includes('LOCAL_PROVIDER_HELPER="97daa513609e74205d1f35362bf9b84b3ff582ef"'));
 need("tests_bind_selected_configuration",I.tests.includes('CONFIG_SHA="'+pin(I.config).sha256+'"'));
 const names=[...I.tests.matchAll(/^ def (test_\w+)\(/gm)].map(x=>x[1]);
 need("17_distinct_test_methods",names.length===17&&new Set(names).size===17,names);
 for(const n of ["test_ready125_reaches_exact_pair_gate","test_ready_historical_count_rejected","test_ready_missing_local_record_rejected","test_finalizer125_preserves_all_rows_and_new_object","test_finalizer124_rejected","test_finalizer126_rejected","test_finalizer_changed_provider_object_rejected","test_finalizer_changed_provider_source_rejected","test_finalizer_changed_runtime_rejected","test_finalizer_changed_target_input_rejected","test_finalizer_changed_archive_rejected"])
  need("required_regression_"+n,names.includes(n));
 need("ready_test_stops_before_source_entry",I.tests.includes('A,"pairs",side_effect=ReachedPairs'));
 need("synthetic_finalizer_never_executes_Lean",!/\b(?:subprocess\.(?:run|Popen|call|check_call|check_output)\s*\(|Popen\s*\(|exec_command\s*\()/.test(I.tests));
 need("explicit_unexecuted_python",D.python_tests.status==="NOT_RUN_HOST_OFFLINE");
 need("no_ready_fabricated",D.ready===null&&D.source_entries===0&&D.native_actions===0);
 return {schema:"p196-consumer125-count-author-checks-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL_SOURCE_METADATA",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,python_executions:0,native_actions:0,provider_executions:0};
}

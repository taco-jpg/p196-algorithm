function(){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),cfg=load("pg_six18collector_config"),term=load("pg_six18collector_binding");
const old=load("pg_core02collector_old_source"),src=load("pg_six18collector_source"),wf=load("pg_six18collector_workflow"),oldWF=load("pg_core02collector_old_workflow"),sp=load("pg_six18collector_source_pin"),wp=load("pg_six18collector_workflow_pin"),priorAPI=load("pg_core02collector_baseline_api"),pp=load("pg_six18collector_producer_packet"),plan=load("pg_six18collector_expected_proof_plan"),dep=load("pg_six18collector_complete103"),closure=load("pg_six18collector_cohort_closure"),scope=load("pg_six18collector_source_scope");
const checks=[];function check(id,ok,evidence){checks.push({id,status:ok?"PASS":"FAIL",evidence});store("pg_six18collector_checks",checks);if(!ok)throw Error(id);}
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function declarations(s){const marks=[...s.matchAll(/^(class|def) ([A-Za-z_]\w*)[(:]/gm)],out=[];for(let i=0;i<marks.length;i++){const start=marks[i].index,end=i+1<marks.length?marks[i+1].index:s.indexOf('\nif __name__ == "__main__":');const text=s.slice(start,end);out.push({name:marks[i][2],kind:marks[i][1],start_utf16:start,end_utf16:end,text,...G.textPin(text)});}return out;}
const before=declarations(old),after=declarations(src);check("nine_top_level_declarations",after.length===9,after.map(x=>x.name));
const generic=after.filter(x=>x.name!=="main").map(x=>{const b=before.find(y=>y.name===x.name);check("generic_exact_"+x.name,x.text===b.text,{old:G.textPin(b.text),current:G.textPin(x.text)});return{name:x.name,kind:x.kind,old_start_utf16:b.start_utf16,new_start_utf16:x.start_utf16,old_pin:G.textPin(b.text),new_pin:G.textPin(x.text),text:x.text,exact:true};});
const nested=priorAPI.nested_publishers.map(x=>{const text=x.new.text,a=old.indexOf(text),b=src.indexOf(text);check(x.name+"_exact",a>=0&&b>=0&&old.indexOf(text,a+1)<0&&src.indexOf(text,b+1)<0,G.textPin(text));return{name:x.name,old:{start_utf16:a,end_utf16:a+text.length,text,...G.textPin(text)},current:{start_utf16:b,end_utf16:b+text.length,text,...G.textPin(text)},exact:true};});
const arc=priorAPI.archive_processing.new.text,ai=src.indexOf(arc);check("archive_processing_whole_exact",ai>=0&&old.includes(arc),G.textPin(arc));
const groups=load("pg_six18collector_source_groups"),wg=load("pg_six18collector_wf_groups");
for(const g of [...groups,...wg])check("bounded_group_"+g.id,g.occurrences>0&&g.sequential_before_offsets_utf16.length===g.occurrences&&g.sequential_after_offsets_utf16.length===g.occurrences,{occurrences:g.occurrences,before:g.before_fragment_pin,after:g.after_fragment_pin});
check("source_pair_exact",term.artifacts.every(a=>src.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")')),term.artifacts);
check("expected_success_run_and_job",src.includes('original["conclusion"] == "success"')&&src.includes('jobs["jobs"][0]["conclusion"] == "success"'),"Only two producer conclusion literals change");
check("old_failure_assertions_removed",!src.includes('== "failure"'),true);
for(const[id,t]of Object.entries({run:"ORIGINAL_RUN = "+term.producer.run,job:"ORIGINAL_JOB = "+term.producer.job,head:'ORIGINAL_HEAD = "'+term.producer.head+'"',branch:JSON.stringify(term.producer.branch),workflow:JSON.stringify(term.producer.workflow),prefix:'PREFIX = "'+cfg.prefix+'"'}))check("producer_"+id,src.includes(t),t);
check("workflow_hash_size",wf.includes(sp.sha256)&&wf.includes("assert p.stat().st_size == "+sp.bytes),sp);
check("workflow_source_paths",wf.split(cfg.source_path).length-1===3,cfg.source_path);
check("workflow_control_directory",wf.split(cfg.directory).length-1===4,cfg.directory);
check("workflow_unique_push_branch",wf.includes("branches: ["+cfg.branch+"]")&&wf.includes("refs/heads/"+cfg.branch),cfg.branch);
check("one_checkout_source_only",wf.includes("/"+cfg.source_path+"\n")&&!wf.includes("lake build"),cfg.source_path);
for(const literal of ["resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","assert 0 < len(infos) <= 10000",'assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"'])check("limit_or_guard_"+checks.length,src.includes(literal)&&old.includes(literal),literal);
for(const literal of ["timeout --signal=TERM --kill-after=30s 1260s python3","timeout-minutes: 30","timeout-minutes: 22","timeout-minutes: 3","timeout-minutes: 1","ast.parse(p.read_text(encoding='utf-8'))","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"])check("workflow_guard_"+checks.length,wf.includes(literal)&&oldWF.includes(literal),literal);
check("no_new_inner_zip_exceptions",!src.includes("native_result.zip")&&!src.includes("packed_intake.zip"),"Unchanged ordinary outer-member limits; no inner ZIP expansion");
check("raw_flush_before_zip",arc.indexOf("            flush()\n")<arc.indexOf("with zipfile.ZipFile"),"Full raw outer archive parts/PARTS flush before ZIP inspection");
check("directory_before_size_guards",arc.indexOf('STATE.setdefault("archive_directories"')<arc.indexOf("assert 0 < len(infos)"),"Complete central-directory manifest flush before guards");
check("sorted_pair_receipt_first",eq(term.actual_download_order,[17963103583,17963746770])&&src.includes("for aid in sorted(EXPECTED):"),{order:term.actual_download_order,receipt_first:true,failure_can_prevent_later_archive:true});
check("source_scope_six_eighteen",term.scope.modules===6&&term.scope.endpoints===18&&plan.target_counts.modules===6&&plan.target_counts.printed_endpoints===18,term.scope.endpoint_counts);
check("target_order_exact",eq(plan.target_order,term.scope.target_order)&&eq(scope.source_order,plan.target_order),plan.target_order);
check("actual_input_exact",eq(plan.native_input,term.scope.accepted_input)&&plan.native_input.pairs===625,plan.native_input);
check("closure103_full",Object.keys(dep.records).length===103&&dep.count===103&&dep.original_count===100&&dep.previously_accepted_native9_count===3,{count:dep.count,original:dep.original_count,native9:dep.previously_accepted_native9_count});
for(const[name,record]of Object.entries(dep.records)){
 check("full_record_"+name,eq(record,load("pg_six18_actual_modules")[name]),{module:name,record_sha256:H.sha256(JSON.stringify(H.canon(record)))});
 for(const imp of record.imports||[])if(imp.startsWith("P196."))check("closed_import_"+name+"->"+imp,!!dep.records[imp],imp);
}
check("four_direct_cohort_edges",eq(closure.same_cohort_imports,term.scope.internal_edges)&&closure.same_cohort_imports.reduce((n,x)=>n+x.imports.length,0)===4,closure.same_cohort_imports);
check("no_external_pending",closure.pending_external_source_dependencies.length===0&&term.scope.external_pending_providers.length===0,[]);
const bindings=[];
for(let i=0;i<scope.modules.length;i++){
 const expected=scope.modules[i],body=load("pg_six18collector_source_"+expected.module),pin=G.textPin(body),mod=plan.modules[expected.module];
 check("source_pin_"+i,eq(pin,expected.source),pin);
 check("planned_source_"+i,mod.sha256===pin.sha256&&mod.bytes===pin.bytes&&eq(mod.imports,expected.imports),mod.path);
 check("endpoint_list_"+i,eq(mod.endpoints,expected.endpoints),mod.endpoints);
 const prints=[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),normalized=prints.map(n=>n.startsWith(expected.namespace+".")?n:expected.namespace+"."+n);
 check("print_count_"+i,prints.length===expected.endpoints.length,prints);
 check("print_names_"+i,eq(normalized,expected.endpoints),normalized);
 check("target_not_accepted_input_"+i,!dep.records[expected.module],expected.module);
 for(const imp of expected.imports)if(imp.startsWith("P196."))check("target_import_"+expected.module+"->"+imp,!!dep.records[imp]||plan.target_order.indexOf(imp)>=0&&plan.target_order.indexOf(imp)<i,{accepted:!!dep.records[imp],earlier_cohort:plan.target_order.indexOf(imp)});
 bindings.push({...expected,print_order:normalized,mathematics_not_reproved:true,compiled:false});
}
check("actual_frozen_fields_pending",["actual_source_commit","actual_source_tree","actual_bundle","actual_frozen_plan"].every(k=>term[k]===null),"Expected preparation plan is not an observed freeze tuple");
const baseRec=load("pg_six18collector_baseline_execution_record");
check("baseline_executed_success",baseRec.activation.head===cfg.baseline_head&&baseRec.activation.tree===cfg.baseline_tree&&baseRec.run===cfg.baseline_run&&baseRec.job===cfg.baseline_job&&baseRec.current_conclusion==="success",baseRec.activation);
check("producer_terminal_scope_matches",load("pg_six18collector_terminal").pending_modules===6&&load("pg_six18collector_terminal").pending_endpoints===18,load("pg_six18collector_terminal").status);
check("producer_log_consumed_archives_untouched",load("pg_six18collector_terminal").original_job_log_state==="CONSUMED_PERMANENTLY"&&load("pg_six18collector_terminal").original_artifact_state==="UNTOUCHED_ROOT_EXCLUSIVE_FIRST_COLLECTOR",null);
const contracts=JSON.parse(JSON.stringify(priorAPI.call_contracts));
contracts.main.original_conclusion="success";contracts.main.original_job_conclusion="success";contracts.main.download_order=term.actual_download_order;contracts.main.download_order_note="Ascending IDs: receipt17963103583 first, data17963746770 second. A first-archive failure can prevent the second acquisition.";
contracts.workflow.sparse_paths=[cfg.source_path];contracts.workflow.source_bytes=sp.bytes;contracts.workflow.source_sha256=sp.sha256;
const future={candidate_commit:null,activation_commit:null,run:null,job:null,original_collection_receipt:null,output_tree:null,actual_source_commit:null,actual_source_tree:null,actual_frozen_plan:null,actual_bundle:null,new_native_result:null};
const api={schema:"e8-six18-native9-derived625-first-source-collector-api-v1",status:"COMPLETE_STATIC_CONTRACT_ONLY_NOT_INVOKED",source:{path:cfg.source_path,...sp},workflow:{path:cfg.workflow,...wp},scope:term.scope,source_bindings:bindings,producer:term.producer,original_archives:term.artifacts,top_level_declarations:after,generic_declarations_exact:generic,nested_publishers:nested,archive_processing:{name:"archive_processing",start_utf16:ai,end_utf16:ai+arc.length,text:arc,...G.textPin(arc),whole_baseline_exact:true},call_contracts:contracts,resources:priorAPI.resources,archive_caps:priorAPI.archive_caps,source_collection_only:true,actual_freeze_validation_deferred_to_root:true,functions_invoked_by_author:[],future};
store("pg_six18collector_api",api);store("pg_six18collector_api_text",JSON.stringify(api,null,2)+"\n");
const inv={schema:"e8-six18-native9-derived625-first-source-collector-exact-inverses-v1",executed_baseline:{head:cfg.baseline_head,tree:cfg.baseline_tree,run:cfg.baseline_run,job:cfg.baseline_job},source:{before:G.textPin(old),after:sp,group_count:groups.length,groups,forward_and_reverse_full_bytes_verified:true},workflow:{before:G.textPin(oldWF),after:wp,group_count:wg.length,groups:wg,forward_and_reverse_full_bytes_verified:true},unchanged_generic_declarations:generic.map(({text,...x})=>x),unchanged_nested_publishers:nested.map(x=>({name:x.name,pin:G.textPin(x.current.text),exact:true})),archive_processing_pin:G.textPin(arc),algorithms_changed:[],limits_changed:[],conclusion_change:"Only two producer run/job conclusion assertions change failure to success."};
store("pg_six18collector_inverses",inv);store("pg_six18collector_inverses_text",JSON.stringify(inv,null,2)+"\n");
store("pg_six18collector_source_bindings",bindings);store("pg_six18collector_future",future);
return{checks:checks.length,failures:checks.filter(x=>x.status!=="PASS").length,source:sp,workflow:wp,api:G.textPin(load("pg_six18collector_api_text")),inverse:G.textPin(load("pg_six18collector_inverses_text"))};
}
function reviewHighRay28NativeActualSource(input,U) {
 const rows=[];const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
 const eq=(a,b)=>same(sort(a),sort(b));const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const check=(name,ok)=>rows.push({id:rows.length+1,name,pass:!!ok});
 const b=k=>input.files[k].body,j=k=>JSON.parse(b(k));
 for(const[k,a]of Object.entries(input.files))check("exact complete source body "+k,eq(U.rawIdentity(U.utf8Encode(a.body,16777216)),a.record));
 const r=b("reader"),p=b("producer"),s=j("scope"),t=j("template"),i=j("inactive"),c=j("contract"),recipe=j("recipe");
 check("exact selected native producer",input.files.producer.record.computed_git_blob==="97d26360f6dff4a2b0aa0c25a5feabac55300c01");
 check("exact selected scope",input.files.scope.record.computed_git_blob==="29da16565a641849f1e1d11c101d4722abe45d04");
 check("exact selected inactive",input.files.inactive.record.computed_git_blob==="8426941efc7459f40fd5f9c1f4159f53be9ec0d2");
 check("exact selected reader",input.files.reader.record.computed_git_blob==="45e07c6ff9c14d48b535798fc99fb02330e96601");
 check("template reader pin",eq(t.source_verifier,input.files.reader.record)&&t.source_entry==="verifyFoundationHighRay28Actual");
 check("template full literal scope",t.fixed_scope.body===b("scope")&&eq(t.fixed_scope.record,input.files.scope.record));
 check("template full literal inactive",t.fixed_binding_template.body===b("inactive")&&eq(t.fixed_binding_template.record,input.files.inactive.record));
 check("all22 current externals unobserved",Object.keys(t.external_expected).length===22&&Object.values(t.external_expected).every(v=>v===null));
 check("raw originals remain unobserved",t.raw_files===null);
 check("recipe22 matches template",eq(recipe.external_expected_required.slice().sort(),Object.keys(t.external_expected).sort()));
 check("source-only operation counters",Object.values(input.operations).every(v=>v===0));
 check("two modules full14+14",s.targets.length===2&&eq(s.targets.map(q=>q.full_statements.map(f=>f.explicit_arguments)),[[14],[14]]));
 check("exact sole Foundation dependency",s.targets.every(q=>eq(q.imports,["P196.Foundations.LychrelDigitSums"]))&&s.infrastructure.length===0);
 for(const[ti,q]of s.targets.entries()){
  const source=b(ti?"ray_source":"high_source"),audit=b(ti?"ray_audit":"high_audit"),f=q.full_statements[0];
  check("literal source pin "+q.module,eq(norm(q.source),input.files[ti?"ray_source":"high_source"].record));
  check("literal audit pin "+q.module,eq(norm(q.audit),input.files[ti?"ray_audit":"high_audit"].record));
  check("whole public header "+q.module,source.includes(f.public_header));
  check("whole imported full14 block "+q.module,audit.includes(f.full_block));
  check("all14 caller names "+q.module,f.argument_names.length===14&&f.arguments.length===14&&f.full_call===f.endpoint+" "+f.argument_names.join(" "));
  check("source/audit query correspondence "+q.module,eq(q.source_axiom_endpoints,q.endpoints)&&eq(q.audit_axiom_endpoints,q.endpoints)&&q.source_query_tokens.every(x=>source.includes("#print axioms "+x))&&q.endpoints.every(x=>audit.includes("#print axioms "+x)));
  check("unattempted new target "+q.module,q.prior_native_attempts===0&&q.source_native_acceptance===null);
 }
 const assertions=[
 ["fixed scope byte authentication",'hashText(input.fixed_scope.body,input.fixed_scope.record'],
 ["fixed binding byte authentication",'hashText(input.fixed_binding_template.body,input.fixed_binding_template.record'],
 ["historical Foundation schema preserved",'authority.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"'],
 ["other24 never restored",'other24_parent_objects_imported:0'],
 ["genuine binding original required",'hashText(e.component_binding_original.body,e.component_binding_original.record'],
 ["genuine copy original required",'hashText(e.foundation_copy_original.body,e.foundation_copy_original.record'],
 ["same execution binding",'same(binding[k],e[k],"External/current binding "+k)'],
 ["same execution copy",'same(copy[k],e[k],"External/current copy "+k)'],
 ["exact23 binding keyset",'keys(binding,Object.keys(inactive)'],
 ["exact30 copy keyset",'keys(copy,scope.foundation_copy_contract.required_fields'],
 ["literal three materialization paths",'keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]'],
 ["all paths independently bound",'same(binding[k],e.materialization_paths[k]'],
 ["externally authenticated physical carrier",'pinned(binding.current_carrier_record,e.current_carrier_expected'],
 ["current direct runtime exact",'pinned(copy.current_runtime_archive_record,scope.exact_runtime_zip_record'],
 ["historical compact provenance only",'pinned(copy.historical_compact_record,fa.compact_record,"Historical compact320 identity is provenance only")'],
 ["copy cannot confer native credit",'copy.native_acceptance_claimed===false'],
 ["original file map exact decoder bijection",'keys(input.raw_files,Object.keys(e.raw_file_records)'],
 ["all whole raw bytes reauthenticated",'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")'],
 ["all numeric tokens lossless",'U.parseLosslessJSON(U.utf8Decode(bytes))'],
 ["success requires native49",'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0'],
 ["native raw49 cap",'Object.keys(raw).length<=49'],
 ["source compile exact command",'[lean,...flags,"--root="+cwd,"-o",s.row.context_object,s.row.context_source]'],
 ["same-object replay command",'[checker,"-v",s.row.module]'],
 ["literal full imported audit command",'[lean,...flags,"--root="+cwd,s.row.context_audit]'],
 ["process start/result equality",'same(p[k],start[k],name+" original start/result "+k)'],
 ["strict environment",'env.LEAN_NUM_THREADS==="1" && env.KERNEL_REPLAY_JOBS==="1" && env.KERNEL_REPLAY_BATCH_SIZE==="1"'],
 ["strict8GiB default stack",'start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true'],
 ["strict timeout minimum",'cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0'],
 ["raw stdout/stderr joins",'pinned(p[k],rawPin(prefix+tail),name+" "+k+" raw join")'],
 ["clean process flags",'p.raw_streams_complete===true'],
 ["no residual group",'p.residual_group_after_leader_exit===false'],
 ["no unexpected warnings",'p.warning_seen===false'],
 ["only exact queried endpoints",'keys(out,row.endpoints'],
 ["standard axioms only",'list.every(x=>scope.allowed_axioms.includes(x))'],
 ["contiguous native prefix",'same(attempted,stageNames.slice(0,attempted.length)'],
 ["failed prefix requires separate admission",'attempt.completed_prefix_requires_separate_root_and_peer_admission===(attempt.failure!==null)'],
 ["full input/before epoch same",'same(si.context_before,r.context_before'],
 ["exact direct dependency epochs",'same(r.direct_dependency_objects[dep],r.context_before[dep.replace(/\\./g,"/")+".olean"]'],
 ["source hash in actual stage",'pinned(si.source,row.source'],
 ["audit hash in actual stage",'pinned(r.context_before[row.context_audit],row.audit'],
 ["stage/process exact original join",'same(r.process,p'],
 ["PASS requires real process/context",'p&&p.status==="PASS"&&r.process!==null&&r.context_after!==null&&r.error===null'],
 ["raw printed axioms match observed",'same(r.observed_axioms,printed(name,row)'],
 ["failed process NULL fields remain",'r.process===null&&r.context_after===null'],
 ["whole original stage reference",'pinned(ref.record,rawPin("stage-results/"+name+".json")'],
 ["compiler before required",'if (attempted.length) require(observedCompilers["before-native"]'],
 ["after compiler only after6passes",'attempted.length===6 && Object.values(stages).every(r=>r.status==="PASS")'],
 ["unchanged compiler full epoch",'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity'],
 ["Foundation validation copy original",'pinned(parent.current_copy_receipt_record,e.foundation_copy_original.record'],
 ["exact initial1/6",'keys(initial,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])]'],
 ["sequential full context epoch",'same(r.context_before,epoch'],
 ["new compile cannot overwrite accepted object",'require(!own(epoch,path)'],
 ["compile appends exactly one object",'keys(after,[...Object.keys(epoch),path]'],
 ["replay/audit preserve complete epoch",'same(r.context_after,epoch'],
 ["source/audit axiom maps agree",'same(stages[String(sr.number-2).padStart(2,"0")+"-compile"].observed_axioms,r.observed_axioms'],
 ["diagnostic accepted map requires whole triple",'triple.every(n=>stages[n]&&stages[n].status==="PASS")'],
 ["diagnostic accepted full14 statement",'same(f.full_statements,row.full_statements'],
 ["failure grants no new admission",'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"'],
 ["failure full-component admission false",'full_component_admission:false'],
 ["success exact two compilers",'keys(observedCompilers,["before-native","after-native"]'],
 ["success final epoch joins",'same(a.final_context_records,finalEpoch'],
 ["success final3/8",'Object.keys(finalEpoch).length===8&&Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===3'],
 ["final object exact compiled/replayed/audited epoch",'same(fresh.object,finalEpoch[row.context_object]'],
 ["literal full14 type and argument order",'same(fresh.full_statements,row.full_statements'],
 ["source observations accepted",'same(fresh.source_observed_axioms,stages[String(3*ti+1).padStart(2,"0")+"-compile"].observed_axioms'],
 ["full imported audit observations accepted",'same(fresh.observed_axioms,stages[auditName].observed_axioms'],
 ["attempt/acceptance accepted map same",'same(attempt.accepted_fresh_modules,a.fresh_modules'],
 ["attempt objects exact same final epoch",'same(attempt.present_fresh_objects[row.module],a.fresh_modules[row.module].object'],
 ["no automatic host admission",'full_host_or_archive_admission:false']
 ];
 for(const[name,fragment]of assertions)check(name,r.includes(fragment));
 check("unchanged prior0 and strict1200",eq(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&r.includes('same(prior,{attempts:0,wall_seconds:0,cpu_seconds:0}')&&r.includes('same(budget,{wall_seconds:1200,cpu_seconds:1200}'));
 check("acceptance costs strictly below caps",r.includes('checkCosts(a.native_costs,"Acceptance",true)')&&r.includes('label+" acceptance wall within1200",false,true')&&r.includes('label+" measured child CPU within1200",false,true'));
 check("producer exact matching acceptance status",p.includes('self.status = "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED"')&&r.includes('a.status==="HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED"'));
 check("producer exact failure status",p.includes('"FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE"')&&r.includes('attempt.status==="FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE"'));
 check("producer full triples before accepted map",p.indexOf('for kind in ("compile", "replay", "audit"):')<p.indexOf('self.accepted[row["module"]] ='));
 check("producer after compiler before full acceptance",p.indexOf('self.observed_compiler("after-native")')<p.indexOf('self.status = "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED"'));
 const failed=rows.filter(x=>!x.pass);
 return {schema:"p196-high-ray28-native-actual-focused-peer-checks-v1",status:failed.length?"FAIL_FOCUSED_SOURCE_REVIEW":"PASS_FOCUSED_NATIVE_ACTUAL_SOURCE_BOUNDARY",checks:rows.length,passed:rows.length-failed.length,failed:failed.length,failures:failed,results:rows,source_only:true,actual_reader_invocations:0,author_gate_replays:0,operations:input.operations};
}

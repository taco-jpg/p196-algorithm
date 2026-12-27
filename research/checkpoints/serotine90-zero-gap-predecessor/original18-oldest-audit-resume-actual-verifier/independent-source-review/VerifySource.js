function reviewOldestAuditActual19Source(I,U){
  const checks=[];
  const ok=(v,label)=>{if(!v)throw Error("Independent actual19 source: "+label);checks.push(label);};
  const norm=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  const ident=body=>U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const auth=(x,label)=>{ok(x&&typeof x.body==="string",label+" complete bytes");U.assertIdentity(ident(x.body),norm(x.record),label);checks.push(label+" exact identity");return x.body;};
  const has=(body,text,label)=>ok(body.includes(text),label);
  ok(I.schema==="p196-oldest-audit-actual19-independent-source-input-v1","Independent complete source schema");
  auth(I.utility,"Byte utility");
  const rawA=auth(I.author.complete_input,"Complete author input"),A=JSON.parse(rawA);
  const index=JSON.parse(auth(I.author.index,"Author index"));
  const authorChecks=JSON.parse(auth(I.author.checks,"Author source checks"));
  auth(I.author.checker,"Author source checker");
  auth(I.author.review,"Author review");auth(I.author.notes,"Author notes");
  for(const [key,value]of Object.entries(I.additional_interfaces))auth(value,"Additional literal interface "+key);
  for(const [key,value]of Object.entries(A.pool)){
    auth(value,"Complete pooled source "+key);ok(norm(value.record).computed_git_blob===key,"Pool key identity "+key);
  }
  const get=role=>{const row=A.selected.find(x=>x.role===role);ok(!!row,"Selected role "+role);const body=A.pool[row.body_ref];U.assertIdentity(norm(row.record),norm(body.record),"Selected "+role);return body;};
  const v=get("actual_verifier"),t=get("null_actual_input_template"),c=get("actual_output_contract");
  const V=v.body,T=JSON.parse(t.body),C=JSON.parse(c.body);
  ok(norm(v.record).computed_git_blob==="8ee6ee513ccfdb400e4a9c3b5ef9f1a05173fe9f","Exact selected native actual verifier");
  ok(norm(t.record).computed_git_blob==="a77790d7e79115491ebd6e6d89e29504465b72dd","Exact selected NULL template");
  ok(norm(c.record).computed_git_blob==="3c713d5fe778f6bd48f8163756993a91a77a2ef6","Exact selected contract");
  const P=Object.fromEntries(Object.entries(A.provenance).map(([k,r])=>[k,A.pool[r.body_ref]]));
  const native=P.native_controller.body,engine=P.native_engine.body,host=P.host_source.body;
  const scope=JSON.parse(P.native_scope.body),hostSpec=JSON.parse(P.host_scope.body),row=scope.targets[0],prior=scope.original356;
  const outerContract=JSON.parse(I.additional_interfaces.outer_control_contract.body);
  const nativeContract=JSON.parse(I.additional_interfaces.native_output_contract.body);
  for(const [name,pin]of Object.entries({native_controller:"6d494e5b926c8b71a9022448b24c38aebcb952fa",
    native_scope:"164b834247ad4e7163eb16ce0d80c6c763670dd0",host_source:"0308853b93a74551021aabdc33bf173dd85cb0d0",
    host_scope:"a9e8247264858468b771513e954f2660f15f9950",native_engine:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    native_exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91",native_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1"}))
    ok(norm(P[name].record).computed_git_blob===pin,"Reviewed literal producer "+name);
  ok(typeof Function(V+";return verifyOriginal18OldestAuditResumeActual;")()==="function","Native actual entry syntax only; not invoked");
  ok(!/\b(?:fetch|eval|spawn|execSync|readFileSync|writeFileSync)\s*\(/.test(V)&&!/\b(?:tools\.|process\.env|Deno\.|Bun\.)/.test(V),"No provider, native, environment or filesystem action in verifier");
  ok(index.source_gate.check_count===222&&authorChecks.check_count===222,"Frozen author222 result");
  ok(I.author_reproduction.status==="EXACT_SAVED_SOURCE_INPUT_REPRODUCTION_ONCE"&&I.author_reproduction.checks===222,"One independent exact author source reproduction recorded");
  U.assertIdentity(norm(I.author_reproduction.result_record),norm(I.author.checks.record),"Exact author result joined");
  checks.push("Author reproduction exact result bytes");
  ok(I.author_reproduction.actual_verifier_invocations===0&&I.author_reproduction.decoder_invocations===0&&I.author_reproduction.old_suite_invocations===0,"Author source reproduction invoked no actual, decoder or old suite");
  const recovered={};
  for(const key of I.published_inverse_recovery.object_key_order)
    recovered[key]=key==="pool"?Object.fromEntries(I.published_inverse_recovery.pool_key_order.map(h=>[h,A.pool[h]])):A.inverse[key];
  const inverseRaw=JSON.stringify(recovered,null,I.published_inverse_recovery.indent)+(I.published_inverse_recovery.terminal_newline?"\n":"");
  U.assertIdentity(ident(inverseRaw),norm(I.published_inverse_recovery.record),"Complete published inverse recovered exactly");
  checks.push("Complete published inverse exact bytes");
  ok(recovered.pair_count===3&&recovered.stage_count===6&&recovered.position_count===6,"Three complete pairs and six source stages");
  let stages=0,positions=0;
  for(const pair of recovered.pairs){
    let body=A.pool[pair.before.body_ref].body;
    U.assertIdentity(ident(body),norm(pair.before.record),"Inverse before "+pair.role);
    for(const st of pair.stages){
      const before=body;U.assertIdentity(ident(body),norm(st.before_record),"Stage before "+st.label);
      let displacement=0,lastEnd=-1;const undo=[];
      for(const pos of st.positions){
        const old=A.pool[pos.before_ref].body,next=A.pool[pos.after_ref].body;
        ok(Number.isSafeInteger(pos.offset)&&pos.offset>=lastEnd&&body.slice(pos.offset,pos.offset+old.length)===old,"Exact positioned span "+pair.role+" "+st.label);
        undo.push({offset:pos.offset+displacement,old:next,next:old});displacement+=next.length-old.length;lastEnd=pos.offset+old.length;
      }
      for(const pos of [...st.positions].reverse()){const old=A.pool[pos.before_ref].body,next=A.pool[pos.after_ref].body;body=body.slice(0,pos.offset)+next+body.slice(pos.offset+old.length);}
      U.assertIdentity(ident(body),norm(st.after_record),"Stage after "+st.label);
      let reverse=body;for(const pos of undo.reverse()){ok(reverse.slice(pos.offset,pos.offset+pos.old.length)===pos.old,"Exact reverse span "+pair.role);reverse=reverse.slice(0,pos.offset)+pos.next+reverse.slice(pos.offset+pos.old.length);}
      ok(reverse===before,"Complete stage reverse "+pair.role+" "+st.label);
      stages++;positions+=st.positions.length;
    }
    ok(body===A.pool[pair.after.body_ref].body,"Complete selected after body "+pair.role);
  }
  ok(stages===6&&positions===6,"All six forward and reverse source stages retained");
  const publication=new Map([
    [norm(v.record).computed_git_blob,v.body],[norm(t.record).computed_git_blob,t.body],[norm(c.record).computed_git_blob,c.body],
    [norm(I.published_inverse_recovery.record).computed_git_blob,inverseRaw],
    [norm(I.author.checker.record).computed_git_blob,I.author.checker.body],
    [norm(I.author.complete_input.record).computed_git_blob,I.author.complete_input.body],
    [norm(I.author.checks.record).computed_git_blob,I.author.checks.body],
    [norm(I.author.review.record).computed_git_blob,I.author.review.body],[norm(I.author.notes.record).computed_git_blob,I.author.notes.body]
  ]);
  ok(index.publication.length===9&&new Set(index.publication.map(x=>x.path)).size===9,"All nine listed author publication paths");
  for(const item of index.publication){const raw=publication.get(norm(item.record).computed_git_blob);ok(typeof raw==="string","Complete publication body "+item.role);U.assertIdentity(ident(raw),norm(item.record),"Publication "+item.path);}
  ok(A.reused_blocks.length===4,"Four literal reviewed primitive blocks");
  for(const block of A.reused_blocks){
    ok(P.baseline_verifier.body.slice(block.baseline_offset,block.baseline_offset+block.body.length)===block.body&&
      V.slice(block.selected_offset,block.selected_offset+block.body.length)===block.body,"Exact reused "+block.name+" primitive");
    U.assertIdentity(ident(block.body),norm(block.record),"Primitive "+block.name);
  }
  ok(scope.targets.length===1&&scope.infrastructure.length===0&&row.full_statements.length===1&&row.full_statements[0].explicit_arguments===18,"One unchanged full18 endpoint and no infrastructure rerun");
  ok(row.source.git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&row.audit.git_blob==="6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea"&&prior.compiled_replayed_object.git_blob==="3840a85245f47c491d7218bfc60d121015e8277a","Exact source, corrected audit and original compiled object");
  ok(prior.compiled_replayed_object.bytes===14029144&&scope.counts.new_object_files===0,"Original object retained without new compilation");
  ok(eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(scope.prior_native_costs,{wall_seconds:1000,cpu_seconds:894}),"Unchanged group1200 and one prior1000/894 charge");
  ok(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.threads===1,"Nominal1800, audit60, cleanup3,8GiB and one thread retained");
  const originalPairTags=[
    ['same(oldCompile.context_after,oldReplay.context_before','Original compile to replay full epoch'],
    ['same(oldReplay.context_before,oldReplay.context_after','Original same-object replay epoch'],
    ['same(oldReplay.context_after,oldFailed.context_before','Original failed-audit before epoch'],
    ['oldFailed.process===null&&oldFailed.context_after===null&&oldFailed.observed_axioms===null','Failed09 NULLs retained'],
    ['pinned(originalEpoch[row.context_object],prior.compiled_replayed_object','Exact original object byte pin'],
    ['pinned(originalEpoch[row.context_source],row.source','Exact original source byte pin'],
    ['pinned(originalEpoch[row.context_audit],prior.failed_audit','Exact original rejected audit byte pin'],
    ['oldPrints.length===1','One genuine original source axiom observation'],
    ['same({[oldPrints[0].endpoint]:[...oldPrints[0].axioms].sort()},oldCompile.observed_axioms','Original raw source axiom equality'],
    ['oldReplay.observed_axioms===null','No invented official replay axiom observation'],
    ['["-o",row.context_object,row.context_source]','Original official compile command'],
    ['["-v",row.module]','Original official same-object replay command'],
    ['["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]','Original strict flags'],
    ['!own(historical,"compiler-after-native.json")&&!own(historical,"original18-remaining3-acceptance.json")','No fabricated historical successful completion'],
    ['execution,{...prior.execution,terminal_outcome:"FAILURE"}','Historical terminal failure tuple']
  ];
  for(const [text,label]of originalPairTags)has(V,text,label);
  ok((V.match(/execution,\{\.\.\.prior\.execution,terminal_outcome:"FAILURE"\}/g)||[]).length===2,"Both complete authored authority tuples preserve FAILURE");
  has(V,'textBytes(input.historical_authority.root,rootPin,"pinned authored final Root356",true)',"Authenticated authored Root wrapper has distinct JSON parser");
  has(V,'textBytes(input.historical_authority.peer,peerPin,"pinned authored independent356",true)',"Authenticated authored peer wrapper has distinct JSON parser");
  has(V,'U.parseLosslessJSON(U.utf8Decode(bytes)).value',"Genuine original native JSON remains lossless");
  has(V,'const parsed=U.parseLosslessJSON(U.utf8Decode(bytes))',"Current native JSON remains lossless");
  has(V,'keys(input.historical_original356,scope.original_files.map(x=>x.member)',"All64 exact historical originals required");
  ok(Object.keys(T.historical_original356).length===64&&scope.original_files.length===64,"Complete immutable original64 available in template");
  const expectedExternal=["host_controller_record","host_run_binding_record","host_source_review","host_actual_output_review","original_job_log_record","decoder_record","binding_decoder_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","runner_temp","os_defpath","root_component_binding","effective_component_binding","raw_file_records","terminal_outcome","whole_current356_authenticated"];
  ok(eq(Object.keys(T.external_expected).sort(),expectedExternal.sort())&&Object.values(T.external_expected).every(x=>x===null)&&Object.keys(T.raw_files).length===0,"All21 current externally authenticated slots NULL and no current fixture");
  has(V,'e.whole_current356_authenticated===true',"Whole356 authentication must come from current outer evidence");
  has(V,'e.source_commit!==prior.execution.source_commit&&e.run_id!==prior.execution.run_id&&e.job_id!==prior.execution.job_id',"Current audit execution differs from original356");
  has(V,'e.root_component_binding.body===e.effective_component_binding.body',"Both separate current bindings must be byte-identical");
  has(V,'root.root_input_review===e.host_source_review',"Current native binding tied to Root host source review");
  has(V,'same(root.parent_execution,prior.execution',"Current binding exact historical provenance");
  has(V,'pinned(root.parent_root_admission_record,rootPin',"Current binding genuine Root356 identity");
  has(V,'pinned(root.parent_independent_review_record,peerPin',"Current binding genuine peer356 identity");
  has(V,'binding.input_root===e.runner_temp+"/"+host.paths.materialized_input_directory',"Exact direct input root");
  has(V,'binding.runtime_root===e.runner_temp+"/"+host.paths.runtime_directory',"Exact direct runtime root");
  has(V,'binding.whole_current_carrier_custody===e.runner_temp+"/"+host.paths.output_directory+"/"+host.paths.archive',"Exact whole356 custody path");
  has(V,'const cwd=e.runner_temp+"/p196-original18-oldest-audit-resume/context"',"Exact current native working directory");
  ok(eq(C.separate_bindings,hostSpec.host_binding_export)&&eq(C.separate_bindings.members,outerContract.binding_stream.members)&&C.separate_bindings.prefix===outerContract.binding_stream.prefix,"Native actual contract and separate outer binding protocol agree");
  const expected=["attempt-result.json","compiler-after-native.json","compiler-before-native.json","oldest-audit-resume-acceptance.json","oldest-audit-resume-parent-validation.json","stage-inputs/01-audit.json","stage-results/01-audit.json","stages/01-audit/process-result.json","stages/01-audit/started.json","stages/01-audit/stderr.bin","stages/01-audit/stdout.bin","stages/compiler-after-native/process-result.json","stages/compiler-after-native/started.json","stages/compiler-after-native/stderr.bin","stages/compiler-after-native/stdout.bin","stages/compiler-before-native/process-result.json","stages/compiler-before-native/started.json","stages/compiler-before-native/stderr.bin","stages/compiler-before-native/stdout.bin"].sort();
  ok(C.native_raw.success_file_count===19&&eq(C.native_raw.success_members.slice().sort(),expected),"Exact current success19 native set");
  ok(eq(nativeContract.success_raw_members.slice().sort(),expected)&&eq(outerContract.native_stream.success_members.slice().sort(),expected),"Both independent producer contracts agree on native19");
  ok(!expected.some(n=>n.includes("component-binding"))&&C.separate_bindings.maximum_files===2,"Two host binding originals stay outside native19");
  has(V,'if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0',"Success rejects any missing prospective native member");
  has(V,'expectedSuccess.includes(name)',"No unexpected current native members");
  has(V,'keys(input.raw_files,Object.keys(e.raw_file_records)',"Current native map joins complete external decoder map");
  has(V,'part.offset===offset',"Canonical raw parts are contiguous");
  has(V,'offset===p.bytes',"Canonical raw parts complete exact file length");
  has(V,'U.assertIdentity(U.rawIdentity(bytes),p,label+" whole bytes")',"Every complete current original byte identity authenticated");
  const producerPairs=[
    ['self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")','"01-audit":[lean,...flags,"--root="+cwd,row.context_audit]','Exactly one current imported audit'],
    ['"status": "EXACT_ORIGINAL34_89_RESTORED_WITH_ONLY_TWO_OPEN_AUDIT_REPAIR"','parentValidation.status==="EXACT_ORIGINAL34_89_RESTORED_WITH_ONLY_TWO_OPEN_AUDIT_REPAIR"','Exact parent-validation status'],
    ['"original_stage08_context": self.original_epoch','same(parentValidation.original_stage08_context,originalEpoch','Complete old epoch separately retained'],
    ['"restored_context_records": self.initial_context','checkEpoch(restored,revised','New restored epoch has exact byte projection'],
    ['"restored_objects": 34, "restored_context_files": 89','parentValidation.restored_objects===34&&parentValidation.restored_context_files===89','Exact restored34/89'],
    ['"whole_current356_record": self.carrier_record','fingerprint(wholeCarrier,"Whole current356 carrier",prior.archive_record.bytes)','Whole356 fingerprint and full bound'],
    ['"audit_replacement": {"before": s["original356"]["failed_audit"]','same(parentValidation.audit_replacement,{before:prior.failed_audit,after:nativePin(row.audit),public_type_changed:false,compiled_source_changed:false}','Only two-open audit repair'],
    ['self.observed_compiler("before-native")','keys(observedCompilers,["before-native","after-native"]','Both current compiler observations required for success'],
    ['self.observed_compiler("after-native")','same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity','Same exact compiler epoch before/after'],
    ['"completed_full_endpoint_count": 1','acceptance.completed_full_endpoint_count===1','One completed endpoint'],
    ['"completed_explicit_arguments": 18','acceptance.completed_explicit_arguments===18','Full18 argument count'],
    ['"final_context_objects": 34, "final_context_files": 89','acceptance.final_context_objects===34&&acceptance.final_context_files===89','Final34/89'],
    ['"final_context_records": final','same(acceptance.final_context_records,restored','Final epoch equals restored epoch'],
    ['"original_batch_failure_preserved": True','acceptance.original_batch_failure_preserved===true','Original batch failure never promoted'],
    ['"original_object": self.scope["original356"]["compiled_replayed_object"]','pinned(completed.original_object,prior.compiled_replayed_object','Original object pin retained'],
    ['"original_compile_record": self.scope["original356"]["original_compile"]','pinned(completed.original_compile_record,prior.original_compile','Original compile receipt retained'],
    ['"original_replay_record": self.scope["original356"]["original_replay"]','pinned(completed.original_replay_record,prior.original_replay','Original replay receipt retained'],
    ['"current_audit_record": self.stage_records[0]["record"]','pinned(completed.current_audit_record,rawPin("stage-results/01-audit.json")','Current exact audit receipt joined'],
    ['"full_statements": row["full_statements"]','same(completed.full_statements,row.full_statements','Full literal public18 statement retained'],
    ['"trace": None','completed.trace===null','No new synthetic trace']
  ];
  for(const [left,right,label]of producerPairs){has(native,left,label+" producer");has(V,right,label+" verifier");}
  const currentChecks=[
    ['start.schema==="p196-original18-owned-stage-start-v1"','Exact process-start schema'],
    ['p.schema==="p196-original18-owned-stage-result-v1"','Exact process-result schema'],
    ['same(p[k],start[k],name+" original start/result "+k)','Full original start/result correspondence'],
    ['same(start.command,commands[name]','Exact audit/compiler commands'],
    ['start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true','8GiB and unchanged default stack'],
    ['start.cpu_affinity.length===1','One CPU'],
    ['availableGroupWall=200,availableGroupCPU=306','Prior-inclusive available ceilings200/306'],
    ['const cap=name.startsWith("compiler-")?30:name.endsWith("-audit")?60:1800','Compiler30/audit60 native bounds'],
    ['cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0','Actual timeout min matches producer'],
    ['pinned(p[k],rawPin(prefix+tail)','Complete original stdout/stderr joins'],
    ['p.raw_streams_complete===true','Complete raw streams required for pass'],
    ['p.warning_seen===false','Warnings-as-errors retained'],
    ['same(c.process,p,"Compiler embedded/separate process")','Compiler embedded/raw process identity'],
    ['c.lean_identity.sha256===scope.runtime.lean_sha256','Exact R95 compiler SHA'],
    ['U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version','Strict compiler stdout version'],
    ['keys(stage.direct_dependency_objects,row.imports','All exact direct imports retained'],
    ['same(stage.context_after,restored','Audit cannot mutate source/object/context'],
    ['same(observedAxioms,oldCompile.observed_axioms','New audit axioms equal original compile observations'],
    ['same(completed.object,restored[row.context_object]','Completion uses same restored object epoch']
  ];
  for(const [text,label]of currentChecks)has(V,text,label);
  has(engine,'timeout = min(wall, stage_limit)',"Inherited process timeout formula literal");
  has(engine,'FLAGS, "--root=" + str(self.context), row["context_audit"]',"Inherited strict imported-audit command literal");
  has(engine,'require(after == before, "Imported audit changed objects or source bytes")',"Inherited same-epoch audit protection literal");
  has(V,'numericLexeme(oldCosts[key])===text',"Original measured cost decimal tokens remain exact");
  has(V,'(n+d-1n)/d===BigInt(debit)',"Exact conservative cumulative ceilings derived without truncation");
  has(V,'same(c.conservative_prior_debit,scope.prior_native_costs',"Exactly one prior1000/894 debit");
  has(V,'a===debit+b',"Current Python binary64 charge arithmetic matched");
  has(V,'same(c.unchanged_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800}',"Nominal aggregate caps retained");
  has(V,'same(c.cumulative_group_caps,{wall_seconds:1200,cpu_seconds:1200}',"Stricter cumulative group retained");
  has(V,'between(c.cumulative_charged_wall_seconds,0,1200,label+" complete wall group",false,true)',"Success wall charge remains strictly within1200");
  has(V,'between(c.cumulative_charged_cpu_seconds,0,1200,label+" complete CPU group",false,true)',"Success CPU charge remains strictly within1200");
  has(V,'c.prior_debit_is_measurement===false&&c.prior_completed_child_cpu_is_measured===true',"Conservative debit distinguished from measured CPU");
  has(V,'cmp(acceptedCosts.current_attempt_wall_seconds,costs.current_attempt_wall_seconds)<=0',"Completion cost precedes closing attempt cost");
  has(V,'cmp(acceptedCosts.current_measured_child_cpu_seconds,costs.current_measured_child_cpu_seconds)<=0',"Completion CPU precedes closing attempt CPU");
  const failAt=V.indexOf('if(e.terminal_outcome==="FAILURE"){'),successAt=V.indexOf('require(stage&&stage.status==="PASS"&&observedAxioms&&restored&&wholeCarrier');
  ok(failAt>=0&&successAt>failAt,"Explicit partial/failure branch precedes success admission gates");
  const failure=V.slice(failAt,successAt);
  has(failure,'candidate_completed_endpoint_count:0',"Partial/failure endpoint credit is zero");
  has(failure,'root_full18_admission:false',"Partial/failure grants no Root admission");
  has(failure,'missing_success_members:missingSuccess',"Missing genuine members remain visible");
  has(failure,'success_receipt_present:own(values,acceptancePath)',"Present completion receipt is reported without promotion on outer failure");
  has(V,'attempt.raw_export_errors.length===0&&missingSuccess.length===0',"Success rejects exporter errors or missing originals");
  has(V,'candidate_completed_endpoint_count:1',"Successful native match yields only one candidate endpoint");
  has(V,'MATCHED_OLDEST_FULL18_AUDIT_ONLY_ORIGINALS_PENDING_ROOT_HOST_ADMISSION',"Native match remains pending Root admission");
  has(V,'object_bytes_acquired_by_verifier:false',"No claim to have downloaded object bytes");
  has(V,'provider_or_archive_requests_by_verifier:0',"No current provider or archive action");
  ok(C.native_raw.limits.generic_decoder_file_bytes===8388608&&C.native_raw.limits.native_stream_bytes===16777216&&C.native_raw.qualification.includes("stricter"),"Stricter unchanged decoder8MiB bound is explicit");
  ok(C.operations.actual_verifier_invocations===0&&C.operations.synthetic_fixture_invocations===0&&C.operations.decoder_invocations===0,"No author current or synthetic actual run");
  ok(Object.values(I.operations).every(x=>x===0)&&I.current_execution===null&&I.current_original_log===null&&I.current_native_acceptance===null,"Independent review remains source-only");
  ok(I.reviewer_disclosure.includes("authored the selected outer host")&&I.reviewer_disclosure.includes("did not author this native19 actual verifier"),"Prior outer-host authorship disclosed");
  return {schema:"p196-oldest-audit-actual19-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_NO_CURRENT_INVOCATION",check_count:checks.length,checks,
    reviewed_author_index:I.author.index.record,selected:{verifier:v.record,template:t.record,contract:c.record},complete_inverse:I.published_inverse_recovery.record,
    author222_reproduced_once:true,scope:{native_success_originals:19,separate_bindings:2,full_endpoints:1,explicit_arguments:18,current_source_compiles:0,current_replays:0,current_audits:1,context_objects:34,context_files:89},
    source_correction_requested:false,actual_or_synthetic_verifier_invocations:0,decoder_invocations:0,old_actual_or_math_suite_invocations:0,provider_requests:0,native_runs:0,ref_changes:0,
    limitation:"Static complete-source/interface review only. All current actual authority and raw originals remain unbound; no current native endpoint is admitted."};
}

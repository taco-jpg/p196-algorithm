/* Independent source/data review only. No actual-reader, decoder, fixture, native, provider, archive or historical-gate invocation. */
function reviewFoundation222NativeActualSource(R, W, U) {
  const checks=[];
  const ok=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const same=(a,b,m)=>ok(U.equalLosslessValues(a,b),m);
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const git=r=>pin(r).computed_git_blob;
  const id=(a,b,m)=>{U.assertIdentity(pin(a),pin(b),m);checks.push(m);};
  const auth=(w,m)=>{ok(w&&typeof w.body==="string"&&w.record,m+" complete body");id(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,m+" whole bytes");return w.body;};
  const json=(w,m)=>JSON.parse(auth(w,m));
  const has=(s,t,m)=>ok(s.includes(t),m);
  const sorted=x=>[...x].sort();
  const unique=x=>new Set(x).size===x.length;
  ok(R.schema==="p196-foundation222-native-actual-independent-source-input-v1","Exact independent source-input schema");
  const M=json(R.author_input_manifest,"Author input manifest");
  id(R.author_source_input_record,M.whole,"Same recovered author whole-input identity");
  id(W.record,M.whole,"Exact recovered author input");
  const I=JSON.parse(auth(W,"Recovered author source input"));
  const IDX=json(R.author_index,"Author index"),AR=json(R.author_review,"Author review"),AC=json(R.author_checks,"Saved author944 result");
  auth(R.author_checker,"Saved author checker not invoked");
  auth(R.author_input_loader,"Saved assembly-only input loader");
  id(R.author_input_loader.record,M.loader.record,"Selected nine-part loader");
  id(R.author_checker.record,IDX.source_gate.checker,"Saved author checker/index join");
  id(R.author_checks.record,IDX.source_gate.checks,"Saved author checks/index join");
  id(R.author_review.record,IDX.author_review,"Whole author review/index join");
  ok(AC.check_count===944&&AC.checks.length===944&&AC.status==="PASS_SOURCE_DATA_FULL_INVERSE_AND_LITERAL_PRODUCER_INTERFACE","Reuse complete first author944 evidence without invocation");
  ok(AR.source_gate.entry_invocations===1&&AR.source_gate.check_count===944,"Author invocation count remains historical one");
  const V=json(I.inverse,"Complete four-pair inverse");
  same(V.counts,{pairs:4,stages:59,positions:92,complete_pooled_bodies:63},"Literal complete inverse dimensions");
  ok(Object.keys(V.pool).length===63&&Object.keys(I.support_pool).length===25,"All source-pool and support bodies present");
  const P={};
  for(const group of [V.pool,I.support_pool])for(const[k,w]of Object.entries(group)){
    auth(w,"Whole pooled body "+k);ok(git(w.record)===k,"Pool key is exact Git identity "+k);
    if(P[k])same(P[k],w,"Duplicate pool identity agrees "+k);P[k]=w;
  }
  const body=r=>{ok(P[git(r)],"Required pooled body "+git(r));id(P[git(r)].record,r,"Required pooled identity "+git(r));return P[git(r)].body;};
  const roles=I.roles;
  const selectedPins={reader:"26cb58799bab362e83bacca7d63fb1343211141a",template:"eaf7e5abb5a018063a776c2e9d406aa15a599b0b",contract:"3295d2edf15a3c9fe383531998edc9cf24ac5c15",recipe:"cbb48b502cc597a4f208aa1d409237610ce50471",controller:"50067bd6c35de6beadc3ed04a071ecc75c6b1fe6",scope:"bf0975316d0cfc0959c9e832cc52e64a631d9669",inactive:"c71a4696ffdc502f3244fb5736539d478ae2ab1b",api:"c54a86fd3a6c754c67bef3a28272c9fe4577454d",outputContract:"467c113d6c19f82ea5e057b2701f27b016e7f6e5",producerIndex:"9170751d54621bc8f20aab9a247b7930284eebb1",producerAuthorReview:"8025f5c02113828b58e832bb4a3fc19cf0ade67f",utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"};
  for(const[k,g]of Object.entries(selectedPins)){ok(git(roles[k])===g,"Frozen selected role "+k);body(roles[k]);}
  id(R.utility.record,roles.utility,"Same frozen byte utility");auth(R.utility,"Byte utility source");
  for(const k of ["reader","template","contract","recipe"]){id(R.selected[k],roles[k],"Independent/current selected "+k);id(M.selected[k],roles[k],"Manifest/current selected "+k);}
  let stages=0,positions=0;
  for(const pair of V.pairs){
    let current=body(pair.before);ok(pair.stages.length>0,"Nonempty inverse chain "+pair.role);
    for(const st of pair.stages){
      stages++;same(current,body(st.before),"Forward predecessor "+pair.role+" stage"+st.stage);
      let cursor=0,out="",priorAfter=0;
      for(const p of st.positions){
        positions++;
        ok(Number.isSafeInteger(p.before_offset)&&p.before_offset>=cursor&&p.before_offset<=current.length,"Ordered original span "+positions);
        same(current.slice(p.before_offset,p.before_offset+p.removed.length),p.removed,"Exact removed span "+positions);
        out+=current.slice(cursor,p.before_offset);
        ok(p.after_offset===out.length&&p.after_offset>=priorAfter,"Exact successor offset "+positions);
        ok(U.utf8Encode(current.slice(0,p.before_offset),33554432).length===p.before_utf8_offset,"Original UTF8 span offset "+positions);
        ok(U.utf8Encode(out,33554432).length===p.after_utf8_offset,"Successor UTF8 span offset "+positions);
        out+=p.inserted;cursor=p.before_offset+p.removed.length;priorAfter=p.after_offset+p.inserted.length;
      }
      out+=current.slice(cursor);same(out,body(st.after),"Complete forward source "+pair.role+" stage"+st.stage);
      let reverse="",tail=0;
      for(const p of st.positions){same(out.slice(p.after_offset,p.after_offset+p.inserted.length),p.inserted,"Exact inverse span "+pair.role+" stage"+st.stage);reverse+=out.slice(tail,p.after_offset)+p.removed;tail=p.after_offset+p.inserted.length;}
      reverse+=out.slice(tail);same(reverse,current,"Complete inverse source "+pair.role+" stage"+st.stage);
      current=out;
    }
    same(current,body(pair.after),"Exact selected inverse endpoint "+pair.role);
    id(pair.after,roles[pair.role],"Inverse/current role "+pair.role);
    id(pair.before,roles["donor_"+pair.role],"Inverse/donor role "+pair.role);
  }
  ok(stages===59&&positions===92,"All59 stages and92 positions reconstructed in both directions");
  const s=body(roles.reader),d=body(roles.donor_reader),controller=body(roles.controller);
  const T=JSON.parse(body(roles.template)),C=JSON.parse(body(roles.contract)),Q=JSON.parse(body(roles.recipe)),S=JSON.parse(body(roles.scope)),B=JSON.parse(body(roles.inactive)),API=JSON.parse(body(roles.api)),O=JSON.parse(body(roles.outputContract));
  new Function(s);
  checks.push("Selected JavaScript parses; its function body is not invoked");
  ok((s.match(/function verifyFoundation222Actual\s*\(/g)||[]).length===1,"One exact selected reader entry");
  ok(!s.includes("Foundation177")&&!s.includes("foundation177")&&!s.includes("const ng7="),"No stale donor cohort or NG7 selector in selected reader");
  ok(I.unchanged_reader_segments.length===6,"Six explicitly retained reviewed primitive segments");
  for(const seg of I.unchanged_reader_segments){
    auth({body:seg.body,record:seg.record},"Retained source segment "+seg.name);
    same(d.slice(seg.donor_start,seg.donor_start+seg.body.length),seg.body,"Exact reviewed donor segment "+seg.name);
    ok(s.includes(seg.body),"Same selected retained segment "+seg.name);
  }
  const runtime={};for(const row of I.runtime_files){ok(!runtime[row.path],"Unique producer path "+row.path);runtime[row.path]=body(row.record);}
  ok(Object.keys(runtime).length===19,"Exact nineteen producer runtime files");
  same(runtime["foundation222.py"],controller,"Literal selected controller");
  same(runtime["scope.json"],body(roles.scope),"Literal selected scope");
  same(runtime["run-binding.inactive.json"],body(roles.inactive),"Literal selected inactive binding");
  const engine=runtime["helpers/standalone_gate.py"],exporter=runtime["helpers/export_stage_bytes.py"];
  ok(engine&&exporter,"Both literal process/export engines are supplied");
  const external=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
  same(Object.keys(T.external_expected),external,"Exact22-field current external bridge");
  ok(external.every(k=>T.external_expected[k]===null)&&T.raw_files===null,"Every external and raw_files remains NULL");
  same(Q.external_expected_required,external,"Recipe exact22 fields");
  same(C.external_expected.required_fields,external,"Contract exact22 fields");
  ok(C.external_expected.field_count===22,"Contract external field count");
  id(T.source_verifier,roles.reader,"Template pins selected reader");
  same(T.source_entry,"verifyFoundation222Actual(input,U)","Template exact entry");
  for(const[k,r]of Object.entries({fixed_scope:roles.scope,fixed_binding_template:roles.inactive,fixed_foundation_authority:S.foundation_authority.record,fixed_admitted25_root:S.foundation_authority.root_admission_record,fixed_admitted25_peer:S.foundation_authority.independent_review_record})){
    id(T[k].record,r,"Fixed original wrapper "+k);auth(T[k],"Fixed original body "+k);
  }
  same(JSON.parse(T.fixed_scope.body),S,"Template scope complete original");
  same(JSON.parse(T.fixed_binding_template.body),B,"Template binding complete original");
  for(const k of ["current_execution","current_originals","current_host_source","current_carrier","current_admission"])ok(C[k]===null,"Unobserved contract "+k);
  for(const k of ["future_host_framing","future_separate_decoder","current_execution","current_input","current_result"])ok(Q[k]===null,"Unobserved recipe "+k);
  for(const k of ["host_producer_record","host_binding_export_prefix","host_binding_export_schema","transfer_ids","separate_decoder_record"])ok(C.separate_host_originals[k]===null,"Unknown outer contract remains NULL "+k);
  const arities=[[32,15,19,29,30,20,20],[29,28]],modules=["P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts","P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched"];
  same(S.targets.map(t=>t.module),modules,"Exact two-module order");
  same(S.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),arities,"Exact nine full caller arities");
  ok(arities.flat().reduce((a,b)=>a+b,0)===222&&S.counts.explicit_arguments===222&&S.counts.new_full_endpoints===9,"Nine endpoints and222 arguments");
  same(C.targets,S.targets,"Complete contract target rows match pinned producer");
  same(C.scope.full_argument_arities,arities,"Contract full arities");
  same(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Fresh222 prior0");
  same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One1200 wall/CPU group");
  same(C.scope.prior_native_costs,S.prior_native_costs,"Contract prior0");
  same(C.scope.native_group_caps,S.native_group_caps,"Contract cumulative caps");
  same(C.scope.limits,S.limits,"All exact resource bounds");
  ok(S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.per_audit_wall_seconds===60&&S.limits.compiler_version_wall_seconds===30,"8GiB one CPU and bounded audit/compiler");
  same(S.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Literal ordinary axiom allowlist");
  for(const[ti,t]of S.targets.entries()){
    const source=runtime[t.source.path],audit=runtime[t.audit.path];
    ok(typeof source==="string"&&typeof audit==="string","Whole selected source/audit "+ti);
    same(t.imports,["P196.Foundations.LychrelDigitSums"],"Foundation-only direct imports "+ti);
    same(t.source_axiom_endpoints,t.endpoints,"All source endpoint queries "+ti);
    same(t.audit_axiom_endpoints,t.endpoints,"All full imported-audit queries "+ti);
    same(t.source_query_tokens.map(x=>t.module+"."+x),t.endpoints,"Short source tokens resolve exactly "+ti);
    ok(t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&t.source_query_tokens.length===[7,2][ti],"All-public observation status "+ti);
    same(t.audit_example_arities,arities[ti],"Exact imported-audit arities "+ti);
    ok(t.prior_native_attempts===0&&t.source_native_acceptance===null,"No invented prior current module acceptance "+ti);
    same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),t.imports,"Literal source import "+ti);
    same([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module],"Literal imported audit "+ti);
    same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.source_query_tokens,"Exact source query tokens "+ti);
    same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),t.audit_axiom_endpoints,"Exact full audit queries "+ti);
    for(const f of t.full_statements){
      ok(f.argument_names.length===f.explicit_arguments&&f.arguments.length===f.explicit_arguments,"Full argument list length "+f.endpoint);
      ok(audit.includes(f.full_block),"Unchanged complete imported caller "+f.endpoint);
      ok(source.includes(f.public_header),"Unchanged public interface "+f.endpoint);
    }
  }
  ok(S.future_current_execution===null&&S.future_carrier_authority===null&&S.future_foundation_copy===null,"Producer future input authority remains NULL");
  same(Object.keys(B),API.binding.keys,"Exact native23 binding keys");
  ok(Object.keys(B).length===23&&API.binding.current_null_fields.length===14&&API.binding.current_null_fields.every(k=>B[k]===null),"Native23 with fourteen NULL execution/materialization fields");
  same(C.separate_host_originals.binding_fields,API.binding.keys,"Actual contract binding23");
  same(C.separate_host_originals.copy_contract,API.copy_contract,"Actual contract complete copy30");
  same(API.copy_contract.required_fields,S.foundation_copy_contract.required_fields,"Producer copy fields exactly30");
  ok(API.copy_contract.required_fields.length===30,"Literal copy30 count");
  same(C.runtime_and_foundation.exact_copied_pair,S.foundation_context,"Only selected Foundation pair");
  same(Object.keys(S.foundation_context),["P196/Foundations/LychrelDigitSums.lean","P196/Foundations/LychrelDigitSums.olean"],"Exact accepted pair paths");
  same(C.runtime_and_foundation.current_runtime_archive_record,S.exact_runtime_zip_record,"Exact current direct runtime ZIP");
  ok(C.runtime_and_foundation.historical_compact_reference_only===true&&C.runtime_and_foundation.historical_archive_extractions===0,"Historical compact identity is not a current extraction claim");
  same([S.counts.retained_parent_objects,S.counts.retained_parent_context_files,S.counts.initial_context_objects,S.counts.initial_context_files,S.counts.final_context_objects,S.counts.final_context_files],[1,2,1,6,3,8],"Exact strict context1/2 to1/6 to3/8");
  const stageNames=Array.from({length:6},(_,i)=>String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][i%3]);
  const raw=[];
  for(const n of ["compiler-before-native","compiler-after-native",...stageNames]){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+n+"/"+tail);
    if(n.startsWith("compiler-"))raw.push(n+".json");else raw.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  raw.push("foundation222-foundation-validation.json","foundation222-acceptance.json","attempt-result.json");
  ok(raw.length===49&&unique(raw),"Independent native49 derivation:36 stage plus10 compiler plus3 receipts");
  same(sorted(raw),sorted(O.native_output.native_raw_members),"Producer exact raw member set");
  same(sorted(raw),sorted(C.native_output.success_members),"Reader contract exact raw member set");
  same(C.native_output.stage_names,stageNames,"Reader contract exact six serial stages");
  same(S.output_contract.native_stage_prefixes,stageNames,"Scope exact six serial stages");
  same(C.separate_host_originals.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two whole originals outside native49");
  ok(C.separate_host_originals.count===2&&C.separate_host_originals.native_raw_members_added===0,"No binding/copy pollution of native49");
  ok(C.native_output.generic_decoder==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&C.native_output.generic_raw_prefix==="ORIGINAL18_NATIVE_RAW"&&C.native_output.raw_chunk_bytes===32768,"Unchanged generic raw protocol");
  ok(!raw.includes("raw-export-summary.json")&&!raw.includes("binding.root.original.json"),"Artifact-only summaries remain outside raw49");
  for(const k of ["validation_member","validation_schema","acceptance_member","acceptance_schema","acceptance_status","attempt_schema"])same(C.native_output[k],O.native_output[k],"Producer/control output field "+k);
  same(C.native_output.failed_status,O.native_output.failure_status,"Exact failed attempt status");
  for(const t of [O.native_output.validation_schema,O.native_output.acceptance_schema,O.native_output.acceptance_status,O.native_output.attempt_schema,O.native_output.failure_status]){has(controller,'"'+t+'"',"Literal producer "+t);has(s,'"'+t+'"',"Literal reader "+t);}
  const countMatch=s.match(/const expectedCounts=\{([\s\S]*?)\};/);
  ok(countMatch,"Literal reader expected-count object");
  const countPairs=[...countMatch[1].matchAll(/([A-Za-z_]\w*)\s*:\s*(\d+)/g)];
  const expectedCounts=Object.fromEntries(countPairs.map(m=>[m[1],Number(m[2])]));
  same(expectedCounts,{fresh_module_count:2,fresh_full_endpoint_count:9,fresh_explicit_arguments:222,fresh_primary_explicit_arguments:222,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:9,fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,retained_parent_objects:1,retained_parent_context_files:2,retained_prefix_recompilations:0,retained_prefix_replays:0,retained_prefix_audit_reruns:0,other_parent_project_objects_installed:0,final_context_objects:3,final_context_files:8,canonical_ledger_entries_added:0,provider_requests_by_component:0},"All literal acceptance dimensions and zero counters");
  const receiptStart=controller.indexOf("        receipt = {"),receiptEnd=controller.indexOf('        g.write_json(self.evidence / "foundation222-acceptance.json"',receiptStart);
  ok(receiptStart>=0&&receiptEnd>receiptStart,"Complete producer acceptance constructor located");
  const receipt=controller.slice(receiptStart,receiptEnd);
  for(const[k,v]of Object.entries(expectedCounts))ok(new RegExp('"'+k+'"\\s*:\\s*'+v+'(?=\\s*[,}])').test(receipt),"Literal emitted acceptance value "+k);
  const joins=[
    ["actual input schema",'input.schema === "p196-foundation222-actual-input-v1"'],
    ["fixed exact scope pin",JSON.stringify(pin(roles.scope))],
    ["fixed exact controller pin",JSON.stringify(pin(roles.controller))],
    ["fixed exact inactive pin",JSON.stringify(pin(roles.inactive))],
    ["active binding schema",'binding.schema==="p196-foundation222-run-binding-v1"'],
    ["active binding state",'binding.state==="ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222"'],
    ["active binding mode",'binding.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_222"'],
    ["binding exact keys",'keys(binding,Object.keys(inactive)'],
    ["current carrier external identity",'pinned(binding.current_carrier_record,e.current_carrier_expected'],
    ["current original copy identity",'pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record'],
    ["copy exact field set",'keys(copy,scope.foundation_copy_contract.required_fields'],
    ["copy current runtime",'pinned(copy.current_runtime_archive_record,scope.exact_runtime_zip_record'],
    ["copy current Foundation pair",'same(copy.copied_files,scope.foundation_context'],
    ["copy provenance only",'pinned(copy.historical_compact_record,fa.compact_record'],
    ["whole materialization paths",'keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]'],
    ["owned runner storage",'binding[k].startsWith(e.runner_temp+"/")'],
    ["strict native command",'const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'],
    ["same-object replay",'[checker,"-v",s.row.module]'],
    ["raw record bijection",'keys(input.raw_files,Object.keys(e.raw_file_records)'],
    ["all49 on success",'if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0'],
    ["raw member rejection",'require(expectedSuccess.includes(name)'],
    ["raw whole-byte identity",'U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes")'],
    ["lossless current originals",'U.parseLosslessJSON(U.utf8Decode(bytes))'],
    ["raw original part order",'part.offset===offset'],
    ["raw original part bound",'piece.length>0 && piece.length<=32768'],
    ["native prefix only",'same(attempted,stageNames.slice(0,attempted.length)'],
    ["native no synthetic credit",'r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&r.mathematical_endpoint_credit===null'],
    ["same whole stage original",'pinned(ref.record,rawPin("stage-results/"+name+".json")'],
    ["failed process preserves NULLs",'require(r.process===null&&r.context_after===null'],
    ["compiler-before required",'if (attempted.length) require(observedCompilers["before-native"]'],
    ["compiler-after scope",'require(attempted.length===6 && Object.values(stages).every(r=>r.status==="PASS")'],
    ["same compiler identity",'same(observedCompilers["before-native"].lean_identity,observedCompilers["after-native"].lean_identity'],
    ["whole initial current epoch",'same(parent.initial_context_records,initial'],
    ["serial stage epoch",'same(r.context_before,epoch'],
    ["new object cannot replace accepted",'require(!own(epoch,path)'],
    ["compile adds one object",'keys(after,[...Object.keys(epoch),path]'],
    ["replay/audit immutable epoch",'same(r.context_after,epoch'],
    ["source/full audit axiom equality",'same(compile[endpoint],r.observed_axioms[endpoint]'],
    ["accepted triple mandatory",'require(triple.every(n=>stages[n]&&stages[n].status==="PASS")'],
    ["partial status no admission",'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"'],
    ["partial no full admission",'full_component_admission:false'],
    ["success requires six passes",'require(haveParent&&attempted.length===6&&Object.values(stages).every(r=>r.status==="PASS")'],
    ["both compiler observations",'keys(observedCompilers,["before-native","after-native"]'],
    ["full source interfaces",'same(fresh.full_statements,row.full_statements'],
    ["all accepted observations",'checkAcceptedSourceObservations(fresh,row'],
    ["attempt no errors on success",'attempt.raw_export_errors.length===0'],
    ["declared acceptance bound",'checkCosts(a.native_costs,"Acceptance",true)'],
    ["actual measured child CPU",'final_cpu_measurement:a.native_costs.current_measured_child_cpu_seconds'],
    ["lossless timing returned",'numericLexeme(a.native_costs.current_wall_seconds)'],
    ["host remains outside native scope",'full_host_or_archive_admission:false'],
    ["binary payload not acquired",'binary_payloads_acquired_or_authenticated_by_this_verifier:false'],
    ["final check count after checks",'aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds),check_count:checks.length']
  ];
  for(const[label,fragment]of joins)has(s,fragment,"Reader source obligation: "+label);
  const producerJoins=[
    [controller,'for kind in ("compile", "replay", "audit"):',"Serial triple producer"],
    [controller,'self.observed_compiler("before-native")',"Before compiler producer"],
    [controller,'self.observed_compiler("after-native")',"After compiler producer"],
    [controller,'"prior_wall_seconds": 0, "prior_cpu_seconds": 0',"Zero prior producer"],
    [controller,'"current_measured_child_cpu_seconds": cpu',"Measured child CPU producer"],
    [controller,'"completed_prefix_requires_separate_root_and_peer_admission": failure is not None',"Failed prefix requires independent admission"],
    [controller,'len(self.raw_exporter.completed) == 49',"Success exact49 export"],
    [controller,'"observed_axioms_origin": "FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"',"Observation origin producer"],
    [engine,'process_receipt = None',"Failed process starts NULL"],
    [engine,'after = None',"Failed after-epoch starts NULL"],
    [engine,'stdout, stderr, process_receipt = self.process(name, command, cap)',"Only returned successful process enters stage"],
    [engine,'"full_interface_count": len(row["full_statements"]) if kind == "audit" else None',"Exact full audit count producer"],
    [engine,'require(after == before, "Official replay changed its object or imports")',"Same-object replay immutability"],
    [engine,'require(after == before, "Imported audit changed objects or source bytes")',"Audit immutability"],
    [exporter,'for tail in ("started.json", "process-result.json", "stdout.bin", "stderr.bin"):',"Four original process members"],
    [exporter,'self.required("stage-inputs/" + name + ".json")',"Original stage-input member"],
    [exporter,'self.required("stage-results/" + name + ".json")',"Original stage-result member"]
  ];
  for(const[src,fragment,label]of producerJoins)has(src,fragment,label);
  const failureAt=s.indexOf('if(e.terminal_outcome==="FAILURE"){'),successAt=s.indexOf('require(haveParent&&attempted.length===6');
  ok(failureAt>0&&successAt>failureAt,"Diagnostic failure return precedes full-success acceptance gate");
  const actualReturn=s.slice(s.indexOf('return {...common,checks,status:"MATCHED_FOUNDATION222'));
  ok(actualReturn.lastIndexOf("check_count:checks.length")>actualReturn.lastIndexOf("numericLexeme("),"Returned check count follows all return-value checking calls");
  ok(!actualReturn.includes("pass(")&&!actualReturn.includes("pinned("),"No result-count mutation after the final pass");
  for(const k of ["actual_reader","decoder","native","fixture","provider_originals","archives","refs","old_source_or_mathematical_gates"])ok(I.operations[k]===0,"Author no forbidden operation "+k);
  ok(R.reviewer_disclosure.native_producer_author===true&&R.reviewer_disclosure.actual_control_author===false,"Producer authorship and actual-control independence disclosed");
  for(const v of Object.values(R.operations))ok(v===0,"Independent source-only operation boundary");
  return {schema:"p196-foundation222-native-actual-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_AND_COMPLETE_INVERSE_NO_ACTUAL_INVOCATION",selected:Object.fromEntries(["reader","template","contract","recipe"].map(k=>[k,roles[k]])),producer:{controller:roles.controller,scope:roles.scope,inactive:roles.inactive,api:roles.api,output:roles.outputContract,index:roles.producerIndex},scope:{modules:2,endpoints:9,arguments:222,stages:6,native_originals:49,separate_originals:2,contexts:[[1,2],[1,6],[3,8]],binding_fields:23,copy_fields:30,current_external_fields:22,prior:{attempts:0,wall_seconds:0,cpu_seconds:0},caps:{wall_seconds:1200,cpu_seconds:1200}},inverse:{pairs:4,stages,positions,pooled_bodies:63,support_bodies:25},author944_reused_without_invocation:true,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,fixture_invocations:0,old_gate_invocations:0,provider_original_requests:0,archives_acquired:0,refs_changed:0,check_count:checks.length,checks};
}

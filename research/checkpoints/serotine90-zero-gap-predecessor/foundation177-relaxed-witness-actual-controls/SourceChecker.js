function checkFoundation177RelaxedActualControlsSource(I,U){
  const checks=[];
  function require(v,label){if(!v)throw Error(label);checks.push({name:label,pass:true});}
  function same(a,b,label){require(U.equalLosslessValues(a,b),label);}
  function normalized(r){if(!r||!Number.isSafeInteger(r.bytes)||r.bytes<0)throw Error("Invalid source identity");const g=r.computed_git_blob||r.git_blob;if(r.computed_git_blob&&r.git_blob&&r.computed_git_blob!==r.git_blob)throw Error("Conflicting source Git aliases");if(!/^[0-9a-f]{40}$/.test(g)||!/^[0-9a-f]{64}$/.test(r.sha256))throw Error("Invalid source digest");return{bytes:r.bytes,computed_git_blob:g,sha256:r.sha256};}
  function pinned(a,b,label){U.assertIdentity(normalized(a),normalized(b),label);checks.push({name:label,pass:true});}
  function body(w,label){require(w&&typeof w.body==="string",label+" complete body");pinned(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record,label+" complete byte identity");return w.body;}
  function json(w,label){return JSON.parse(body(w,label));}
  function includes(s,t,label){require(s.includes(t),label);}
  function section(s,start,end,label){const i=s.indexOf(start),j=s.indexOf(end,i+start.length);require(i>=0&&j>i,label+" unique ordered boundaries");require(s.indexOf(start,i+1)<0,label+" unique start");return s.slice(i,j);}
  const clone=v=>JSON.parse(JSON.stringify(v));
  require(I&&typeof I==="object"&&I.inverse&&I.selected,"Complete authored source input");
  const V=I.inverse;
  pinned(U.rawIdentity(U.utf8Encode(JSON.stringify(V,null,2)+"\n",33554432)),I.inverse_record,"Complete source inverse identity");
  require(V.pair_count===4&&V.pairs.length===4,"Exactly four complete editable file pairs");
  require(V.stage_count===57&&V.position_count===90,"Exact57-stage90-position construction and final metadata history");
  require(V.current_component_author_index_pending===false,"Final component author index is bound");
  const pool=V.pool;
  require(Object.keys(pool).length===61,"All61 before/intermediate/after bodies retained");
  for(const [g,w]of Object.entries(pool)){
    body(w,"Inverse pool "+g);require(normalized(w.record).computed_git_blob===g,"Inverse pool key "+g);
  }
  function get(r){const g=normalized(r).computed_git_blob,w=pool[g];if(!w)throw Error("Missing complete inverse body "+g);pinned(w.record,r,"Referenced complete body "+g);return w.body;}
  let stages=0,positions=0;
  for(const pair of V.pairs){
    let at=pair.before;get(at);
    require(pair.stages.length>0,pair.role+" nonempty history");
    for(const stage of pair.stages){
      pinned(at,stage.before,pair.role+" contiguous history "+stages);
      const before=get(stage.before),after=get(stage.after),spans=stage.spans;
      require(Array.isArray(spans)&&spans.length>0,pair.role+" positioned stage "+stages);
      let lastBefore=0,lastAfter=0;
      for(const span of spans){
        require(Number.isSafeInteger(span.before_offset)&&Number.isSafeInteger(span.after_offset)&&span.before_offset>=lastBefore&&span.after_offset>=lastAfter,pair.role+" nonoverlapping positions "+positions);
        require(before.slice(span.before_offset,span.before_offset+span.deleted.length)===span.deleted,pair.role+" original span "+positions);
        require(after.slice(span.after_offset,span.after_offset+span.inserted.length)===span.inserted,pair.role+" selected span "+positions);
        require(U.utf8Encode(before.slice(0,span.before_offset),33554432).length===span.before_byte_offset&&U.utf8Encode(after.slice(0,span.after_offset),33554432).length===span.after_byte_offset,pair.role+" exact UTF8 offsets "+positions);
        lastBefore=span.before_offset+span.deleted.length;lastAfter=span.after_offset+span.inserted.length;positions++;
      }
      let forward=before,backward=after;
      for(const span of [...spans].reverse()){forward=forward.slice(0,span.before_offset)+span.inserted+forward.slice(span.before_offset+span.deleted.length);backward=backward.slice(0,span.after_offset)+span.deleted+backward.slice(span.after_offset+span.inserted.length);}
      require(forward===after&&backward===before,pair.role+" complete forward and inverse "+stages);at=stage.after;stages++;
    }
    pinned(at,pair.after,pair.role+" final identity");
  }
  require(stages===57&&positions===90,"Whole history counters reconstructed");
  const pairByRole=Object.fromEntries(V.pairs.map(p=>[p.role,p]));
  same(Object.keys(pairByRole).sort(),["actual_reader","actual_recipe","input_template","output_contract"].sort(),"Four exact selected roles");
  const reader=get(pairByRole.actual_reader.after),donor=get(pairByRole.actual_reader.before);
  const T=JSON.parse(get(pairByRole.input_template.after)),C=JSON.parse(get(pairByRole.output_contract.after)),R=JSON.parse(get(pairByRole.actual_recipe.after));
  for(const [name,role]of Object.entries({reader:"actual_reader",template:"input_template",contract:"output_contract",recipe:"actual_recipe"}))pinned(I.selected[name],pairByRole[role].after,"Selected "+name+" final record");
  require(normalized(I.selected.reader).computed_git_blob==="4118b7eb964043d9d51eb055e49aa0d3c87964e9","Frozen complete actual reader");
  require(normalized(pairByRole.actual_reader.before).computed_git_blob==="45e07c6ff9c14d48b535798fc99fb02330e96601","Exact reviewed full28 donor");
  new Function(reader+"\nreturn verifyFoundation177AndRelaxedWitnessActual;");
  checks.push({name:"Selected actual reader parses as JavaScript; function not invoked",pass:true});
  const producer=json(I.producer_checkpoint,"Complete frozen producer checkpoint");
  const A=json(producer.api,"Exact producer API");
  const runtime={};
  require(producer.runtime_files.length===29&&producer.runtime_file_count===29,"Complete29 runtime source files");
  for(const row of producer.runtime_files){require(!runtime[row.path],"Unique selected runtime path "+row.path);body(row,"Runtime "+row.path);runtime[row.path]=row;}
  const H=runtime["foundation177_relaxed_witness.py"].body,S=JSON.parse(runtime["scope.json"].body),B=JSON.parse(runtime["run-binding.inactive.json"].body);
  require(A.class_name==="Foundation177AndRelaxedWitness"&&A.controller_file==="foundation177_relaxed_witness.py","Literal class and controller API");
  const fixed={controller:"838fb7e602899c3e2b496f7e866ccf09c5e5774f",scope:"3f6d9baed545a434669d22cdf5c7a9120bd1bebd",inactive:"77352204b40ecda1ee3faba765414ac8c6964351"};
  require(normalized(runtime[A.controller_file].record).computed_git_blob===fixed.controller&&normalized(runtime["scope.json"].record).computed_git_blob===fixed.scope&&normalized(runtime["run-binding.inactive.json"].record).computed_git_blob===fixed.inactive,"Exact final native source trio");
  for(const g of Object.values(fixed))includes(reader,g,"Reader binds native source "+g);
  const component=json(I.component_author_index,"Final component author index"),author=json(I.component_source_gate,"Completed component source authority"),root=json(I.component_root_source_review,"Independent Root source authority"),OC=json(I.component_output_contract,"Final producer output contract"),TC=json(I.component_type_closure,"Complete selected type closure");
  require(author.status==="PASS_SOURCE_ONLY836_FROZEN_177_AND_RELAXED_WITNESS_NATIVE_UNRUN"&&root.status==="ROOT_INDEPENDENT_SOURCE_INTEGRATION_PASS_NATIVE_UNRUN"&&root.check_count===52,"Existing source authorities retained without rerun");
  pinned(C.selected_component,I.component_author_index.record,"Contract final component consolidation");
  pinned(C.native_output.record,I.component_output_contract.record,"Contract exact producer output contract");
  pinned(C.component_source_authorities.complete_type_closure,I.component_type_closure.record,"Contract complete type closure");
  const selection=json(I.selection,"Root composite selection"),original=json(I.original177_packet,"Original five177 packet"),witness=json(I.witness_packet,"Original relaxed witness packet");
  require(selection.composite_scope.new_modules===6&&selection.composite_scope.new_full_endpoints===12&&selection.composite_scope.explicit_arguments===177&&selection.composite_scope.native_stages===18,"Root exact6/12/177/18 selection");
  const arities=[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]];
  same(S.targets.map(t=>t.full_statements.map(f=>f.explicit_arguments)),arities,"All twelve complete explicit-argument arities");
  same(S.targets.map(t=>t.audit_example_arities),arities,"Audit metadata full caller arities");
  require(S.targets.length===6&&S.targets.flatMap(t=>t.endpoints).length===12&&arities.flat().reduce((a,b)=>a+b,0)===177,"Exact public endpoint and argument count");
  same(S.targets.slice(0,5).map(t=>t.module),selection.original177_scope.order,"Original five module order unchanged");
  require(S.targets[5].module===selection.additional_last_target.module,"Unchanged relaxed witness last");
  for(let i=0;i<6;i++){
    const row=S.targets[i],label="Target "+(i+1),source=runtime[row.source.path],audit=runtime[row.audit.path];
    require(source&&audit,label+" complete selected source and imported audit");
    pinned(source.record,row.source,label+" literal source identity");pinned(audit.record,row.audit,label+" literal audit identity");
    const fixedSource=S.fixed_input_files.find(r=>r.path===row.source.path),fixedAudit=S.fixed_input_files.find(r=>r.path===row.audit.path);
    pinned(fixedSource,row.source,label+" fixed source closure");pinned(fixedAudit,row.audit,label+" fixed audit closure");
    if(i<5){pinned(row.source,selection.original177_sources[i].source,label+" Root original source");pinned(row.audit,selection.original177_sources[i].audit,label+" Root original audit");require(source.body===original.modules[i].source.raw&&audit.body===original.modules[i].audit.raw,label+" original complete bytes preserved");}
    else{require(normalized(row.source).computed_git_blob===selection.additional_last_target.source&&normalized(row.audit).computed_git_blob===selection.additional_last_target.audit,label+" original witness source/audit preserved");}
    same(row.imports,[S.foundation.module],label+" sole accepted Foundation dependency");
    require(row.prior_native_attempts===0&&row.source_native_acceptance===null,label+" selected source remains unattempted");
    const tokens=[...source.body.matchAll(/^\s*#print\s+axioms\s+([^\s]+)/gm)].map(m=>m[1]);
    same(tokens,row.source_query_tokens,label+" original source query tokens");
    same(tokens.map(t=>row.module+"."+t),row.source_axiom_endpoints,label+" resolved qualified source observations");
    same(row.source_print_names,row.source_axiom_endpoints,label+" exact source print metadata");
    same(row.audit_axiom_endpoints,row.endpoints,label+" complete imported audit endpoint observations");
    const auditQueries=[...audit.body.matchAll(/^\s*#print\s+axioms\s+([^\s]+)/gm)].map(m=>m[1]);
    require(auditQueries.length===row.endpoints.length,label+" complete imported query count");
    for(let k=0;k<row.full_statements.length;k++){
      const f=row.full_statements[k],q=label+" endpoint "+(k+1);
      includes(source.body,f.public_header+" := by",q+" literal public source header");
      includes(audit.body,f.full_block,q+" whole imported caller block");
      require(f.explicit_arguments===f.argument_names.length&&f.explicit_arguments===arities[i][k],q+" all explicit arguments retained");
      require(f.full_call_resolved_endpoint===f.endpoint&&row.endpoints[k]===f.endpoint,q+" resolved endpoint");
      require(auditQueries.includes(f.endpoint)||auditQueries.includes(f.endpoint.slice(row.module.length+1)),q+" literal audit query");
    }
    require(row.supplemental_statements.length===0&&row.supplemental_explicit_arguments===0,label+" no supplemental scope expansion");
    require(row.source_axiom_query_status===(i===2?"NOT_QUERIED":"ALL_PUBLIC_ENDPOINTS_QUERIED"),label+" truthful query qualification");
  }
  require(S.targets[2].source_axiom_endpoints.length===0&&S.targets[2].audit_axiom_endpoints.length===1&&S.targets[2].full_statements[0].explicit_arguments===7,"NG7 absent source query and mandatory full7 audit");
  require(S.source_control.empty_compile_query_means_not_queried===true&&S.source_control.empty_compile_query_does_not_claim_axiom_free===true&&S.source_control.ng7_imported_audit_and_same_object_replay_required===true,"Producer truthful NG7 policy");
  same(S.targets[5].audit_example_arities,[0,0],"Relaxed witness does not add explicit hypotheses");
  require(C.outcomes.relaxed_witness.includes("do not assert actual196")&&R.explicit_boundaries.relaxed_witness_is_actual196_or_global_claim===false,"No actual196 orbit or global claim from relaxed witness");
  same(S.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Exact established allowed axioms");
  same(S.infrastructure,[],"No additional infrastructure source");
  same(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"No unrelated native debit");
  same(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Finite1200 group wall/CPU caps");
  require(S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.default_stack_unchanged===true,"Unchanged recorded aggregate and memory/CPU settings");
  require(S.counts.retained_parent_objects===1&&S.counts.retained_parent_context_files===2&&S.counts.initial_context_objects===1&&S.counts.initial_context_files===14&&S.counts.final_context_objects===7&&S.counts.final_context_files===20,"Exact strict1/2 to1/14 to7/20 contexts");
  same(Object.keys(S.foundation_context).sort(),[S.foundation.context_source,S.foundation.context_object].sort(),"Only exact Foundation source/object pair");
  require(S.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&S.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Literal accepted Foundation pair");
  require(S.source_control.no_whole25_or31_context_restoration&&S.source_control.historical_compact_reference_only,"Historical25/31 context and compact are not current installations");
  const names=[],members=[];
  for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+tail);members.push(n+".json");}
  for(let i=1;i<=18;i++){const name=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];names.push(name);for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+name+"/"+tail);members.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
  members.push("foundation177-relaxed-foundation-validation.json","foundation177-relaxed-acceptance.json","attempt-result.json");
  require(members.length===121&&new Set(members).size===121,"Independent121 success inventory derivation");
  same(A.output.native_raw_members,members,"Producer API exact121 raw originals");
  same(C.native_output.success_members,members,"Control contract exact121 raw originals");
  same(S.output_contract.native_stage_prefixes,names,"Exact eighteen serial stage names");
  same(C.native_output.stage_names,names,"Control eighteen-stage contract");
  require(S.output_contract.success_raw_members===121&&S.exporter_limits.raw_export_max_files===121&&S.exporter_limits.raw_export_chunk_bytes===32768,"Exact bounded exporter121 and32KiB chunks");
  for(const k of ["validation_member","validation_schema","acceptance_member","acceptance_schema","acceptance_status","attempt_schema"])same(C.native_output[k],A.output[k],"Exact emitted "+k);
  same(C.native_output.failed_status,A.output.failure_status,"Exact failed-attempt status");
  for(const value of [A.output.validation_member,A.output.validation_schema,A.output.acceptance_member,A.output.acceptance_schema,A.output.acceptance_status,A.output.attempt_schema,A.output.failure_status]){includes(H,value,"Producer emits "+value);includes(reader,value,"Reader selects "+value);}
  require(A.binding.keys.length===23&&S.foundation_copy_contract.required_fields.length===30,"Exact current binding23 and copy30");
  same(Object.keys(B).sort(),A.binding.keys.slice().sort(),"Literal inactive23 binding key set");
  same(C.separate_host_originals.binding_fields,A.binding.keys,"Contract exact23 binding fields");
  same(C.separate_host_originals.copy_contract.required_fields,S.foundation_copy_contract.required_fields,"Contract exact30 copy fields");
  same(C.separate_host_originals.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Two distinct host originals outside121");
  require(C.separate_host_originals.native_raw_members_added===0&&members.every(n=>!C.separate_host_originals.members.includes(n)),"No host/native raw-set overlap");
  for(const k of ["host_producer_record","host_binding_export_prefix","host_binding_export_schema","transfer_ids","separate_decoder_record","framing_owner","outer_actual_control_owner"])require(C.separate_host_originals[k]===null,"Unknown future host framing remains NULL "+k);
  const externals=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
  same(Object.keys(T.external_expected),externals,"Exact22 mandatory external fields");
  same(C.external_expected.required_fields,externals,"Contract exact22 external fields");
  same(R.external_expected_required,externals,"Recipe exact22 external fields");
  for(const k of externals){require(T.external_expected[k]===null,"Future actual external remains NULL "+k);includes(reader,k,"Actual reader consumes external "+k);}
  require(T.raw_files===null,"No invented current raw records");
  same(C.external_expected.materialization_path_fields,["input_root","runtime_root","whole_current_carrier_custody"],"Exact three external materialization paths");
  const fixedMap={fixed_scope:"scope.json",fixed_binding_template:"run-binding.inactive.json",fixed_foundation_authority:"authority/foundation-copy-authority.json",fixed_admitted25_root:"authority/admitted25-root.original.json",fixed_admitted25_peer:"authority/admitted25-peer.original.json"};
  for(const [k,path]of Object.entries(fixedMap)){body(T[k],"Fixed template "+k);require(T[k].body===runtime[path].body,"Complete fixed template body "+k);pinned(T[k].record,runtime[path].record,"Fixed template runtime join "+k);}
  require(T.source_entry==="verifyFoundation177AndRelaxedWitnessActual(input,U)","Template exact callable entry");
  pinned(T.source_verifier,I.selected.reader,"Template selected reader");
  pinned(C.native_reader,I.selected.reader,"Contract selected reader");pinned(C.input_template,I.selected.template,"Contract selected template");
  pinned(R.reader,I.selected.reader,"Recipe selected reader");pinned(R.template,I.selected.template,"Recipe selected template");pinned(R.contract,I.selected.contract,"Recipe final contract");
  for(const k of ["current_execution","current_originals","current_host_source","current_carrier","current_admission"])require(C[k]===null,"No current authority in contract "+k);
  require(R.current_execution===null&&R.current_input===null&&R.current_result===null,"No current actual invocation recipe");
  for(const [k,v]of Object.entries(R.invocation_counts))require(v===0,"Recipe zero actual operation "+k);
  same(section(reader,"  const numericLexeme =","  require(obj(input)", "Selected byte/number block"),section(donor,"  const numericLexeme =","  require(obj(input)","Donor byte/number block"),"Literal lossless decimal/rational and fingerprint primitives");
  same(section(reader,"  function checkProcess(","  function printed(", "Selected process block"),section(donor,"  function checkProcess(","  function printed(","Donor process block"),"Literal strict original process/environment/timeout machinery");
  same(section(reader,"  for (const phase of [\"before-native\",\"after-native\"])","  for(const [i,name]of attempted.entries()){","Selected compiler block"),section(donor,"  for (const phase of [\"before-native\",\"after-native\"])","  for(const [i,name]of attempted.entries()){","Donor compiler block"),"Literal two compiler observations and full original process joins");
  for(const t of ["U.parseLosslessJSON","U.decodeCanonicalBase64","Original part offset/gap","Incomplete original parts","Conflicting Git aliases","all_original_number_tokens:numericTokens","mtime_ns","ctime_ns","BigInt(m[2]"] )includes(reader,t,"Preserved exact-byte/numeric protection "+t);
  for(const t of ["keys(input.raw_files,Object.keys(e.raw_file_records)","expectedSuccess.length===121","new Set(expectedSuccess).size===121","missingSuccess.length===0","piece.length<=32768","offset===p.bytes","U.assertIdentity(U.rawIdentity(bytes),p"] )includes(reader,t,"Complete original extraction membership "+t);
  for(const t of ["const ng7=ti===2","ng7?[]:row.endpoints","NOT_QUERIED","kind===\"compile\"?row.source_axiom_endpoints:row.audit_axiom_endpoints","source_axiom_endpoints.length?compile.observed_axioms:null","same(fresh.source_print_observations,compile.observed_axioms","same(fresh.observed_axioms,audit.observed_axioms","FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY","for(const endpoint of sr.row.source_axiom_endpoints)"] )includes(reader,t,"Truthful source/audit observation boundary "+t);
  require((reader.match(/checkAcceptedSourceObservations\(/g)||[]).length===3,"One shared source observation definition and both partial/full call sites");
  for(const t of ["same(r.context_before,epoch","!own(epoch,path)","Only one new compiled object","Compile preserves complete prior epoch","Same complete object/context epoch","same(f.object,stages[triple[2]].context_after","triple.every(n=>stages[n]&&stages[n].status===\"PASS\")","same(fresh.object,finalEpoch[row.context_object]","same(fresh.full_statements,row.full_statements"] )includes(reader,t,"Source/object/full-interface immutability "+t);
  for(const t of ["attempted.length===18","Both exact compiler observations","Object.keys(finalEpoch).length===20","length===7","fresh_module_count:6","fresh_full_endpoint_count:12","fresh_explicit_arguments:177","fresh_full_imported_audits:6","retained_prefix_recompilations:0","retained_prefix_replays:0","retained_prefix_audit_reruns:0","provider_requests_by_component:0"] )includes(reader,t,"Complete success or zero inherited work "+t);
  for(const t of ["r.process===null&&r.context_after===null","OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","full_component_admission:false","diagnostic_accepted_fresh_modules","no_missing_context_or_stream_reconstructed:true","completed_prefix_requires_separate_root_and_peer_admission"] )includes(reader,t,"Honest failed-prefix boundary "+t);
  includes(H,"source_observed = observations[\"compile\"] if row[\"source_axiom_endpoints\"] else None","Producer selects NULL for absent source query");
  includes(H,"\"source_observed_axioms\": source_observed","Producer emits source observation NULL for unqueried module");
  includes(H,"\"source_print_observations\": observations[\"compile\"]","Producer preserves exact source print map");
  includes(H,"\"observed_axioms\": observations[\"audit\"]","Producer selects imported audit observation map");
  includes(H,"\"observed_axioms_origin\": \"FULL_IMPORTED_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY\"","Producer records imported-audit origin");
  includes(reader,"same(a.whole_current_carrier,parent.current_carrier_record","Exact protected whole current carrier epoch");
  includes(reader,"aggregate_native_wall_lexeme:numericLexeme(a.native_costs.current_wall_seconds),check_count:checks.length","Final count after all successful normalization");
  includes(reader,"relaxed_witness_is_actual196_or_global_P196_claim:false","Successful result preserves finite-witness qualification");
  require(I.construction_attempts.count===3&&I.construction_attempts.completed===1&&I.construction_attempts.actual_reader_invocations===0,"Honest source-construction attempt history, no actual invocation");
  require(I.construction_attempts.first_error&&I.construction_attempts.first_correction&&I.construction_attempts.second_error&&I.construction_attempts.second_correction,"Both bounded constructor errors and complete corrections retained");
  const counts={pairs:V.pairs.length,stages,positions,pool_bodies:Object.keys(pool).length,producer_runtime_files:producer.runtime_files.length,modules:S.targets.length,full_endpoints:12,explicit_arguments:177,native_stages:18,native_raw_success_members:121,separate_host_originals:2,mandatory_external_fields:22};
  return{schema:"p196-foundation177-relaxed-witness-actual-controls-source-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_EXECUTION_AND_ORIGINALS_UNBOUND",selected:I.selected,component_index:I.component_author_index.record,producer_checkpoint:I.producer_checkpoint.record,counts,checks,operations:{this_source_checker:1,old_source_gates:0,actual_reader:0,decoder:0,fixtures:0,native:0,provider:0},qualification:"Complete source, exact inverse and literal interface checks only. No native result or current actual evidence is fabricated, invoked or admitted.",check_count:checks.length};
}

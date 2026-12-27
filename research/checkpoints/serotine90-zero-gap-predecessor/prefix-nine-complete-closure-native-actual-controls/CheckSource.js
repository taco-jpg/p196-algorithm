function checkPrefixNineNativeActualControlsSource(I,U){
 const checks=[],req=(x,m)=>{if(!x)throw Error("Prefix9 actual source gate: "+m);checks.push(m);};
 const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
 const norm=r=>({bytes:r.bytes===undefined?r.size:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const identity=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 function auth(p,label,pin){req(p&&typeof p.body==="string"&&p.record,"Complete source body "+label);const r=identity(p.body);same(r,norm(p.record),"Complete source identity "+label);if(pin)req(r.computed_git_blob===pin,"Exact selected Git "+label);return p.body;}
 const json=(p,l,pin)=>JSON.parse(auth(p,l,pin));
 function get(name,pin){const r=I.roots[name];return auth(r,name,pin);}
 function object(name,pin){return JSON.parse(get(name,pin));}
 const has=(b,s,l)=>req(b.includes(s),l);
 function span(b,a,z){const p=b.indexOf(a),q=b.indexOf(z,p+a.length);req(p>=0&&q>p,"Bounded source span "+a.slice(0,45));return b.slice(p,q);}
 req(I.schema==="p196-prefix-nine-native-actual-controls-complete-source-input-v1","Complete source-only input schema");
 auth(I.utility,"byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 req(Object.keys(I.roots).length===16,"All16 complete root bodies");
 for(const[name,p]of Object.entries(I.roots))auth(p,"root "+name);
 const index=object("component_index","a64873d32f473653ee3e7cbac9445f00523e2912");
 const producer=get("component_controller","714eb79bcd6438b1aff8f230c2793a0b723431e0");
 const output=object("component_output_contract","61760af7acad65a47c88192cfa34371199b21d2c");
 const inv=object("full_inverse","9255ec0f21761e27fc3755aa42e68b6a517673e6");
 const ci=object("source_builder_input","fc16beb66a83bf9f42207a8a585aecce1c07e12d");
 get("source_builder","c9f9cc2e1ca043e97295850b8591676148c9efac");
 const attempts=object("builder_attempts","0e28742611a8866ac67a667cacf0a3168cd258eb");
 const labelHistory=object("builder_label_history","e37ad599e18026842d3aecd7b5c4e52e0dfbc79b");
 const draft=object("initial_prefix_draft","c9259fe07edff5389e3e5d64f5bedff22960bb62");
 get("initial_prefix_builder","3ca8dc395d9dad40b142c0060a1170a17660507f");
 object("prefix_draft_derivation","26111fd1ef55a1048eda90741ad87a06ee35b0fe");
 object("superseded_longnine_preparation","c22ded0ac1d0937b0bc27626b94024a467d429da");
 get("superseded_longnine_builder","e1d233626c5bf69fdd53c5c313e2629d7411b318");
 const engine=get("engine","c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"),exporter=get("exporter","690777b2d99c3ea6284581dbe5f4f1c423d58e91"),decoder=get("generic_decoder","f0b23dd08e96aaad9b3dd705396340ac211bfee1");
 const v=auth(inv.verifier.after,"selected native reader","20dd9fe36bea1921487bb7dadbbf854d9944af19"),old=auth(inv.verifier.before,"complete donor reader","66bcbd42ae96d944edc79f02e3f726e00729099d");
 const tb=auth(inv.template.after,"selected NULL template","efee909c47d792ebc85c267dc3615bef86d9a9a3"),oldtb=auth(inv.template.before,"complete donor template","777427411ddad6039cc3fd50e9f43d673c9bc80a");
 const t=JSON.parse(tb),oldT=JSON.parse(oldtb),contract=JSON.parse(auth(inv.contract.after,"complete output contract","51229a09b61471b0101d36db8ccdde027954aa13")),recipe=auth(inv.recipe.after,"input recipe","f5d4357329cfaf071031e0ce0e4f2d9df13919ed");
 new Function(v);req(true,"Reader parses without actual invocation");
 req(inv.counts.whole_pairs===4&&inv.counts.derived_pairs===2&&inv.counts.creation_pairs===2&&inv.counts.positioned_verifier_stages===82&&inv.verifier.stages.length===82,"Four complete pairs,82 positioned reader stages,two creations");
 same(inv.verifier.before,ci.inputs.donor_verifier,"Whole reader donor matches builder input");
 same(inv.template.before,ci.inputs.donor_template,"Whole template donor matches builder input");
 let cur=old,firstCandidate=null;
 for(const[i,st]of inv.verifier.stages.entries()){
  same(identity(cur),norm(st.input_record),"Reader stage"+i+" whole before");
  const p=st.offset_utf16;req(Number.isSafeInteger(p)&&p>=0&&cur.slice(p,p+st.removed.length)===st.removed,"Reader stage"+i+" exact positioned span");
  const before=cur;cur=cur.slice(0,p)+st.inserted+cur.slice(p+st.removed.length);
  same(identity(cur),norm(st.output_record),"Reader stage"+i+" whole after");
  req(cur.slice(0,p)+st.removed+cur.slice(p+st.inserted.length)===before,"Reader stage"+i+" literal inverse");
  if(i===78)firstCandidate={body:cur,record:identity(cur)};
 }
 req(cur===v,"All82 stages produce exact selected reader");
 for(const st of inv.verifier.stages.slice().reverse()){const p=st.offset_utf16;req(cur.slice(p,p+st.inserted.length)===st.inserted,"Full reverse span "+st.label);cur=cur.slice(0,p)+st.removed+cur.slice(p+st.inserted.length);}
 req(cur===old,"Full reverse returns exact donor");
 for(const role of ["contract","recipe"]){auth(inv[role].before,"empty before "+role);req(inv[role].before.body===""&&inv[role].creation===true,"Exact whole creation inverse "+role);}
 req(attempts.source_builder_attempts.length===1&&attempts.source_builder_attempts[0].status==="PASS_SOURCE_CONSTRUCTION_ONLY","One successful source builder invocation, no old actual call");
 same(firstCandidate.record,norm(attempts.source_builder_attempts[0].verifier),"Reconstructed first candidate authenticates preserved builder output");
 const pre=JSON.parse(tb);pre.source_verifier=firstCandidate.record;delete pre.qualification.diagnostic_completed_prefix_metadata_requires_literal_full_callers_and_both_print_maps;
 same(identity(JSON.stringify(pre,null,2)+"\n"),norm(attempts.source_builder_attempts[0].template),"Complete first candidate template recoverable without builder rerun");
 req(draft.builder_invocations===0&&draft.actual_verifier_generated===false&&draft.actual_verifier_invocations===0&&attempts.initial_draft_builder_invocations===0&&attempts.superseded_longnine_builder_invocations===0,"Paused prefix and superseded longnine drafts remain uninvoked");
 let lb=auth(labelHistory.before,"before draft labels"),la=auth(labelHistory.after,"after draft labels");
 req(labelHistory.stages.length===7,"Seven preinvocation journal-label fixes");
 for(const st of labelHistory.stages){same(identity(lb),norm(st.before_record),"Draft label full before");req(lb.slice(st.position_utf16,st.position_utf16+st.before.length)===st.before,"Draft label exact position");lb=lb.slice(0,st.position_utf16)+st.after+lb.slice(st.position_utf16+st.before.length);same(identity(lb),norm(st.after_record),"Draft label full after");}
 req(lb===la&&la===I.roots.source_builder.body,"Exact retained label-only builder successor");
 for(const[k,p]of Object.entries(ci.inputs))auth(p,"builder complete input "+k);
 const scope=JSON.parse(auth(t.fixed_scope,"literal current scope","435deef41835354427d9a2412f093e309d5006c5"));
 const inactive=JSON.parse(auth(t.fixed_binding_template,"literal current inactive","44f8d72e75c1d494155c6a8085d444ca4ad36ddd"));
 const handoff=JSON.parse(auth(t.fixed_prefix_nine_handoff,"literal handoff","1e9f3527946a70d62eb52fe527615c2057b8675a"));
 const comparison=JSON.parse(auth(t.fixed_full_header_comparison,"complete full15 comparison","ae2f5f1071186358ae9b9227da1c90b8aaf90f44"));
 same(t.fixed_scope,ci.inputs.scope,"Whole frozen scope in construction and actual template");
 same(t.fixed_binding_template,ci.inputs.inactive,"Whole frozen binding in construction and actual template");
 same(t.fixed_prefix_nine_handoff,ci.inputs.handoff,"Whole selected source handoff in both inputs");
 same(t.fixed_full_header_comparison,ci.inputs.comparison,"Whole selected full15 comparison in both inputs");
 same(norm(ci.inputs.controller.record),norm(I.roots.component_controller.record),"Builder selected literal producer");
 same(norm(index.selected.controller),norm(ci.inputs.controller.record),"Frozen component controller pin");
 same(norm(index.selected.scope),norm(t.fixed_scope.record),"Frozen component scope pin");
 same(norm(index.selected.inactive),norm(t.fixed_binding_template.record),"Frozen component inactive pin");
 const ext=Object.keys(t.external_expected);
 req(ext.length===22&&Object.values(t.external_expected).every(x=>x===null)&&Object.keys(t.raw_files).length===0,"Exactly22 NULL current externals and empty raw_files");
 same(ext,Object.keys(oldT.external_expected),"External native interface key order preserved");
 for(const key of ["fixed_foundation_authority","fixed_admitted25_root","fixed_admitted25_peer"]){same(t[key],oldT[key],"Complete literal historical authority "+key);auth(t[key],"fixed authority "+key);}
 req(t.source_entry==="verifyPrefixNineCompleteClosureActual"&&t.schema==="p196-prefix-nine-complete-closure-actual-input-v1","Exact selected entry and input schema");
 same(norm(t.source_verifier),norm(inv.verifier.after.record),"Template source verifier pin");
 for(const [k,x]of Object.entries(inactive))if(["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"].includes(k))req(x===null,"Frozen native current field NULL "+k);
 for(const k of ["future_current_execution","future_carrier_authority","future_foundation_copy","future_current_context_authority"])req(scope[k]===null,"Frozen source future authority NULL "+k);
 same(scope.counts,index.scope,"Complete native scope counts match sealed component");
 const counts={fresh_modules:10,new_full_endpoints:27,explicit_arguments:175,source_compiles:10,same_object_replays:10,full_audit_files:10,native_stages:30,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:20,initial_context_objects:1,initial_context_files:22,final_context_objects:11,final_context_files:32,fresh_context_modules:5,fresh_context_endpoints:17,fresh_context_arguments:106,fresh_target_modules:5,fresh_target_endpoints:10,fresh_target_arguments:69,semantic_modules_including_foundation:11};
 for(const[k,x]of Object.entries(counts))req(scope.counts[k]===x,"Exact cohort count "+k);
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"1200 cumulative wall/CPU group");
 same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Zero prior native attempts and costs");
 req(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3,"Nominal1800 with stricter1200 group,8GiB,j1,audit60,cleanup3");
 has(producer,'caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)',"Producer applies cumulative wall group");has(producer,'caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)',"Producer applies cumulative CPU group");
 has(v,'same(budget,{wall_seconds:1200,cpu_seconds:1200}',"Reader exact group caps");has(v,'same(prior,{attempts:0,wall_seconds:0,cpu_seconds:0}',"Reader exact zero debit");has(v,'checkCosts(a.native_costs,"Acceptance",true)',"Acceptance measured costs remain bounded");
 const arities=[[6,3,7,6,6,7],[6,6,7],[10,4,2],[6],[7,7,8,8],[5,7],[8],[5,5,6],[6],[5,7,15]];
 same(scope.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),arities,"All27 exact explicit arities");
 req(arities.flat().length===27&&arities.flat().reduce((a,b)=>a+b,0)===175,"Full27/175 arithmetic");
 req(arities.slice(0,5).flat().length===17&&arities.slice(0,5).flat().reduce((a,b)=>a+b,0)===106&&arities.slice(5).flat().length===10&&arities.slice(5).flat().reduce((a,b)=>a+b,0)===69,"Distinct5/17/106 and5/10/69 partitions");
 const hs=[...handoff.preexisting_context,...handoff.modules],seen=new Set([scope.foundation.module]);let endpointCount=0;
 same(hs.map(r=>r.module),scope.targets.map(r=>r.module),"Exact owner topological source order");
 for(const[i,row]of scope.targets.entries()){
  const sr=hs[i];req(row.closure_role===(i<5?"PREEXISTING_SOURCE_CURRENT_OBJECT_UNBOUND":"PREFIX_NINE_TARGET_SOURCE"),"Source-only context versus selected target role "+i);
  same(identity(sr.source.raw),norm(row.source),"Whole source literal "+row.module);same(identity(sr.imported_audit.raw),norm(row.audit),"Whole audit literal "+row.module);
  same(Array.from(sr.source.raw.matchAll(/^import (\S+)$/gm),m=>m[1]),row.imports,"Literal source imports "+row.module);
  same(Array.from(sr.imported_audit.raw.matchAll(/^import (\S+)$/gm),m=>m[1]),[row.module],"Literal imported audit dependency "+row.module);
  for(const dep of row.imports)req(dep==="Std"||seen.has(dep),"No missing or future project dependency "+row.module+" -> "+dep);seen.add(row.module);
  same(row.source_axiom_endpoints,row.endpoints,"All source queries selected "+row.module);same(row.audit_axiom_endpoints,row.endpoints,"All audit queries selected "+row.module);
  same(Array.from(sr.source.raw.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),row.source_print_names,"Whole source print names "+row.module);
  same(Array.from(sr.imported_audit.raw.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),row.audit_axiom_endpoints,"Whole audit print names "+row.module);
  req(row.prior_native_attempts===0&&row.source_native_acceptance===null,"No assumed current object acceptance "+row.module);
  req(row.audit_examples===row.endpoints.length&&row.supplemental_statements.length===0&&row.supplemental_explicit_arguments===0,"No extra or incomplete audit interface "+row.module);
  for(const st of row.full_statements){
   endpointCount++;req(st.explicit_arguments===st.arguments.length&&st.argument_names.length===st.arguments.length,"Complete argument table "+st.endpoint);
   same(st.arguments.map(x=>x.name),st.argument_names,"Exact argument order "+st.endpoint);
   req(sr.source.raw.split(st.public_header+st.public_header_delimiter).length===2,"Exact full source header "+st.endpoint);
   req(sr.imported_audit.raw.split(st.full_block).length===2,"Exact whole full-audit type/call "+st.endpoint);
   req(sr.imported_audit.raw.includes(st.full_call),"Complete selected application "+st.endpoint);
  }
 }
 req(endpointCount===27&&seen.size===11,"Exact27 public interfaces and11 semantic project modules");
 same(handoff.topological_import_order,[scope.foundation.module,...scope.targets.map(r=>r.module)],"Complete Foundation-plus-ten topology");
 same(comparison.new_core,handoff.modules[4],"Whole selected new core comparison");
 const old15=comparison.old_core.endpoints[2],new15=comparison.new_core.endpoints[2];
 req(old15.arity===15&&new15.arity===15,"Same full15 caller cardinality");same(old15.arguments,new15.arguments,"All15 caller arguments unchanged");
 req(old15.header.replace("actual_precenter_six_palindrome_cut_lt_thirteen","actual_precenter_six_palindrome_cut_lt_nine").replace("cut < 13","cut < 9")===new15.header,"Exact same premise header with stronger conditional bound");
 req(scope.targets[7].full_statements.every(x=>x.full_type_form==="EXPLICIT_FORALL_WHOLE_THEOREM"),"All three zero8 full-type audits preserved");
 has(v,'require(standard&&standard.relative_path==="runtime/toolchain/lib/lean/Std.olean"',"Runtime Std source record required");
 has(v,'require(imported.sha256===standard.sha256',"R95 Std byte identity required");has(v,'same(imported,stdRuntimeEpoch',"Std full epoch cannot change across triple");has(v,'require(!own(r.context_before,"Std.olean")',"Std remains outside project context");
 has(engine,'result[module] = self.runtime_records[relative]',"Literal engine obtains runtime Std fingerprint");has(engine,'require(fresh is None or module in self.accepted',"Fresh project imports require completed acceptance");
 const expected=[],prefixes=[];
 for(let i=0;i<10;i++)for(let j=0;j<3;j++){const name=String(3*i+j+1).padStart(2,"0")+"-"+["compile","replay","audit"][j];prefixes.push(name);for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/"+name+"/"+tail);expected.push("stage-inputs/"+name+".json","stage-results/"+name+".json");}
 for(const phase of ["before-native","after-native"]){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expected.push("stages/compiler-"+phase+"/"+tail);expected.push("compiler-"+phase+".json");}
 expected.push("prefix-nine-foundation-validation.json","prefix-nine-complete-closure-acceptance.json","attempt-result.json");
 req(expected.length===193&&new Set(expected).size===193,"193 complete unique prospective originals");
 same(expected.slice().sort(),output.full_success_raw_members.slice().sort(),"Complete literal producer raw-member bijection");
 same(prefixes,scope.output_contract.native_stage_prefixes,"Exactly30 compile/replay/audit prefixes");
 same(contract.success_native_raw_members,output.full_success_raw_members,"Contract retains literal193-member map");
 req(contract.success_native_raw_count===193&&contract.separate_host_originals.count===2&&contract.separate_host_originals.native_members_added===0,"193 native plus2 separate originals");
 for(const k of ["outer_producer","outer_actual_control","separate_decoder","frame_prefix","frame_schema","transfer_ids"])req(contract.separate_host_originals[k]===null,"Future outer contract remains unbound "+k);
 const caps={logBytes:33554432,fileBytes:8388608,totalBytes:25165824,files:512,transfers:1024,chunks:8192,chunkBytes:65536,lineChars:1048576,summaries:128};
 same(contract.generic_native_decoder.caps,caps,"All unchanged generic decoder caps");req(193<=caps.files&&scope.exporter_limits.raw_export_max_files===193&&scope.exporter_limits.raw_export_chunk_bytes===32768,"Native cardinality and chunks fit unchanged decoder envelope");
 has(decoder,"fileBytes:8388608,totalBytes:25165824","Actual generic per-file and total bounds");has(decoder,"files:512,transfers:1024","Actual generic file and transfer bounds");
 same(norm(contract.generic_native_decoder.source_record),norm(I.roots.generic_decoder.record),"Exact unchanged decoder source pin");
 same(span(v,"  const numericLexeme =","  require(obj(input)"),span(old,"  const numericLexeme =","  require(obj(input)"),"Lossless numeric/fingerprint primitives unchanged");
 same(span(v,"  function checkProcess(","  function printed("),span(old,"  function checkProcess(","  function printed("),"Complete process/environment/resource checks unchanged");
 same(span(v,'  require(obj(input.raw_files)','  const missingSuccess='),span(old,'  require(obj(input.raw_files)','  const missingSuccess='),"Exact canonical byte/part/lossless raw parser unchanged");
 for(const needle of ['expectedSuccess.length===RAW_COUNT&&new Set(expectedSuccess).size===RAW_COUNT','if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0','attempted.length===STAGES','keys(observedCompilers,["before-native","after-native"]','same(r.context_before,epoch','same(r.context_after,epoch','require(!own(epoch,path)','same(a.final_context_records,finalEpoch','same(a.current_stage_records,attempt.completed_stage_records','keys(a.fresh_context_modules,scope.dependency_closure.new_context_modules','keys(a.fresh_target_modules,scope.dependency_closure.new_target_modules','same(attempt.accepted_fresh_modules,a.fresh_modules'])has(v,needle,"Selected success/epoch guard "+needle);
 for(const needle of ['same(f.closure_role,row.closure_role','same(f.supplemental_statements,row.supplemental_statements','same(f.source_observed_axioms,stages[triple[0]].observed_axioms','same(fresh.source_observed_axioms,stages[String(3*ti+1)','same(fresh.observed_axioms,stages[auditName]'])has(v,needle,"Whole partial/full acceptance correspondence "+needle);
 has(v,'full_component_admission:false',"Failure branch cannot admit component");has(v,'no_missing_context_or_stream_reconstructed:true',"No reconstruction in diagnostic partial result");has(v,'binary_payloads_acquired_or_authenticated_by_this_verifier:false',"No binary/archive possession claim");
 for(const name of ["prefix-nine-foundation-validation.json","prefix-nine-complete-closure-acceptance.json","attempt-result.json"]){has(producer,'"'+name+'"',"Producer exact output "+name);has(v,'"'+name+'"',"Reader exact output "+name);}
 for(const status of ["PREFIX_NINE_TEN_MODULES_TWENTY_SEVEN_FULL_ENDPOINTS175_ACCEPTED","FAILED_NO_FULL_PREFIX_NINE_CLOSURE_ACCEPTANCE"]){has(producer,status,"Producer status "+status);has(v,status,"Reader status "+status);}
 req((v.match(/critical-ancestry3/g)||[]).length===1,"Only historical Foundation-authority ancestry schema remains");has(v,'p196-root179-critical-ancestry3-foundation-authority-v1',"Literal historical Foundation schema retained");
 req(!/\b(?:fetch|eval)\s*\(|tools\./.test(v),"Pure reader has no I/O or evaluation entry");
 same(norm(contract.reader),norm(inv.verifier.after.record),"Contract selected reader pin");same(norm(contract.template),norm(inv.template.after.record),"Contract selected NULL template pin");
 same(contract.scope,scope.counts,"Complete contract cohort counts");same(contract.native_group_caps,scope.native_group_caps,"Contract same1200 group");same(contract.prior_native_costs,scope.prior_native_costs,"Contract same prior0");
 req(contract.mathematical_scope.same_full15_caller===true&&contract.mathematical_scope.selected_bound==="cut < 9"&&contract.mathematical_scope.global_P196_claim===false&&contract.mathematical_scope.actual_occurrence_claim===false,"Conditional mathematical scope only");
 for(const k of ["current_execution","current_carrier","current_foundation_copy","current_context_authority","current_actual_result"])req(contract[k]===null,"Current contract input NULL "+k);
 for(const needle of ["22 external_expected","193-member success set","no circular record","full24 attachment"])has(recipe,needle,"Exact input recipe boundary "+needle);
 req(I.metadata.source_builder_invocations===1&&I.metadata.bounded_source_finalization_invocations===1,"Honest bounded source construction history");
 for(const k of ["current_actual_reader_invocations","donor_actual_reader_invocations","synthetic_actual_fixtures","decoder_invocations","native_invocations","provider_original_requests","ref_mutations","old_gate_reinvocations","mathematical_source_edits","component_source_edits"])req(I.metadata[k]===0,"Zero operation "+k);
 return {schema:"p196-prefix-nine-native-actual-controls-source-checks-v1",status:"PASS_SOURCE_ONLY_ACTUAL_READER_UNINVOKED",checks,check_count:checks.length,selected:{reader:norm(inv.verifier.after.record),template:norm(inv.template.after.record),contract:norm(inv.contract.after.record),recipe:norm(inv.recipe.after.record)},scope:{fresh_modules:10,full_endpoints:27,explicit_arguments:175,native_stages:30,native_originals:193,separate_originals:2,context:[[1,2],[1,22],[11,32]],prior:{attempts:0,wall_seconds:0,cpu_seconds:0},group_caps:{wall_seconds:1200,cpu_seconds:1200}},full_inverse:{whole_pairs:4,positioned_reader_stages:82,positioned_reader_spans:82,whole_creations:2,forward_exact:true,reverse_exact:true},source_builder_invocations:1,current_external_nulls:22,raw_files:{},operations:I.metadata,qualification:"Source and fixed supplied type/shape checks only. Neither this actual reader nor a donor actual reader/decoder/native process is invoked. No current originals, objects, success fixture or mathematical admission are created."};
}

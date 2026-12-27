"use strict";
/* Independent source/interface review only. This function never evaluates a producer,
   actual reader, native decoder, fixture, or inherited source checker. */
function reviewA0Consumer25ActualControlsSource(input,U){
 const checks=[];
 const ck=(name,v,detail=null)=>{checks.push({name,pass:v===true,detail});if(v!==true)throw Error("A0 independent source check: "+name);};
 const same=(a,b)=>U.equalLosslessValues(a,b);
 const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const canonical=s=>s.replace(/\s+/g,"");
 function auth(w,pin,label){
   ck(label+" complete body",!!w&&typeof w.body==="string");
   const actual=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));
   U.assertIdentity(actual,norm(w.record),label);
   if(pin)ck(label+" fixed Git",actual.computed_git_blob===pin);
   return actual;
 }
 function authored(w,pin,label){auth(w,pin,label);return JSON.parse(w.body);}
 ck("independent input schema",input.schema==="p196-a0-consumer25-independent-actual-source-input-v1");
 const src=authored(input.authored_source_input,"6ba1d990ef14cb15d812dc0b61f5e2a02aa88a8f","complete author source input");
 const ix=authored(input.author_index,"986c1542a36794753c8b6e388c2bb44ff06e7a10","sole author index");
 const author=authored(input.author_review,"e07a53a89ff4f83acc419a85c432829adb211265","author source review");
 const historicalChecks=authored(input.author_checks,"87f9be1608a24710bb91a28b6a2f828dd7351277","unreplayed author573 checks");
 ck("author573 evidence held without invocation",historicalChecks.check_count===573&&author.source_gate.selected_source_gate_invocations===1&&input.operations.author_gate_invocations===0);
 const inv=authored(src.inverse,"4b229b450eea99708279ab097475fca9667edaa9","complete four-pair inverse");
 ck("source input correct schema",src.schema==="p196-a0-consumer25-actual-controls-source-input-v1");
 const pool={...src.support_pool,...inv.pool};
 for(const [git,w]of Object.entries(pool))auth(w,git,"pooled "+git);
 ck("all15 inverse bodies",Object.keys(inv.pool).length===15);
 const roles=src.roles;
 function body(role){const r=roles[role];ck("complete role "+role,!!r&&!!pool[r.computed_git_blob]);U.assertIdentity(norm(pool[r.computed_git_blob].record),norm(r),role);return pool[r.computed_git_blob].body;}
 const reader=body("reader"),template=JSON.parse(body("template")),contract=JSON.parse(body("contract")),recipe=JSON.parse(body("recipe"));
 const py=body("controller"),scope=JSON.parse(body("scope")),inactive=JSON.parse(body("inactive"));
 const source=body("target_source"),audit=body("target_audit"),engine=body("engine");
 const donor=body("donor_reader"),row=scope.targets[0];
 for(const [role,pin]of Object.entries({
   reader:"ed100e12cf53718c7b5151908e71d0e11b0a5670",template:"39030815c2f0326167fb04f3ed1077aee6ca42ef",
   controller:"b5958bebc2cab6a3dc424e3c3837adc16b37759c",scope:"27536e0efefdad42b9f2862750c263f943280f0e",
   inactive:"9e3fcfa852f8d975c85fa4acca20b72f4855ca37",target_source:"83c8c006dca051780069838832fac7f66665802c",
   target_audit:"3ba9f2c02d782c0d1fa148f42fe5a8f139ee2896",generic_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",
   byte_utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"}))ck("exact selected "+role,roles[role].computed_git_blob===pin);
 for(const role of ["reader","template","contract","recipe"])ck("sole index selects "+role,same(norm(ix.selected[role]),norm(roles[role])));
 ck("unmodified primitive prefix",donor.slice(0,donor.indexOf("  require(obj(input)")).replace("verifyFoundation222Actual","verifyA0Consumer25Actual").trimEnd()===reader.slice(0,reader.indexOf("  const FIXED =")).trimEnd());
 let stageCount=0,spanCount=0;
 for(const pair of inv.pairs){
   let current=pool[pair.before.computed_git_blob].body;
   auth(pool[pair.before.computed_git_blob],pair.before.computed_git_blob,pair.role+" whole before");
   for(const s of pair.stages){
     stageCount++;
     ck(pair.role+" stage"+s.number+" before continuity",current===pool[s.before.computed_git_blob].body);
     const before=current,spans=[...s.spans].sort((a,b)=>a.offset-b.offset);
     let last=-1;
     for(const t of spans){spanCount++;ck(pair.role+" positioned before",Number.isSafeInteger(t.offset)&&t.offset>=0&&t.offset>=last&&current.slice(t.offset,t.offset+t.before.length)===t.before);last=t.offset+t.before.length;}
     for(const t of [...spans].reverse())current=current.slice(0,t.offset)+t.after+current.slice(t.offset+t.before.length);
     ck(pair.role+" whole stage after",current===pool[s.after.computed_git_blob].body);
     let back=current,delta=0;const reverse=[];
     for(const t of spans){reverse.push({...t,new_offset:t.offset+delta});delta+=t.after.length-t.before.length;}
     for(const t of reverse.reverse()){ck(pair.role+" positioned inverse",back.slice(t.new_offset,t.new_offset+t.after.length)===t.after);back=back.slice(0,t.new_offset)+t.before+back.slice(t.new_offset+t.after.length);}
     ck(pair.role+" exact inverse before",back===before);
   }
   ck(pair.role+" final exact selected body",current===pool[pair.after.computed_git_blob].body);
 }
 ck("full4/11/11 source inverse",inv.pairs.length===4&&stageCount===11&&spanCount===11);
 ck("all12 literal producer runtime files",Object.keys(src.runtime_files).length===12);
 for(const [path,record]of Object.entries(src.runtime_files)){
   const p=record.record||record;
   ck("runtime body exists "+path,!!pool[p.computed_git_blob||p.git_blob]);
   if(pool[p.computed_git_blob||p.git_blob])U.assertIdentity(norm(pool[p.computed_git_blob||p.git_blob].record),norm(p),"runtime "+path);
 }
 const expectedCounts={accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,accepted_sidecar_files:38,new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,final_context_objects:40,final_context_files:81,new_modules:1,new_endpoints:2,explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0};
 ck("strict39/78 to39/80 to40/81",same(scope.counts,expectedCounts));
 ck("separate38 ileans and exact117 input",Object.keys(scope.accepted_sidecar_custody).length===38&&Object.keys(scope.accepted_context).length===78&&scope.direct_input_count===117&&scope.direct_input_paths.length===117);
 ck("39 pairs, one target, no infrastructure",scope.accepted_pairs.length===39&&scope.targets.length===1&&scope.infrastructure.length===0);
 const stageOrder=[{name:"01_compile_consumer",kind:"compile",original_kind:"source"},{name:"02_full13_full12_audit",kind:"audit",original_kind:"audit"},{name:"03_default_official_replay",kind:"replay",original_kind:"replay"}];
 ck("literal compile audit replay order",same(scope.stage_order,stageOrder));
 ck("zero prior",same(scope.prior_native_costs,{attempts:0,active_seconds:0}));
 for(const key of ["extra_native_processes","compiler_version_processes","support_calls","history_calls"])ck("zero "+key,scope[key]===0);
 const endpoints=["Direct196Overflow.AZeroTwelfthGrowingRayExclusion.twelfth_front_nongrowing","Direct196Overflow.AZeroTwelfthGrowingRayExclusion.actual_nongrowing_twelfth_from_eleventh"];
 ck("actual namespace distinct from import module",row.namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion"&&row.module==="P196."+row.namespace);
 ck("full13 plus12 endpoints",same(row.endpoints,endpoints)&&same(row.full_statements.map(x=>x.explicit_arguments),[13,12]));
 for(const f of row.full_statements){
   ck("literal source full header "+f.endpoint,source.split(f.public_header+" := by").length===2);
   ck("literal imported caller "+f.endpoint,audit.split(f.full_block).length===2);
   ck("all explicit arguments "+f.endpoint,f.argument_names.length===f.explicit_arguments&&f.full_call==="exact "+f.endpoint.split(".").pop()+" "+f.argument_names.join(" "));
 }
 ck("source import closure literal",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),row.imports));
 ck("audit import exactly consumer",same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[row.module]));
 for(const [label,text,tokens]of [["source",source,row.source_query_tokens],["audit",audit,row.audit_query_tokens]]){
   ck(label+" exactly two query tokens",same([...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),tokens)&&tokens.length===2);
   ck(label+" full qualified endpoint names",same(tokens.map(x=>row.namespace+"."+x),endpoints));
 }
 const limits={aggregate_active_seconds:180,overall_cpu_seconds:180,overall_wall_seconds:180,active_stop_headroom_seconds:0.2,sampled_rss_bytes:3221225472,virtual_memory_bytes:8589934592,sample_interval_seconds:0.05,cleanup_wall_seconds:5,one_cpu:true,threads:1,default_stack_unchanged:true};
 for(const [k,v]of Object.entries(limits))ck("exact finite "+k,scope.limits[k]===v);
 ck("contract limits exact scope",same(Object.keys(contract.process_contract.limits).sort(),Object.keys(scope.limits).sort())&&Object.keys(scope.limits).every(k=>contract.process_contract.limits[k]===scope.limits[k]));
 function matching(text,start,open,close){
   ck("source delimiter exists "+open,start>=0&&text[start]===open);
   let depth=0,q=null,escaped=false;
   for(let i=start;i<text.length;i++){const ch=text[i];if(q){if(escaped)escaped=false;else if(ch==="\\")escaped=true;else if(ch===q)q=null;continue;}if(ch==="\""||ch==="'"){q=ch;continue;}if(ch===open)depth++;else if(ch===close&&--depth===0)return{text:text.slice(start,i+1),end:i+1};}
   throw Error("Unclosed source delimiter");
 }
 function arrayAfter(text,marker){const p=text.indexOf(marker);ck("literal array marker "+marker,p>=0);return JSON.parse(matching(text,text.indexOf("[",p),"[","]").text);}
 function dictAfter(marker){
   const p=py.indexOf(marker);ck("literal producer dictionary "+marker,p>=0);
   const text=matching(py,py.indexOf("{",p),"{","}").text;
   const names=[];let level=0;
   for(let i=0;i<text.length;i++){
     const ch=text[i];if(ch==="\""||ch==="'"){const quote=ch;let j=i+1,value="",escape=false;for(;j<text.length;j++){if(escape){value+=text[j];escape=false;}else if(text[j]==="\\")escape=true;else if(text[j]===quote)break;else value+=text[j];}let k=j+1;while(/\s/.test(text[k]||"")&&k<text.length)k++;if(level===1&&text[k]===":")names.push(value);i=j;continue;}
     if("{[(".includes(ch))level++;else if("}])".includes(ch))level--;
   }
   ck("unique dictionary keys "+marker,new Set(names).size===names.length);return names;
 }
 const sorted=a=>[...a].sort();
 const joins=[];
 function keyJoin(label,producerMarker,readerMarker,omit=[]){
   const pk=dictAfter(producerMarker).filter(x=>!omit.includes(x)),rk=arrayAfter(reader,readerMarker);
   ck("literal writer/reader dictionary "+label,same(sorted(pk),sorted(rk)),{producer:pk,reader:rk});
   joins.push({role:label,producer_fields:pk,reader_fields:rk});
 }
 keyJoin("process start",'start = {"schema": "p196-original18-owned-stage-start-v1"',"const startFields=");
 keyJoin("process result added fields",'rec = {**start',"const resultExtraFields=",["schema","status"]);
 keyJoin("stage input",'g.write_json(self.evidence / "stage-inputs"',"const inputFields=");
 keyJoin("stage result",'receipt = {"schema": "p196-a0-consumer25-native-stage-v1"',"const stageFields=");
 keyJoin("attempt",'result = {"schema": "p196-a0-consumer25-attempt-v1"',"const attemptFields=");
 keyJoin("runtime receipt",'runtime_receipt = {"schema": "p196-a0-consumer25-original-runtime-validation-v1"','keys(r,["schema","status","manifest_record"');
 keyJoin("parent receipt",'receipt = {"schema": "p196-a0-consumer25-exact39-parent-validation-v1"','keys(p,["schema","status","current_execution"');
 keyJoin("acceptance",'receipt = {"schema": "p196-a0-consumer25-scoped-acceptance-v1"','keys(a,["schema","status","current_execution"');
 keyJoin("accepted module",'self.accepted[row["module"]] = {','keys(acceptedCurrent,[');
 keyJoin("auxiliary receipt",'receipt = {"schema": "p196-a0-consumer25-auxiliary-products-v1"','keys(aux,["schema","stage"');
 keyJoin("measured costs",'return {"aggregate_active_seconds": self.active_seconds','keys(c,["aggregate_active_seconds"');
 const external=arrayAfter(reader,"const externalFields =");
 ck("22 exact current external fields",external.length===22&&new Set(external).size===22&&same(external,contract.external_expected_required)&&same(external,recipe.external_expected_required));
 ck("all22 template values NULL",same(Object.keys(template.external_expected),external)&&Object.values(template.external_expected).every(x=>x===null));
 ck("raw files unbound NULL",template.raw_files===null);
 ck("current physical/custody interface replaces Foundation copy",external.includes("host_input_validation_original")&&external.includes("physical_transport_expected")&&!external.includes("foundation_copy_original")&&!external.includes("current_carrier_expected"));
 ck("materialization input/runtime/custody",same(contract.external_semantics.materialization_paths.required_keys,["input_root","runtime_root","custody_files"])&&contract.external_semantics.materialization_paths.maximum_items===8&&contract.external_semantics.materialization_paths.physical_transport_must_be_protected===true);
 ck("literal binding key set",same(arrayAfter(py,"BINDING_KEYS ="),scope.binding_keys)&&scope.binding_keys.length===22);
 ck("literal117th receipt key set",same(arrayAfter(py,"VALIDATION_KEYS ="),scope.host_input_validation.required_fields)&&scope.host_input_validation.required_fields.length===22);
 for(const [field,role]of [["fixed_scope","scope"],["fixed_binding_template","inactive"],["fixed_target_source","target_source"],["fixed_target_audit","target_audit"]]){
   auth(template[field],roles[role].computed_git_blob,"template fixed "+field);
   ck("complete template source "+field,template[field].body===body(role));
 }
 ck("five immutable authority roles",Object.keys(scope.authorities).length===5&&same(sorted(Object.keys(scope.authorities)),sorted(Object.keys(template.fixed_authorities))));
 for(const [role,record]of Object.entries(scope.authorities))auth(template.fixed_authorities[role],record.git_blob||record.computed_git_blob,"template authority "+role);
 ck("current runtime never inferred",contract.exact_runtime.broad_runtime_equivalence_claim===false&&contract.exact_runtime.runtime_version_calls===0&&contract.exact_runtime.manifest_sha256===scope.runtime.manifest_sha256&&same(contract.exact_runtime.required_original_core,scope.runtime.required_original_core));
 const members=[];
 for(const s of stageOrder){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+s.name+"/"+tail);members.push("stage-inputs/"+s.name+".json","stage-results/"+s.name+".json");}
 members.push("a0-consumer25-parent-validation.json","runtime-original-validation.json","a0-consumer25-acceptance.json","attempt-result.json","auxiliary-products/01_compile_consumer.json","auxiliary-products/02_full13_full12_audit.json");
 ck("exact24 success originals",members.length===24&&same(members,recipe.raw_originals)&&same(members,contract.current_original_transport.native_members));
 ck("two separate originals excluded",same(recipe.separate_originals,["receipts/current-component-binding.json","receipts/host-input-validation.original.json"])&&recipe.separate_originals.every(x=>!members.includes(x)));
 ck("generic decoder unchanged ceilings",same(contract.current_original_transport.unchanged_generic_decoder_limits,{file_bytes:8388608,total_recovered_bytes:25165824,original_log_bytes:33554432}));
 ck("worker stream cap remains distinct",contract.current_original_transport.stream_byte_limit===16777216);
 const obligations=[
 ["no incomplete success",'if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0'],
 ["original lossless parsing","const parsed=U.parseLosslessJSON(U.utf8Decode(bytes));"],
 ["whole raw reauthentication",'U.assertIdentity(U.rawIdentity(bytes),p,name+" whole exact original");'],
 ["raw exact member bijection",'keys(input.raw_files,Object.keys(e.raw_file_records)'],
 ["actual numeric token preservation","[name,a.number_tokens]"],
 ["both path sources genuine",'same(binding[k],e.materialization_paths[k]'],
 ["protected physical transport",'require(physicalCovered,"The actual physical transport'],
 ["original117th body pinned",'pinned(binding.host_input_validation_record,e.host_input_validation_original.record'],
 ["Root source approval consistent",'same(binding.root_source_review,e.host_source_review'],
 ["runtime complete manifest authority",'r.manifest_record.sha256===scope.runtime.manifest_sha256'],
 ["no runtime compatibility inference",'r.compatibility_inferred===false'],
 ["source namespace exact",'row.namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion"'],
 ["full audit arguments",'same(row.audit_example_arities,[13,12]'],
 ["failure early return",'status:"QUALIFIED_A0_CONSUMER25_FAILURE_OR_INCOMPLETE_NO_ADMISSION"'],
 ["failure never admits",'completed_scope_admission:false,accepted_endpoints:[]'],
 ["failed process fields remain NULL",'stage.status==="FAILED"&&stage.process===null&&stage.context_after===null'],
 ["successful process flag",'require(passed&&p.native_process_started&&p.stdout!==null&&p.stderr!==null'],
 ["sampled RSS exactly checked",'p.rss_limit_exceeded===(p.sampled_rss_peak_bytes>3221225472)'],
 ["active headroom literal",'Math.min(finiteFloat(start.overall_remaining_seconds)-0.2,180)'],
 ["active cumulative serial join",'cmp(start.aggregate_active_seconds_before,previousActive)===0'],
 ["CPU budget cannot reset",'cmp(start.cpu_remaining_seconds,previousCPU)<=0'],
 ["complete source/audit axiom set",'keys(observed,expected,name+" exact complete original axiom-query set")'],
 ["only standard axiom observations",'axioms.every(a=>scope.allowed_axioms.includes(a))'],
 ["same source and audit maps",'same(axiomMaps.compile,axiomMaps.audit'],
 ["same current object replay",'same(r.context_after[row.context_object],newObject'],
 ["all retained epochs unchanged",'same(previousContext[path],parent.restored_context_epoch[path]'],
 ["compiler and replay auxiliary isolation",'same(r.auxiliary_products,{}'],
 ["full final40/81",'Object.keys(previousContext).length===81'],
 ["attempt process originals exact",'same(attempt.process_records,processResults'],
 ["final active total exact",'cmp(attempt.native_costs.aggregate_active_seconds,previousActive)===0'],
 ["CPU exact final bound",'between(c.aggregate_measured_child_cpu_seconds,0,180'],
 ["no final admission",'native_success_predicates_completed:true,completed_scope_admission:false'],
 ["object payload remains external",'object_payload_locally_acquired:false'],
 ["both result counts evaluated last",'checks,check_count:checks.length']
 ];
 for(const [label,text]of obligations)ck("reader obligation "+label,reader.includes(text));
 const canonicalPy=canonical(py),canonicalReader=canonical(reader);
 const paired=[
 ["remaining active accounting",'left = self.limits["aggregate_active_seconds"] - self.active_seconds','180-finiteFloat(start.aggregate_active_seconds_before)'],
 ["timeout headroom",'timeout = min(wall - self.limits["active_stop_headroom_seconds"], stage_limit)','Math.min(finiteFloat(start.overall_remaining_seconds)-0.2,180)'],
 ["process active update","self.active_seconds += active_elapsed","finiteFloat(start.aggregate_active_seconds_before)+finiteFloat(p.active_seconds)"],
 ["literal process PASS","passed = returncode == 0 and complete and failure is None and not warning and not residual_group","p.returncode===0&&p.raw_streams_complete&&p.failure===null&&!p.warning_seen&&!p.residual_group_after_leader_exit"],
 ["source/audit axiom agreement",'observed["compile"] == observed["audit"]','same(axiomMaps.compile,axiomMaps.audit'],
 ["no accepted stage calls",'classification == "NEW_SOURCE"','q.classification==="NEW_SOURCE"']
 ];
 for(const [label,p,r]of paired)ck("semantic producer/reader join "+label,canonicalPy.includes(canonical(p))&&canonicalReader.includes(canonical(r)));
 ck("failure returns before complete-success predicates",reader.indexOf('status:"QUALIFIED_A0_CONSUMER25_FAILURE_OR_INCOMPLETE_NO_ADMISSION"')<reader.indexOf("const runtimeReceipt=checkRuntimeReceipt(),parent=checkParentReceipt();"));
 ck("both final check counts computed after checks",reader.split("checks,check_count:checks.length").length===3);
 ck("same-object original epoch not projected away",reader.includes('same(r.context_after,previousContext')&&reader.includes('same(acceptedCurrent.object,newObject')&&reader.includes('same(attempt.present_fresh_objects[row.module],newObject'));
 ck("no actual execution from source checker",input.operations.actual_reader_invocations===0&&input.operations.native_invocations===0&&input.operations.decoder_invocations===0&&input.operations.fixture_invocations===0);
 for(const key of ["author_gate_invocations","old_gate_invocations","provider_original_requests","archive_requests","ref_mutations","selected_source_changes"])ck("operation zero "+key,input.operations[key]===0);
 ck("earlier component-source review disclosed",input.disclosure.earlier_component_source_review===true&&input.disclosure.current_actual_reader_author===false);
 return{schema:"p196-a0-consumer25-independent-native-actual-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_INTERFACE_CURRENT_ORIGINALS_UNBOUND",check_count:checks.length,checks,selected:ix.selected,producer:ix.native_producer,source_inverse:{pairs:inv.pairs.length,stages:stageCount,positions:spanCount,complete_pool_bodies:Object.keys(inv.pool).length,record:src.inverse.record},literal_dictionary_joins:joins,exact_native_members:members,external_fields:external,current_slots_all_null:true,meaningful_scope:{modules:1,endpoints:2,arguments:[13,12],context:[[39,78],[39,80],[40,81]],accepted_sidecars_outside_context:38,direct_inputs:117,stage_order:["compile","audit","official replay"],native_originals:24,separate_originals:2,active_seconds:180,child_cpu_seconds:180,prior_attempts:0},concrete_defects:[],selected_source_changes:0,operations:input.operations,disclosure:input.disclosure,qualifications:["Whole actual R95 compatibility remains unobserved; exact old core byte identities do not establish it. The future native worker must authenticate the complete approved manifest and tree.","This review reads the current actual-reader source and exact producer; it never invokes that reader, native decoder, fixtures or historical gates.","The generic decoder's8MiB per-file cap is intentionally narrower than the native16MiB stream cap. Incomplete recovery cannot enter full-success acceptance.","The current outer reader and separate original decoder remain future external prerequisites; this source review grants no current mathematical admission."]};
}

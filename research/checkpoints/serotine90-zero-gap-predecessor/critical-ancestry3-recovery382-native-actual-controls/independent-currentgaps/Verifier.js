"use strict";
function reviewRecovery382NativeActualSource(I,U){
 const checks=[];const c=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>canonical(a)===canonical(b);
 const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
 const hash=(w,label,git)=>{c(label+" complete body",w&&typeof w.body==="string"&&w.record);const r=U.rawIdentity(U.utf8Encode(w.body,33554432));c(label+" exact bytes",eq(pin(r),pin(w.record))&&(!git||r.computed_git_blob===git));return w.body;};
 const json=(w,label,git)=>JSON.parse(hash(w,label,git));
 const A=json(I.author_input,"complete author source input","58edfca854114cf4fef98778c1349e3cfa0444ef");
 const X=json(I.author_index,"selected author index","c2d866200c9b41c2b34e676315d4b34f975084f9");
 const AC=json(I.author_checks,"held author278 result","fed62843ef3388f4110e417fa386806e7604fdfe");
 const AR=json(I.author_review,"held author source review","61b2843b4a59d8e772c34a1e2ebd9a336f8d67e3");
 c("held278 evidence only",AC.check_count===278&&AC.checks.length===278&&AC.checks.every(x=>x.status==="PASS")&&AR.source_gate_invocations===1);
 c("exact author source pins",eq(X.selected,A.selected)&&eq(AC.selected,A.selected)&&eq(AR.selected,A.selected));
 for(const[k,w]of Object.entries(A.sources))hash(w,"complete author source "+k);
 const C=JSON.parse(A.sources.construction_input.body),V=JSON.parse(A.sources.full_inverse.body);
 for(const[k,w]of Object.entries(C.inputs))hash(w,"complete construction input "+k);
 c("full inverse selected",eq(pin(A.sources.full_inverse.record),pin(X.construction.full_inverse)));
 const pair=Object.fromEntries(V.pairs.map(p=>[p.role,p]));
 c("exact four inverse roles",eq(Object.keys(pair).sort(),["contract","recipe","template","verifier"]));
 for(const[k,p]of Object.entries(pair)){hash(p.before,"whole donor "+k);hash(p.after,"whole selected "+k);c("selected inverse identity "+k,eq(pin(p.after.record),pin(A.selected[k])));c("whole donor input join "+k,p.before.body===C.inputs["donor_"+k].body);}
 const R=pair.verifier.after.body,D=pair.verifier.before.body;
 const T=JSON.parse(pair.template.after.body),DT=JSON.parse(pair.template.before.body);
 const K=JSON.parse(pair.contract.after.body),Q=JSON.parse(pair.recipe.after.body);
 for(const[k,w]of Object.entries(T).filter(([k])=>k.startsWith("fixed_")))hash(w,"whole fixed template "+k);
 const S=JSON.parse(T.fixed_recovery382_host_spec.body),RA=JSON.parse(T.fixed_recovery382_authority.body),N=JSON.parse(T.fixed_scope.body),NB=JSON.parse(T.fixed_binding_template.body);
 const H=C.inputs.producer_host.body,NC=C.inputs.native_controller.body;
 c("exact complete producer host668",pin(C.inputs.producer_host.record).computed_git_blob==="668acaa30f51b7e12c020fe462eb2c4083573fca");
 c("exact complete producer spec587",pin(T.fixed_recovery382_host_spec.record).computed_git_blob==="5870895794fe8d7ee87c2cf4cfafd06f0b2844c4"&&T.fixed_recovery382_host_spec.body===C.inputs.producer_spec.body);
 c("exact whole Root382 authority1f36",pin(T.fixed_recovery382_authority.record).computed_git_blob==="1f36b0b7f3e91886736463ee4543e095d1b9e8ef"&&T.fixed_recovery382_authority.body===C.inputs.recovery_authority.body);
 c("literal native source23171",pin(C.inputs.native_controller.record).computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49");
 c("literal native scope2954 and inactive0def",pin(T.fixed_scope.record).computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&pin(T.fixed_binding_template.record).computed_git_blob==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
 let stages=0,positions=0;
 for(const [role,p]of Object.entries(pair)){
  let s=p.before.body;
  for(const st of p.stages){stages++;positions+=st.positions.length;c("stage before identity "+role+" "+st.label,eq(pin(U.rawIdentity(U.utf8Encode(s,33554432))),pin(st.before_record)));
   const ps=[...st.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);
   c("bounded nonoverlap "+role+" "+st.label,ps.every((x,i)=>Number.isSafeInteger(x.offset_utf16)&&x.offset_utf16>=0&&(!i||x.offset_utf16>=ps[i-1].offset_utf16+ps[i-1].removed.length)));
   for(const x of ps.slice().reverse()){c("exact removed span "+role+" "+st.label,s.slice(x.offset_utf16,x.offset_utf16+x.removed.length)===x.removed);s=s.slice(0,x.offset_utf16)+x.inserted+s.slice(x.offset_utf16+x.removed.length);}
   c("stage after identity "+role+" "+st.label,eq(pin(U.rawIdentity(U.utf8Encode(s,33554432))),pin(st.after_record)));
  }
  c("complete forward "+role,s===p.after.body);
  for(const st of p.stages.slice().reverse()){const ps=[...st.positions].sort((a,b)=>a.offset_utf16-b.offset_utf16);let shift=0;const qs=ps.map(x=>{const at=x.offset_utf16+shift;shift+=x.inserted.length-x.removed.length;return{...x,at};});
   for(const x of qs.slice().reverse()){c("exact reverse span "+role+" "+st.label,s.slice(x.at,x.at+x.inserted.length)===x.inserted);s=s.slice(0,x.at)+x.removed+s.slice(x.at+x.inserted.length);}
  }
  c("complete inverse "+role,s===p.before.body);
 }
 c("whole4 pair12 stage12 position inverse",V.pairs.length===4&&stages===12&&positions===12);
 const labels=["new pure entry","new input schema","fixed custody-only382 authority","exact new outer source pin","separate new execution from failed382","new physical current carrier","complete current-copy provenance","recovery382 result schema","honest physical/virtual result provenance"];
 c("exact nine reader changes",eq(pair.verifier.stages.map(s=>s.label),labels)&&pair.verifier.stages.every(s=>s.positions.length===1));
 const span=(s,a,b)=>{const x=s.indexOf(a),y=s.indexOf(b,x+a.length);c("bounded source span "+a,x>=0&&y>x);return s.slice(x,y);};
 c("native raw/process/epochs logic entire literal block",span(R,"  const stageRows=[]","  const common={")===span(D,"  const stageRows=[]","  const common={"));
 c("native partial/success acceptance entire literal tail",R.slice(R.indexOf("  require(obj(attempt.accepted_fresh_modules)"))===D.slice(D.indexOf("  require(obj(attempt.accepted_fresh_modules)")));
 c("prior cost arithmetic entire literal block",span(R,"  const prior=scope.prior_native_costs","  const recoverySpec=")===span(D,"  const prior=scope.prior_native_costs","  const e=input.external_expected;"));
 c("new function signature only expected entry",R.includes("function verifyCriticalAncestry3Recovery382Actual(input, U)")&&!R.includes("function verifyCriticalAncestry3Recovery378Actual("));
 c("new template schema exact",T.schema==="p196-critical-ancestry3-recovery382-actual-input-v1"&&R.includes('input.schema === "'+T.schema+'"'));
 c("all22 current externals NULL",Object.keys(T.external_expected).length===22&&Object.values(T.external_expected).every(v=>v===null));
 c("no actual raw fixture",eq(T.raw_files,{}));
 c("external key set unchanged",eq(Object.keys(T.external_expected).sort(),Object.keys(DT.external_expected).sort()));
 for(const k of Object.keys(DT).filter(k=>k.startsWith("fixed_")))c("literal fixed historical native authority "+k,eq(T[k],DT[k]));
 c("only two extra fixed bodies",eq(Object.keys(T).filter(k=>!Object.prototype.hasOwnProperty.call(DT,k)).sort(),["fixed_recovery382_authority","fixed_recovery382_host_spec"]));
 c("template selected source pin",eq(pin(T.source_verifier),pin(A.selected.verifier))&&T.source_entry==="verifyCriticalAncestry3Recovery382Actual");
 c("recipe exact template and reader",eq(pin(Q.input_template),pin(A.selected.template))&&eq(pin(Q.verifier),pin(A.selected.verifier))&&Q.entry==="verifyCriticalAncestry3Recovery382Actual(input,U)");
 c("recipe current external boundary",Q.steps.some(x=>x.includes("22 declared external_expected"))&&Q.steps.some(x=>x.includes("physical whole382"))&&Q.steps.some(x=>x.includes("Partial failure")));
 c("contract unchanged scope record",eq(pin(K.fixed_scope),pin(T.fixed_scope.record))&&eq(pin(K.fixed_controller),pin(C.inputs.native_controller.record)));
 c("contract all22 fields NULL",K.future_field_count===22&&K.future_fields_all_null===true&&K.raw_files_empty===true&&eq(K.future_fields,Object.keys(T.external_expected)));
 const prior={attempts:1,wall_seconds:154,cpu_seconds:141};
 c("native selected scope3/6/27/9",N.counts.fresh_modules===3&&N.counts.new_full_endpoints===6&&N.counts.explicit_arguments===27&&N.counts.native_stages===9);
 c("exact six full arities",eq(N.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[6,6],[5,5,0],[5]]));
 c("fixed context1/2 to1/8 to4/11",N.counts.retained_parent_objects===1&&N.counts.retained_parent_context_files===2&&N.counts.initial_context_objects===1&&N.counts.initial_context_files===8&&N.counts.final_context_objects===4&&N.counts.final_context_files===11);
 c("no infrastructure insertion",eq(N.infrastructure,[])&&Object.keys(N.foundation_context).length===2);
 c("literal Foundation source and R95 object",pin(N.foundation.source).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(N.foundation.object).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
 c("same native component from exact host",eq(pin(S.component.controller),pin(C.inputs.native_controller.record))&&eq(pin(S.component.scope),pin(T.fixed_scope.record))&&eq(pin(S.component.inactive_binding),pin(T.fixed_binding_template.record)));
 c("same host native limits runtime",eq(S.native_limits,N.limits)&&eq(S.runtime,N.runtime));
 c("unchanged charged prior and caps",eq(S.native_prior_debits,prior)&&eq(N.prior_native_costs,prior)&&eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.native_group_caps,N.native_group_caps));
 c("nominal1800 retained with cumulative1200",N.limits.overall_wall_seconds===1800&&N.limits.overall_cpu_seconds===1800&&K.remaining_caps.wall_seconds===1046&&K.remaining_caps.cpu_seconds===1059);
 c("one logical failed first-module attempt",eq(N.targets.map(t=>t.prior_native_attempts),[1,0,0])&&N.targets.every(t=>t.source_native_acceptance===null));
 c("Root382 authority key and state",RA.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&RA.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT"&&RA.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER");
 c("same custody-only failed382 execution",eq(RA.execution,{...Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,S.parent[k]])),terminal_outcome:"FAILURE"}));
 c("same exact new382 artifact descriptor",eq(RA.artifact,{...S.parent.artifact,name:S.parent.artifact_name})&&S.parent.artifact.id===17985147567&&S.parent.artifact.bytes===1225176904);
 for(const k of ["primary_binding_record","root_failure_review_record","independent_failure_review_record"])c("exact Root382 parent pin "+k,eq(pin(RA[k]),pin(S.parent[k])));
 c("same virtual378 descriptor and binding",eq(RA.retained378_artifact,S.retained378.artifact)&&eq(pin(RA.retained378_binding_record),pin(S.retained378.primary_binding_record)));
 c("same virtual378 member role",RA.retained378_member===S.current_parent_producer.whole_retained378_member);
 c("no invented382 attempt or admission",RA.new_native_attempts===0&&RA.native_admission===false&&eq(RA.prior_native_costs,prior));
 c("historical body custody remains unheld",RA.archive_body_held===false&&RA.binding_body_held===false&&RA.host_result_body_held===false);
 const newGuard=span(R,"  const recoverySpec=","  const stageRows=[]");
 for(const text of ["recoveryAuthority.new_native_attempt_qualification","e.source_commit!==custodyParent.source_commit","e.run_id!==custodyParent.run_id","e.job_id!==custodyParent.job_id","same(e.workflow_name,recoverySpec.workflow.name","same(e.job_name,recoverySpec.workflow.job_key","keys(binding,Object.keys(inactive)","pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record","same(copy.copied_files,scope.foundation_context"])c("new provenance guard "+text,newGuard.includes(text));
 c("new reader pins exact668 host",newGuard.includes("668acaa30f51b7e12c020fe462eb2c4083573fca")&&newGuard.includes("5870895794fe8d7ee87c2cf4cfafd06f0b2844c4"));
 c("physical382 file path externally joined",newGuard.includes('e.runner_temp+"/"+recoverySpec.paths.output_directory+"/"+recoverySpec.paths.archive')&&newGuard.includes("e.current_carrier_expected.bytes===custodyParent.artifact.bytes")&&newGuard.includes("e.current_carrier_expected.sha256===custodyParent.artifact.sha256"));
 c("native physical path producer matches",H.includes('whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])')&&S.paths.archive==="original/current382-primary.zip");
 const copyWriter=span(H,"        copy = {","        raw = h.json_bytes(copy)");
 const writerFields=[...new Set([...copyWriter.matchAll(/"([A-Za-z0-9_]+)"\s*:/g)].map(m=>m[1]).concat(["source_commit","base_commit","run_id","job_id","attempt"]))].sort();
 const readerMatch=/keys\(copy,(\[[^\n]*\]),"Literal recovery382 Foundation-copy fields"\)/.exec(R);
 c("complete native copy field reader present",!!readerMatch);
 const readerFields=JSON.parse(readerMatch[1]).sort();
 c("exact39 producer consumer contract bijection",writerFields.length===39&&eq(writerFields,readerFields)&&eq(readerFields,[...K.copy_original_fields].sort())&&K.copy_original_field_count===39);
 const copyPins=[
  ["current_recovery_authority_record","input.fixed_recovery382_authority.record",'self.spec["parent"]["root_recovery_authority_record"]'],
  ["current_primary_binding_record","custodyParent.primary_binding_record","self.current_primary_binding_record"],
  ["retained378_primary_binding_record","virtual378.primary_binding_record","self.retained378_primary_binding_record"],
  ["retained378_recovery_authority_record","input.fixed_prior_failure_authority.record",'self.spec["retained378"]["root_recovery_authority_record"]'],
  ["retained_companion_record","recoverySpec.retained378_producer.whole_companion_record","self.retained_companion_record"],
  ["runtime_companion_authority_record","virtual376.root_runtime_authority_record",'self.spec["retained_companion"]["root_runtime_authority_record"]'],
  ["companion_manifest_record","virtual376.manifest_record","self.manifest_record"],
  ["original_producer_primary_binding_record","virtual376.primary_binding_record","self.primary_binding_record"],
  ["runtime_archive_record","recoverySpec.retained378_producer.runtime_archive_record","self.runtime_archive_record"]
 ];
 for(const[k,expect,expression]of copyPins){c("exact copy source field "+k,copyWriter.includes('"'+k+'":'+expression));c("exact native copy field pin "+k,R.includes("pinned(copy."+k+","+expect+","));}
 c("virtual378 full byte descriptor retained",R.includes("copy.retained378_record.bytes===virtual378.artifact.bytes")&&R.includes("copy.retained378_record.sha256===virtual378.artifact.sha256")&&R.includes("copy.retained378_virtual===true"));
 c("closed376 virtual distinction",R.includes("copy.retained_companion_virtual===true")&&copyWriter.includes('"retained_companion_virtual":True'));
 c("same physical carrier in copy and binding",R.includes("pinned(copy.current_carrier_record,binding.current_carrier_record")&&copyWriter.includes('"current_carrier_record":native_pin(self.archive_record)'));
 c("same five execution fields in both originals",R.includes('const execution=["source_commit","base_commit","run_id","job_id","attempt"]')&&R.includes('for(const k of execution)same(copy[k],e[k]')&&R.includes('for(const k of [...execution,"workflow_name","job_name"])same(binding[k],e[k]'));
 c("all native copy reader zero operations",R.includes('["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests"]')&&R.includes("require(copy[k]===0"));
 c("copy source admission remains false",R.includes("copy.native_acceptance_claimed===false")&&copyWriter.includes('"native_acceptance_claimed":False'));
 c("three distinct owned paths",R.includes('["input_root","runtime_root","whole_current_carrier_custody"]')&&R.includes('binding[k].startsWith(e.runner_temp+"/")')&&R.includes("new Set(Object.values(e.materialization_paths)).size===3"));
 const nativeNames=["compiler-before-native",...N.output_contract.native_stage_prefixes,"compiler-after-native"],members=[];
 for(const n of nativeNames){for(const t of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+t);if(n.startsWith("compiler-"))members.push(n+".json");else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
 members.push(...N.output_contract.extra_native_members);
 c("exact native67 list derived from frozen scope",members.length===67&&new Set(members).size===67&&N.output_contract.success_raw_members===67);
 c("exact serial9 prefixes",eq(N.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","07-compile","08-replay","09-audit"]));
 c("separate host2 not native members",S.host_binding_export.maximum_files===2&&S.host_binding_export.native_raw_members_added===0&&S.host_binding_export.members.every(n=>!members.includes(n)));
 c("binding export contract remains literal",S.host_binding_export.prefix==="ANCESTRY3_HOST_BINDING"&&S.host_binding_export.first_transfer_id===9100000000&&eq(K.separate_export.members,S.host_binding_export.members));
 const assertions=[
  ["whole raw bytes","U.assertIdentity(U.rawIdentity(bytes),p,name"],
  ["lossless original JSON","U.parseLosslessJSON(U.utf8Decode(bytes))"],
  ["exact bounded complete chunk joins","require(offset===p.bytes"],
  ["strict67 on success","if (e.terminal_outcome===\"SUCCESS\") require(missingSuccess.length===0"],
  ["serial attempted prefix","same(attempted,stageNames.slice(0,attempted.length)"],
  ["both compiler observations","keys(observedCompilers,[\"before-native\",\"after-native\"]"],
  ["unchanged compiler epoch","same(observedCompilers[\"before-native\"].lean_identity,observedCompilers[\"after-native\"].lean_identity"],
  ["complete context before join","same(r.context_before,epoch"],
  ["compile adds only one object","keys(after,[...Object.keys(epoch),path]"],
  ["same replay audit epoch","same(r.context_after,epoch"],
  ["full argument order","same(fresh.full_statements,row.full_statements"],
  ["allowed axioms","list.every(x=>scope.allowed_axioms.includes(x))"],
  ["same complete source audit axioms","Same source/full imported audit axiom map"],
  ["prior-inclusive remaining wall","between(start.overall_remaining_seconds,0,availableGroupWall"],
  ["prior-inclusive remaining CPU","between(start.cpu_remaining_seconds,1,availableGroupCPU"],
  ["exact measured prior decimal","153.95206555099998"],
  ["exact measured CPU decimal","140.23218999999997"],
  ["no full admission from failure","status:\"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION\""],
  ["failure full admission false","full_component_admission:false"],
  ["new success only pending Root","MATCHED_CRITICAL_ANCESTRY3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"],
  ["no archive ownership claim","host_custody_or_archive_authenticated_by_this_verifier:false"],
  ["no binary acquisition claim","binary_payloads_acquired_or_authenticated_by_this_verifier:false"]
 ];
 for(const[label,text]of assertions)c("inherited native requirement "+label,R.includes(text));
 c("source entry has no module invocation trailer",R.trim().endsWith("}")&&R.match(/verifyCriticalAncestry3Recovery382Actual\(/g).length===1);
 c("no network or filesystem implementation",!/\b(fetch|require|import)\s*\(\s*["'](?:https?:|fs|child_process)/.test(R));
 c("scope no current carrier fixture",N.future_current_execution===null&&N.future_carrier_authority===null&&N.future_foundation_copy===null);
 c("peer disclosed producer and uniform roles",I.authorship.original_critical_native_author===true&&I.authorship.recovery382_host_author===true&&I.authorship.prior_uniform_native_control_peer===true&&I.authorship.new_native_actual_control_author==="StripStatesReview");
 c("no old builder gate actual decoder fixture native provider invocation",Object.values(I.operations).every(x=>x===0));
 return{schema:"p196-critical-ancestry3-recovery382-native-actual-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_NO_ACTUAL_INVOCATION",check_count:checks.length,checks,selected:A.selected,reviewed_author_index:pin(I.author_index.record),reviewed_author_input:pin(I.author_input.record),inverse:{pairs:4,stages,positions},native_scope:{modules:3,endpoints:6,arguments:27,stages:9,native_originals:67,separate_originals:2,copy_fields:39,current_externals_null:22,prior},authorship:I.authorship,operations:I.operations,author278_reinvoked:false,current_execution:null,native_admission:false};
}

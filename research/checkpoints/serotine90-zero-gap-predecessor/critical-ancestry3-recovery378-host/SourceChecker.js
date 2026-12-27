"use strict";
function checkCriticalAncestry3Recovery378HostSource(I,U) {
  const checks=[];
  function ok(id,value){if(!value)throw new Error("SOURCE_CHECK_FAILED: "+id);checks.push({id,pass:true});}
  function norm(x){if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object"){const r={};for(const k of Object.keys(x).sort())r[k]=norm(x[k]);return r;}return x;}
  const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
  const project=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  const id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
  ok("exact source-only input",I.schema==="p196-critical-ancestry3-recovery378-host-complete-source-input-v1"&&I.mode==="SOURCE_ONLY_NO_CURRENT_EXECUTION");
  const V=I.inverse,P=V.pool;
  ok("complete standalone inverse identity",eq(id(JSON.stringify(V,null,2)+"\n"),I.inverse_record));
  ok("full inverse schema",V.schema==="p196-critical-ancestry3-recovery378-host-full-inverse-v1");
  for(const [sha,row] of Object.entries(P))ok("complete body "+sha,typeof row.body==="string"&&eq(id(row.body),project(row.record))&&sha===row.record.computed_git_blob);
  function body(ref){if(!P[ref])throw new Error("Missing complete body "+ref);return P[ref].body;}
  const json=ref=>JSON.parse(body(ref));
  const ref=r=>r.computed_git_blob||r.git_blob;
  ok("27 complete runtime pairs",V.pairs.length===27&&V.counts.file_pairs===27);
  ok("four authored control derivations",V.pairs.filter(p=>p.kind==="SOURCE_DERIVATION").length===4);
  ok("23 literal reviewed input selections",V.pairs.filter(p=>p.kind==="LITERAL_EXISTING_REVIEWED_INPUT_SELECTION").length===23);
  for(const pair of V.pairs){
    let current=body(pair.before_ref);
    for(let si=0;si<pair.stages.length;si++){
      const s=pair.stages[si],before=current;
      ok(pair.role+" stage "+si+" before",eq(id(before),s.before_record));
      let previous=-1;
      for(const sp of s.spans){ok(pair.role+" stage "+si+" positioned span "+sp.offset,Number.isSafeInteger(sp.offset)&&sp.offset>=0&&sp.offset>=previous&&before.slice(sp.offset,sp.offset+sp.before.length)===sp.before);previous=sp.offset+sp.before.length;}
      for(const sp of [...s.spans].reverse())current=current.slice(0,sp.offset)+sp.after+current.slice(sp.offset+sp.before.length);
      ok(pair.role+" stage "+si+" after",eq(id(current),s.after_record));
      let restored=current,shift=0;const inverse=[];
      for(const sp of s.spans){inverse.push({offset:sp.offset+shift,before:sp.after,after:sp.before});shift+=sp.after.length-sp.before.length;}
      for(const sp of inverse.reverse()){ok(pair.role+" stage "+si+" inverse span "+sp.offset,restored.slice(sp.offset,sp.offset+sp.before.length)===sp.before);restored=restored.slice(0,sp.offset)+sp.after+restored.slice(sp.offset+sp.before.length);}
      ok(pair.role+" stage "+si+" inverse complete",restored===before);
    }
    ok("whole pair "+pair.path,current===body(pair.after_ref));
    if(pair.kind==="LITERAL_EXISTING_REVIEWED_INPUT_SELECTION")ok("no input rewrite "+pair.path,pair.before_ref===pair.after_ref&&pair.stages.length===0);
    if(pair.draft_ref)ok("complete unactivatable draft "+pair.role,!!P[pair.draft_ref]);
    if(pair.before_qualification_ref)ok("complete prequalification runtime "+pair.role,!!P[pair.before_qualification_ref]);
  }
  ok("exact58 staged changes",V.counts.stages===58&&V.pairs.reduce((n,p)=>n+p.stages.length,0)===58);
  ok("exact60 positioned changes",V.counts.positions===60&&V.pairs.reduce((n,p)=>n+p.stages.reduce((a,s)=>a+s.spans.length,0),0)===60);
  ok("no earlier source invocation hidden",V.history.source_gate_invocations_before_correction===0);
  const H=body(ref(V.selected.host)),S=json(ref(V.selected.spec)),W=body(ref(V.selected.workflow)),A=json(ref(V.selected.inactive));
  const BH=body(ref(V.baseline.host)),BS=json(ref(V.baseline.spec));
  const N=json(I.refs.native_scope),NC=body(I.refs.native_controller),NI=json(I.refs.native_inactive);
  const NR=json(I.refs.native_author_review),NX=json(I.refs.native_index),R=json(I.refs.current_root_authority);
  const Root=json(I.refs.current_root_final),Peer=json(I.refs.current_peer_review);
  function section(text,name,indent=""){const start=text.indexOf("\n"+indent+"def "+name+"(");const p=start<0?(text.startsWith(indent+"def "+name+"(")?0:-1):start+1;if(p<0)throw new Error("Missing definition "+name);const tail=text.slice(p);const re=indent?/\n    def /g:/\n(?:def |class |if __name__)/g;re.lastIndex=tail.indexOf("\n")+1;const match=re.exec(tail);return match?tail.slice(0,match.index):tail;}
  function has(label,text,needle){ok(label,text.includes(needle));}


  ok("exact repaired component pins",I.refs.native_controller==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49"&&I.refs.native_scope==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&I.refs.native_inactive==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
  ok("exact component author selection",eq(NR.selected,{controller:S.component.controller,scope:S.component.scope,inactive:S.component.inactive_binding}));
  ok("exact reviewed component author state",NR.schema==="p196-critical-ancestry3-retry378-component-author-review-v1"&&NR.status==="PASS_SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW");
  ok("author cumulative prior",eq(NR.prior,S.native_prior_debits));
  ok("final selected-component qualification",S.component.source_selection_status==="EXACT_REPAIRED_COMPONENT_SOURCE_AUTHORITY_BOUND"&&S.component_source_files_pending===false&&!S.qualification.includes("selection is still NULL")&&S.qualification.includes("current activation, execution and native acceptance remain NULL"));
  ok("current failed-parent state",S.state==="ROOT_BOUND_FAILED378_PRIMARY_FOR_ANCESTRY3_RETRY");
  ok("23 supplied26 preflight27 runtime",S.source_files.length===23&&S.source_file_count===23&&S.source_preflight_count===26&&V.pairs.length===27);
  const supplied=Object.fromEntries(S.source_files.map(r=>[r.path,project(r)]));
  ok("all supplied paths unique",Object.keys(supplied).length===23);
  for(const row of S.source_files)ok("selected body/path "+row.path,eq(P[ref(row)].record,project(row))&&V.pairs.some(p=>p.path===row.path&&p.after_ref===ref(row)));
  const nativeRows=NX.publication.paths.slice(0,19);
  ok("19 literal native runtime files",nativeRows.length===19&&nativeRows.every(r=>eq(supplied[r.path],project(r))));
  ok("exact source authority supplied",eq(supplied[S.component.native_source_review_file],S.component.native_source_review_record)&&ref(S.component.native_source_review_record)===I.refs.native_author_review);
  ok("literal native limits/runtime/counts",eq(N.runtime,S.runtime)&&eq(N.limits,S.native_limits)&&eq(N.counts,S.component.native_counts));
  ok("no infrastructure or accepted-native additions",N.infrastructure.length===0&&N.provider_requests_by_component===0&&N.accepted_prefix_native_runs===0);
  ok("3 modules6 endpoints27 arguments",N.targets.length===3&&N.targets.reduce((n,t)=>n+t.endpoints.length,0)===6&&N.targets.reduce((n,t)=>n+t.primary_explicit_arguments,0)===27);
  ok("full arities6/6/5/5/0/5",eq(N.targets.flatMap(t=>t.audit_example_arities),[6,6,5,5,0,5]));
  ok("first logical attempt row1/0/0",eq(N.targets.map(t=>t.prior_native_attempts),[1,0,0]));
  for(const target of N.targets)ok("no selected-source native acceptance "+target.module,target.source_native_acceptance===null);
  for(const [i,target] of N.targets.entries())if(i<2)ok("repaired bytes have no native attempts "+target.module,target.selected_source_native_attempts===0);
  ok("literal selected proof bytes",N.targets[0].git_blob==="b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"&&N.targets[1].git_blob==="9cee5f34b621bf38ed279e395b10b9eaa441e5e6"&&N.targets[2].git_blob==="3f403e842587902872ffb61583aad0b5845b1b0e");
  ok("six exact source/audit inputs",N.fixed_input_files.length===6&&S.component.source_input_map.length===6);
  for(const item of S.component.source_input_map){
    const row=N.fixed_input_files.find(r=>r.path===item.input_path);
    ok("literal input map "+item.input_path,!!row&&eq(project(row),item.record)&&eq(supplied[item.repository_path],item.record));
  }
  for(const row of N.authority_files.concat(N.helpers))ok("literal authority/helper "+row.path,eq(supplied[S.component.directory+"/"+row.path],project(row.record)));
  ok("Foundation-only parent1/2",Object.keys(N.foundation_context).length===2&&eq(S.foundation.context,N.foundation_context)&&N.counts.retained_parent_objects===1&&N.counts.retained_parent_context_files===2);
  ok("strict1/8 to4/11",N.counts.initial_context_objects===1&&N.counts.initial_context_files===8&&N.counts.final_context_objects===4&&N.counts.final_context_files===11);
  ok("exact Foundation source/object",ref(S.foundation.source_record)==="8a865176625283648a8a20dd2411ed77670eb0a2"&&ref(S.foundation.object_record)==="63f80c5d3211e3835241337b7622593246519fb3");
  ok("no old25/31 or other restored objects",S.counts.old25_restoration===0&&S.counts.old31_restoration===0&&S.counts.other_parent_project_objects===0&&S.counts.restored_project_objects===1);
  ok("one cumulative1200 group",eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(N.native_group_caps,S.native_group_caps)&&eq(N.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141})&&eq(N.prior_native_costs,S.native_prior_debits));
  ok("nominal1800 and8GiB oneCPU",N.limits.overall_wall_seconds===1800&&N.limits.overall_cpu_seconds===1800&&N.limits.virtual_memory_bytes===8589934592&&N.limits.threads===1&&N.limits.per_audit_wall_seconds===60);
  ok("inactive current attempt preserves prior1",NI.current_native_prior_attempts===1&&NI.source_commit===null&&NI.run_id===null&&NI.job_id===null);
  ok("literal inherited helpers",S.transport.record===undefined?ref(S.transport)==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5":ref(S.transport.record)==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");


  const p=S.parent,cp=S.current_parent_producer;
  ok("sole new primary17982840804",eq(p.artifact,{id:17982840804,bytes:1221232920,sha256:"73d5793430abad5f0c33aefce4548fd73d3fe76e07403bcef63ece7c06009202"}));
  ok("exact378 failed execution",p.source_commit==="01e4f5675d348f8bebfaace5f9beb3c1348305b2"&&p.base_commit==="a9ebddc965e633fd8a1cb03eb2e14853e5468c0a"&&p.run_id===52125243745&&p.job_id===161179168473&&p.attempt===1&&p.terminal_conclusion==="failure");
  ok("reported106 plus binding107",p.payload_files===106&&p.regular_files===107&&p.archive_prefix==="p196-critical-ancestry3-runtime-companion-evidence/"&&ref(p.primary_binding_record)==="ae0a55699eef3b18476b2b25ecba56866a8b17e7");
  ok("exact final Root and independent failed-only authority",ref(p.root_recovery_authority_record)===I.refs.current_root_authority&&I.refs.current_root_authority==="b901a450ee3c69af6663bf69816abe8f1a882f0f"&&ref(p.root_failure_review_record)===I.refs.current_root_final&&I.refs.current_root_final==="c662b3cccf87f877080ff78a0b4c9fcaa10ee962"&&ref(p.independent_failure_review_record)===I.refs.current_peer_review&&I.refs.current_peer_review==="4a6b1c8829efc53f38fe5251bb3c200544932b1b");
  ok("unheld archive/binding/result qualification",p.archive_body_held===false&&R.current_primary_body_held===false&&R.primary_binding_body_held===false&&R.host_result_body_held===false&&R.current_primary_requests===0);
  ok("Root authority schema and state",R.schema==="p196-critical-ancestry3-recovery378-root-authority-v1"&&R.state==="ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION");
  ok("Root producer/schema projection",eq(R.producer,cp.sources)&&eq(R.artifact,{...p.artifact,name:p.artifact_name})&&eq(R.primary_binding_record,p.primary_binding_record));
  ok("final Root failure state",Root.status==="ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"&&Root.fresh_objects===0&&Root.fresh_endpoints===0&&Root.accepted_before===306&&Root.accepted_after===306);
  ok("independent failure state",Peer.status==="INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION"&&Peer.mathematical_admission===false&&Peer.accepted_counter_before===306&&Peer.accepted_counter_after===306);
  ok("six complete original authority wrappers",eq(Object.keys(R.originals).sort(),["artifacts","attempt","custody_marker","failed_process","failed_stage","terminal_jobs"]));
  for(const [name,row] of Object.entries(R.originals))ok("whole actual378 authority original "+name,eq(id(row.body),row.record));
  const O=Object.fromEntries(Object.entries(R.originals).map(([k,r])=>[k,JSON.parse(r.body)]));
  ok("exact original terminal job",O.terminal_jobs.total_count===1&&O.terminal_jobs.jobs[0].id===p.job_id&&O.terminal_jobs.jobs[0].head_sha===p.source_commit&&O.terminal_jobs.jobs[0].conclusion==="failure");
  ok("exact original primary metadata",O.artifacts.total_count===1&&O.artifacts.artifacts[0].id===p.artifact.id&&O.artifacts.artifacts[0].size_in_bytes===p.artifact.bytes&&O.artifacts.artifacts[0].digest==="sha256:"+p.artifact.sha256);
  ok("reported complete failed custody",O.custody_marker.files===106&&O.custody_marker.status==="COMPLETE_OUTPUT_INVENTORY"&&O.custody_marker.custody_errors===0&&O.custody_marker.unverified_files===0&&O.custody_marker.native_acceptance===false);
  ok("genuine failed-stage NULLs",O.failed_stage.process===null&&O.failed_stage.context_after===null&&O.failed_stage.status==="FAILED"&&O.failed_process.returncode===1&&O.failed_process.timed_out===false);
  ok("failed first source grants no object",O.attempt.last_started_stage==="01-compile"&&eq(O.attempt.accepted_fresh_modules,{})&&eq(O.attempt.present_fresh_objects,{})&&O.attempt.completed_stage_records.length===1);
  ok("exact13 native plus2 originals",Object.keys(cp.native_original_records).length===13&&Object.keys(cp.separate_original_records).length===2&&eq(cp.native_original_records,R.native_original_records)&&eq(cp.separate_original_records,R.separate_original_records));
  ok("no inherited after-compiler/acceptance invention",!Object.keys(cp.native_original_records).some(k=>k.includes("after-native")||k==="critical-ancestry3-acceptance.json"));
  ok("original prior remains0",eq(O.attempt.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
  const lex=R.measured_cost_lexemes;
  ok("original measured lexemes",eq(lex,{wall_seconds:"153.95206555099998",measured_child_cpu_seconds:"140.23218999999997"})&&eq(lex,cp.measured_cost_lexemes)&&eq(lex,N.retry_history.measured_cost_lexemes));
  for(const [key,value] of [["current_wall_seconds",lex.wall_seconds],["current_measured_child_cpu_seconds",lex.measured_child_cpu_seconds]])ok("whole original numeric token "+key,new RegExp('"'+key+'"\\s*:\\s*'+value.replace(/\./g,"\\.")+'(?=\\s*[,}])').test(R.originals.attempt.body));
  function ceiling(s){ok("positive decimal syntax "+s,/^[0-9]+\.[0-9]+$/.test(s));const [whole,fraction]=s.split(".");return Number(BigInt(whole)+(BigInt(fraction)>0n?1n:0n));}
  ok("exact integer ceilings154/141",ceiling(lex.wall_seconds)===154&&ceiling(lex.measured_child_cpu_seconds)===141);
  ok("charged integers are not measurements",R.charged_cost_derivation.charged_integers_are_measurements===false&&eq(R.charged_prior_native_costs,S.native_prior_debits));
  ok("remaining1046/1059 no budget reset",eq(R.remaining_native_budget,{wall_seconds:1046,cpu_seconds:1059})&&1200-154===1046&&1200-141===1059);
  ok("closed companion remains ancestry only",R.retained_companion_artifact_id===17981385223&&R.retained_companion_endpoint_state==="CONSUMED_ONCE_CLOSED"&&ref(R.retained_companion_record)==="96dc23e8e50b4156fe0a1c844eb7dc44107ddf7b"&&eq(R.retained_companion_record,cp.whole_companion_record));
  const oldSources=Object.fromEntries(BS.source_files.map(r=>[r.path,project(r)]));
  oldSources[BS.workflow.controller_path]=V.baseline.host;oldSources[BS.workflow.spec_path]=V.baseline.spec;oldSources[BS.workflow.inactive_path]=V.baseline.workflow;oldSources[BS.parent.root_runtime_authority_file]=S.retained_companion.root_runtime_authority_record;
  ok("actual378 complete22 source snapshot",Object.keys(oldSources).length===22&&eq(oldSources,cp.source_records)&&cp.selected_source_files===22);
  for(const row of V.baseline.dependency_closure)ok("preserved baseline source "+row.path,eq(project(row),P[ref(row)].record));


  for(const name of ["verified_module","complete_record","original_json","native_pin","export_original_component_binding"])ok("unchanged original function "+name,section(H,name)===section(BH,name));
  for(const name of ["small_unpinned_member","extract_runtime_and_foundation_only"])ok("unchanged bounded method "+name,section(H,name,"    ")===section(BH,name,"    "));
  for(const name of ["acquire","current_job","zip_members","read_member","stream_member"])ok("literal inherited transport "+name,!H.includes("def "+name+"(")&&body(I.refs.transport).includes("def "+name+"("));
  const loadSpec=section(H,"load_spec"),preflight=section(H,"source_preflight"),requireParent=section(H,"require_parent");
  const auth=section(H,"authenticate_current378","    "),virtual=section(H,"authenticate_retained_companion","    ");
  const prepare=section(H,"prepare_component_binding","    "),execute=section(H,"execute_component","    "),run=section(H,"run","    "),collect=section(H,"collect");
  const guardRows=[
    ["new source selection gate",loadSpec,'c["source_selection_status"] == "EXACT_REPAIRED_COMPONENT_SOURCE_AUTHORITY_BOUND"'],
    ["native pin literal",loadSpec,I.refs.native_controller],["scope pin literal",loadSpec,I.refs.native_scope],["inactive pin literal",loadSpec,I.refs.native_inactive],
    ["NULL future gate",loadSpec,'all(value is None for value in spec["future"].values())'],
    ["no pending supplied files",loadSpec,'spec["component_source_files_pending"] is False'],
    ["original actual authority required",requireParent,'p["root_recovery_authority_record"]["computed_git_blob"]'],
    ["new artifact sole endpoint",requireParent,'"id":17982840804'],
    ["original failure before request",preflight,"validate_current378_authority(spec,authority_raw,root_raw,peer_raw)"],
    ["retained authority remains separate",preflight,"validate_retained_companion_authority(spec,retained_raw)"],
    ["new authority selected before import",preflight,'review["selected"] == {"controller":cfg["controller"],"scope":cfg["scope"],'],
    ["two-path exact activation",preflight,'{w["active_path"]:"A",w["activation_path"]:"M"}'],
    ["clean base source identities",preflight,'["show",activation["base_commit"]+":"+path]'],
    ["same literal component load",preflight,"scope, scope_raw = component.load_spec()"],
    ["native prior copied exactly",preflight,'scope["prior_native_costs"] == spec["native_prior_debits"]'],
    ["current107 safe enumeration",auth,'len(members) == p["regular_files"] == 107'],
    ["complete106 payload map",auth,'len(files) == b["copied_files"] == p["payload_files"] == 106'],
    ["archive binding bijection",auth,'set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}'],
    ["source snapshots flattened",auth,'"source/"+relative.replace("/","__")'],
    ["original22 snapshots",auth,"len(source_names) == 22"],
    ["stream every current payload",auth,"for name,expected in sorted(files.items()):"],
    ["full selected leaf hash/CRC",auth,"self.stream_member(archive,members[prefix+name],projected(expected),destination)"],
    ["no old accepted batch",auth,'b["observed_ancestry3_acceptance"] is None'],
    ["failed stage processNULL",auth,'stage["process"] is None and stage["context_after"] is None'],
    ["artifact-only result read genuinely",auth,'result = read_selected("receipts/host-result.json")'],
    ["original host failure preserved",auth,'result["failure"] is not None and result["native_failure"] is not None'],
    ["old companion is virtual",auth,'h.TimedSeekReader(retained_stream,producer["whole_companion_record"]["bytes"],self.remaining)'],
    ["current complete before virtual",auth,'self.current_parent_authenticated = True'],
    ["new parent receipt retained",auth,'self.out/"receipts/current378-parent-validation.json"'],
    ["old logical native prior0 preserved",auth,'"original_native_prior_costs":{"attempts":0,"wall_seconds":0,"cpu_seconds":0}'],
    ["new prior is charged not measured",auth,'"charged_integers_are_measurements":False'],
    ["old companion spec separated",virtual,'self.spec["retained_companion"],self.spec["producer"]'],
    ["copy uses physical carrier",prepare,'"current_carrier_record":native_pin(self.archive_record)'],
    ["binding uses physical carrier",prepare,'current_carrier_record=native_pin(self.archive_record)'],
    ["physical custody path",prepare,'whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])'],
    ["new logical native prior1",prepare,'current_native_prior_attempts=1'],
    ["copy preserves separate ancestry",prepare,'"retained_companion_virtual":True'],
    ["actual native binding original retained",prepare,'self.out/"receipts/current-component-binding.json"'],
    ["sole exact native constructor",execute,"self.component.Actual196Ancestry3(self.scope,self.scope_raw,binding,raw)"],
    ["native protected current originals",execute,'gate.protected_inputs[str(path)] = self.g.file_record(path,limit)'],
    ["one native run",execute,"gate.run()"],
    ["always partial close",execute,"gate.close_receipt(failure)"],
    ["67 complete native export",execute,"len(expected_raw) == 67"],
    ["no native missing frames",execute,"not gate.raw_exporter.missing_members and not gate.export_errors"],
    ["new physical archive final hash",execute,'"whole original current378 primary after native close"'],
    ["bounded disk before request",run,'shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"]'],
    ["only current metadata",run,"self.current_job(token)"],
    ["only new archive",run,"path = self.acquire(token)"],
    ["current before runtime",run,"self.authenticate_current378(path)"],
    ["runtime before native",run,"self.materialize_runtime()"],
    ["fixed binding/copy exporter",collect,"export_original_component_binding(spec,out)"],
    ["partial bytes retained",collect,'"classification":"UNVERIFIED_DIAGNOSTIC_BYTES"'],
    ["unverified metadata cannot be complete",collect,'"status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY"'],
    ["sole retained whole378 file",collect,'"current378_parent_artifact":art,"whole_current378_verified":verified'],
    ["collector current binding identity",collect,'files[spec["paths"]["current_primary_binding"]] != spec["parent"]["primary_binding_record"]'],
    ["collector copy binds primary",collect,'"Current copy binds physical current378, not its virtual companion"'],
    ["partial originals cannot become acceptance",collect,'"native_acceptance_claimed_by_collector":False'],
    ["no optional recursive companion",collect,'"optional_companion_selected":False'],
    ["collector genuine selection receipt",collect,'files.get("receipts/compact320-foundation-runtime-view.json")']
  ];
  for(const [label,text,needle] of guardRows)has(label,text,needle);
  ok("sole current archive call",run.split("self.acquire(token)").length===2&&H.split("self.acquire(token)").length===2);
  ok("proper current request/restoration/native ordering",run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)")&&run.indexOf("self.acquire(token)")<run.indexOf("self.authenticate_current378(path)")&&run.indexOf("self.authenticate_current378(path)")<run.indexOf("self.materialize_runtime()")&&run.indexOf("self.materialize_runtime()")<run.indexOf("self.execute_component()"));
  ok("current archive fully authenticated before virtual reader",auth.indexOf("for name,expected in sorted(files.items()):")<auth.indexOf("self.current_parent_authenticated = True")&&auth.indexOf("self.current_parent_authenticated = True")<auth.indexOf("h.TimedSeekReader("));
  ok("new execution stays behind two-path activation",preflight.indexOf('"Inactive current activation"')<preflight.indexOf("validate_current378_authority("));


  ok("literal approved compact descriptor",eq(S.compact320,BS.compact320));
  ok("literal Foundation pair descriptor",eq(S.foundation,BS.foundation));
  ok("literal4672-file R95",eq(S.runtime,BS.runtime)&&S.runtime.regular_file_count===4672&&S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  ok("older full93 source layout remains repository-relative",S.producer.source_snapshot_mode==="REPOSITORY_RELATIVE_UNDER_SOURCE"&&S.producer.selected_source_files===21);
  ok("new primary2GiB and107 bounded entries",S.limits.parent_max_archive_bytes===2147483648&&S.limits.parent_expanded_bytes===2147483648&&S.limits.parent_regular_files===107&&S.limits.parent_zip_entries===1024);
  ok("virtual companion1GiB3 members",S.limits.retained_companion_max_archive_bytes===1073741824&&S.limits.retained_companion_expanded_bytes===1073741824&&S.limits.retained_companion_regular_files===3);
  ok("compact212 and1.5GiB",S.limits.compact_regular_files===212&&S.limits.compact_expanded_bytes===1610612736&&S.counts.compact_disk_copies===0);
  ok("output4GiB finite",S.limits.collection_total_bytes===4294967296&&S.limits.collection_file_limit===4096&&S.limits.nonarchive_bytes===536870912);
  ok("host finite3300/1800/600/300",S.limits.overall_host_wall_seconds===3300&&S.limits.prepare_wall_seconds===1800&&S.limits.download_wall_seconds===600&&S.limits.collection_wall_seconds===300);
  ok("free12GiB before acquisition",S.limits.minimum_free_bytes_before_intake===12884901888);
  ok("literal separate original protocol",eq(S.host_binding_export,BS.host_binding_export)&&S.host_binding_export.prefix==="ANCESTRY3_HOST_BINDING"&&S.host_binding_export.first_transfer_id===9100000000&&S.host_binding_export.maximum_files===2);
  ok("one original binding plus one original copy",eq(S.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]));
  ok("separate original export bounded",S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384&&S.host_binding_export.per_file_bytes===1048576&&S.host_binding_export.total_original_bytes===2097152&&S.host_binding_export.console_bytes===4194304&&S.host_binding_export.wall_seconds===20);
  ok("export adds no native originals or synthesis",S.host_binding_export.native_raw_members_added===0&&S.host_binding_export.original_bytes_rewritten===0&&S.host_binding_export.missing_originals_synthesized===0);
  const raw=new Set(N.output_contract.extra_native_members);
  for(const phase of ["before-native","after-native"]){const name="compiler-"+phase;raw.add(name+".json");for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.add("stages/"+name+"/"+leaf);}
  for(const name of N.output_contract.native_stage_prefixes){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.add("stages/"+name+"/"+leaf);for(const root of ["stage-inputs","stage-results"])raw.add(root+"/"+name+".json");}
  ok("exact67 member success contract",raw.size===67&&N.output_contract.success_raw_members===67&&S.output_raw_contract.native_members===67);
  ok("exact9 serial native stage names",eq(N.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","07-compile","08-replay","09-audit"]));
  ok("both compiler observations mandatory",raw.has("compiler-before-native.json")&&raw.has("compiler-after-native.json")&&S.counts.compiler_observations===2);
  ok("partial failure not batch success",N.output_contract.partial_failure_preserves_completed_prefix===true&&N.output_contract.partial_batch_success===false);
  ok("future source/output fields allNULL",Object.values(S.future).every(v=>v===null)&&Object.values(I.future).every(v=>v===null));
  ok("inactive current activation",A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null&&A.parent_artifact_id===17982840804);
  ok("exact selected control pins",A.controller_git_blob===ref(V.selected.host)&&A.spec_git_blob===ref(V.selected.spec)&&A.workflow_git_blob===ref(V.selected.workflow)&&H.includes('SPEC_GIT = "'+ref(V.selected.spec)+'"'));
  has("workflow exact host pin",W,ref(V.selected.host));has("workflow exact spec pin",W,ref(V.selected.spec));
  ok("workflow least required read permissions",W.includes("contents: read")&&W.includes("actions: read")&&!W.includes("contents: write")&&!W.includes("actions: write"));
  has("workflow fixed native OS timeout",W,"timeout --signal=TERM --kill-after=3s 3300s");
  has("workflow memory limit",W,"ulimit -v 8388608");
  has("workflow90min",W,"timeout-minutes: 90");
  has("workflow partial collect always",W,"id: collect\n        if: always()");
  has("workflow partial upload always",W,"id: primary\n        if: always()");
  has("whole current output upload",W,"runner.temp }}/p196-critical-ancestry3-recovery378-evidence");
  has("native fallback upload",W,"runner.temp }}/p196-critical-ancestry3-strict-foundation");
  has("input fallback upload",W,"runner.temp }}/p196-critical-ancestry3-recovery378-foundation-input");
  has("hidden originals retained",W,"include-hidden-files: true");
  ok("no optional output or second artifact acquisition",!W.includes("runtime_compact")&&!W.includes("download-artifact")&&(W.match(/actions\/upload-artifact/g)||[]).length===1);
  ok("no old source/native/actual gate rerun",Object.values(I.historical_gates).every(v=>v===false)&&Object.values(I.operation_counts).every(v=>v===0));
  return {schema:"p196-critical-ancestry3-recovery378-host-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_CURRENT_EXECUTION",checks,check_count:checks.length,selected:V.selected,complete_input_schema:I.schema,full_inverse_record:I.inverse_record,scope:{modules:3,endpoints:6,arguments:27,native_stages:9,success_native_originals:67,separate_originals:2,supplied_source_files:23,preflight_files:26,runtime_files:27},prior_charged:{attempts:1,wall_seconds:154,cpu_seconds:141},original_measured_lexemes:R.measured_cost_lexemes,carrier:{sole_new_primary:17982840804,physical_current:true,closed_companion_virtual_only:17981385223,all_payloads_required:106,regular_members_required:107},operation_counts:I.operation_counts,actual_output:null,qualification:"Source/data inspection only; no Python/Lean/decoder/native/fixture/provider/ref execution. Current378 archive and complete binding remain unheld until the sole authorized future intake."};
}

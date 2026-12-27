"use strict";
function verifyCriticalAncestryRecovery378HostSourceIndependent(input,U){
  "use strict";
  const checks=[], M=33554432;
  function ok(id,p,detail){if(!p)throw new Error("Independent source check failed: "+id);checks.push({id,status:"PASS",...(detail===undefined?{}:{detail})});}
  function canon(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";}
  const eq=(a,b)=>canon(a)===canon(b);
  function pin(r){if(r.git_blob&&r.computed_git_blob&&r.git_blob!==r.computed_git_blob)throw Error("Conflicting Git pins");if(r.bytes!==undefined&&r.size!==undefined&&r.bytes!==r.size)throw Error("Conflicting byte pins");return {bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
  function rid(body){return U.rawIdentity(U.utf8Encode(body,M));}
  function whole(w,id){ok(id,eq(rid(w.body),pin(w.record)));return w.body;}
  function block(source,name,indent){const lines=source.split("\n"),prefix=" ".repeat(indent)+"def "+name+"(";const start=lines.findIndex(x=>x.startsWith(prefix));if(start<0)throw Error("Missing method "+name);let end=start+1;while(end<lines.length){const x=lines[end];if(x.trim()&&!x.startsWith(" ".repeat(indent+1)))break;end++;}return lines.slice(start,end).join("\n").trimEnd()+"\n";}
  function has(id,body,terms){ok(id,terms.every(x=>body.includes(x)),{required_terms:terms.length});}
  function before(id,body,a,b){ok(id,body.includes(a)&&body.includes(b)&&body.indexOf(a)<body.indexOf(b));}
  function parseRaw(w,id){whole(w,id);return U.parseLosslessJSON(w.body).value;}
  function lex(v){return typeof v==="number"?String(v):v&&typeof v==="object"&&U.NUMBER_TAG in v?v[U.NUMBER_TAG]:String(v);}
  ok("review.mode",input.schema==="p196-critical-ancestry3-recovery378-independent-source-input-v1"&&input.mode==="SOURCE_ONLY_NO_RUNTIME_INVOCATION");
  const authorRaw=whole(input.complete_author_input,"complete.author.input.identity"),I=JSON.parse(authorRaw),V=I.inverse,P=V.pool;
  ok("complete.input.inverse.pin",eq(rid(JSON.stringify(V,null,2)+"\n"),pin(I.inverse_record)));
  for(const [git,w] of Object.entries(P))ok("pool."+git,eq(rid(w.body),pin(w.record))&&git===w.record.computed_git_blob);
  const get=(r)=>{const git=typeof r==="string"?r:r.computed_git_blob??r.git_blob;if(!P[git])throw Error("Missing complete body "+git);return P[git].body;};
  let stages=0,positions=0;const paths=new Set();
  for(const [j,p] of V.pairs.entries()){
    ok("inverse.path."+j,!paths.has(p.path)&&p.path&&!p.path.startsWith("/")&&!p.path.split("/").includes(".."));paths.add(p.path);
    let forward=get(p.before_ref);
    for(const [k,stage] of p.stages.entries()){
      ok("inverse.before."+j+"."+k,eq(rid(forward),pin(stage.before_record)));
      const spans=stage.spans.slice().sort((a,b)=>a.offset-b.offset);let last=0;
      for(const [n,s] of spans.entries()){ok("inverse.span."+j+"."+k+"."+n,Number.isSafeInteger(s.offset)&&s.offset>=last&&forward.slice(s.offset,s.offset+s.before.length)===s.before);last=s.offset+s.before.length;positions++;}
      let after=forward;for(const s of spans.slice().reverse())after=after.slice(0,s.offset)+s.after+after.slice(s.offset+s.before.length);
      ok("inverse.after."+j+"."+k,eq(rid(after),pin(stage.after_record)));
      let reverse=after,shift=0;const transformed=spans.map(s=>{const r={offset:s.offset+shift,before:s.after,after:s.before};shift+=s.after.length-s.before.length;return r;});
      for(const s of transformed.reverse()){if(reverse.slice(s.offset,s.offset+s.before.length)!==s.before)throw Error("Inverse reverse position mismatch");reverse=reverse.slice(0,s.offset)+s.after+reverse.slice(s.offset+s.before.length);}
      ok("inverse.reverse."+j+"."+k,reverse===forward);forward=after;stages++;
    }
    ok("inverse.final."+j,forward===get(p.after_ref));
    if(p.kind==="LITERAL_EXISTING_REVIEWED_INPUT_SELECTION")ok("literal.selection."+j,p.before_ref===p.after_ref&&p.stages.length===0);
  }
  ok("inverse.counts",V.pairs.length===27&&V.counts.file_pairs===27&&V.counts.source_derivation_pairs===4&&V.counts.literal_input_selections===23&&stages===V.counts.stages&&positions===V.counts.positions);
  for(const [key,record] of Object.entries(input.selected))ok("selected."+key,eq(pin(record),pin(V.selected[key]))&&eq(rid(get(record)),pin(record)));
  const H=get(V.selected.host),S=JSON.parse(get(V.selected.spec)),W=get(V.selected.workflow),A=JSON.parse(get(V.selected.inactive)),OH=get(V.baseline.host),OS=JSON.parse(get(V.baseline.spec));
  const N=JSON.parse(get(I.refs.native_scope)),B=JSON.parse(get(I.refs.native_inactive)),NR=JSON.parse(get(I.refs.native_author_review));
  ok("component.literal.pins",I.refs.native_controller==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49"&&I.refs.native_scope==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039"&&I.refs.native_inactive==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38"&&I.refs.native_author_review==="2f721b7ae8f0df0833730e455185097cfc2c0373");
  ok("host.spec.pin",H.includes('SPEC_GIT = "'+V.selected.spec.computed_git_blob+'"'));
  ok("activation.closed",A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null&&Object.values(S.future).every(x=>x===null));
  ok("activation.pins",A.controller_git_blob===V.selected.host.computed_git_blob&&A.spec_git_blob===V.selected.spec.computed_git_blob&&A.workflow_git_blob===V.selected.workflow.computed_git_blob&&A.parent_artifact_id===17982840804);
  ok("qualification.selected.vs.current",!S.qualification.includes("Repaired native component selection is still NULL")&&S.component_source_files_pending===false&&S.component.source_selection_status==="EXACT_REPAIRED_COMPONENT_SOURCE_AUTHORITY_BOUND");
  ok("counts.23.26.27",S.source_files.length===23&&S.source_file_count===23&&S.source_preflight_count===26&&paths.size===27);
  const sourceMap=Object.fromEntries(S.source_files.map(r=>[r.path,pin(r)]));
  ok("source.paths.unique",Object.keys(sourceMap).length===23);
  for(const row of S.source_files)ok("source.body."+row.path,eq(rid(get(row)),pin(row))&&V.pairs.some(p=>p.path===row.path&&p.after_ref===row.computed_git_blob));
  const currentPaths=[S.workflow.controller_path,S.workflow.spec_path,S.workflow.inactive_path,S.workflow.activation_path];
  ok("source.current.roles",currentPaths.every((p,j)=>V.pairs.some(x=>x.path===p&&x.after_ref===[V.selected.host,V.selected.spec,V.selected.workflow,V.selected.inactive][j].computed_git_blob))&&new Set(currentPaths).size===4);
  const c=S.component;
  ok("component.exact.selection",eq(c.controller,pin(P[I.refs.native_controller].record))&&eq(c.scope,pin(P[I.refs.native_scope].record))&&eq(c.inactive_binding,pin(P[I.refs.native_inactive].record)));
  ok("component.author.authority",NR.schema==="p196-critical-ancestry3-retry378-component-author-review-v1"&&NR.status==="PASS_SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW"&&eq(NR.selected,{controller:c.controller,scope:c.scope,inactive:c.inactive_binding})&&eq(NR.prior,S.native_prior_debits));
  for(const [path,record] of [[c.native_source_review_file,c.native_source_review_record],[S.parent.root_recovery_authority_file,S.parent.root_recovery_authority_record],[S.parent.root_failure_review_file,S.parent.root_failure_review_record],[S.parent.independent_failure_review_file,S.parent.independent_failure_review_record],[S.retained_companion.root_runtime_authority_file,S.retained_companion.root_runtime_authority_record],[S.transport.path,S.transport.record],[S.runtime_helper.path,S.runtime_helper.record]])ok("source.alias."+path,eq(sourceMap[path],pin(record)));
  const inputMap=Object.fromEntries(c.source_input_map.map(r=>[r.input_path,pin(r.record)])),fixed=Object.fromEntries(N.fixed_input_files.map(r=>[r.path,pin(r)]));
  ok("six.new.fixed.inputs",Object.keys(inputMap).length===6&&eq(inputMap,fixed));
  for(const r of c.source_input_map)ok("new.source.repository."+r.input_path,eq(sourceMap[r.repository_path],pin(r.record)));
  for(const row of N.authority_files.concat(N.helpers))ok("native.authority.helper."+row.path,eq(sourceMap[c.directory+"/"+row.path],pin(row.record)));
  ok("native.controls.literal",eq(N.runtime,S.runtime)&&eq(N.limits,S.native_limits)&&eq(N.native_group_caps,S.native_group_caps)&&eq(N.prior_native_costs,S.native_prior_debits)&&eq(N.counts,c.native_counts)&&N.infrastructure.length===0);
  ok("native.frozen.scope",N.counts.fresh_modules===3&&N.counts.new_full_endpoints===6&&N.counts.explicit_arguments===27&&N.counts.native_stages===9&&N.counts.initial_context_objects===1&&N.counts.initial_context_files===8&&N.counts.final_context_objects===4&&N.counts.final_context_files===11);
  ok("native.prior.logical.module",eq(S.native_prior_debits,{attempts:1,wall_seconds:154,cpu_seconds:141})&&eq(N.targets.map(t=>t.prior_native_attempts),[1,0,0])&&B.current_native_prior_attempts===1);
  ok("native.caps.not.reset",eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&S.native_limits.virtual_memory_bytes===8589934592);
  ok("native.foundation.literal",eq(N.foundation_context,S.foundation.context)&&eq(N.foundation_authority.record,S.foundation.authority_record)&&Object.keys(N.foundation_context).length===2);
  const oldSource={};
  oldSource[OS.workflow.controller_path]=pin(V.baseline.host);oldSource[OS.workflow.spec_path]=pin(V.baseline.spec);oldSource[OS.workflow.inactive_path]=pin(V.baseline.workflow);
  for(const row of OS.source_files)oldSource[row.path]=pin(row);
  oldSource[OS.parent.root_runtime_authority_file]=pin(OS.parent.root_runtime_authority_record);
  ok("current378.complete.old22",Object.keys(oldSource).length===22&&eq(oldSource,S.current_parent_producer.source_records));
  ok("retained376.producer.literal",eq(S.producer,OS.producer)&&eq(S.compact320,OS.compact320)&&eq(S.runtime,OS.runtime)&&eq(S.foundation,OS.foundation));
  const p=S.parent,cp=S.current_parent_producer,old=S.retained_companion;
  ok("current378.immutable.execution",p.source_commit==="01e4f5675d348f8bebfaace5f9beb3c1348305b2"&&p.base_commit==="a9ebddc965e633fd8a1cb03eb2e14853e5468c0a"&&p.run_id===52125243745&&p.job_id===161179168473&&p.attempt===1&&p.terminal_conclusion==="failure");
  ok("current378.sole.artifact",eq(p.artifact,{id:17982840804,bytes:1221232920,sha256:"73d5793430abad5f0c33aefce4548fd73d3fe76e07403bcef63ece7c06009202"})&&p.payload_files===106&&p.regular_files===107&&p.archive_prefix==="p196-critical-ancestry3-runtime-companion-evidence/");
  ok("current378.binding",p.primary_binding_record.computed_git_blob==="ae0a55699eef3b18476b2b25ecba56866a8b17e7"&&p.primary_binding_record.bytes===31784);
  const auth=JSON.parse(get(I.refs.current_root_authority)),root=JSON.parse(get(I.refs.current_root_final)),peer=JSON.parse(get(I.refs.current_peer_review));
  ok("authority.complete.exact",I.refs.current_root_authority==="b901a450ee3c69af6663bf69816abe8f1a882f0f"&&I.refs.current_root_final==="c662b3cccf87f877080ff78a0b4c9fcaa10ee962"&&I.refs.current_peer_review==="4a6b1c8829efc53f38fe5251bb3c200544932b1b");
  ok("authority.producer.roles",eq(auth.producer,cp.sources)&&eq(auth.primary_binding_record,p.primary_binding_record)&&auth.artifact.id===p.artifact.id&&eq(auth.native_original_records,cp.native_original_records)&&eq(auth.separate_original_records,cp.separate_original_records));
  ok("authority.no.new.credit",auth.new_proof_credit===0&&auth.new_project_object_credit===0&&root.fresh_objects===0&&root.fresh_endpoints===0&&peer.mathematical_admission===false&&root.accepted_before===root.accepted_after);
  const raw={};for(const [name,w] of Object.entries(auth.originals))raw[name]=parseRaw(w,"authority.original."+name);
  ok("authority.old.failure",raw.attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&raw.attempt.last_started_stage==="01-compile"&&eq(raw.attempt.accepted_fresh_modules,{})&&eq(raw.attempt.present_fresh_objects,{})&&raw.failed_stage.process===null&&raw.failed_stage.context_after===null&&lex(raw.failed_process.returncode)==="1"&&raw.failed_process.timed_out===false);
  ok("authority.cost.lexemes",lex(raw.attempt.native_costs.current_wall_seconds)==="153.95206555099998"&&lex(raw.attempt.native_costs.current_measured_child_cpu_seconds)==="140.23218999999997"&&eq(auth.measured_cost_lexemes,cp.measured_cost_lexemes));
  ok("authority.conservative.debit",eq(auth.charged_prior_native_costs,S.native_prior_debits)&&eq(auth.remaining_native_budget,{wall_seconds:1046,cpu_seconds:1059})&&auth.charged_cost_derivation.charged_integers_are_measurements===false);
  ok("authority.original.prior.zero",lex(raw.attempt.prior_native_costs.attempts)==="0"&&lex(raw.attempt.prior_native_costs.wall_seconds)==="0"&&lex(raw.attempt.prior_native_costs.cpu_seconds)==="0");
  ok("authority.archive.unheld",auth.current_primary_body_held===false&&auth.primary_binding_body_held===false&&auth.host_result_body_held===false&&p.archive_body_held===false);
  ok("old.compact.roles",old.artifact.id===17981385223&&old.artifact.bytes===622667940&&cp.whole_companion_record.computed_git_blob==="96dc23e8e50b4156fe0a1c844eb7dc44107ddf7b"&&eq(auth.retained_companion_record,cp.whole_companion_record)&&cp.whole_companion_member==="original/current-runtime-companion.zip");
  const oldAuthority=JSON.parse(get(old.root_runtime_authority_record));for(const [name,w] of Object.entries(oldAuthority.originals))whole(w,"retained376.original."+name);
  const L=S.limits;
  ok("bounded.current.and.views",L.parent_max_archive_bytes===2147483648&&L.parent_expanded_bytes===2147483648&&L.parent_regular_files===107&&L.parent_zip_entries===1024&&L.retained_companion_expanded_bytes===1073741824&&L.retained_companion_regular_files===3&&L.retained_companion_zip_entries===16&&L.compact_regular_files===212&&L.compact_expanded_bytes===1610612736);
  ok("bounded.physical.and.collection",L.minimum_free_bytes_before_intake===12884901888&&L.collection_total_bytes===4294967296&&L.collection_file_limit===4096&&L.prepare_wall_seconds===1800&&L.overall_host_wall_seconds===3300&&L.download_wall_seconds===600&&L.collection_wall_seconds===300);
  const pre=block(H,"source_preflight",0),cur=block(H,"authenticate_current378",4),ret=block(H,"authenticate_retained_companion",4),copy=block(H,"prepare_component_binding",4),run=block(H,"run",4),exec=block(H,"execute_component",4),collect=block(H,"collect",0),close=block(H,"close",4);
  has("preflight.two.paths",pre,['{w["active_path"]:"A",w["activation_path"]:"M"}','[source["source_commit"],activation["base_commit"]]','records = {w["controller_path"]:own,w["spec_path"]:identity(raw),w["inactive_path"]:wr}','len(records) == spec["source_preflight_count"] == len(spec["source_files"])+3']);
  has("preflight.authority.alias.closure",pre,['authority_path in records','parent["root_failure_review_file"] in records','parent["independent_failure_review_file"] in records','retained["root_runtime_authority_file"] in records','review_path.relative_to(workspace).as_posix() in records','validate_current378_authority(spec,authority_raw,root_raw,peer_raw)']);
  has("preflight.repaired.selection",pre,['review["selected"] == {"controller":cfg["controller"],"scope":cfg["scope"],','"inactive":cfg["inactive_binding"]}','review["prior"] == spec["native_prior_debits"]']);
  before("request.preflight.first",block(H,"main",0),"source_preflight(spec,raw)","host.run()");
  before("request.current.job.first",run,"self.current_job(token)","self.acquire(token)");
  before("request.authentication.first",run,"self.authenticate_current378(path)","self.materialize_runtime()");
  before("request.runtime.before.native",run,"self.materialize_runtime()","self.execute_component()");
  ok("request.one.acquire.call",(H.match(/self\.acquire\(token\)/g)||[]).length===1&&!H.includes("requests.get(")&&!H.includes("urllib.request."));
  has("current378.all.member.bijection",cur,['len(members) == p["regular_files"] == 107','len(files) == b["copied_files"] == p["payload_files"] == 106','set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}','for name,expected in sorted(files.items()):','self.stream_member(archive,members[prefix+name],projected(expected),destination)']);
  has("current378.historical.producer",cur,['source_names = {"source/"+relative.replace("/","__")','len(source_names) == 22','b["observed_ancestry3_acceptance"] is None','original_stage_process":None','original_stage_context_after":None']);
  has("current378.failed.originals",cur,['original_native_prior_costs":{"attempts":0,"wall_seconds":0,"cpu_seconds":0}','original_binding','original_copy','producer["native_original_records"]','producer["separate_original_records"]','stage["process"] is None and stage["context_after"] is None','result["native_failure"] is not None','export["native_raw_members_added"]']);
  before("current378.full.auth.before.view",cur,'self.current_parent_authenticated = True','self.authenticate_retained_companion(view)');
  has("current378.virtual.not.copy",cur,['with archive.open(whole_info,"r") as retained_stream:','h.TimedSeekReader(retained_stream,producer["whole_companion_record"]["bytes"],self.remaining)','retained_companion_disk_copies":0']);
  has("retained376.exact3",ret,['set(members) == wanted and len(members) == 3','m["complete_artifact_regular_files"] == 3','self.spec["limits"]["retained_companion_expanded_bytes"]','b["whole_current372_verified"] is True','{"source/"+relative for relative in producer["source_records"]}']);
  has("retained376.virtual.compact",ret,['self.stream_member(archive,compact_info,producer["compact_record"])','h.TimedSeekReader(compact_stream,producer["compact_record"]["bytes"],self.remaining)','self.extract_runtime_and_foundation_only(compact_archive)']);
  for(const name of ["verified_module","complete_record","original_json","native_pin","small_unpinned_member","extract_runtime_and_foundation_only","export_original_component_binding"]){
    const indent=["small_unpinned_member","extract_runtime_and_foundation_only"].includes(name)?4:0;
    ok("literal.method."+name,block(H,name,indent)===block(OH,name,indent));
  }
  const extract=block(H,"extract_runtime_and_foundation_only",4);
  has("runtime.strict.extraction",extract,['212','211','foundation_members','runtime_archive_record','compact_authenticated = True']);
  has("copy.exact.one.pair",copy,['self.component.exact_paths(staged) == set(expected_files)','self.foundation_stage_records == expected_files','os.rename(staged,target)','"project_objects_installed":1,"project_files_installed":2','"other_parent_project_objects_installed":0','"current_native_prior_attempts":1']);
  has("copy.physical.current.carrier",copy,['"current_carrier_record":native_pin(self.archive_record)','whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"])','"retained_companion_virtual":True','"current_primary_binding_record":self.current_primary_binding_record','self.component.check_binding(binding,self.scope)']);
  has("copy.runtime.all.regular",copy,['sum(row.get("type") != "symlink" for row in runtime_records.values()) == 4672','manifest_record["sha256"] == self.scope["runtime"]["manifest_sha256"]']);
  has("component.protected.current",exec,['self.out/self.spec["paths"]["archive"]','self.out/self.spec["paths"]["current_primary_binding"]','self.out/"receipts/current378-parent-validation.json"','gate.protected_inputs[str(path)] = self.g.file_record(path,limit)','gate.close_receipt(failure)','set(gate.raw_exporter.completed) == expected_raw','len(expected_raw) == 67']);
  ok("raw67.plus2.literal",eq(S.output_raw_contract.component_contract,N.output_contract)&&S.output_raw_contract.native_members===67&&S.output_raw_contract.separate_host_binding_members===2&&eq(S.host_binding_export,OS.host_binding_export));
  has("output.current.roles",close,['"whole_current378_record":self.archive_record','"retained_companion_record":self.retained_companion_record','"retained_companion_disk_copies":0','"charged_prior_native_costs":self.spec["native_prior_debits"]','"measured_prior_cost_lexemes":self.spec["current_parent_producer"]["measured_cost_lexemes"]']);
  has("collection.complete.or.partial",collect,['"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY"','"UNVERIFIED_DIAGNOSTIC_BYTES"','"retained_in_output":True','os.rename(path,target)','fallback.append(str(path))','"native_acceptance_claimed_by_collector":False']);
  has("collection.exact.copy.roles",collect,['copy["current_native_prior_attempts"] == 1','copy["current_recovery_authority_record"] == spec["parent"]["root_recovery_authority_record"]','projected(copy["current_carrier_record"]),files[spec["paths"]["archive"]]','"observed_compact_runtime_selection":files.get("receipts/compact320-foundation-runtime-view.json")']);
  has("workflow.pins",W,[V.selected.host.computed_git_blob,V.selected.spec.computed_git_blob,S.workflow.packet_directory,S.workflow.active_path]);
  has("workflow.bounded.custody",W,['cancel-in-progress: false','timeout-minutes: 90','ulimit -v 8388608','timeout --signal=TERM --kill-after=3s 3300s','if: always()','include-hidden-files: true','compression-level: 0','if-no-files-found: error']);
  ok("workflow.only.primary",!W.includes("continue-on-error:")&&!W.includes("select_companion")&&!W.includes("companion-selector")&&S.output_raw_contract.optional_output_companion===false);
  ok("no.current.output.invented",S.output_raw_contract.current_artifact===null&&S.output_raw_contract.current_binding_record===null&&S.output_raw_contract.current_native_originals===null);
  ok("review.no.old.or.native.invocations",Object.values(input.operation_counts).every(x=>x===0));
  return {schema:"p196-critical-ancestry3-recovery378-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_NATIVE_OR_ARTIFACT_ACCEPTANCE",selected:V.selected,source_files:23,preflight_files:26,total_runtime_files:27,complete_body_pool:Object.keys(P).length,inverse:{pairs:27,stages,positions},checks,check_count:checks.length,scope:{modules:3,endpoints:6,explicit_arguments:27,native_stages:9,native_originals:67,separate_host_originals:2},charged_prior:{attempts:1,wall_seconds:154,cpu_seconds:141},current_execution_bound:false,actual_archive_bytes_held:false,operation_counts:input.operation_counts};
}

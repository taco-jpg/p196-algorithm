function reviewCriticalAncestry3OuterSource(input,U) {
 "use strict";
 const checks=[];
 const ok=(name,condition,detail)=>{checks.push({name,pass:condition===true,...(detail===undefined?{}:{detail})});};
 const canon=x=>x===null?"null":Array.isArray(x)?"["+x.map(canon).join(",")+"]":typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const eq=(name,a,b)=>ok(name,canon(a)===canon(b));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 const ident=b=>U.rawIdentity(U.utf8Encode(b,33554432));
 const authenticate=(name,body,record)=>eq(name,ident(body),pin(record));
 const bodyBlock=(s,n,indent=4)=>{
   const lines=s.split("\n"), prefix=" ".repeat(indent)+"def "+n+"(";
   const start=lines.findIndex(l=>l.startsWith(prefix));
   if(start<0)throw Error("Missing source method "+n);
   let end=start+1;
   while(end<lines.length){
     const line=lines[end];
     if(line.trim()&&!line.startsWith(" ".repeat(indent+1))&&/^(?: {0,4})(?:def |class |if __name__)/.test(line))break;
     end++;
   }
   return lines.slice(start,end).join("\n");
 };
 const has=(name,body,tokens)=>ok(name,tokens.every(t=>body.includes(t)),{required_tokens:tokens});
 const order=(name,body,tokens)=>{let p=-1;const indexes=tokens.map(t=>{p=body.indexOf(t,p+1);return p;});ok(name,indexes.every(x=>x>=0)&&indexes.every((x,i)=>i===0||x>indexes[i-1]),{indexes});};
 const O=input.originals;
 ok("input is a source-only complete review",input.source_only===true&&input.schema==="p196-critical-ancestry3-outer-independent-source-input-v1");
 const expectedOriginals={
  "author-index":"2a07f57677d639dab357090f44a79d3d753a7393",
  "input":"f54a7eda3965e28d2af86021eb2425131b204c03",
  "author-checks":"bf12a52836157bd422d54e68e52b375f6cd17d21",
  "author-review":"3f51178a13c389bc570a6bee993c8b418c3802e7",
  "selected-index":"3796080a68d1f632b8cf8c8e898ccedb991a9839",
  "correction-inverse":"28fb4546fccdc789687a2ce3f9fe4780ae6200c4",
  "correction-input":"bd83bce15db4b89c85c59a57f85e27c49a5c864b",
  "correction-checker":"83444f7509fe4057de375104244a3ae0f69fc3b4",
  "correction-checks":"0fedbc07a3f4ae1e3e97c103653c043d8ce515cd",
  "correction-review":"b863cad31a91f0048c639ae293c3ed90cd7ca0ae",
  "final-contract":"e3e754ef8619549f2080edd5312cbfcce7c32f17",
  "api":"b0804c66e0da4ce8943e69704441691b4c48ca28",
  "output-contract":"7678845f49cc8091952d15eab6603a0e3bfe214d",
  "authority-template":"0ba38c8c2d5109ed52373435ddf12917d0139061"
 };
 eq("complete original input member set",Object.keys(O).sort(),Object.keys(expectedOriginals).sort());
 for(const [name,sha] of Object.entries(expectedOriginals)){
  authenticate("whole original "+name,O[name].body,O[name].record);
  eq("selected original "+name,O[name].record.computed_git_blob,sha);
 }
 const I=JSON.parse(O.input.body), J=JSON.parse(O["selected-index"].body), V=I.inverse, P=V.pool;
 const resolve=r=>P[r.body_ref].body;
 const D=JSON.parse(O["correction-inverse"].body);
 eq("original whole inverse identity",ident(JSON.stringify(V,null,2)+"\n").computed_git_blob,"ae873dcd373ab58b1799df03ef28b86f4457f599");
 eq("original complete inverse shape",V.summary,{whole_pairs:22,stages:25,positions:25,complete_pool_bodies:49});
 eq("whole source body pool count",Object.keys(P).length,49);
 for(const [sha,row] of Object.entries(P)){
  authenticate("pooled source "+sha,row.body,row.record);
  eq("pool key "+sha,row.record.computed_git_blob,sha);
 }
 let oldStages=0;
 for(const [i,p] of V.pairs.entries()){
  const a=resolve(p.before),b=resolve(p.after);
  authenticate("inverse "+i+" before",a,p.before.record);authenticate("inverse "+i+" after",b,p.after.record);
  let current=a;
  for(const [j,s] of p.stages.entries()){
   oldStages++;
   authenticate("inverse "+i+"/"+j+" preimage",current,s.before_record);
   eq("inverse "+i+"/"+j+" exact removal",current.slice(s.offset,s.offset+s.before.length),s.before);
   const next=current.slice(0,s.offset)+s.after+current.slice(s.offset+s.before.length);
   authenticate("inverse "+i+"/"+j+" image",next,s.after_record);
   eq("inverse "+i+"/"+j+" reverse",next.slice(0,s.offset)+s.before+next.slice(s.offset+s.after.length),current);
   current=next;
  }
  eq("inverse "+i+" complete forward",current,b);
  for(const s of [...p.stages].reverse()){
   current=current.slice(0,s.offset)+s.before+current.slice(s.offset+s.after.length);
  }
  eq("inverse "+i+" complete reverse",current,a);
 }
 eq("all original positioned source stages",oldStages,25);
 eq("correction inverse counts",D.counts,{pairs:3,stages:4,positions:4});
 const expectedFinal={controller:"1d5cb8349ad8187de7fb8cef55fdcbb43fb2361b",spec:"5b8826bf0e73eb23177db0ad2d0125c624c9f23f",workflow:"20d2f3f434f1f12d520885ff941d4381d1fbcec9",inactive:"2a0b20e69c261bbe18b16027a4c818cc9c34a06c"};
 let correctionStages=0;
 for(const p of D.pairs){
  authenticate("correction "+p.name+" before",p.before.body,p.before.record);
  authenticate("correction "+p.name+" after",p.after.body,p.after.record);
  let current=p.before.body;
  for(const [i,s] of p.stages.entries()){
   correctionStages++;
   authenticate("correction "+p.name+"/"+i+" preimage",current,s.before_record);
   eq("correction "+p.name+"/"+i+" removal",current.slice(s.offset_utf16,s.offset_utf16+s.removed.length),s.removed);
   const next=current.slice(0,s.offset_utf16)+s.inserted+current.slice(s.offset_utf16+s.removed.length);
   authenticate("correction "+p.name+"/"+i+" image",next,s.after_record);
   eq("correction "+p.name+"/"+i+" reverse",next.slice(0,s.offset_utf16)+s.removed+next.slice(s.offset_utf16+s.inserted.length),current);
   current=next;
  }
  eq("correction "+p.name+" complete",current,p.after.body);
  const role=p.name==="activation"?"inactive":p.name;
  eq("correction "+p.name+" original selection",p.before.record,I.selected[role].record);
  eq("correction "+p.name+" final selection",p.after.record,J.selected[role]);
 }
 eq("four correction positions",correctionStages,4);
 const cp=D.pairs.find(p=>p.name==="controller"),wp=D.pairs.find(p=>p.name==="workflow"),ap=D.pairs.find(p=>p.name==="activation");
 eq("sole controller edit count",cp.stages.length,1);
 eq("sole controller edit removed",cp.stages[0].removed,'"observed_compact_runtime_selection":files.get("receipts/compact320-runtime-only-view.json")');
 eq("sole controller edit inserted",cp.stages[0].inserted,'"observed_compact_runtime_selection":files.get("receipts/compact320-foundation-runtime-view.json")');
 for(const [role,sha] of Object.entries(expectedFinal))eq("selected final "+role,J.selected[role].computed_git_blob,sha);
 eq("spec preserved exactly",J.selected.spec,I.selected.spec.record);
 const H=cp.after.body,W=wp.after.body,A=JSON.parse(ap.after.body),S=JSON.parse(resolve(I.selected.spec));
 const N=JSON.parse(resolve(I.native.scope)),NC=resolve(I.native.controller), NB=JSON.parse(resolve(I.native.inactive));
 const PH=resolve(I.producer.host),PS=JSON.parse(resolve(I.producer.spec)),PW=resolve(I.producer.workflow),SEL=resolve(I.producer.selector);
 const T=P["cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"].body,R=P["9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"].body,G=P["c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"].body;
 const OUT=JSON.parse(O["output-contract"].body),AUTH=JSON.parse(O["authority-template"].body);
 eq("native controller literal",I.native.controller.record.computed_git_blob,"b9b2bc84d84000076dd5ae0182e6e7ce0e767464");
 eq("native scope literal",I.native.scope.record.computed_git_blob,"e0a1225ace0de40d1951a16058f9a1fc9fba61eb");
 eq("native binding literal",I.native.inactive.record.computed_git_blob,"d21657b1df0faacb9db44839eab82a5d9d1cbaa3");
 eq("all supplied source rows count",I.files.length,18);
 eq("source map agrees with complete files",S.source_files.map(r=>({path:r.path,record:pin(r)})),I.files.map(r=>({path:r.path,record:pin(r.record)})));
 for(const row of I.files){
  authenticate("selected runtime source "+row.path,resolve(row),row.record);
  const indexed=J.publication_rows.filter(r=>r.path===row.path);
  ok("one published runtime path "+row.path,indexed.length===1);
  if(indexed.length===1)eq("runtime publication pin "+row.path,indexed[0].record,row.record);
 }
 eq("native exact runtime",S.runtime,N.runtime);eq("native exact limits",S.native_limits,N.limits);
 eq("native exact group cap",S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200});
 eq("native no earlier attempt debit",S.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0});
 eq("native group projection",N.native_group_caps,S.native_group_caps);eq("native prior projection",N.prior_native_costs,S.native_prior_debits);
 eq("native exact counters",S.component.native_counts,N.counts);
 eq("no infrastructure",N.infrastructure,[]);
 eq("no old accepted native work",[N.counts.accepted_dependency_compiles,N.counts.accepted_dependency_replays,N.counts.accepted_dependency_audits,N.counts.infrastructure_compiles],[0,0,0,0]);
 eq("three-module interfaces",[N.targets.length,N.targets.reduce((n,t)=>n+t.full_statements.length,0),N.targets.reduce((n,t)=>n+t.full_statements.reduce((m,f)=>m+f.explicit_arguments,0),0)],[3,6,27]);
 eq("per-target full arities",N.targets.map(t=>t.full_statements.map(f=>f.explicit_arguments)),[[6,6],[5,5,0],[5]]);
 eq("strict context counts",[N.counts.retained_parent_objects,N.counts.retained_parent_context_files,N.counts.initial_context_objects,N.counts.initial_context_files,N.counts.final_context_objects,N.counts.final_context_files],[1,2,1,8,4,11]);
 for(const target of N.targets){
  const source=P[target.git_blob].body,audit=P[target.audit.git_blob].body;
  ok("literal new source "+target.module,source.length>0&&audit.length>0);
  for(const f of target.full_statements){
   ok("source header retained "+f.endpoint,source.includes(f.public_header));
   ok("full imported caller retained "+f.endpoint,audit.includes(f.full_block));
   eq("full caller arity "+f.endpoint,f.argument_names.length,f.explicit_arguments);
   eq("full caller audit identity "+f.endpoint,f.audit_git_blob,target.audit.git_blob);
  }
 }
 const fixed=Object.fromEntries(N.fixed_input_files.map(r=>[r.path,pin(r)]));
 eq("six literal source/audit input joins",fixed,Object.fromEntries(S.component.source_input_map.map(r=>[r.input_path,pin(r.record)])));
 eq("Foundation context literal",S.foundation.context,N.foundation_context);
 eq("Foundation source exact",S.foundation.source_record.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("Foundation object exact",S.foundation.object_record.git_blob,"63f80c5d3211e3835241337b7622593246519fb3");
 eq("Foundation bytes and SHA",[S.foundation.object_record.bytes,S.foundation.object_record.sha256],[13922984,"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"]);
 eq("one source one object only",[S.foundation.source_copy_count,S.foundation.object_copy_count,S.foundation.other_parent_project_files,S.foundation.accepted_dependency_native_runs],[1,1,0,0]);
 eq("Foundation authority join",S.foundation.authority_record,N.foundation_authority.record);
 for(const [name,row] of Object.entries(S.compact320.foundation_members)){
  eq("Foundation compact member "+name,name,"parent-context/"+row.context_path);
  eq("Foundation input path "+name,row.input_path,N.paths.foundation_context+"/"+row.context_path);
  eq("Foundation complete byte pin "+name,pin(row.record),pin(N.foundation_context[row.context_path]));
 }
 eq("two Foundation input selections",Object.keys(S.compact320.foundation_members).length,2);
 eq("parent/current authority unbound",Object.values(S.future).every(x=>x===null),true);
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion","artifact_name","manifest_record","primary_binding_record","primary_payload_files","root_runtime_authority_record","observed_selection"])eq("future parent "+k,S.parent[k],null);
 for(const k of ["artifact","primary_artifact"])eq("future artifact "+k,Object.values(S.parent[k]).every(x=>x===null),true);
 eq("inactive activation state",A.state,"INACTIVE_SOURCE_ONLY");
 for(const k of ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"])eq("inactive "+k,A[k],null);
 eq("inactive selected controller",A.controller_git_blob,expectedFinal.controller);
 eq("inactive selected spec",A.spec_git_blob,expectedFinal.spec);
 eq("inactive selected workflow",A.workflow_git_blob,expectedFinal.workflow);
 eq("authority template execution empty",Object.values(AUTH.producer_execution).every(x=>x===null),true);
 eq("authority template no observed originals",Object.values(AUTH.originals).every(x=>x.record===null&&x.body===null),true);
 eq("authority template one copied object no admission",[AUTH.project_objects_to_install,AUTH.native_admission_claimed],[1,false]);
 eq("authority template source producer",AUTH.producer_source,Object.fromEntries(["host","spec","workflow","selector"].map(k=>[k,S.producer[k]])));
 const producerMap={};
 producerMap[PS.workflow.controller_path]=I.producer.host.record;
 producerMap[PS.workflow.spec_path]=I.producer.spec.record;
 producerMap[PS.workflow.inactive_path]=I.producer.workflow.record;
 for(const row of PS.source_files)producerMap[row.path]=pin(row);
 for(const k of ["root_custody_review","independent_custody_review"])producerMap[PS.parent[k+"_file"]]=pin(PS.parent[k+"_record"]);
 for(const k of ["root_custody_review","independent_custody_review","log","closure"])producerMap[PS.current372[k+"_file"]]=pin(PS.current372[k+"_record"]);
 eq("producer exact source count",Object.keys(producerMap).length,21);
 eq("producer source map independently reconstructed",S.producer.source_records,producerMap);
 eq("complete producer rows agree",Object.fromEntries(I.producer.source_files.map(r=>[r.path,pin(r.record)])),producerMap);
 for(const [path,record] of Object.entries(producerMap)){
  const row=I.producer.source_files.find(r=>r.path===path);
  authenticate("producer whole source "+path,resolve(row),record);
 }
 has("literal producer path-preserving writer",bodyBlock(PH,"__init__"),['self.out/"source"/safe_relative(relative)']);
 const auth=bodyBlock(H,"authenticate_companion"),extract=bodyBlock(H,"extract_runtime_and_foundation_only"),runtime=bodyBlock(H,"materialize_runtime"),copy=bodyBlock(H,"prepare_component_binding"),execute=bodyBlock(H,"execute_component"),collect=bodyBlock(H,"collect",0),pre=bodyBlock(H,"source_preflight",0),bound=bodyBlock(H,"require_parent",0),root=bodyBlock(H,"validate_root_authority",0),run=bodyBlock(H,"run");
 has("consumer exact path-preserving source set",auth,['{"source/"+relative for relative in producer["source_records"]}','member = "source/"+relative','expected_record(files[member],expected']);
 ok("no flattened producer reader",!auth.includes('relative.replace("/","__")'));
 has("distinct current writer retained",bodyBlock(H,"__init__"),['self.out/"source"/relative.replace("/","__")']);
 has("source review and current binding before intake",pre,["require_parent(spec)","validate_root_authority(spec, authority_raw)","len(records) == 22",'activation["base_commit"]+":"+path',"PASS_FOCUSED_SOURCE_CONTRACT_REVIEW_NATIVE_UNRUN"]);
 order("only bounded one intake after current job",run,["require_parent(self.spec)","shutil.disk_usage(self.tmp).free","self.current_job(token)","self.acquire(token)","self.authenticate_companion(path)","self.materialize_runtime()","self.execute_component()"]);
 has("genuine parent authority required",bound,['p["observed_selection"] is True','p["regular_files"] == 3','p["native_admission_required"] is False','p["artifact"]["id"] != p["primary_artifact"]["id"]','p["artifact"]["id"] not in (','complete_record(p[key], key)']);
 has("whole Root original observations authenticated",root,['set(originals) == {"terminal_jobs","artifacts","primary_custody_marker","selector_marker"}',"expected_record(identity(body), row[\"record\"], name)",'value["producer_execution"] == execution','value["producer_source"] ==','job["id"] == p["job_id"]','job["head_sha"] == p["source_commit"]']);
 has("observed complete companion upload required",root,['rows[0]["conclusion"] == "success"','row["size_in_bytes"] == expected["bytes"]','row["workflow_run"]["head_sha"] == p["source_commit"]','custody["whole_current372_verified"] is True','selection["complete_artifact_regular_files"] == 3']);
 has("root source-only role and no synthetic native credit",root,['value["native_admission_claimed"] is False','selection["native_acceptance"] is False','selection["provider_requests"] == selection["native_processes"] == 0']);
 has("three exact whole companion members",auth,['set(members) == wanted and len(members) == 3','p["manifest_record"]','p["primary_binding_record"]','m["selector_record"] == producer["selector"]','m["files"] ==','m["payload_files"] == 2']);
 has("original complete primary identity and no companion-time rewrite",auth,['b["source_commit"] == p["source_commit"]','b["whole_current372_verified"] is True','b["current372_parent_artifact"] == producer["current_parent_descriptor"]','b["optional_companion_selected"] is False','len(files) == b["copied_files"] == p["primary_payload_files"]']);
 order("whole compact hash before virtual nested view",auth,["self.compact_record = self.stream_member(","h.TimedSeekReader(","self.extract_runtime_and_foundation_only(","whole companion after virtual runtime selection","self.parent_authenticated = True"]);
 eq("exact immutable compact",pin(S.compact320.whole_record),{bytes:622486777,computed_git_blob:"23b23a543042e4c1725fe5554f66bb1b58b9f63f",sha256:"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"});
 eq("compact member counts",[S.compact320.archive_files,S.compact320.selected_files],[212,211]);
 has("whole compact inventory closure",extract,['len(members) == p["archive_files"] == 212','len(rows) == p["selected_files"] == selection["file_count"] == 211','set(members) == set(rows)|{p["selection_member"]}','set(relative_rows) == selected_names','selection["selected_byte_total"]']);
 has("compact fixed source and historical binding preserved",extract,['selection["source_commit"] == p["source_commit"]','selection["parent_context_objects"] == 25','selection["parent_context_files"] == 60','selection["compact_contains_nested_history"] is False','selection["interoperability_success_claimed"] is False','binding["whole317_verified"] is True']);
 has("only runtime and Foundation destination selection",extract,['destination = None','if relative == p["runtime_member"]','elif relative in selected_foundation:','self.stream_member(archive,members[prefix+relative],projected(expected),destination)','len(selected_foundation) == 2']);
 has("exact Foundation pin at both historical views",extract,['expected_record(projected(relative_rows[relative]),row["record"]','expected_record(projected(binding["files"][relative]),row["record"]','self.foundation_stage_records == {row["context_path"]:row["record"]']);
 has("all compact receipts preserved",extract,['parent/compact320-selection.original.json','parent/compact320-primary-binding.original.json','receipts/compact320-foundation-runtime-view.json','"complete_regular_files":212,"payload_files":211']);
 eq("R95 exact regular inventory count",S.runtime.regular_file_count,4672);
 eq("R95 manifest exact",S.runtime.manifest_sha256,"7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 eq("R95 archive exact",S.runtime.zip_sha256,"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8");
 has("all RuntimeBootstrap adapter attributes bound",runtime,["adapter.spec =","adapter.runtime, adapter.scope, adapter.g =","adapter.archive_record =","adapter.out =","adapter.counts =","adapter.remaining =","adapter.event =","adapter.extract_runtime(runtime_path)"]);
 has("regular count excludes symlinks",copy,['sum(row.get("type") != "symlink" for row in runtime_records.values()) == 4672']);
 has("exact runtime inventory called",copy,["self.g.runtime_inventory(self.scope,self.runtime,True)",'manifest_record["sha256"] == self.scope["runtime"]["manifest_sha256"]']);
 has("safe one-directory Foundation move",copy,["self.component.exact_paths(staged) == set(expected_files)","self.foundation_stage_records == expected_files","staged.stat().st_dev == self.inputs.stat().st_dev","os.rename(staged,target)"]);
 has("genuine current copy receipt contains exact observed authorities",copy,['"current_carrier_record":native_pin(self.archive_record)','"compact_record":native_pin(self.compact_record)','"copied_files":self.scope["foundation_context"]','"runtime_manifest_record":projected(manifest_record)','"project_objects_installed":1,"project_files_installed":2','"native_acceptance_claimed":False']);
 order("copy receipt exists before current native binding",copy,["new_bytes(self.inputs/","self.foundation_copy_record = identity(raw)","receipts/foundation-copy.original.json","binding.update(","self.component.check_binding(binding,self.scope)","receipts/current-component-binding.json"]);
 has("direct input is exactly source object and current receipt",copy,['self.component.exact_paths(self.inputs) ==','{self.scope["paths"]["foundation_context"]+"/"+name for name in expected_files}','{self.scope["paths"]["foundation_copy_receipt"]}']);
 order("current copy and source authentication precede native",execute,["self.prepare_component_binding()",'self.source["source_records"].items()', "self.component.Actual196Ancestry3(", "gate.run()"]);
 has("whole carrier and originals protected through native",execute,['gate.protected_inputs[str(path)]','gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {}','gate.close_receipt(failure)','whole original companion after native close']);
 has("exact full native output required for success",execute,['len(expected_raw) == 67 and set(gate.raw_exporter.completed) == expected_raw','not gate.raw_exporter.missing_members and not gate.export_errors']);
 const nativeRun=bodyBlock(NC,"run");
 order("native triples and both compiler observations",nativeRun,['self.prepare()','self.observed_compiler("before-native")','for row in self.scope["targets"]:','for kind in ("compile", "replay", "audit")','self.accepted[row["module"]] =','self.observed_compiler("after-native")','self.protected_unchanged(full=True)','self.remaining()','self.status =']);
 has("strict parent epochs and final counts",nativeRun,['len(self.accepted) == 3 and len(self.objects) == 4 and len(final) == 11','len(self.stage_records) == 9','all(final[p] == old for p, old in self.parent_snapshot.items())','"canonical_ledger_written": False']);
 const nr=bodyBlock(NC,"remaining");
 has("cumulative1200 cap no stage reset",nr,['super().remaining()','caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)','caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)']);
 eq("native strict memory threads audit cleanup",[N.limits.virtual_memory_bytes,N.limits.threads,N.limits.per_audit_wall_seconds,N.limits.cleanup_wall_seconds],[8589934592,1,60,3]);
 const members=[...N.output_contract.extra_native_members];
 for(const phase of ["before-native","after-native"]){const name="compiler-"+phase;members.push(name+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+name+"/"+tail);}
 for(let i=1;i<=9;i++){const name=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+name+"/"+tail);for(const dir of ["stage-inputs","stage-results"])members.push(dir+"/"+name+".json");}
 eq("literal success native member set",members.sort(),OUT.native.success_members);
 eq("native original cardinality",new Set(members).size,67);
 eq("partial failure does not admit batch",[N.output_contract.partial_failure_preserves_completed_prefix,N.output_contract.partial_batch_success,OUT.native.completed_prefix_requires_separate_root_and_peer_admission],[true,false,true]);
 eq("two current original roles",S.host_binding_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]);
 eq("two original IDs",OUT.separate_host_originals.transfer_ids,[9100000000,9100000001]);
 eq("native and separate output member counts",[S.output_raw_contract.native_members,S.output_raw_contract.separate_host_binding_members],[67,2]);
 const exported=bodyBlock(H,"export_original_component_binding",0);
 has("export schema and role exact",exported,[S.host_binding_export.schema,S.host_binding_export.prefix,'"BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED"','"native_raw_members_added": 0']);
 has("export preserves absent originals as missing",exported,['missing.append(member)','errors.append({"member": member','"missing_originals_synthesized": 0','"provider_requests": 0, "native_processes": 0']);
 eq("export finite caps",[S.host_binding_export.per_file_bytes,S.host_binding_export.total_original_bytes,S.host_binding_export.console_bytes,S.host_binding_export.chunk_raw_bytes,S.host_binding_export.chunk_base64_bytes,S.host_binding_export.wall_seconds],[1048576,2097152,4194304,12288,16384,20]);
 has("corrected collector observes actual written receipt",collect,['files.get("receipts/compact320-foundation-runtime-view.json")']);
 ok("stale collector lookup eliminated",!collect.includes('files.get("receipts/compact320-runtime-only-view.json")'));
 has("partial collection preserves bytes and counters",collect,['"UNVERIFIED_DIAGNOSTIC_BYTES"','"retained_in_output":True','"PARTIAL_OUTPUT_INVENTORY"','fallback.append(str(path))','"request_counts_known":counts is not None']);
 has("collector validates both copy originals and actual input pair",collect,['expected_record(files[copy_member],copy_record','expected_record(files[current_input_copy],copy_record','expected_record(files[member],row["record"]','"foundation_input_objects_supplied":1 if foundation_supplied else 0']);
 has("collector no native admission or fallback provider",collect,['"collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False','"compact_disk_copies":0,"provider_requests_by_component":0','"optional_companion_selected":False,"expanded_runtime_upload_required":False']);
 const zip=bodyBlock(T,"zip_members"),stream=bodyBlock(T,"stream_member"),download=bodyBlock(T,"acquire"),redirect=bodyBlock(T,"response_parent");
 has("safe exact ZIP entries",zip,["info.orig_filename == info.filename","name not in names","not info.flag_bits & 1","stat.S_IFREG","total <= total_limit","set(members) & directories"]);
 has("full stream bytes and all three hashes",stream,['info.file_size == expected["bytes"]','os.O_EXCL','os.O_NOFOLLOW','count <= info.file_size','expected_record(rec, projected(expected)','destination.chmod(0o444)']);
 has("single endpoint early count and safe storage",redirect,['self.counts["parent_archive_endpoint_requests"] == 0','self.counts["parent_archive_endpoint_requests"] = 1','self.counts["parent_storage_transfers"] = 1','parts.scheme == "https"','parts.username is None and parts.password is None']);
 has("whole exact provider transfer and partial custody",download,['partial = self.out / self.spec["paths"]["partial"]','total <= art["bytes"]','total == art["bytes"] and digest.hexdigest() == art["sha256"]','partial.rename(final)','self.archive_record = file_record']);
 const wantedLimits={parent_max_archive_bytes:1073741824,parent_expanded_bytes:1073741824,parent_regular_files:3,parent_zip_entries:16,compact_regular_files:212,compact_expanded_bytes:1610612736,runtime_total_file_bytes:8589934592,minimum_free_bytes_before_intake:12884901888,prepare_wall_seconds:1800,overall_host_wall_seconds:3300,download_wall_seconds:600,collection_wall_seconds:300,collection_file_limit:4096,collection_total_bytes:4294967296,nonarchive_bytes:536870912};
 for(const [k,v] of Object.entries(wantedLimits))eq("finite bound "+k,S.limits[k],v);
 has("workflow isolated trigger and one strict group",W,[S.workflow.active_path,S.branch,'timeout-minutes: 90','ulimit -v 8388608','--kill-after=3s 3300s','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"']);
 has("workflow exact hashes and hidden complete upload",W,[expectedFinal.controller,expectedFinal.spec,'include-hidden-files: true','compression-level: 0','if-no-files-found: error','retention-days: 14']);
 eq("two always preservation/upload steps",(W.match(/if: always\(\)/g)||[]).length,2);
 ok("no toolchain install or extra native job",!W.includes("elan")&&!W.includes("pip install")&&!W.includes("lake build"));
 for(const role of ["controller","spec","workflow","inactive"]){
  const paths={controller:S.workflow.controller_path,spec:S.workflow.spec_path,workflow:S.workflow.inactive_path,inactive:S.workflow.activation_path};
  const rows=J.publication_rows.filter(r=>r.path===paths[role]);
  ok("selected publication path "+role,rows.length===1);
  if(rows.length===1)eq("selected publication identity "+role,rows[0].record,J.selected[role]);
 }
 eq("publication rows unique",[J.publication_rows.length,new Set(J.publication_rows.map(r=>r.path)).size],[41,41]);
 eq("old479 invocation remains historical",J.source_gate.invocations,1);
 eq("old479 not rerun by author correction",J.baseline_source479_reexecutions,0);
 eq("new61 result preserved",JSON.parse(O["correction-checks"].body).check_count,61);
 eq("new61 source status preserved",JSON.parse(O["correction-checks"].body).failures,0);
 eq("original479 status preserved",JSON.parse(O["author-checks"].body).check_count,479);
 ok("review performs only new source checks",Object.values(input.operations).every(x=>x===0));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-critical-ancestry3-outer-independent-source-checks-v1",status:failures.length?"FAIL_SOURCE_ONLY":"PASS_COMPLETE_FINAL_OUTER_SOURCE_NO_RUNTIME_EXECUTION",check_count:checks.length,failures,selected:J.selected,source_inverse:{original_pairs:22,original_stages:25,original_positions:25,correction_pairs:3,correction_stages:4,correction_positions:4},counts:S.counts,checks,operations:input.operations,qualification:"Independent static whole-source/data/inverse review only. No Python import, native or actual/synthetic invocation. Historical479/199 and new author61 results are authenticated references, not reexecuted. The exact future companion and current execution remain unbound."};
}

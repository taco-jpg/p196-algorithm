"use strict";
function verifyOriginal323Independent(x, U) {
 const checks=[],add=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
 const pin=o=>({bytes:o.bytes,computed_git_blob:o.computed_git_blob===undefined?o.git_blob:o.computed_git_blob,sha256:o.sha256});
 const sort=v=>Array.isArray(v)?v.map(sort):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v);
 const equal=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const byteEqual=(a,b)=>equal(pin(a),pin(b));
 const exact=(s,r)=>typeof s==="string"&&byteEqual(id(s),r);
 const parse=s=>U.parseLosslessJSON(s).value;
 const numeric=v=>typeof v==="number"?v:Number(v.source);
 const count=(s,t)=>s.split(t).length-1;
 const expectedRun={repository:"taco-jpg/p196-algorithm",source_commit:"ae10913c3ba6034d36c095045057ff53528ffadc",base_commit:"72a6a4175b187fce03269a46b832a5e5f1e4e1ae",run_id:52051810530,job_id:160944391370,attempt:1};
 add("input schema",x.schema==="p196-original323-independent-native-input-v1");
 add("exact original execution",equal(x.original_execution,expectedRun));
 add("exact original log identity",exact(x.log.body,x.log.identity)&&x.log.identity.computed_git_blob==="9f85b556a0a6bb4244800b5dd04bdebdea8d4492"&&x.log.identity.bytes===1055752&&x.log.identity.sha256==="d378960c1654ef90dd0af861f2a99b18b4f79042689786109a7eb0eac2bf06dd");
 add("original log intake is Root-owned and closed",x.log.original_log_intake_count===1&&x.log.original_log_closed===true&&x.review_boundary.original_log_requests===0);
 add("unchanged decoder and byte utility",exact(x.decoder.body,x.decoder.identity)&&x.decoder.identity.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1"&&exact(x.utility.body,x.utility.identity)&&x.utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const decoder=Function(x.decoder.body+";return decodeOriginal18NativeRaw;")();
 const decoded=decoder(x.log.body,U,{expectedLog:x.log.identity,expectedFiles:49,expectedChunkBytes:32768});
 add("all49 complete original raw exports",decoded.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&decoded.file_count===49&&decoded.begin_records===49&&decoded.chunk_records===50&&decoded.complete_records===49&&decoded.raw_bytes===714006);
 add("no missing rejected or incomplete transfer",decoded.errors.length===0&&decoded.missing_members.length===0&&decoded.incomplete_transfers.length===0);
 const exports=new Map(x.raw_exports.map(r=>[r.member,r])),decodedByName=new Map(decoded.files.map(r=>[r.member,r]));
 add("49 distinct complete raw input bodies",exports.size===49&&x.raw_exports.length===49);
 for(const f of x.raw_exports){
  const d=decodedByName.get(f.member);
  add("raw console byte join "+f.member,!!d&&exact(f.body,f.record)&&byteEqual(f.record,d.record)&&U.equalBytes(U.utf8Encode(f.body,U.LIMITS.logical_record_bytes),U.decodeCanonicalBase64(d.base64)));
 }
 const original=(name)=>{const v=exports.get(name);if(!v)throw Error("missing member "+name);return parse(v.body);};
 const raw=(name)=>exports.get(name).body;
 add("Root raw49 publication index identity",exact(x.raw_index.body,x.raw_index.identity)&&x.raw_index.identity.computed_git_blob==="9c355d766fc81cc8a9c46757385b261f4bd37a3f");
 const index=parse(x.raw_index.body);
 add("Root complete49 publication agrees",index.file_count===49&&index.unique_blobs===39&&index.raw_byte_total===714006&&index.files.length===49&&index.files.every(f=>exports.has(f.member)&&byteEqual(f.record,exports.get(f.member).record)&&f.sha===f.record.computed_git_blob));
 add("39 exact unique published raw blobs",new Set(x.raw_exports.map(f=>f.record.computed_git_blob)).size===39);
 const stages=Array.from({length:6},(_,j)=>String(j+1).padStart(2,"0")+"-"+["compile","replay","audit"][j%3]);
 const processNames=["compiler-before-native",...stages,"compiler-after-native"];
 const expectedMembers=["attempt-result.json","compact25-validation.json","compiler-before-native.json","compiler-after-native.json","fresh2-acceptance.json",...stages.flatMap(s=>["stage-inputs/"+s+".json","stage-results/"+s+".json"]),...processNames.flatMap(s=>["started.json","process-result.json","stdout.bin","stderr.bin"].map(n=>"stages/"+s+"/"+n))].sort();
 add("complete exact native member set",equal([...exports.keys()].sort(),expectedMembers));
 add("all8 empty stderr files present",decoded.empty_members.length===8&&equal(decoded.empty_members.slice().sort(),processNames.map(n=>"stages/"+n+"/stderr.bin").sort()));
 const files=new Map(x.selected_host_files.map(f=>[f.path,f]));
 const select=suffix=>{const a=x.selected_host_files.filter(f=>f.path.endsWith("/"+suffix));if(a.length!==1)throw Error("selected file "+suffix);return a[0];};
 add("15 immutable selected host bodies",files.size===15&&x.selected_host_files.length===15&&x.selected_host_files.every(f=>exact(f.body,f.record)));
 const scope=JSON.parse(select("scope.json").body),host=JSON.parse(select("host-spec.json").body),component=select("fresh2.py").body,engine=select("helpers/standalone_gate.py").body;
 add("fixed component scope engine and host",pin(select("scope.json").record).computed_git_blob==="889d096e4c244ab96239003edff580196c223449"&&pin(select("fresh2.py").record).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2"&&pin(select("helpers/standalone_gate.py").record).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&pin(select("fresh2_host.py").record).computed_git_blob==="46da8a3302d7983133bea3f07e028e78d926bd56");
 add("exact new scope2 endpoints63",scope.targets.length===2&&equal(scope.targets.map(r=>r.full_statements[0].explicit_arguments),[32,31])&&scope.counts.fresh_modules===2&&scope.counts.native_stages===6&&scope.counts.explicit_arguments===63);
 const acceptance=original("fresh2-acceptance.json"),attempt=original("attempt-result.json"),validation=original("compact25-validation.json");
 for(const [name,o] of [["acceptance",acceptance],["attempt",attempt]]){
  add("exact run join "+name,["source_commit","base_commit","run_id","job_id","attempt"].every(k=>equal(o[k],expectedRun[k])));
  add("complete successful status "+name,o.status==="TWO_NEW_MODULES_TWO_FULL_ENDPOINTS63_ACCEPTED");
 }
 add("no attempt failure or raw export errors",attempt.failure===null&&attempt.raw_export_errors.length===0&&attempt.last_started_stage==="compiler-after-native");
 add("original parent validation complete",validation.status==="EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"&&validation.retained_objects===25&&validation.retained_context_files===60&&validation.new_source_audit_files===4);
 add("accepted parent authority identical",equal(validation.native_parent,scope.admitted_parent)&&equal(acceptance.native_parent,scope.admitted_parent));
 add("same compact authority in current receipts",equal(acceptance.compact_carrier,validation.compact_carrier)&&acceptance.compact_carrier.artifact_id===17951617177&&acceptance.compact_carrier.source_commit===host.parent.source_commit&&acceptance.compact_carrier.run_id===host.parent.run_id&&acceptance.compact_carrier.job_id===host.parent.job_id);
 add("same complete compact bytes",acceptance.compact_carrier.archive_record.bytes===622486777&&acceptance.compact_carrier.archive_record.sha256==="5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"&&equal(acceptance.whole_compact_preserved,validation.whole_compact_record)&&acceptance.whole_compact_preserved.bytes===622486777&&acceptance.whole_compact_preserved.sha256===acceptance.compact_carrier.archive_record.sha256);
 add("original compact selection boundary retained",acceptance.compact_carrier.selected_files===211&&acceptance.compact_carrier.archive_files===212&&acceptance.compact_carrier.selection_record===null&&acceptance.compact_carrier.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"&&equal(acceptance.compact_carrier.primary_binding_record,host.parent.primary_binding_record));
 add("no interop objects or new credit inherited",acceptance.compact_carrier.interoperability_success_required===false&&acceptance.compact_carrier.new_mathematical_credit===0&&acceptance.compact_carrier.source_compiles_claimed===0);
 const parent=validation.parent_context_epoch,final=acceptance.final_context_records;
 add("full parent60 epoch equals acceptance",Object.keys(parent).length===60&&equal(parent,acceptance.parent_context_epoch)&&Object.keys(validation.parent_object_epoch).length===25);
 add("full parent60 exact accepted byte identities",equal(Object.keys(parent).sort(),Object.keys(scope.parent_context).sort())&&Object.keys(parent).every(k=>byteEqual(parent[k],scope.parent_context[k])));
 add("genuine16516-byte ledger unchanged",byteEqual(validation.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger)&&byteEqual(acceptance.whole_genuine_current295_ledger,scope.parent_contract.genuine_current295_ledger)&&acceptance.whole_genuine_ledger_unchanged===true&&acceptance.whole_genuine_current295_ledger.bytes===16516&&acceptance.whole_genuine_current295_ledger.git_blob==="d0df78fd7bdc8be9ce4820b145f0f8ce7164e864");
 add("no parent native work or synthetic acceptance",validation.new_source_compilations===0&&validation.accepted_object_recompilations===0&&validation.accepted_object_replays===0&&acceptance.retained_prefix_recompilations===0&&acceptance.retained_prefix_replays===0&&acceptance.retained_prefix_audit_reruns===0&&attempt.retained_prefix_native_runs===0&&acceptance.infrastructure_new_mathematical_credit===0);
 add("no canonical key trace or ledger entry invented",acceptance.canonical_replay_key===null&&acceptance.canonical_ledger_written===false&&acceptance.canonical_ledger_entries_added===0&&acceptance.trace_synthesized===false&&attempt.canonical_ledger_written===false&&validation.canonical_ledger_written===false&&validation.trace_synthesized===false);
 const fresh=acceptance.fresh_modules,mods=scope.targets.map(t=>t.module);
 add("only2 genuinely new accepted modules",equal(Object.keys(fresh).sort(),mods.slice().sort())&&equal(fresh,attempt.accepted_fresh_modules)&&mods.every(m=>!scope.parent_contract.modules.includes(m)));
 add("2 source2 replay2 full imported audits",acceptance.fresh_module_count===2&&acceptance.fresh_full_endpoint_count===2&&acceptance.fresh_explicit_arguments===63&&acceptance.fresh_source_compilations===2&&acceptance.fresh_same_object_replays===2&&acceptance.fresh_full_imported_audits===2);
 add("six ordered complete stage references",acceptance.current_stage_records.length===6&&equal(acceptance.current_stage_records,attempt.completed_stage_records)&&equal(acceptance.current_stage_records.map(s=>s.name),stages));
 const ctx="/home/runner/work/_temp/p196-original18-standalone/context",rt="/home/runner/work/_temp/p196-fresh2-exact-r95-runtime";
 const lean=rt+"/"+scope.runtime.lean_relative_path,checker=rt+"/"+scope.runtime.checker_relative_path;
 const leanFlags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true","--root="+ctx];
 const processSummary=new Map(decoded.summaries.filter(s=>s.marker==="ORIGINAL18_PROCESS").map(s=>{const o=parse(s.raw_utf8);return[o.name,o];}));
 add("eight genuine process summaries",processSummary.size===8&&equal([...processSummary.keys()].sort(),processNames.slice().sort()));
 function checkProcess(name) {
  const p=original("stages/"+name+"/process-result.json"),s=original("stages/"+name+"/started.json"),out=exports.get("stages/"+name+"/stdout.bin"),err=exports.get("stages/"+name+"/stderr.bin");
  add("process PASS "+name,p.status==="PASS"&&p.returncode===0&&p.failure===null&&p.timed_out===false&&p.warning_seen===false&&p.cleanup_error===null&&p.interrupted_signal===null&&p.residual_group_after_leader_exit===false&&p.stream_limit_exceeded===false&&p.raw_streams_complete===true);
  add("same command and start "+name,p.name===name&&s.name===name&&s.status==="STARTED"&&p.source_commit===expectedRun.source_commit&&s.source_commit===expectedRun.source_commit&&equal(p.command,s.command)&&p.cwd===ctx&&s.cwd===ctx&&equal(p.environment,s.environment));
  add("raw stdout and stderr receipt join "+name,byteEqual(p.stdout,out.record)&&byteEqual(p.stderr,err.record)&&err.record.bytes===0&&p.raw_stdout==="stdout.bin"&&p.raw_stderr==="stderr.bin"&&s.raw_stdout==="stdout.bin"&&s.raw_stderr==="stderr.bin");
  add("bounded unchanged native resource limits "+name,equal(p.cpu_affinity,[0])&&equal(s.cpu_affinity,[0])&&p.virtual_memory_bytes===8589934592&&s.virtual_memory_bytes===8589934592&&p.default_stack_unchanged===true&&s.default_stack_unchanged===true&&numeric(p.elapsed_seconds)>=0&&numeric(p.elapsed_seconds)<=numeric(p.timeout_seconds)&&numeric(p.overall_remaining_seconds)>0&&numeric(p.overall_remaining_seconds)<=1800&&numeric(p.cpu_remaining_seconds)>0&&numeric(p.cpu_remaining_seconds)<=1800&&equal(p.timeout_seconds,s.timeout_seconds));
  add("exact single-thread R95 environment "+name,p.environment.LEAN_NUM_THREADS==="1"&&p.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&p.environment.KERNEL_REPLAY_JOBS==="1"&&p.environment.LEAN_PATH===ctx&&p.environment.LEAN_SYSROOT===rt+"/runtime/toolchain"&&p.environment.LC_ALL==="C"&&p.environment.PATH===rt+"/runtime/toolchain/bin:/bin:/usr/bin");
  const z=processSummary.get(name);
  add("original console process joins full raw "+name,z.status===p.status&&z.returncode===p.returncode&&equal(z.stdout,p.stdout)&&equal(z.stderr,p.stderr));
  return p;
 }
 const proc=new Map(processNames.map(n=>[n,checkProcess(n)]));
 const inputRows=[],receiptRows=[];

 for(let j=0;j<6;j++){
  const name=stages[j],kind=["compile","replay","audit"][j%3],target=scope.targets[Math.floor(j/3)];
  const si=original("stage-inputs/"+name+".json"),r=original("stage-results/"+name+".json"),p=proc.get(name),ref=acceptance.current_stage_records[j];
  inputRows.push(si);receiptRows.push(r);
  add("stage identity and raw reference "+name,r.schema==="p196-original18-native-stage-v1"&&r.status==="PASS"&&r.error===null&&r.kind===kind&&r.module===target.module&&r.classification==="NEW_SOURCE"&&ref.kind===kind&&ref.module===target.module&&ref.classification==="NEW_SOURCE"&&ref.status==="PASS"&&byteEqual(ref.record,exports.get("stage-results/"+name+".json").record));
  add("raw process identical inside native receipt "+name,equal(r.process,p)&&equal(r.command,p.command));
  add("stage input matches source and before epoch "+name,si.module===target.module&&si.classification==="NEW_SOURCE"&&byteEqual(si.source,target.source)&&equal(si.source,r.context_before[target.context_source])&&equal(si.context_before,r.context_before)&&equal(si.direct_dependency_objects,r.direct_dependency_objects));
  const dependencyNames=Object.keys(r.direct_dependency_objects).sort();
  add("same admitted direct dependency objects "+name,equal(dependencyNames,target.imports.slice().sort())&&dependencyNames.every(m=>equal(r.direct_dependency_objects[m],parent[m.replace(/\./g,"/")+".olean"])));
  add("stage full type count follows real audit "+name,si.full_interface_count===(kind==="audit"?1:null));
  add("stage no synthetic canonical key or ledger "+name,r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false);
  const command=kind==="compile"?[lean,...leanFlags,"-o",target.context_object,target.context_source]:kind==="replay"?[checker,"-v",target.module]:[lean,...leanFlags,target.context_audit];
  add("exact selected native command "+name,equal(p.command,command));
  if(kind==="audit")add("full audit60 second bound "+name,p.timeout_seconds===60);
  const beforeKeys=Object.keys(r.context_before).sort(),afterKeys=Object.keys(r.context_after).sort();
  if(kind==="compile"){
   add("fresh only object addition "+name,!beforeKeys.includes(target.context_object)&&equal(afterKeys,[...beforeKeys,target.context_object].sort())&&beforeKeys.every(k=>equal(r.context_before[k],r.context_after[k])));
  }else add("lossless same-object epoch through "+name,equal(r.context_before,r.context_after));
  if(j>0)add("lossless adjacent stage epoch "+name,equal(receiptRows[j-1].context_after,r.context_before));
  const out=raw("stages/"+name+"/stdout.bin");
  if(kind==="replay"){
   add("exact replay output "+name,out==="replaying "+target.module+"\n"&&r.observed_axioms===null);
  }else{
   const m=/^'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]\s*$/.exec(out);
   const names=m?m[2].split(",").map(x=>x.trim()).filter(Boolean).sort():[];
   add("complete allowed axiom observation "+name,!!m&&m[1]===target.endpoints[0]&&equal(names,scope.allowed_axioms.slice().sort())&&equal(r.observed_axioms,{[target.endpoints[0]]:names}));
  }
 }
 const initial=receiptRows[0].context_before,newText=scope.targets.flatMap(t=>[t.context_source,t.context_audit]);
 add("initial64 context has exactly old60 plus four sources",Object.keys(initial).length===64&&equal(Object.keys(initial).sort(),[...Object.keys(parent),...newText].sort()));
 for(const name of Object.keys(parent)){
  add("unchanged retained full fingerprint "+name,equal(parent[name],final[name])&&receiptRows.every(r=>equal(r.context_before[name],parent[name])&&equal(r.context_after[name],parent[name])));
 }
 add("same25 original object epochs",Object.entries(validation.parent_object_epoch).every(([m,r])=>equal(r,parent[m.replace(/\./g,"/")+".olean"])&&equal(r,final[m.replace(/\./g,"/")+".olean"])));
 add("final66 exact terminal epoch",Object.keys(final).length===66&&acceptance.final_context_files===66&&acceptance.final_context_objects===27&&equal(final,receiptRows[5].context_after));
 add("final contains precisely27 objects",Object.keys(final).filter(k=>k.endsWith(".olean")).length===27&&Object.keys(parent).filter(k=>k.endsWith(".olean")).length===25);
 add("final exact added6 names",equal(Object.keys(final).filter(k=>!(k in parent)).sort(),scope.targets.flatMap(t=>[t.context_source,t.context_audit,t.context_object]).sort()));
 function binderNames(h){
  let i=/^(?:example|theorem\s+\S+)/.exec(h)[0].length;const names=[];
  for(;;){while(/\s/.test(h[i]||""))i++;if(h[i]===":")return names;if(h[i]!=="(")throw Error("binder syntax");const p=++i;let d=1;
   for(;i<h.length;i++){if(h[i]==="(")d++;else if(h[i]===")")d--;if(!d)break;}
   const b=h.slice(p,i);names.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i++;
  }
 }
 const currentObjects={};
 for(let k=0;k<2;k++){
  const t=scope.targets[k],f=fresh[t.module],statement=t.full_statements[0],src=select(t.source.path),aud=select(t.audit.path);
  const compile=receiptRows[k*3],replay=receiptRows[k*3+1],audit=receiptRows[k*3+2];
  add("whole exact source and full audit "+t.module,exact(src.body,t.source)&&exact(aud.body,t.audit)&&byteEqual(initial[t.context_source],t.source)&&byteEqual(initial[t.context_audit],t.audit));
  add("literal public and imported full type "+t.module,count(src.body,statement.public_header+" := by")===1&&count(aud.body,statement.full_header+statement.header_delimiter)===1&&count(aud.body,statement.full_call)===1&&statement.full_header.trimEnd()===statement.public_header.replace(/^theorem\s+\S+/,"example"));
  add("exact complete caller arity "+t.module,equal(binderNames(statement.public_header),statement.argument_names)&&statement.argument_names.length===[32,31][k]&&statement.explicit_arguments===[32,31][k]&&statement.full_call.replace(/\s+/g," ").trim()==="@"+statement.endpoint+" "+statement.argument_names.join(" "));
  add("source and imported audit explicit axiom query "+t.module,aud.body.includes("#print axioms "+t.endpoints[0])&&src.body.includes("#print axioms "+t.endpoints[0].split(".").at(-1)));
  add("accepted exact source and literal full statement "+t.module,byteEqual(f.source,t.source)&&equal(f.endpoints,t.endpoints)&&equal(f.full_statements,t.full_statements)&&f.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED");
  add("new object remains same through all three phases "+t.module,equal(f.object,compile.context_after[t.context_object])&&equal(f.object,replay.context_before[t.context_object])&&equal(f.object,replay.context_after[t.context_object])&&equal(f.object,audit.context_before[t.context_object])&&equal(f.object,audit.context_after[t.context_object])&&equal(f.object,final[t.context_object])&&equal(f.object,attempt.present_fresh_objects[t.module]));
  add("new object regular readonly bounded nonempty "+t.module,f.object.bytes>0&&f.object.bytes===f.object.size&&f.object.mode===33060&&f.object.links===1&&f.object.bytes<=536870912);
  add("source and audit identical measured axioms "+t.module,equal(compile.observed_axioms,audit.observed_axioms)&&equal(f.observed_axioms,audit.observed_axioms));
  add("new standalone acceptance has no invented key or trace "+t.module,f.canonical_replay_key===null&&f.ledger_written===false&&f.trace===null);
  add("four text fingerprints unchanged throughout "+t.module,[t.context_source,t.context_audit].every(n=>receiptRows.every(r=>equal(r.context_before[n],initial[n])&&equal(r.context_after[n],initial[n]))&&equal(final[t.context_source],initial[t.context_source])&&equal(final[t.context_audit],initial[t.context_audit])));
  currentObjects[t.module]=pin(f.object);
 }
 add("exact newly measured object identities",currentObjects[mods[0]].computed_git_blob==="782b67b4b48a5c098721d0c8e1302c12896a4787"&&currentObjects[mods[0]].bytes===3609696&&currentObjects[mods[1]].computed_git_blob==="aa887a4152c2eb7e8387df91e8272fb470b387e2"&&currentObjects[mods[1]].bytes===3686184);
 const observed=[];
 for(const phase of ["before-native","after-native"]){
  const o=original("compiler-"+phase+".json"),p=proc.get("compiler-"+phase),stdout=raw("stages/compiler-"+phase+"/stdout.bin");
  add("strict actual compiler observation "+phase,o.status==="EXACT_VERSION_PASSED"&&o.phase===phase&&o.stderr_used_for_version===false&&o.version===scope.runtime.expected_version&&stdout===scope.runtime.expected_version+"\n"&&equal(o.command,[lean,"--version"])&&equal(o.process,p)&&p.timeout_seconds===30);
  add("exact actual Lean binary "+phase,o.lean_identity.sha256===scope.runtime.lean_sha256&&o.lean_identity.bytes===8880&&o.lean_identity.git_blob==="1d71eb1937c09bbb698499dfa83dc5cdd5900c7d");
  add("compiler raw acceptance join "+phase,equal(acceptance.compiler_observations[phase],o));
  observed.push(o);
 }
 add("same compiler binary epoch before and after",equal(observed[0].lean_identity,observed[1].lean_identity));
 add("selected exact R95 runtime identities",scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&scope.runtime.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&scope.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&scope.runtime.regular_file_count===4672&&scope.runtime.provider_requests===0&&scope.runtime.tool_builds===0&&scope.runtime.elan_installations===0);
 add("successful controller requires full R95 inventory before native",component.includes("self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)")&&component.includes("self.protected_unchanged(full=True)")&&engine.includes('require(manifest_record["sha256"] == rt["manifest_sha256"]')&&engine.includes('require(records[relative]["sha256"] == expected'));
 add("successful controller preserves entire runtime epoch after native",component.includes('self.observed_compiler("after-native")\n        self.protected_unchanged(full=True)')&&engine.includes('now, _, _ = runtime_inventory(self.scope, self.runtime, full, self.runtime_records)')&&engine.includes('require(now == self.runtime_records, "Runtime inventory or epoch changed")'));
 add("only the selected two modules run",component.includes('for row in self.scope["targets"]:\n            observations = {}\n            for kind in ("compile", "replay", "audit"):')&&scope.infrastructure.length===0&&scope.counts.accepted_dependency_compiles===0&&scope.counts.accepted_dependency_replays===0);
 add("bounded full original native duration",numeric(acceptance.aggregate_native_wall_seconds)<1800&&numeric(attempt.aggregate_native_wall_seconds)<1800&&numeric(attempt.aggregate_native_wall_seconds)>=numeric(acceptance.aggregate_native_wall_seconds));
 const lines=x.log.body.split("\n").map(l=>l.replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,""));
 const observations={};
 for(const name of ["COMPACT25_FRESH2_SOURCE","COMPACT25_FRESH2_ATTEMPT","COMPACT25_FRESH2_CUSTODY"]){
  const selected=lines.filter(l=>l.startsWith(name+" "));add("one original console observation "+name,selected.length===1);
  const body=selected[0].slice(name.length+1),supplied=x.console_observations[name];
  add("exact original summary bytes "+name,body===supplied.body&&exact(body,supplied.identity));observations[name]=parse(body);
 }
 const pre=observations.COMPACT25_FRESH2_SOURCE,at=observations.COMPACT25_FRESH2_ATTEMPT,custody=observations.COMPACT25_FRESH2_CUSTODY;
 add("actual source preflight passed",pre.status==="EXACT_SOURCE_GATE_PASSED"&&pre.source_commit===expectedRun.source_commit&&pre.selected_files===14&&pre.new_modules===2&&pre.full_endpoints===2&&pre.explicit_arguments===63&&pre.provider_requests===0);
 add("original attempt summary agrees",at.status===attempt.status&&at.failure===null&&at.stages===6&&equal(at.accepted_fresh_modules,mods)&&at.provider_requests_by_component===0&&at.retained_prefix_native_runs===0);
 add("complete original collector custody summary",custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===461&&custody.custody_errors===0&&custody.unverified_files===0&&custody.fallback_upload_paths.length===0&&custody.whole_compact_verified===true&&custody.native_acceptance===false);
 add("one compact endpoint one storage transfer",equal(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1})&&validation.provider_requests_by_component===0&&acceptance.provider_requests_by_component===0&&attempt.provider_requests_by_component===0&&validation.runtime_provider_requests===0);
 add("exact observed inventory binding identity",byteEqual(custody.binding_record,x.current_binding)&&custody.binding_record.bytes===121841&&custody.binding_record.computed_git_blob==="4005d12e8fcbd6e480f04f4ceed8c62da5c5c714"&&x.current_binding.body_held===false);
 add("original completed upload exact artifact",x.primary_artifact.id===17953300472&&x.primary_artifact.bytes===1305798291&&x.primary_artifact.sha256==="f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c"&&lines.includes("SHA256 digest of uploaded artifact zip is "+x.primary_artifact.sha256)&&lines.includes("Artifact compact25-fresh2-52051810530-1 has been successfully uploaded! Final size is 1305798291 bytes. Artifact ID is 17953300472"));
 add("binary and binding raw body boundary explicit",x.current_binding.body_held===false&&x.review_boundary.runtime_manifest_raw_body_held===false&&x.review_boundary.new_objects.includes("artifact-only"));
 add("no independent provider native or ref action",x.review_boundary.native_reexecution===false&&x.review_boundary.provider_requests===0&&x.review_boundary.artifact_requests===0&&x.review_boundary.original_log_requests===0&&x.review_boundary.ref_actions===0&&x.review_boundary.source_edits===0);
 add("existing source review not rerun",x.existing_host_review.source_review_rerun===false&&x.existing_host_review.index==="21a318cbccb2d8249e4fd72a3bb54e29a696c5d1");
 return {schema:"p196-original323-independent-native-checks-v1",status:"PASS_SCOPED_NATIVE2_FULL2_63",passed:checks.length,failed:0,original_execution:expectedRun,original_acceptance_record:exports.get("fresh2-acceptance.json").record,source_modules:mods,new_source_records:Object.fromEntries(scope.targets.map(t=>[t.module,pin(t.source)])),new_object_records:currentObjects,full_arities:[32,31],stage_count:6,retained_context:{objects:25,files:60,all_fingerprints_unchanged:true},final_context:{objects:27,files:66},final66_byte_records:Object.fromEntries(Object.entries(final).map(([p,r])=>[p,pin(r)])),raw_export:{files:49,unique_blobs:39,bytes:714006,begin:49,chunks:50,complete:49,empty_stderr:8},canonical_ledger_entries_added:0,canonical_replay_key:null,artifact:x.primary_artifact,binding_body_held:false,checks,qualification:"Independent review of the original saved log and all49 authenticated raw members. Both new modules passed exact-source compilation, same-object kernel replay and literal full32/full31 imported audits under the fixed R95 controls. Full60 historical fingerprints remain unchanged. New binary bodies and the final inventory binding remain inside the unacquired primary artifact; no new original/provider/native/ref action or canonical key is claimed."};
}

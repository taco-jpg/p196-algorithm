(I,H)=>{
const out=[],c=(name,pass)=>out.push({name,pass:!!pass}),eq=H.equal,pin=H.textPin,phys=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),J=p=>JSON.parse(I.raw[p.git_blob]),T=p=>I.raw[p.git_blob];
const d=JSON.parse(I.descriptor),v=JSON.parse(I.inverse),iv=J(d.inventory),rv=J(d.root_custody_review),ad=J(d.root_acceptance),ctl=Object.fromEntries(Object.entries(d.control_members).map(([k,x])=>[k,J(x.pin)])),b=ctl.batch,cache=ctl.cache,m=ctl.manifest;
c("helper exact after pin",eq(pin(I.helper),v.after));c("helper full after text",I.helper===v.after_source);c("donor whole before pin",eq(pin(v.before_source),v.before));c("31 sequential edits",v.operations.length===31);
let f=v.before_source,z=v.after_source;
for(const[i,x]of v.operations.entries()){c("forward slice "+i,f.slice(x.before_start_utf16,x.before_start_utf16+x.before.length)===x.before);f=f.slice(0,x.before_start_utf16)+x.after+f.slice(x.before_start_utf16+x.before.length);}
for(let i=v.operations.length-1;i>=0;i--){const x=v.operations[i];c("reverse slice "+i,z.slice(x.after_start_utf16,x.after_start_utf16+x.after.length)===x.after);z=z.slice(0,x.after_start_utf16)+x.before+z.slice(x.after_start_utf16+x.after.length);}
c("whole forward equality",f===v.after_source);c("whole reverse equality",z===v.before_source);
c("current descriptor schema",d.schema==="P196_ORIGINAL_GUARD14_EXACT_GUARD13_PASS_RESTORATION_V1");c("copy-only descriptor",d.status==="COPY_TWO_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION"&&d.transport==="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS");for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes"])c("zero "+k,d[k]===0);
c("no retry/checker",d.automatic_retry_allowed===false&&d.separate_official_object_checker===false);
c("original run exact",eq(d.original_run,{run_id:52983174426,job_id:164047082152,head:"f2da6fbf5aeee2bc501b1a6f9be1b5a6bbef0ede",attempt:1}));
c("inventory schema",iv.schema==="P196_ROOT494839_GUARD13_ORIGINAL_RAW_INVENTORY_V1");c("inventory run/job/head",iv.run_id===d.original_run.run_id&&iv.job_id===d.original_run.job_id&&iv.head===d.original_run.head);c("one original acquisition,zero rerun",iv.original_endpoint_acquisitions===1&&iv.original_run_reexecutions===0);c("610 original paths",iv.files.length===iv.file_count&&iv.file_count===610);c("682 stream chunks",iv.chunk_count===682);c("4511445 raw bytes",iv.files.reduce((a,x)=>a+x.bytes,0)===iv.raw_bytes&&iv.raw_bytes===4511445);
const indexed=new Map(iv.files.map(x=>[x.path,phys(x)]));c("unique 610 paths",indexed.size===610);
c("review schema",rv.schema==="P196_ROOT494839_GUARD13_NATIVE_REVIEW_V1");c("review no findings",eq(rv.findings,[])&&rv.comparisons===118&&rv.checks.length===118&&rv.checks.every(x=>x.pass===true));
for(const k of ["inventory","batch","cache"])c("review identity "+k,eq(rv[k],d[k]));c("original log reference retained",eq(rv.original_log,iv.raw_log));c("review invocation counts",rv.source_invocations===3&&rv.imported_type_invocations===2&&rv.provider_replay===0&&rv.prior_type_replay===0);
c("review admitted module list",eq(rv.accepted_modules,d.rows.map(x=>x.module)));c("review failed module list",eq(rv.failed_modules,d.original_failed.map(x=>x.module)));c("review uninvoked list",eq(rv.uninvoked_modules,d.original_uninvoked.map(x=>x.module)));c("fresh successors required",rv.source_only_successors_required===true);
c("adoption schema/status",ad.schema==="P196_ROOT494839_GUARD13_ACCEPTED_TWO_V1"&&ad.status==="TWO_ACTUAL_PASS_ONE_REJECTED_TWO_EXPLICIT_UNINVOKED");for(const [k,q]of [["root_review","root_custody_review"],["inventory","inventory"],["batch","batch"],["cache","cache"]])c("adoption pin "+k,eq(ad[k],d[q]));
c("adoption no replay",ad.provider_or_source_replay===0);c("exact pool counts",eq(ad.counts,{prior_providers:43,new_providers:2,total_providers:45,new_object_bytes:1647248,total_object_bytes:38984712,new_source_audits:26,total_source_audits:430,new_public_types:35,total_public_types:394}));
c("failed and uninvoked whole records retained",eq(ad.failed,d.original_failed)&&eq(ad.uninvoked,d.original_uninvoked)&&ad.accepted.length===2);
for(const [k,x]of Object.entries(d.control_members)){c("control inventory "+k,eq(indexed.get(x.path),x.pin));c("control text pin "+k,eq(pin(T(x.pin)),x.pin));}
for(const k of ["batch","cache"])c("control primary pin "+k,eq(d.control_members[k].pin,d[k]));for(const k of ["manifest","selection","authority"])c("original control pin "+k,eq(d.control_members[k].pin,d["original_"+k]));
for(const k of ["controller","authority","manifest","selection"])c("activation pin "+k,eq(ctl.activation[k],d["original_"+k]));for(const k of ["manifest","selection"])c("authority pin "+k,eq(ctl.authority[k],d["original_"+k]));
c("batch origin",b.run_id===d.original_run.run_id&&b.head===d.original_run.head&&b.attempt===1&&eq(b.manifest,d.original_manifest)&&eq(b.selection,d.original_selection));
c("exact results indices/statuses",eq(b.results.map(x=>x.index),[0,3,4])&&eq(b.results.map(x=>x.status),["REJECTED","PASS","PASS"]));
c("uninvoked exact whole records",eq(b.uninvoked,d.original_uninvoked)&&eq(b.uninvoked.map(x=>x.index),[1,2])&&b.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
c("failed original receipt",eq(b.results[0].original,J(d.original_failed[0].receipt))&&eq(d.original_failed[0].source,m.build_order[0].source)&&d.original_failed[0].adopted===false);
c("source invocations exact",b.source_compiler_invocations===3&&b.new_guard_source_compiler_invocations===3&&b.dependency_cache_compiler_invocations===0&&b.restored_provider_compiler_invocations===0);
c("type invocation counts",b.imported_type_audit_compiler_invocations===2&&b.prior_passed_type_audit_reexecutions===0);
c("prior cache43",b.prior_fresh_objects_copied===43&&cache.copied_dependency_count===43&&cache.restored_rows.length===43&&cache.rows.length===0&&cache.verified_new_guard_objects.length===2);
for(const [k,p]of Object.entries(d.prior_restorations))c("literal prior restoration "+k,eq(m[k],p));
c("same fixed limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));

const parseAudits=s=>Array.from(s.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g),x=>({declaration:x[1],axioms:x[2].split(",").map(v=>v.trim()).filter(Boolean)}));
const allowed=new Set(["propext","Classical.choice","Quot.sound"]),ready=new Map(cache.restored_rows.map(x=>[x.module,x.object]));
c("old provider uniqueness",ready.size===43);c("old provider bytes",cache.restored_rows.reduce((a,x)=>a+x.object.bytes,0)===37337464);
for(const [i,r] of d.rows.entries()){
 const n="row"+i+" ",p=J(r.evidence.receipt.pin),q=J(r.evidence.qualified_receipt.pin),u=J(r.evidence.consumed.pin),s=J(r.evidence.process_started.pin),a=J(r.type_evidence.receipt.pin),e=J(r.type_evidence.entry.pin);
 c(n+"original and restored positions",r.index===3+i&&r.restored_index===43+i);
 for(const [k,val]of Object.entries(ad.accepted[i]))c(n+"complete admission field "+k,eq(r[k],val));
 for(const [k,item]of Object.entries(r.evidence)){
  c(n+"source member inventory "+k,eq(indexed.get(item.path),item.pin));c(n+"source member path "+k,r.original_members[k]===item.path);c(n+"source member pin "+k,eq(r.member_pins[k],item.pin));
  if(k!=="object")c(n+"whole member bytes "+k,eq(pin(T(item.pin)),item.pin));
 }
 for(const [k,item]of Object.entries(r.type_evidence)){
  c(n+"type member inventory "+k,eq(indexed.get(item.path),item.pin));c(n+"whole type member bytes "+k,eq(pin(T(item.pin)),item.pin));
  c(n+"type original-member binding "+k,r.public_types.original_members.some(x=>x.path===item.path&&eq(x.pin,item.pin)));
 }
 c(n+"source physical projection",eq(r.evidence.source.pin,phys(r.source)));
 c(n+"driver physical projection",eq(r.type_evidence.source.pin,phys(r.type_descriptor.source)));
 for(const [k,val]of [["object",r.object],["receipt",r.receipt],["qualified_receipt",r.qualified_receipt]])c(n+"exact "+k+" carrier",eq(r.evidence[k].pin,val));
 c(n+"type receipt carrier",eq(r.type_evidence.receipt.pin,r.imported_type_receipt));
 c(n+"full original target",eq(r.original_target,m.build_order[r.index]));
 c(n+"full type target",eq(r.type_descriptor,m.new_source_public_type_audits[r.index]));
 c(n+"ordered audits",eq(r.audits,r.ordered_declarations)&&eq(r.audits,r.original_target.audits)&&eq(r.type_descriptor.audits,r.audits));
 c(n+"source PASS and invocation",p.status==="PASS"&&p.exit_code===0&&p.adoptable_object===true&&p.original_invocations===1&&p.new_guard_source_compiler_invocations===1&&p.dependency_cache_compiler_invocations===0);
 c(n+"source receipt identity",eq(p.source,r.source)&&p.module===r.module&&eq(p.candidate_object,r.object)&&eq(p.limits,m.limits));
 const ps=parseAudits(T(r.evidence.stdout.pin)),ts=parseAudits(T(r.type_evidence.stdout.pin));
 c(n+"source complete audit stream",eq(ps,p.printed_axioms)&&eq(ps,r.source_audits));c(n+"source audit names",eq(ps.map(x=>x.declaration),r.audits));c(n+"source audit count",ps.length===r.source_audit_count&&ps.length===13);
 c(n+"source allowed axioms",ps.every(x=>x.axioms.every(v=>allowed.has(v))));
 for(const k of ["stdout","stderr"]){const actual=pin(T(r.evidence[k].pin));c(n+"source receipt stream "+k,eq({bytes:actual.bytes,sha256:actual.sha256},p[k]));}
 c(n+"source stderr empty",T(r.evidence.stderr.pin)==="");
 c(n+"whole consumed target",eq(u.target,r.original_target));c(n+"consumed process boundary",u.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&u.reentry_allowed===false&&u.role==="new_guard_source"&&eq(u.limits,m.limits));
 c(n+"original source command",u.command.length===6&&eq(u.command.slice(1,4),["-j","1","-o"])&&u.command[5]===r.original_target.relative_source&&u.command[0].includes("lean-4.19.0-linux/bin/lean"));
 c(n+"started identity",s.module===r.module&&eq(s.source,r.source)&&s.role==="new_guard_source"&&s.dependency_cache_compiler_invocations===0&&s.new_guard_source_compiler_invocations===1&&Number.isInteger(s.pid)&&s.pid>0);
 c(n+"type PASS",a.status==="PASS"&&a.exit_code===0&&eq(a.limits,m.limits));
 c(n+"type source and count",eq(a.source,r.type_descriptor.source)&&a.public_type_count===r.imported_public_type_count&&a.public_type_count===r.type_descriptor.public_type_count&&a.public_type_count===[16,19][i]);
 c(n+"type no proof/provider replay",a.original_subject_proof_recompilations===0&&a.accepted_provider_source_invocations===0&&a.separate_official_object_checker===false);
 c(n+"type receipt in batch",b.imported_type_audit_results.some(x=>eq(x,a)));
 c(n+"type audit complete stream",eq(ts,a.printed_axioms)&&eq(ts,r.public_types.audits));c(n+"type names",eq(ts.map(x=>x.declaration),r.type_descriptor.audits));c(n+"type allowed axioms",ts.every(x=>x.axioms.every(v=>allowed.has(v))));
 for(const k of ["stdout","stderr"])c(n+"type exact receipt stream "+k,eq(pin(T(r.type_evidence[k].pin)),a[k]));
 c(n+"type stderr empty",T(r.type_evidence.stderr.pin)==="");
 c(n+"type entry exact",eq(e.source,a.source)&&eq(e.command,a.command)&&eq(e.limits,m.limits)&&e.accepted_provider_source_invocations===0&&e.original_subject_proof_recompilations===0&&e.automatic_retry_allowed===false);
 c(n+"qualified complete batch row",eq(q,b.results.find(x=>x.index===r.index)));
 c(n+"qualified original and audit",q.status==="PASS"&&q.usable_fresh_object===true&&eq(q.original,p)&&eq(q.imported_type_audit,a));
 c(n+"qualification kind",r.evidence_kind===q.evidence_kind&&r.evidence_kind===r.original_target.evidence_kind&&r.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
 c(n+"original object cache join",eq(cache.verified_new_guard_objects[i],{module:r.module,fresh:{index:r.index,source:r.source,object:r.object,origin:"ORIGINAL_GUARD13_SOURCE_BUILD"}}));
 c(n+"original kind",r.kind==="ORIGINAL_GUARD13_FRESH_OBJECT");
 const imports=Array.from(T(r.evidence.source.pin).matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]);
 c(n+"literal import list",eq(imports,r.imports)&&eq(imports,r.original_target.imports));for(const name of imports)c(n+"already-ready import "+name,ready.has(name));
 c(n+"no prior object replacement",!ready.has(r.module));ready.set(r.module,r.object);
 c(n+"source literal audit list",eq(Array.from(T(r.evidence.source.pin).matchAll(/^#print axioms .+$/gm),x=>x[0]),r.original_target.literal_ordered_audits));
 c(n+"driver full audit names",eq(Array.from(T(r.type_evidence.source.pin).matchAll(/^#print axioms\s+(.+)$/gm),x=>x[1]),r.type_descriptor.audits));
}
c("two object bytes exact",d.rows.reduce((a,x)=>a+x.object.bytes,0)===1647248);c("forty-five ready unique",ready.size===45);c("combined object bytes exact",Array.from(ready.values()).reduce((a,x)=>a+x.bytes,0)===38984712);
c("26 source audits exact",d.rows.reduce((a,x)=>a+x.source_audit_count,0)===26);c("35 type count exact",d.rows.reduce((a,x)=>a+x.imported_public_type_count,0)===35);

for(const [sha,raw]of Object.entries(I.raw))c("authenticated whole text "+sha,pin(raw).git_blob===sha);
const h=I.helper;
for(const [name,needle]of [
 ["strict read-only original member route",'require(indexed[item["path"]]==item["pin"],"Exact published original member")'],
 ["current runtime and limits equality",'original["runtime"]==m["runtime"] and original["limits"]==m["limits"]'],
 ["current inherited descriptors equality",'all(original[k]==m[k]==p for k,p in d["prior_restorations"].items())'],
 ["ordered historical audit parser retained",'audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"]'],
 ["ordered historical type parser retained",'audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"]'],
 ["source physical identity projection",'row["evidence"]["source"]["pin"]=={k:row["source"][k] for k in ("git_blob","bytes","sha256")}'],
 ["driver physical identity projection",'{k:row["type_descriptor"]["source"][k] for k in ("git_blob","bytes","sha256")}==row["type_evidence"]["source"]["pin"]'],
 ["complete source dictionary preserved",'proof["source"]==row["source"]'],
 ["complete driver dictionary preserved",'audit["source"]==row["type_descriptor"]["source"]'],
 ["complete Root admission preserved",'all(row[k]==v for k,v in admitted.items())'],
 ["prerequisite object bytes checked",'ready[name]["object"],"Unchanged restored supplier "+name)'],
 ["exclusive no-replacement check",'row["module"] not in ready and not dest.exists()'],
 ["exclusive object write",'with dest.open("xb") as f:'],
 ["object durable write",'f.write(raw["object"]);f.flush();os.fsync(f.fileno())'],
 ["object readonly and full recheck",'dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")'],
 ["retained proof evidence",'{"proof_"+k:v for k,v in raw.items() if k!="object"}'],
 ["retained type evidence",'{"type_"+k:v for k,v in typed.items()}'],
 ["restore receipt no new entry",'"source_compiler_invocations":0,"provider_compiler_invocations":0,'],
 ["restore receipt no type or endpoint entry",'"imported_type_audit_invocations":0,"original_endpoint_requests":0,'],
 ["exact cache filename",'save(OUT/"RESTORED_GUARD13_CACHE.json"'],
 ["actual source origin retained",'"origin":"ORIGINAL_GUARD13_SOURCE_BUILD"'],
 ["return copied pool",'return ready,restored']
])c("text contract "+name,h.includes(needle));
c("one defined restorer and nested member",eq(Array.from(h.matchAll(/^(\s*)def\s+(\w+)\(/gm),x=>[x[1].length,x[2]]),[[0,"restore_original_guard13_passes"],[4,"member"]]));
c("no compiler/helper/controller calls",!/\b(?:invoke|imported_type_audit|install_runtime|main|activation_guard|validate_inputs)\s*\(/.test(h));
c("no process or network primitives",!/\b(?:subprocess|Popen|urlopen|requests\.|os\.system|eval|exec)\b/.test(h));
c("finite exact original source arrays",eq(d.rows.map(x=>x.source.git_blob),["16296c084c88b7f66f8705cb9b22f68d6a585adc","d33437aa9be8e2866dc796a8bdd8d6cd844fc52f"]));
c("no failed or uninvoked source in copy pool",d.rows.every(x=>!d.original_failed.concat(d.original_uninvoked).some(y=>y.source.git_blob===x.source.git_blob)));
c("same complete descriptor counts",eq(d.counts,{original_files:610,original_raw_bytes:4511445,prior_ready_objects:43,restored_objects:2,restored_object_bytes:1647248,restored_source_audits:26,restored_public_types:35,cumulative_ready_objects:45,cumulative_object_bytes:38984712,cumulative_source_audits:430,cumulative_public_types:394}));

return out;}

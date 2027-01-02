function checkNative31AdopterPacket(d,H){
  const checks=[],findings=[],eq=(a,b,label)=>{const pass=H.equal(a,b);checks.push({label,pass});if(!pass)findings.push({label,actual:a,expected:b});},ok=(x,label)=>eq(!!x,true,label);
  const read=k=>{const w=d[k];ok(w&&typeof w.raw==="string"&&w.pin,"whole wrapper "+k);if(!w?.raw)throw Error("missing "+k);eq(H.textPin(w.raw),w.pin,"whole-byte identity "+k);return JSON.parse(w.raw);};
  const B=read("bindings"),P=read("plan"),O=read("observation"),OI=read("observer_input"),R=read("member_readback"),PR=read("physical_stage_readback"),OR=read("observer_receipt"),IP=read("input_map"),oldPool=read("prior_providers"),oldLedger=read("prior_consumption"),oldAdopt=read("prior_adoption"),peer=read("observer_peer"),prechecks=read("preflight_checks");
  for(const k of ["source","prior_source","deriver","preflight"]){ok(typeof d[k]?.raw==="string","complete source "+k);eq(H.textPin(d[k].raw),d[k].pin,"whole source bytes "+k);}
  for(const [k,p]of Object.entries(IP.documents))eq(d[k].pin,p,"input-map immutable identity "+k);
  eq(IP.input_schema,"P196_FINITE196_NATIVE31_ADOPTION_BUILDER_INPUT_V1","actual input schema");
  eq([B.plan,B.observer,B.observer_schema,B.observer_peer],[d.plan.pin,d.observer.pin,d.observer_schema.pin,d.observer_peer.pin],"exact final observer tuple");
  for(const [k,dk]of Object.entries({observation:"observation",observer_input:"observer_input",member_readback:"member_readback",custody:"custody",physical_stage_readback:"physical_stage_readback",observer_receipt:"observer_receipt"}))eq(B.actual_evidence[k],d[dk].pin,"exact current evidence "+k);
  eq(peer.subject,{source:B.observer,plan:B.plan,schema:B.observer_schema},"distinct observer source peer subjects");
  eq(B.observer_interface,d.observer_interface.pin,"exact separately frozen observer interface");
  eq(peer.findings,[],"distinct observer peer clear");
  eq(peer.status,"CLOSED_CURRENT_BYTE_OBSERVER_PEER_REVIEW","closed observer peer status");
  const PI=read("observer_peer_independent");
  eq([peer.comparisons,PI.comparisons],[233,14],"complete Root observer review");
  eq(peer.independent,d.observer_peer_independent.pin,"exact independent observer checks");eq(PI.findings,[],"independent observer findings clear");ok(PI.records.length===14&&PI.records.every(r=>r.ok===true),"all fourteen independent Root checks pass");
  eq(peer.exact_author_static,d.observer_checks.pin,"exact retained 219-check observer author result");
  eq(B.current_native31_publication_history,P.current_publication_history,"current publisher history literal");
  eq([OR.actual_invocations,OR.completed_results,OR.original_job_log_requests],[1,1,1],"real current observer execution and original log");
  eq([B.current_native31_publication_history.publisher_invocations,B.current_native31_publication_history.actual_native_activations],[1,1],"actual current publisher1 native1");
  eq([oldPool.providers.length,oldPool.counts.providers,oldPool.counts.total_object_bytes,oldLedger.count,oldLedger.excluded_source_ids.length],[185,185,98338896,1114,1114],"exact adopted baseline185/current1114");
  eq([d.prior_providers.pin,d.prior_consumption.pin,d.prior_adoption.pin],[B.prior_providers,B.prior_consumption,B.prior_adoption],"genuine current authority");
  eq(oldAdopt.observer_execution,B.prior_native30_observer_execution,"prior actual30 observer history");
  eq([B.prior_native24_data_adopter_history.actual_adopter_invocations,B.prior_native24_data_adopter_history.complete_adopter_results,B.prior_native24_data_adopter_history.distinct_adopter_results],[2,2,1],"prior data reset2/2/1 remains");
  eq([B.prior_native25_zero_entry_history.counts.consumed_sources,B.prior_native25_zero_entry_history.new_adoption_created],[0,false],"separate prior25 zero entry without adoption");
  eq([B.prior_native16_observer_execution.actual_observer_invocations,B.prior_native16_observer_execution.complete_results],[2,1],"prior16 true observer accounting");
  const inverse=read("inverse"),bi=read("bindings_inverse");
  for(const [v,before,after,label]of [[inverse,d.prior_source.raw,d.source.raw,"whole source"],[bi,JSON.stringify(JSON.parse(inverse.before_utf8.slice(inverse.before_utf8.indexOf("const NATIVE30_ADOPTION_BINDINGS=")+"const NATIVE30_ADOPTION_BINDINGS=".length,inverse.before_utf8.indexOf(";\nfunction buildFinite196Native30Adoption"))),null,2)+"\n",d.bindings.raw,"whole binding"]]){
    eq(v.before_utf8,before,label+" complete before");eq(v.after_utf8,after,label+" complete after");
    eq(H.textPin(v.before_utf8),v.before,label+" before hash");eq(H.textPin(v.after_utf8),v.after,label+" after hash");
    let forward=v.before_utf8;for(const r of v.ordered_edits){eq(forward.slice(r.at_utf16,r.at_utf16+r.before.length),r.before,label+" bounded before");forward=forward.slice(0,r.at_utf16)+r.after+forward.slice(r.at_utf16+r.before.length);}
    let reverse=v.after_utf8;for(const r of [...v.ordered_edits].reverse()){eq(reverse.slice(r.at_utf16,r.at_utf16+r.after.length),r.after,label+" bounded after");reverse=reverse.slice(0,r.at_utf16)+r.before+reverse.slice(r.at_utf16+r.after.length);}
    eq(forward,v.after_utf8,label+" full forward");eq(reverse,v.before_utf8,label+" full reverse");
  }
  const derive=Function(d.deriver.raw+";return deriveNative31Adopter;")();
  const regen=derive(d.prior_source.raw,B);
  eq(regen.source,d.source.raw,"complete deterministic source derivation");
  eq(regen.logical_edits,inverse.logical_derivation,"complete logical edit record");
  const extract=(raw,start,end)=>{const a=raw.indexOf(start),b=raw.indexOf(end,a);if(a<0||b<a)throw Error("missing literal gate "+start);return raw.slice(a,b);};
  const a=d.prior_source.raw,b=d.source.raw;
  eq(extract(a,"  const candidates=obs.admitted_candidates;","  const totalProviders="),extract(b,"  const candidates=obs.admitted_candidates;","  const totalProviders="),"full candidate/source/type/object/axiom gate literal");
  eq(extract(a,"  const selectedEvidence=targets.map","  const origin=copy"),extract(b,"  const selectedEvidence=targets.map","  const origin=copy"),"complete selected-evidence projection literal");
  eq(extract(a,"  const members=new Map(),seenReadback=new Set();","  const targets=plan.targets"),extract(b,"  const members=new Map(),seenReadback=new Set();","  const targets=plan.targets"),"whole inventory/readback identity gate literal");
  eq(extract(a,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;").replace(/\b180\b/g,"185"),extract(b,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;"),"complete partial/rejected/uninvoked/unknown gate only count changes");
  ok(b.includes('exact(providers.slice(0,185),prior.providers,"first185 complete rows remain literal");'),"literal first185 whole-row preservation gate");
  ok(b.includes("providers=[...prior.providers,...admissions]"),"append-only complete source/type admissions");
  ok(b.includes("const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();"),"sorted union only actual consumed source identities");
  Function(b+";return buildFinite196Native31Adoption;");
  eq(prechecks.findings,[],"authority/custody prefix static findings");
  eq(prechecks.comparisons,822,"complete authority/custody prefix count");
  ok(prechecks.checks.every(x=>x.matched)&&prechecks.checks.length===prechecks.comparisons,"all authority/custody prefix checks pass");
  ok(!d.preflight.raw.includes("const members=new Map()")&&!d.preflight.raw.includes("const totalProviders=")&&!d.preflight.raw.includes("admissions.push"),"preflight stops before any admission construction");
  eq(O.status,"VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","actual complete partition");
  eq(O.findings,[],"actual observer no findings");
  eq([O.comparisons,O.checks.length],[915,915],"complete actual observer check count");
  ok(O.checks.every(x=>x.pass===true),"actual observer checks all pass");
  eq([O.run_id,O.job_id,O.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"exact actual original origin");
  const N={};for(const k of ["run","jobs","result","inventory","activation","custody"]){const w=OI.documents[k];eq(H.textPin(w.raw),w.pin,"nested whole original "+k);eq(O.documents[k],w.pin,"actual observation whole "+k);N[k]=JSON.parse(w.raw);}
  const inv=N.inventory,mem=new Map(inv.files.map(r=>[r.path,r.pin]));
  eq([mem.size,inv.file_count,inv.unique_blob_count,inv.total_bytes],[71,71,63,4478364],"exact71 physical members63 distinct originals");
  eq([R.checks.length,R.members,R.unique_members,R.total_bytes,R.checks.filter(r=>r.encoding==="utf8").length,R.checks.filter(r=>r.encoding==="base64").length],[71,71,63,4478364,63,8],"whole current readback exact counts");
  for(const row of R.checks){eq(row.pin,mem.get(row.path),"whole-read pin "+row.path);eq(row.matched,true,"whole-read success "+row.path);}
  eq(new Set(R.checks.map(r=>r.path)).size,inv.files.length,"one whole-read record per original member");
  const physical=new Map(PR.checks.map(r=>[r.path,r.sha]));
  const prefix=B.actual_member_prefix,companions={"ORIGINAL_RUN.json":O.documents.run,"ORIGINAL_JOBS.json":O.documents.jobs,"ORIGINAL_JOB_LOG.txt":N.custody.original_job_log,"ORIGINAL_JOB_LOG_RECEIPT.json":N.custody.original_job_log_receipt,"ORIGINAL_RESULT.json":O.documents.result,"ORIGINAL_INVENTORY.json":O.documents.inventory,"ROOT_ACTIVATION_RECEIPT.json":d.current_publication_receipt.pin};
  eq([...physical.keys()].filter(x=>x.startsWith(prefix)).sort(),[...inv.files.map(r=>prefix+r.path),...Object.keys(companions).map(k=>prefix+k)].sort(),"original physical prefix exact inventory plus seven companion files");
  for(const row of inv.files)eq(physical.get(prefix+row.path),row.pin.git_blob,"physical exact original member "+row.path);
  for(const [k,p]of Object.entries(companions))eq(physical.get(prefix+k),p.git_blob,"physical original companion "+k);
  eq([R.checkpoint.commit,N.custody.physical_checkpoint.commit,PR.commit],[B.actual_evidence.physical_commit,B.actual_evidence.physical_commit,B.actual_evidence.physical_commit],"whole current physical commit bindings");
  eq([R.checkpoint,N.custody.physical_checkpoint],[B.actual_physical_checkpoint,B.actual_physical_checkpoint],"whole current checkpoint records literal");
  eq([OR.output,OR.member_readback,OR.input],[d.observation.pin,d.member_readback.pin,d.observer_input.pin],"actual31 exact receipt selectors");
  eq(OI.documents.custody.pin,d.custody.pin,"receipt-bound whole input authenticates exact custody");
  eq([OR.entry,N.custody.original_job_log_receipt],[d.observer_entry.pin,d.original_log_receipt.pin],"exact original observer-entry and log-receipt pins");
  eq([P.targets.length,O.selected_sources,O.source_dispositions.length],[5,5,5],"fixed five complete dispositions");
  const oldIDs=new Set(oldLedger.excluded_source_ids),oldModules=new Set(oldPool.providers.map(r=>r.module)),states=O.source_dispositions;
  eq(states.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"actual measured five-source partition");
  for(const t of P.targets){
    const s=states[t.index],folder="source_"+t.index;
    eq([s.index,s.module,s.source],[t.index,t.module,t.source],"exact selected source disposition "+t.index);
    ok(!oldIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"fresh still-current selected source "+t.index);
    eq(s.consumed,mem.has(folder+"/SOURCE_CONSUMED.json"),"only real consumption marker "+t.index);
    if(s.status==="EXPLICIT_UNINVOKED"){ok(mem.has(folder+"/UNINVOKED.json")&&!s.consumed,"explicit parent-blocked uninvoked "+t.index);ok(!mem.has(folder+"_public_types/AUDIT_ENTRY.json"),"uninvoked type driver absent "+t.index);}
  }
  eq(states.filter(r=>r.consumed).map(r=>r.index),[0,1,2,3,4],"actual five consumed identities");
  eq(states.filter(r=>r.status==="SOURCE_REJECTED").map(r=>r.index),[4],"exact rejected original Contraction");
  eq(O.admitted_candidates.map(c=>c.index),[0,1,2,3],"only four complete source/type PASS candidates");
  const get=path=>{ok(mem.has(path),"actual member present "+path);return mem.get(path);};
  for(const c of O.admitted_candidates){
    const t=P.targets[c.index],f="source_"+c.index,tf=f+"_public_types";
    eq([c.module,c.source,c.driver,c.public_type_count,c.ordered_audits],[t.module,t.source,t.public_type_audit.source,t.public_type_audit.public_type_count,t.audits],"full candidate tuple "+c.index);
    eq(get(f+"/SOURCE.lean.txt"),t.source,"actual complete source "+c.index);
    eq(get(tf+"/AUDIT.lean.txt"),t.public_type_audit.source,"actual complete imported-type driver "+c.index);
    eq(c.object_member,{path:f+"/"+t.module.split(".").at(-1)+".olean",pin:c.object},"full exact source-object identity "+c.index);
    eq(get(c.object_member.path),c.object,"whole-read original source object "+c.index);
    eq(c.type_object_member.path,tf+"/Audit.olean","full imported-type object path "+c.index);
    eq(get(c.type_object_member.path),c.type_object_member.pin,"whole-read imported-type object "+c.index);
    ok(c.object.bytes>0&&c.type_object_member.pin.bytes>0,"positive actual source/type objects "+c.index);
    eq([c.source_receipt,c.qualified_receipt,c.type_receipt],[get(f+"/RECEIPT.json"),get(f+"/QUALIFIED_RECEIPT.json"),get(tf+"/RECEIPT.json")],"actual source/type qualification receipts "+c.index);
    eq(c.printed_axioms.map(r=>r.declaration),t.audits,"ordered source axiom declaration names "+c.index);
    ok(c.printed_axioms.every(r=>Array.isArray(r.axioms)&&r.axioms.every(x=>P.allowed_axioms.includes(x))&&!r.axioms.includes("sorryAx")),"only exact permitted axioms "+c.index);
    eq(t.public_type_audit.audits,t.audits,"complete driver audit order "+c.index);
    for(const path of [f+"/SOURCE_CONSUMED.json",f+"/PROCESS_STARTED.json",f+"/STDOUT.txt",f+"/STDERR.txt",tf+"/AUDIT_ENTRY.json",tf+"/STDOUT.txt",tf+"/STDERR.txt"])get(path);
    ok(t.api&&t.peer&&Array.isArray(t.imports),"exact source/API/peer/import scopes retained "+c.index);
  }
  const observedCounts={admission_candidates:O.admitted_candidates.length,consumed:states.filter(r=>r.consumed).length,rejected:states.filter(r=>r.status==="SOURCE_REJECTED").length,uninvoked:states.filter(r=>r.status==="EXPLICIT_UNINVOKED").length,public_types:O.admitted_candidates.reduce((n,r)=>n+r.public_type_count,0),ordered_audits:O.admitted_candidates.reduce((n,r)=>n+r.ordered_audits.length,0),new_object_bytes:O.admitted_candidates.reduce((n,r)=>n+r.object.bytes,0)};
  eq([observedCounts.admission_candidates,observedCounts.consumed,observedCounts.rejected,observedCounts.uninvoked,observedCounts.public_types,observedCounts.ordered_audits,observedCounts.new_object_bytes],[4,5,1,0,5,4,3870288],"exact actual observed candidate totals");
  return{schema:"P196_NATIVE31_DATA_ADOPTER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"COMPLETE_PURE_DATA_ADOPTER_STATIC_CHECKS",comparisons:checks.length,findings,checks,observed_counts:observedCounts,conditional_after_Root_invocation:{providers:185+observedCounts.admission_candidates,current_consumed:1114+observedCounts.consumed,object_bytes:98338896+observedCounts.new_object_bytes,status:"NOT_ADOPTED_BY_THIS_CHECKER"},syntax_only:true,execution:{actual_adopter_invocations:0,actual_observer_invocations:0,native:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}};
}

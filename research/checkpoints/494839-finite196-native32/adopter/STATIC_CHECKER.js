function checkNative32AdopterPacket(d,H){
 const checks=[],findings=[],eq=(a,b,label)=>{const pass=H.equal(a,b);checks.push({label,pass});if(!pass)findings.push({label,actual:a,expected:b});},ok=(x,label)=>eq(!!x,true,label);
 const read=k=>{const w=d[k];ok(w&&typeof w.raw==="string"&&w.pin,"whole wrapper "+k);if(!w?.raw)throw Error("missing "+k);eq(H.textPin(w.raw),w.pin,"whole-byte identity "+k);return JSON.parse(w.raw);};
 const B=read("bindings"),P=read("plan"),O=read("observation"),OI=read("observer_input"),R=read("member_readback"),PR=read("physical_stage_readback"),OR=read("observer_receipt"),IP=read("input_map"),oldPool=read("prior_providers"),oldLedger=read("prior_consumption"),oldAdopt=read("prior_adoption"),peer=read("observer_peer"),prechecks=read("preflight_checks");
 for(const k of ["source","prior_source","deriver","preflight"]){ok(typeof d[k]?.raw==="string","complete source "+k);eq(H.textPin(d[k].raw),d[k].pin,"whole source bytes "+k);}
 for(const [k,p]of Object.entries(IP.documents)){eq(d[k].pin,p,"input-map immutable identity "+k);eq(H.textPin(d[k].raw),p,"full actual input wrapper "+k);}
 eq(IP.input_schema,"P196_FINITE196_NATIVE32_ADOPTION_BUILDER_INPUT_V1","actual input schema");
 eq([B.plan,B.observer,B.observer_schema,B.observer_peer],[d.plan.pin,d.observer.pin,d.observer_schema.pin,d.observer_peer.pin],"exact fresh observer tuple");
 for(const [k,dk]of Object.entries({observation:"observation",observer_input:"observer_input",member_readback:"member_readback",custody:"custody",physical_stage_readback:"physical_stage_readback",observer_receipt:"observer_receipt"}))eq(B.actual_evidence[k],d[dk].pin,"exact current evidence "+k);
 eq(peer.subject,{source:B.observer,plan:B.plan,input:d.observer_input.pin,interface:B.observer_interface},"fresh distinct observer peer exact subjects");
 eq(peer.findings,[],"distinct observer peer clear");eq(peer.status,"CLOSED_CURRENT_BYTE_OBSERVER_PEER_REVIEW","closed observer peer status");
 const PI=read("observer_peer_independent"),SC=read("observer_checks");
 eq([peer.comparisons,PI.comparisons,SC.comparisons],[159,8,151],"exact current observer repair review");
 eq(peer.independent,d.observer_peer_independent.pin,"whole independent observer review");
 eq(peer.static,d.observer_checks.pin,"exact retained repair static review");eq(PI.findings,[],"independent review no findings");
 ok(PI.checks.length===8&&PI.checks.every(r=>r.pass===true),"all independent observer repair checks pass");
 eq([B.current_native32_publication_history.publisher_invocations,B.current_native32_publication_history.actual_native_activations],[1,1],"actual publisher once and native once");
 eq(B.current_native32_publication_history,P.current_publication_history,"current publication history literal");
 eq([OR.actual_observer_invocations,OR.complete_results,OR.valid_results,OR.source_specific_invocations,OR.source_specific_complete_results,OR.original_job_log_requests],[2,2,1,1,1,1],"truthful two complete observations one valid result");
 eq([B.observer_execution.actual_observer_invocations,B.observer_execution.complete_results,B.observer_execution.valid_results],[2,2,1],"same bound total and valid observer accounting");
 const FI=read("current_invalid_observation"),FH=read("current_invalid_observer_history"),FR=read("current_invalid_observer_receipt");
 eq([FI.status,FI.comparisons,FI.findings.length,FI.admitted_source_count,FI.admitted_full_types,FI.admitted_ordered_audits],["INVALID_EVIDENCE",874,12,0,0,0],"first invalid result retained with zero credit");
 eq(FI.admitted_candidates,[],"invalid result has no admission candidates");
 eq([OR.first_invalid_history,OR.first_invalid_receipt],[d.current_invalid_observer_history.pin,d.current_invalid_observer_receipt.pin],"fresh actual receipt preserves first invalid history");
 eq([FH.input,FR.input],[d.observer_input.pin,d.observer_input.pin],"same complete actual input without original replay");
 eq([oldPool.providers.length,oldPool.counts.providers,oldPool.counts.total_object_bytes,oldLedger.count,oldLedger.excluded_source_ids.length],[189,189,102209184,1119,1119],"exact actual189/current1119 baseline");
 eq([d.prior_providers.pin,d.prior_consumption.pin,d.prior_adoption.pin],[B.prior_providers,B.prior_consumption,B.prior_adoption],"genuine prior authority");
 eq(oldAdopt.observer_execution,B.prior_native31_observer_execution,"prior Native31 observer history literal");
 eq([B.prior_native24_data_adopter_history.actual_adopter_invocations,B.prior_native24_data_adopter_history.complete_adopter_results,B.prior_native24_data_adopter_history.distinct_adopter_results],[2,2,1],"prior Native24 recovered data2/2/1 literal");
 eq([B.prior_native25_zero_entry_history.counts.consumed_sources,B.prior_native25_zero_entry_history.new_adoption_created],[0,false],"prior25 zero entry separate");
 eq([B.prior_native16_observer_execution.actual_observer_invocations,B.prior_native16_observer_execution.complete_results],[2,1],"prior16 observer2 complete1 separate");
 const inverse=read("inverse"),bi=read("bindings_inverse");
 const priorMarker="const NATIVE31_ADOPTION_BINDINGS=",priorBindingRaw=JSON.stringify(JSON.parse(d.prior_source.raw.slice(d.prior_source.raw.indexOf(priorMarker)+priorMarker.length,d.prior_source.raw.indexOf(";\nfunction buildFinite196Native31Adoption"))),null,2)+"\n";
 for(const [v,before,after,label]of [[inverse,d.prior_source.raw,d.source.raw,"whole source"],[bi,priorBindingRaw,d.bindings.raw,"whole binding"]]){
  eq(v.before_utf8,before,label+" complete before");eq(v.after_utf8,after,label+" complete after");
  eq(H.textPin(v.before_utf8),v.before,label+" before hash");eq(H.textPin(v.after_utf8),v.after,label+" after hash");
  let forward=v.before_utf8;for(const r of v.ordered_edits){eq(forward.slice(r.at_utf16,r.at_utf16+r.before.length),r.before,label+" bounded before");forward=forward.slice(0,r.at_utf16)+r.after+forward.slice(r.at_utf16+r.before.length);}
  let reverse=v.after_utf8;for(const r of [...v.ordered_edits].reverse()){eq(reverse.slice(r.at_utf16,r.at_utf16+r.after.length),r.after,label+" bounded after");reverse=reverse.slice(0,r.at_utf16)+r.before+reverse.slice(r.at_utf16+r.after.length);}
  eq(forward,v.after_utf8,label+" full forward");eq(reverse,v.before_utf8,label+" full reverse");
 }
 const regen=Function(d.deriver.raw+";return deriveNative32Adopter;")()(d.prior_source.raw,B);
 eq(regen.source,d.source.raw,"complete deterministic exact derivation");eq(regen.logical_edits,inverse.logical_edits,"all32 logical regions recorded");
 const extract=(raw,start,end)=>{const a=raw.indexOf(start),b=raw.indexOf(end,a);if(a<0||b<a)throw Error("missing literal gate "+start);return raw.slice(a,b);};
 const a=d.prior_source.raw,b=d.source.raw;
 eq(extract(a,"  const candidates=obs.admitted_candidates;","  const totalProviders="),extract(b,"  const candidates=obs.admitted_candidates;","  const totalProviders="),"full candidate/source/type/object/axiom gate literal");
 eq(extract(a,"  const selectedEvidence=targets.map","  const origin=copy"),extract(b,"  const selectedEvidence=targets.map","  const origin=copy"),"complete selected-evidence projection literal");
 eq(extract(a,"  const members=new Map(),seenReadback=new Set();","  const targets=plan.targets"),extract(b,"  const members=new Map(),seenReadback=new Set();","  const targets=plan.targets"),"whole inventory/readback identity gate literal");
 eq(extract(a,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;").replace(/\b185\b/g,"189"),extract(b,"  const targets=plan.targets","  const candidates=obs.admitted_candidates;"),"complete partial/rejected/uninvoked/unknown gate only baseline count changes");
 ok(b.includes('exact(providers.slice(0,189),prior.providers,"first189 complete rows remain literal");'),"literal first189 whole rows");
 ok(b.includes("providers=[...prior.providers,...admissions]"),"append-only complete source/type admissions");
 ok(b.includes("const ids=[...new Set([...ledger.excluded_source_ids,...consumed.map(r=>r.source.git_blob)])].sort();"),"only actual source consumption extends ledger");
 Function(b+";return buildFinite196Native32Adoption;");
 eq([prechecks.comparisons,prechecks.findings],[964,[]],"authority/custody prefix complete");
 ok(prechecks.checks.every(x=>x.matched)&&prechecks.checks.length===prechecks.comparisons,"all authority/custody prefix checks pass");
 ok(!d.preflight.raw.includes("const members=new Map()")&&!d.preflight.raw.includes("const totalProviders=")&&!d.preflight.raw.includes("admissions.push"),"preflight stops before admission construction");
 eq([O.status,O.comparisons,O.checks.length,O.findings],["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES",909,909,[]],"actual complete valid observation");
 ok(O.checks.every(x=>x.pass===true),"all actual valid observation checks pass");
 eq([O.run_id,O.job_id,O.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"exact original current origin");
 const N={};for(const k of ["run","jobs","result","inventory","activation","custody"]){const w=OI.documents[k];eq(H.textPin(w.raw),w.pin,"nested whole original "+k);eq(O.documents[k],w.pin,"actual whole observation "+k);N[k]=JSON.parse(w.raw);}
 const inv=N.inventory,mem=new Map(inv.files.map(r=>[r.path,r.pin]));
 eq([mem.size,inv.file_count,inv.unique_blob_count,inv.total_bytes],[71,71,62,1995998],"exact71 original members62 distinct blobs");
 eq([R.checks.length,R.files,R.unique_blobs,R.total_bytes,R.mismatches],[71,71,62,1995998,0],"actual raw current readback exact totals");
 for(const row of R.checks){eq(row.pin,mem.get(row.path),"whole-read pin "+row.path);eq(row.whole_bytes_matched,true,"whole-read success "+row.path);}
 eq(new Set(R.checks.map(r=>r.path)).size,inv.files.length,"one whole-read per original member");
 const binary=inv.files.filter(r=>r.path.endsWith(".olean"));eq(binary.length,6,"all six whole original binary objects");
 const physical=new Map(PR.checks.map(r=>[r.path,r.sha])),prefix=B.actual_member_prefix;
 const companions={"RUN.json":O.documents.run,"JOBS.json":O.documents.jobs,"RESULT.json":O.documents.result,"INVENTORY.json":O.documents.inventory,"ORIGINAL_JOB_LOG.txt":N.custody.original_job_log,"ORIGINAL_JOB_LOG_RECEIPT.json":N.custody.original_job_log_receipt,"PUBLISHER_ENTRY.json":d.current_publication_entry.pin,"PUBLISHER_RECEIPT.json":d.current_publication_receipt.pin,"STAGE_READBACK.json":d.current_initial_stage_readback.pin};
 eq([...physical.keys()].filter(x=>x.startsWith(prefix)).sort(),[...inv.files.map(r=>prefix+r.path),...Object.keys(companions).map(k=>prefix+k)].sort(),"exact physical inventory and nine companions");
 for(const row of inv.files)eq(physical.get(prefix+row.path),row.pin.git_blob,"physical exact original member "+row.path);
 for(const [k,p]of Object.entries(companions))eq(physical.get(prefix+k),p.git_blob,"physical original companion "+k);
 eq([R.physical_checkpoint,N.custody.physical_checkpoint],[B.actual_physical_checkpoint,B.actual_physical_checkpoint],"complete physical checkpoint identities");
 eq([OR.result,OR.input,OR.custody,N.custody.current_member_readback],[d.observation.pin,d.observer_input.pin,d.custody.pin,d.member_readback.pin],"exact current raw receipt and custody selectors");
 eq([OR.entry,N.custody.original_job_log_receipt],[d.observer_entry.pin,d.original_log_receipt.pin],"current entry and original log receipts");
 eq([P.targets.length,O.selected_sources,O.source_dispositions.length],[6,6,6],"fixed six complete dispositions");
  const oldIDs=new Set(oldLedger.excluded_source_ids),oldModules=new Set(oldPool.providers.map(r=>r.module)),states=O.source_dispositions;
  eq(states.map(r=>r.status),["SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"],"actual measured six-source partition");
  for(const t of P.targets){
    const s=states[t.index],folder="source_"+t.index;
    eq([s.index,s.module,s.source],[t.index,t.module,t.source],"exact selected source disposition "+t.index);
    ok(!oldIDs.has(t.source.git_blob)&&!oldModules.has(t.module),"fresh still-current selected source "+t.index);
    eq(s.consumed,mem.has(folder+"/SOURCE_CONSUMED.json"),"only real consumption marker "+t.index);
    if(s.status==="EXPLICIT_UNINVOKED"){ok(mem.has(folder+"/UNINVOKED.json")&&!s.consumed,"explicit parent-blocked uninvoked "+t.index);ok(!mem.has(folder+"_public_types/AUDIT_ENTRY.json"),"uninvoked type driver absent "+t.index);}
  }
  eq(states.filter(r=>r.consumed).map(r=>r.index),[0,1,2,3,4,5],"actual six consumed identities");
  eq(states.filter(r=>r.status==="SOURCE_REJECTED").map(r=>r.index),[0,2,5],"exact three rejected original identities");
  eq(O.admitted_candidates.map(c=>c.index),[1,3,4],"only three complete source/type PASS candidates");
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
 eq([observedCounts.admission_candidates,observedCounts.consumed,observedCounts.rejected,observedCounts.uninvoked,observedCounts.public_types,observedCounts.ordered_audits,observedCounts.new_object_bytes],[3,6,3,0,8,8,1357120],"exact current observed candidate totals");
 return{schema:"P196_NATIVE32_DATA_ADOPTER_STATIC_CHECKS_V1",status:findings.length?"STATIC_FINDINGS":"COMPLETE_PURE_DATA_ADOPTER_STATIC_CHECKS",comparisons:checks.length,findings,checks,observed_counts:observedCounts,conditional_after_Root_invocation:{providers:189+observedCounts.admission_candidates,current_consumed:1119+observedCounts.consumed,object_bytes:102209184+observedCounts.new_object_bytes,status:"NOT_ADOPTED_BY_THIS_CHECKER"},syntax_only:true,execution:{actual_adopter_invocations:0,actual_observer_invocations:0,native:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}};
}

function checkNative18Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o);
const ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native17_adoption.data,rat=d.native17_ratification.data,p143=d.actual143.data,p145=d.actual145.data,cur=d.current1058.data;
for(const [name,w] of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Native17 complete exact partition",ad.schema==="P196_FINITE196_NATIVE17_ROOT_ADOPTION_V1"&&ad.status==="VERIFIED_COMPLETE_NATIVE17_PARTITION"&&ad.comparisons===750&&same(ad.findings,[])&&ad.complete_batch);
ck("Exact original Native17 origin",same(ad.origin,{run_id:53178751828,job_id:164677375227,head:"74516e4c13fc6442cdc9639e174fdab25a3c22b2",stage:"0dbea87d42f7a2b706ec5f02b6baabe2ea99bd5e",attempt:1,run_number:1}));
ck("Two passes three rejects one uninvoked",same(ad.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED","EXPLICIT_UNINVOKED"]));
ck("Eight complete public types and six audits",ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0)===8&&ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)===6);
ck("First143 complete rows literal",same(p145.providers.slice(0,143),p143.providers));
ck("Only two actual Native17 rows appended",same(p145.providers.slice(143),ad.source_and_type_admissions)&&p145.providers.length===145);
ck("Only CarryCoefficient and ZeroDefectEntry admitted",same(ad.source_and_type_admissions.map(r=>r.module),["P196.OriginalMotifCarryCoefficient","P196.OriginalMotifZeroDefectEntry"]));
ck("Three rejected sources remain unqualified",same(ad.rejected_sources.map(r=>r.module),["P196.OriginalMotifZeroDefectCommutation","P196.OriginalMotifCentralCarryProbe","P196.OriginalMotifCycleCarry"])&&ad.rejected_sources.every(r=>r.consumed===true&&r.admitted===false));
ck("Actual145 original object bytes",p145.providers.reduce((n,r)=>n+r.object.bytes,0)===79883880&&ad.new_original_object_bytes===633088&&p145.counts.total_object_bytes===79883880);
ck("Exact prior authority",same(p145.retained_actual143,d.actual143.pin)&&same(p145.adoption,d.native17_adoption.pin)&&same(p145.current1058,d.current1058.pin)&&same(ad.prior_actual143,d.actual143.pin));
const ids=[...new Set([...d.current1053.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
ck("Exact current1058 consumed-source union",cur.count===1058&&same(cur.excluded_source_ids,ids)&&new Set(ids).size===1058&&same(cur.entered_native17,ad.consumed));
ck("Exact remaining dispositions",ad.consumed.length===5&&ad.rejected_sources.length===3&&ad.uninvoked.length===1&&same(ad.unresolved_sources,[])&&same(ad.no_source_entry,[]));
ck("Uninvoked source eligibility preserved",ad.uninvoked[0].source.git_blob==="b5abca88c49bb5b4646f66e4ee8768c4c606615f"&&!ids.includes(ad.uninvoked[0].source.git_blob));
ck("Exact current1058 authority fields",same(cur.prior_context,d.current1053.pin)&&same(cur.native17_adoption,d.native17_adoption.pin)&&same(cur.native17_observation,ad.observer_result)&&same(cur.native17_inventory,ad.inventory));
ck("Root exact current145 ratification",rat.schema==="P196_FINITE196_NATIVE17_ROOT_RATIFICATION_V1"&&rat.status==="ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS"&&same([rat.adoption,rat.providers,rat.current],[d.native17_adoption.pin,d.actual145.pin,d.current1058.pin])&&same(rat.prior_providers,d.actual143.pin)&&rat.first143_rows_literal===true);
ck("Ratified source/type/member evidence",same(rat.observation,ad.observer_result)&&same(rat.observer_peer,ad.observer_peer)&&same(rat.member_readback,ad.binary_full_readback)&&same(rat.custody,ad.custody)&&same(rat.origin,ad.origin));
ck("Exact ratified original scope",same(rat.counts,{prior_providers:143,admitted:2,providers:145,entered:5,rejected:3,uninvoked:1,unresolved:0,no_source_entry:0,exclusions:1058,new_public_types:8,new_ordered_audits:6})&&rat.total_object_bytes===79883880);
ck("Exact separate current and prior execution accounting",same(rat.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_original_job_log_requests:1,prior_native16_observer_invocations:2,prior_native16_complete_observer_results:1,native_replays:0,provider_reexecution:0})&&same(ad.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1}));
ck("Held BaseSafety separate origins preserved",same(p145.providers[129],p143.providers[129])&&p145.providers[129].original_run.run_id===53143451248&&p145.providers[129].imported_type_original_run.run_id===53157969285&&p145.providers[129].source_consumption_delta===0);
ck("Native16 prior two-invocation history literal",same(ad.prior_native16_observer_execution,d.native16_adoption.data.observer_execution)&&same(ad.prior_native16_observer_error_history,d.observer_error_history.pin)&&same(ad.prior_native16_ratification,d.prior_manifest.data.baseline.native16_ratification));
const readback=d.authority_checkpoint_readback.data;
ck("Actual145 authority checkpoint exact",readback.status==="ALL_PATHS_MATCH"&&readback.mismatches===0&&readback.commit===d.authority_checkpoint&&readback.paths===110&&readback.checks.length===110&&readback.checks.every(c=>c.matched));
for(const x of [d.actual145,d.current1058,d.native17_adoption,d.native17_ratification])ck("Physical authority "+x.pin.git_blob,readback.checks.some(c=>c.sha===x.pin.git_blob&&c.matched));
const available=new Set(p145.providers.map(p=>p.module)),byProvider=new Map(p145.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All145 original imports remain closed",p145.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
for(const x of d.targets){const a=x.API.data,p=x.peer.data,module=a.subject.module,ns=a.subject.namespace||module;
 ck(module+" explicit peer identity layout",["SUBJECT","TOP_LEVEL"].includes(x.peer_identity_layout));
 const ps=x.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
 for(const [kind,w] of Object.entries({source:x.source,driver:x.driver,API:x.API,peer:x.peer}))ck(module+" full "+kind+" bytes",same(H.textPin(w.raw),w.pin));
 ck(module+" exact API subject",same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin));
 ck(module+" complete source and driver texts",at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw);
 ck(module+" exact closed peer",["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(p.status)&&same(at(p,x.peer_findings_check.path),x.peer_findings_check.expected)&&same(ps.source,x.source.pin)&&same(ps.driver,x.driver.pin)&&same(ps.API,x.API.pin));
 ck(module+" fresh source identity",!cur.excluded_source_ids.includes(x.source.pin.git_blob)&&!available.has(module));
 const im=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 ck(module+" topological imports",im.every(i=>available.has(i)||sdk.includes(i)));
 ck(module+" driver imports only reviewed module",same([...x.driver.raw.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[module]));
 const audits=at(a,x.api_ordered_audits_path),sa=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]),da=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 ck(module+" exact ordered source and type audits",same(sa,audits)&&same(da,audits));
 ck(module+" no forbidden proof commands",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(x.source.raw+"\n"+x.driver.raw));
 ck(module+" complete public-type terms",a.public_types.every(t=>x.public_type_text_fields.every(k=>typeof t[k]==="string"&&t[k].length>0)));
 ck(module+" no structure-field target",a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length===0);
 for(const node of at(d.closures[x.key].data,x.closure_nodes_path)){const sel=bySelected.get(node.module),prior=byProvider.get(node.module);ck(module+" current closure "+node.module,sel?same(node.source,sel.source.pin)&&same(node.imports,[...sel.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))):!!prior&&same(node.source,prior.source)&&same(node.imports,prior.imports));}
 available.add(module);
}
const m=d.manifest.data,expected={copied_providers:145,copied_object_bytes:79883880,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current145 and1058",same(m.baseline.actual145,d.actual145.pin)&&same(m.baseline.native17_adoption,d.native17_adoption.pin)&&same(m.baseline.native17_ratification,d.native17_ratification.pin)&&same(m.current_consumption,{authority:d.current1058.pin,count:1058,excluded_source_ids:cur.excluded_source_ids}));
ck("Every inherited authority baseline field remains literal",Object.entries(d.prior_manifest.data.baseline).every(([k,v])=>same(m.baseline[k],v)));
ck("Fixed manifest selection is the exact requested packet order",same(m.build_order.map(t=>[t.module,t.source,t.public_type_audit.source,t.api,t.peer]),d.targets.map(t=>[t.API.data.subject.module,t.source.pin,t.driver.pin,t.API.pin,t.peer.pin])));
for(const [name,w] of Object.entries(d.primary))ck(name+" full artifact bytes",same(H.textPin(w.raw),w.pin));
for(const [name,inv] of Object.entries(d.text_inverses)){
 let f=inv.before_utf8,r=inv.after_utf8,ok=true;
 for(const e of inv.ordered_edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before){ok=false;break;}f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 ck(name+" whole forward",ok&&f===inv.after_utf8&&same(H.textPin(f),inv.after));
 ok=true;for(const e of [...inv.ordered_edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after){ok=false;break;}r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 ck(name+" whole inverse",ok&&r===inv.before_utf8&&same(H.textPin(r),inv.before));
}
const funcs=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));},oldFns=funcs(d.controller_before.raw),newFns=funcs(d.primary.controller.raw);
const changed=["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"];
for(const name of Object.keys(oldFns))if(!changed.includes(name))ck("Literal inherited gate "+name,oldFns[name]===newFns[name]);
ck("Exactly inherited23 and identity/authority6 functions",Object.keys(oldFns).length===29&&Object.keys(oldFns).filter(k=>oldFns[k]===newFns[k]).length===23);
const ctl=d.primary.controller.raw;
ck("Exact frozen manifest constant",ctl.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)));
ck("Exact frozen counts constant",ctl.includes("EXPECTED_COUNTS="+JSON.stringify(expected)));
ck("Exact current1058 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1058"));
const oldLoop=oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
const currentLoop=newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
ck("Entire source and full-type intake loop byte-literal",oldLoop===currentLoop);
ck("All frozen source peer adapters exact",m.build_order.every((t,i)=>t.peer_identity_layout===d.targets[i].peer_identity_layout));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current145 copy label",wf.includes("Copy145 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native18-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native18-controller.py"'));
ck("Always preserve current evidence",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"));
const pub=d.primary.publisher.raw;
ck("Publisher flat release consumer preflight",pub.includes('Root release must satisfy the exact flat activation_guard consumer')&&pub.includes('Object.prototype.hasOwnProperty.call(release,k)'));
ck("Publisher stage parent and absent activation checks",pub.includes('x.name==="ACTIVATE.json"')&&pub.includes('stage_commit:head')&&pub.includes('parent_sha:head'));
ck("Publisher nonforced expected-head CAS",pub.includes("expected_sha:head")&&pub.includes("force:false"));
ck("Valid flat release accepted",d.flat_release_checks.flat_pass);
ck("Historical nested release rejected",d.flat_release_checks.nested_rejected);
ck("Missing release field rejected",d.flat_release_checks.missing_rejected);
ck("Wrong release workflow rejected",d.flat_release_checks.wrong_workflow_rejected);
for(const t of d.targets){for(const row of t.API.data.public_types){const ex=row.complete_imported_example||row.full_imported_example;ck(t.API.data.subject.module+" complete imported example "+row.index,typeof ex==="string"&&t.driver.raw.includes(ex));}}
ck("Complete fixed eight selection",d.targets.length===8&&same(m.build_order.map(t=>t.source.git_blob),["59e7bffb110b0eb8ee8f0ffe90a9596316c559bf","705117d0ff4d9e1edaed9e2a70e41f61bb08b97a","573169d294dc2e2c9d1c86721585496582b65b96","b5abca88c49bb5b4646f66e4ee8768c4c606615f","e9845263b4fb63f28bc68bd6476865db13f84e1f","fc93c1a59801987db0560086af1d175ba1f31c01","d895eb0a2c2ebf87df9ede613fb209deccde8497","c15a170668bdb624e5e2572a1e0418f15d8fde2c"]));
ck("Complete22 types and20 audits",m.counts.public_types===22&&m.counts.ordered_audits===20&&m.counts.source_bytes===73197&&m.counts.driver_bytes===14599);
ck("Exact current owner join",same(m.current_parent_qualification,d.current_parent_qualification.pin)&&d.current_parent_qualification.data.counts.selected_fresh===8&&d.current_parent_qualification.data.nodes.every(n=>n.object===null?bySelected.has(n.module):byProvider.has(n.module)));
ck("Historical current1053 and actual143 comparisons frozen",ctl.includes('current16["count"] == 1053')&&ctl.includes('len(set(ids16)) == 1053')&&ctl.includes('len(providers17["providers"]) == 143')&&ctl.includes('providers17["counts"]["total_object_bytes"] == 79250792'));
ck("Rejected original sources never become copied providers",ad.rejected_sources.every(r=>cur.excluded_source_ids.includes(r.source.git_blob)&&!p145.providers.some(p=>p.source.git_blob===r.source.git_blob)));
const eh=d.observer_error_history.data,oldad=d.native16_adoption.data;
ck("Native16 exact host-error record retained",eh.schema==="P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1"&&eh.status==="UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE"&&eh.first_invocation===1&&eh.native_or_original_replays===0&&same(eh.observer,oldad.observer)&&same(eh.plan,oldad.observer_plan)&&same(eh.input,oldad.observer_input));
ck("Native16 history distinct in current adoption and baseline",same(ad.prior_native16_observer_error_history,d.observer_error_history.pin)&&same(m.baseline.native16_observer_error_history,d.observer_error_history.pin)&&ad.prior_native16_observer_execution.first_invocation_completion==="NOT_ASSERTED");
ck("Runtime retains exact prior two and current one observer calls",ctl.includes('adoption16["actual_observer_invocations"] == 2')&&ctl.includes('ratification16["actual_observer_invocations"] == 2')&&ctl.includes('adoption17["actual_observer_invocations"] == 1')&&ctl.includes('"current_complete_observer_results": 1')&&ctl.includes('"prior_native16_observer_invocations": 2'));
ck("No alternate lowercase peer gate",!ctl.includes("TOP_LEVEL_LOWERCASE_API")&&ctl.includes('peer_identity["API"] == target["api"]'));
ck("All current peers use explicit subject source driver API",m.build_order.every(t=>t.peer_identity_layout==="SUBJECT"&&t.peer_findings_check.path.join(".")==="findings"&&same(t.peer_findings_check.expected,[])));
const findings=checks.filter(c=>!c.pass);
return {schema:"P196_NATIVE18_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}

function reviewNative18Root(d,I,H){
 const r=checkNative18Packet(d,H),ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=H.equal;
 for(const [name,w] of Object.entries(d.primary)){
  ck(name+" interface binding",eq(I.subject[name],w.pin));
  const inv=d.text_inverses[name];ck(name+" inverse actual after bytes",inv.after_utf8===w.raw&&eq(inv.after,w.pin));
 }
 ck("controller exact previous whole body",d.text_inverses.controller.before_utf8===d.controller_before.raw&&eq(d.text_inverses.controller.before,d.controller_before.pin));
 ck("manifest exact previous whole body",d.text_inverses.manifest.before_utf8===d.prior_manifest.raw&&eq(d.text_inverses.manifest.before,d.prior_manifest.pin));
 ck("exact22 controller edits",d.text_inverses.controller.ordered_edits.length===22);
 ck("interface counts and source order",eq(I.counts,d.manifest.data.counts)&&eq(I.source_order,d.manifest.data.build_order.map(x=>x.module)));
 ck("root peer subject exact",I.root_peer_required.status==="CLOSED_COMPACT_FINITE196_NATIVE18_CONTROL"&&eq(I.root_peer_required.subject,I.subject)&&eq(I.root_peer_required.findings,[]));
 const req=I.root_release_required;
 ck("flat release three primary exact fields",req.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&["controller","manifest","workflow"].every(k=>eq(req[k],d.primary[k].pin)));
 ck("workflow path and activation identity",I.workflow_path===d.manifest.data.workflow_path&&I.activation_path===d.manifest.data.activation_path&&d.primary.workflow.raw.includes("paths:\n      - "+I.activation_path));
 ck("workflow no dispatch or rerun trigger",!d.primary.workflow.raw.includes("workflow_dispatch")&&d.primary.workflow.raw.includes("cancel-in-progress: false"));
 ck("publisher has exact entry and no automatic replay",d.primary.publisher.raw.includes("async function activateFinite196Native18()")&&d.primary.publisher.raw.includes("automatic_retry_allowed:false")&&d.primary.publisher.raw.includes("prior_provider_compiler_invocations_authorized:0"));
 ck("publisher parses without invocation",typeof new Function("tools","store","load",d.primary.publisher.raw+";return activateFinite196Native18;")==="function");
 const prior=new Map(d.actual145.data.providers.map(p=>[p.module,p])),sel=new Map(d.targets.map(x=>[x.API.data.subject.module,x]));
 for(const n of d.current_parent_qualification.data.nodes){
  const p=prior.get(n.module),t=sel.get(n.module);
  if(p)ck("qualified complete owner "+n.module,n.status==="EXACT_CURRENT145_QUALIFIED_PROVIDER"&&eq(n.source,p.source)&&eq(n.object,p.object)&&eq(n.imports,p.imports));
  else ck("fresh exact owner "+n.module,!!t&&n.object===null&&eq(n.source,t.source.pin)&&eq(n.imports,[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))));
 }
 ck("all25 owner nodes unique",d.current_parent_qualification.data.nodes.length===25&&new Set(d.current_parent_qualification.data.nodes.map(n=>n.module)).size===25);
 ck("exact17 qualified and8 fresh owners",d.current_parent_qualification.data.nodes.filter(n=>n.object!==null).length===17&&d.current_parent_qualification.data.nodes.filter(n=>n.object===null).length===8);
 for(const [i,t] of d.targets.entries()){
  const m=d.manifest.data.build_order[i],a=t.API.data;
  ck(t.key+" ordered explicit source driver peer",m.index===i&&eq(m.source,t.source.pin)&&eq(m.public_type_audit.source,t.driver.pin)&&eq(m.api,t.API.pin)&&eq(m.peer,t.peer.pin));
  ck(t.key+" all actual imports literal",eq(m.imports,[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/))));
  ck(t.key+" actual types counted",m.public_type_audit.public_type_count===a.public_types.length);
  ck(t.key+" complete source API uses exact declared paths",eq(m.api_source_text_path,t.api_source_text_path)&&eq(m.api_driver_text_path,t.api_driver_text_path)&&eq(m.api_ordered_audits_path,t.api_ordered_audits_path));
  ck(t.key+" exact peer status and no findings adapter",m.peer_status===t.peer.data.status&&m.peer_identity_layout==="SUBJECT"&&eq(m.peer_findings_check,{path:["findings"],expected:[]}));
  const w=d.closures[t.key];ck(t.key+" whole closure pin",eq(H.textPin(w.raw),w.pin)&&eq(w.pin,t.closure));
 }
 ck("Canonical Certificate and ScalarEscape remain excluded",d.targets.every(t=>!["P196.OriginalMotifZeroRightCanonical","P196.OriginalMotifZeroRightCertificate","P196.OriginalMotifZeroScalarEscape"].includes(t.API.data.subject.module)));
 ck("separate Native17 observer and adopter each one",d.native17_ratification.data.execution.current_observer_invocations===1&&d.native17_ratification.data.execution.current_adopter_invocations===1&&d.native17_ratification.data.execution.current_original_job_log_requests===1);
 r.schema="P196_NATIVE18_ROOT_CONTROL_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";r.independent_root_checks=r.comparisons-392;return r;
}

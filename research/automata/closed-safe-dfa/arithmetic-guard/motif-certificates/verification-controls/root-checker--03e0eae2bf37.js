function recordNative19Authority(d,H,ck){
 const eq=H.equal,must=(x,s)=>{ck(s,x);if(!x)throw Error(s);},m=d.prior_manifest.data,a=d.native19_adoption.data,r=d.native19_ratification.data,p=d.actual155.data,old=d.actual153.data,c=d.current1069.data;
 for(const w of [d.actual155,d.current1069,d.native19_adoption,d.native19_ratification,d.actual153,d.current1066,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole authority bytes");
 must(p.schema==="P196_ACTUAL155_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE19_PARTITION_ADOPTED","Actual155 schema/status");
 must(eq(p.retained_actual153,d.actual153.pin)&&eq(p.adoption,d.native19_adoption.pin)&&eq(p.current1069,d.current1069.pin),"Provider authority joins");
 must(p.providers.length===155&&eq(p.providers.slice(0,153),old.providers)&&eq(p.providers.slice(153),a.source_and_type_admissions),"First153 literal plus exact two admissions");
 must(eq(p.counts,{prior_qualified:153,new_source_and_type_admissions:2,providers:155,total_object_bytes:82804432,new_object_bytes:558448,new_public_types:7,new_ordered_audits:4})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===82804432,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE19_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE19_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===571,"Complete Native19 actual partition");
 must(eq(a.origin,{run_id:53186712915,job_id:164702533899,head:"58fb05e2058db03b21d65720f73928dd20916d20",stage:"16c278304e17edd83552dd7cf609c65587ddd705",attempt:1,run_number:1}),"Original Native19 origin");
 must(a.original_provider_count===153&&a.provider_count_after_admission===155&&a.new_original_object_bytes===558448&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual153,d.actual153.pin)&&eq(a.prior_adoption,d.native18_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(a.source_and_type_admissions.length===2&&a.consumed.length===3&&a.rejected_sources.length===1&&eq(a.uninvoked,[])&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"Two admitted three consumed one rejected zero uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]),"Exact previous dispositions");
 for(let i=0;i<3;i++){const x=a.consumed[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===true,"Exact consumed source "+i);}
 for(let i=0;i<2;i++){const x=a.source_and_type_admissions[i],t=m.build_order[i];must(x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===t.public_type_audit.public_type_count&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits),"Exact admitted complete source/type/API "+i);}
 must(a.source_and_type_admissions.reduce((n,x)=>n+x.public_types,0)===7&&a.source_and_type_admissions.reduce((n,x)=>n+x.ordered_source_audits.length,0)===4,"Seven full types and four audits");
 const rejected=a.rejected_sources[0];must(rejected.index===2&&eq(rejected.source,m.build_order[2].source)&&rejected.status==="SOURCE_REJECTED"&&rejected.consumed===true&&rejected.admitted===false,"Old Scalar is consumed and unqualified");
 const ids=[...new Set([...d.current1066.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1069_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1069"&&c.count===1069&&new Set(ids).size===1069&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1066.pin)&&c.prior_count===1066&&c.entered_native19_count===3&&eq(c.entered_native19,a.consumed)&&eq(c.native19_adoption,d.native19_adoption.pin)&&eq(c.native19_observation,a.observer_result)&&eq(c.native19_inventory,a.inventory)&&eq(c.native19_uninvoked,[])&&eq(c.native19_unresolved,[])&&eq(c.native19_no_source_entry,[]),"Current1069 exact original consumed union");
 must(r.schema==="P196_FINITE196_NATIVE19_ROOT_RATIFICATION_V1"&&r.status==="ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS"&&eq([r.adoption,r.providers,r.current],[d.native19_adoption.pin,d.actual155.pin,d.current1069.pin])&&eq(r.prior_providers,d.actual153.pin)&&r.first153_rows_literal===true,"Exact Root ratification");
 must(eq(r.counts,{prior_providers:153,admitted:2,providers:155,entered:3,rejected:1,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1069,new_public_types:7,new_ordered_audits:4})&&r.total_object_bytes===82804432&&eq(r.uninvoked_sources,[]),"Exact ratified scope and empty uninvoked");
 for(const [x,y]of [["origin","origin"],["observer","observer"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"],["custody","custody"]])must(eq(r[x],a[y]),"Exact original evidence "+x);
 must(r.physical_evidence_checkpoint===a.physical_checkpoint.commit&&eq(p.binary_full_readback,{prior153:old.binary_full_readback,native19:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_original_job_log_requests:1,prior_native18_observer_invocations:1,prior_native18_complete_observer_results:1,prior_native17_observer_invocations:1,prior_native17_complete_observer_results:1,prior_native16_observer_invocations:2,prior_native16_complete_observer_results:1,native_replays:0,provider_reexecution:0}),"Distinct exact execution accounting");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 for(const n of [18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&rb.paths===85&&rb.checks.length===85&&rb.checks.every(x=>x.matched),"CP703 full authority publication");
 for(const w of [d.actual155,d.current1069,d.native19_adoption,d.native19_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}

function checkNative20Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o),ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native19_adoption.data,rat=d.native19_ratification.data,p153=d.actual153.data,p155=d.actual155.data,cur=d.current1069.data;
recordNative19Authority(d,H,ck);
for(const[name,w]of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Held BaseSafety separate original source and type origins preserved",same(p155.providers[129],p153.providers[129])&&p155.providers[129].original_run.run_id===53143451248&&p155.providers[129].imported_type_original_run.run_id===53157969285&&p155.providers[129].source_consumption_delta===0);
const available=new Set(p155.providers.map(p=>p.module)),byProvider=new Map(p155.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All155 original imports remain closed",p155.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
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
const m=d.manifest.data,expected={copied_providers:155,copied_object_bytes:82804432,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current155 and1069",same(m.baseline.actual155,d.actual155.pin)&&same(m.baseline.native19_adoption,d.native19_adoption.pin)&&same(m.baseline.native19_ratification,d.native19_ratification.pin)&&same(m.current_consumption,{authority:d.current1069.pin,count:1069,excluded_source_ids:cur.excluded_source_ids}));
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
ck("Exact current1069 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1069"));
const oldLoop=oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
const currentLoop=newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
ck("Entire source and full-type intake loop byte-literal",oldLoop===currentLoop);
ck("All frozen source peer adapters exact",m.build_order.every((t,i)=>t.peer_identity_layout===d.targets[i].peer_identity_layout));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current155 copy label",wf.includes("Copy155 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native20-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native20-controller.py"'));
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

ck("Complete fixed three selection",d.targets.length===3&&same(m.build_order.map(t=>t.source.git_blob),["6ce5a9e58079675f8c4295de0aa7123c8ea02588","9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c","c2d52d804dfb04275751cd47db49d3fdba660985"]));
ck("Complete seven types and seven audits",m.counts.public_types===7&&m.counts.ordered_audits===7&&m.counts.source_bytes===17651&&m.counts.driver_bytes===3881);
const union=[...new Set(d.targets.flatMap(t=>at(d.closures[t.key].data,t.closure_nodes_path).map(n=>n.module)))].sort(),own=d.current_parent_qualification.data;
ck("Exact whole current owner join",same(m.current_parent_qualification,d.current_parent_qualification.pin)&&same(own.nodes.map(n=>n.module),union)&&same(own.counts,{project_modules:union.length,qualified:union.filter(n=>byProvider.has(n)).length,selected_fresh:3})&&own.nodes.every(n=>n.object===null?bySelected.has(n.module):byProvider.has(n.module)));
ck("Whole current owner document exact",same(H.textPin(d.current_parent_qualification.raw),d.current_parent_qualification.pin));
ck("Historical current1066 and actual153 comparisons frozen",ctl.includes('current18["count"] == 1066')&&ctl.includes('len(set(ids18)) == 1066')&&ctl.includes('len(providers19["providers"]) == 153')&&ctl.includes('sum(r["object"]["bytes"] for r in providers19["providers"]) == 82245984'));
ck("Historical current1058 and actual145 comparisons frozen",ctl.includes('current17["count"] == 1058')&&ctl.includes('len(set(ids17)) == 1058')&&ctl.includes('len(providers18["providers"]) == 145')&&ctl.includes('providers18["counts"]["total_object_bytes"] == 79883880'));
ck("Historical current1053 and actual143 comparisons retained",ctl.includes('current16["count"] == 1053')&&ctl.includes('len(set(ids16)) == 1053')&&ctl.includes('len(providers17["providers"]) == 143')&&ctl.includes('providers17["counts"]["total_object_bytes"] == 79250792'));
ck("Current Native19 zero uninvoked has no nonexistent index",!ctl.includes('adoption19["uninvoked"][0]')&&ctl.includes('ratification19["uninvoked_sources"] == []')&&ctl.includes('adoption19["uninvoked"] == adoption19["unresolved_sources"] == adoption19["no_source_entry"] == []'));
ck("Historical Native18 zero uninvoked stays literal",!ctl.includes('adoption18["uninvoked"][0]')&&ctl.includes('ratification18["uninvoked_sources"] == []'));
ck("Historical Native17 actual one-uninvoked scope retained",ctl.includes('ratification17["uninvoked_source"] == adoption17["uninvoked"][0]["source"]["git_blob"]'));
const ownAuthority=ctl.slice(ctl.indexOf('    adoption19 = '),ctl.indexOf('    available = {p["module"] for p in providers}'));
ck("Complete added authority block exact",ownAuthority===d.authority_block+"\n");
for(const[name,obj]of [["adoption19",ad],["current19",cur],["providers20",p155],["ratification19",rat]]){
 const fields=[...new Set([...ownAuthority.matchAll(new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]","g"))].map(m=>m[1]))];
 for(const field of fields)ck("New authority reader existing exact field "+name+"."+field,Object.prototype.hasOwnProperty.call(obj,field));
 const re=new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]\\s*(?:==|is)\\s*(\"[^\"\\n]*\"|\\d+|True|False|\\[\\])(?=\\s*(?:and|,|\\n))","g");
 for(const v of ownAuthority.matchAll(re)){const expected=v[2]==="True"?true:v[2]==="False"?false:JSON.parse(v[2]);ck("New authority exact scalar consumer "+name+"."+v[1],same(obj[v[1]],expected));}
}
const eh=d.observer_error_history.data,oldad=d.native16_adoption.data;
ck("Native16 exact host-error record retained",eh.schema==="P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1"&&eh.status==="UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE"&&eh.first_invocation===1&&eh.native_or_original_replays===0&&same(eh.observer,oldad.observer)&&same(eh.plan,oldad.observer_plan)&&same(eh.input,oldad.observer_input));
ck("Native16 history distinct in current adoption and baseline",same(ad.prior_native16_observer_error_history,d.observer_error_history.pin)&&same(m.baseline.native16_observer_error_history,d.observer_error_history.pin)&&ad.prior_native16_observer_execution.first_invocation_completion==="NOT_ASSERTED");
ck("Runtime retains exact prior two and current one observer calls",ctl.includes('adoption16["actual_observer_invocations"] == 2')&&ctl.includes('ratification16["actual_observer_invocations"] == 2')&&ctl.includes('adoption17["actual_observer_invocations"] == 1')&&ctl.includes('"current_complete_observer_results": 1')&&ctl.includes('"prior_native16_observer_invocations": 2'));
ck("No alternate lowercase peer gate",!ctl.includes("TOP_LEVEL_LOWERCASE_API")&&ctl.includes('peer_identity["API"] == target["api"]'));
ck("All current peers use explicit subject source driver API",m.build_order.every(t=>t.peer_identity_layout==="SUBJECT"&&t.peer_findings_check.path.join(".")==="findings"&&same(t.peer_findings_check.expected,[])));
const findings=checks.filter(c=>!c.pass);
return{schema:"P196_NATIVE20_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}
function reviewNative20Root(d,I,H){
 const r=checkNative20Packet(d,H),ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=H.equal;
 for(const [name,w]of Object.entries(d.primary)){
  ck(name+" exact interface binding",eq(I.subject[name],w.pin));
  const inv=d.text_inverses[name];
  ck(name+" exact whole inverse after",inv.after_utf8===w.raw&&eq(inv.after,w.pin));
 }
 ck("whole previous controller",d.text_inverses.controller.before_utf8===d.controller_before.raw&&eq(d.text_inverses.controller.before,d.controller_before.pin));
 ck("whole previous manifest",d.text_inverses.manifest.before_utf8===d.prior_manifest.raw&&eq(d.text_inverses.manifest.before,d.prior_manifest.pin));
 ck("23 bounded controller edit regions",d.text_inverses.controller.ordered_edits.length===23);
 ck("exact selected counts",eq(I.counts,d.manifest.data.counts)&&eq(I.counts,{copied_providers:155,copied_object_bytes:82804432,new_sources:3,source_bytes:17651,drivers:3,driver_bytes:3881,public_types:7,ordered_audits:7}));
 ck("exact ordered modules",eq(I.source_order,d.manifest.data.build_order.map(x=>x.module)));
 ck("exact required Root control peer",I.root_peer_required.status==="CLOSED_COMPACT_FINITE196_NATIVE20_CONTROL"&&eq(I.root_peer_required.subject,I.subject)&&eq(I.root_peer_required.findings,[]));
 ck("flat actual release primary fields",I.root_release_required.status==="ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"&&["controller","manifest","workflow"].every(k=>eq(I.root_release_required[k],d.primary[k].pin)));
 ck("workflow only exact activation path",I.workflow_path===d.manifest.data.workflow_path&&I.activation_path===d.manifest.data.activation_path&&d.primary.workflow.raw.includes("paths:\n      - "+I.activation_path));
 ck("no dispatch trigger",!d.primary.workflow.raw.includes("workflow_dispatch"));
 ck("no cancellation of running evidence",d.primary.workflow.raw.includes("cancel-in-progress: false"));
 ck("single first attempt run",d.primary.workflow.raw.includes("github.run_attempt == 1 && github.run_number == 1"));
 ck("publisher entry and zero prior replay",d.primary.publisher.raw.includes("async function activateFinite196Native20()")&&d.primary.publisher.raw.includes("automatic_retry_allowed:false")&&d.primary.publisher.raw.includes("prior_provider_compiler_invocations_authorized:0"));
 ck("publisher parse only",typeof new Function("tools","store","load",d.primary.publisher.raw+";return activateFinite196Native20;")==="function");
 const prior=new Map(d.actual155.data.providers.map(p=>[p.module,p])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t]));
 for(const n of d.current_parent_qualification.data.nodes){
  const p=prior.get(n.module),t=selected.get(n.module);
  if(p)ck("whole qualified current owner "+n.module,n.status==="EXACT_CURRENT155_QUALIFIED_PROVIDER"&&eq(n.source,p.source)&&eq(n.object,p.object)&&eq(n.imports,p.imports));
  else ck("whole fresh selected owner "+n.module,!!t&&n.object===null&&eq(n.source,t.source.pin)&&eq(n.imports,[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))));
 }
 ck("all24 unique owner modules",d.current_parent_qualification.data.nodes.length===24&&new Set(d.current_parent_qualification.data.nodes.map(x=>x.module)).size===24);
 ck("exact21 qualified and3 fresh owners",d.current_parent_qualification.data.nodes.filter(x=>x.object!==null).length===21&&d.current_parent_qualification.data.nodes.filter(x=>x.object===null).length===3);
 for(const [i,t]of d.targets.entries()){
  const m=d.manifest.data.build_order[i],a=t.API.data;
  ck(t.key+" exact index and source driver API peer",m.index===i&&eq(m.source,t.source.pin)&&eq(m.public_type_audit.source,t.driver.pin)&&eq(m.api,t.API.pin)&&eq(m.peer,t.peer.pin));
  ck(t.key+" exact original imports",eq(m.imports,[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/))));
  ck(t.key+" exact full type count",m.public_type_audit.public_type_count===a.public_types.length);
  ck(t.key+" explicit full source driver audit paths",eq(m.api_source_text_path,t.api_source_text_path)&&eq(m.api_driver_text_path,t.api_driver_text_path)&&eq(m.api_ordered_audits_path,t.api_ordered_audits_path));
  ck(t.key+" peer strict status and complete findings",m.peer_status===t.peer.data.status&&m.peer_identity_layout==="SUBJECT"&&eq(m.peer_findings_check,{path:["findings"],expected:[]}));
  const w=d.closures[t.key];ck(t.key+" complete closure identity",eq(H.textPin(w.raw),w.pin)&&eq(w.pin,t.closure));
 }
 for(const parent of d.targets[2].API.data.current_parent_bindings){
  const t=selected.get(parent.module);
  ck("consumer exact selected parent "+parent.module,!!t&&eq(parent.source,t.source.pin)&&eq(parent.driver,t.driver.pin)&&eq(parent.API,t.API.pin)&&eq(parent.peer,t.peer.pin));
 }
 ck("stronger trace excluded from fixed batch",d.targets.every(t=>t.API.data.subject.module!=="P196.OriginalMotifEscapeTrace"));
 ck("Native19 source rejected oldScalar remains consumed",d.current1069.data.excluded_source_ids.includes("6ff2888213081747d3510d49b2939b748714f834"));
 ck("Native19 closed observer adopter and log count",d.native19_ratification.data.execution.current_observer_invocations===1&&d.native19_ratification.data.execution.current_complete_observer_results===1&&d.native19_ratification.data.execution.current_adopter_invocations===1&&d.native19_ratification.data.execution.current_original_job_log_requests===1);
 r.schema="P196_NATIVE20_ROOT_CONTROL_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";r.independent_root_checks=r.comparisons-348;return r;
}

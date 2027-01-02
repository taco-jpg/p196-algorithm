function checkNative16Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o);
const ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native15_adoption.data,rat=d.native15_ratification.data,p138=d.actual138.data,p140=d.actual140.data,cur=d.current1048.data;
for(const [name,w] of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Native15 exact complete original partition",ad.schema==="P196_FINITE196_NATIVE15_ROOT_ADOPTION_V1"&&ad.status==="VERIFIED_COMPLETE_NATIVE15_PARTITION"&&ad.comparisons===654&&same(ad.findings,[])&&ad.complete_batch);
ck("Native15 exact original run and job",ad.origin.run_id===53170684688&&ad.origin.job_id===164651872989);
ck("Native15 exact two-pass and two-rejection dispositions",same(ad.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED"]));
ck("Native15 exact5 complete types and5 ordered audits",ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0)===5&&ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)===5);
ck("First138 complete rows literal",same(p140.providers.slice(0,138),p138.providers));
ck("Only two actual Native15 rows appended",same(p140.providers.slice(138),ad.source_and_type_admissions)&&p140.providers.length===140);
ck("Only CapLoss and AllPhase admitted",same(ad.source_and_type_admissions.map(r=>r.module),["P196.OriginalMotifCapLossSeparation","P196.OriginalMotifAllPhaseNormalForm"]));
ck("Prior RightCap and Geometric remain rejected",same(ad.rejected_sources.map(r=>r.module),["P196.OriginalMotifRightCapBalance","P196.OriginalMotifGeometricValue"])&&ad.rejected_sources.every(r=>r.consumed===true&&r.admitted===false));
ck("Actual140 original object bytes",p140.providers.reduce((n,r)=>n+r.object.bytes,0)===77433688&&ad.new_original_object_bytes===526200);
ck("Prior authority pointers retained",same(p140.retained_actual138,d.actual138.pin)&&same(p140.adoption,d.native15_adoption.pin)&&same(p140.current1048,d.current1048.pin)&&same(ad.prior_actual138,d.actual138.pin));
const ids=[...new Set([...d.current1044.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
ck("Exact current1048 real consumed-source union",cur.count===1048&&same(cur.excluded_source_ids,ids)&&new Set(ids).size===1048&&same(cur.entered_native15,ad.consumed));
ck("Closed exact other dispositions",ad.consumed.length===4&&ad.rejected_sources.length===2&&["uninvoked","unresolved_sources","no_source_entry"].every(k=>same(ad[k],[])));
ck("Current1048 authority fields",same(cur.prior_context,d.current1044.pin)&&same(cur.native15_adoption,d.native15_adoption.pin)&&same(cur.native15_observation,ad.observer_result)&&same(cur.native15_inventory,ad.inventory));
ck("Root exact140 ratification",rat.schema==="P196_FINITE196_NATIVE15_ROOT_RATIFICATION_V1"&&rat.status==="ROOT_ADOPTED_ACTUAL_COMPLETE_PARTITION"&&same([rat.adoption,rat.providers,rat.current_consumption],[d.native15_adoption.pin,d.actual140.pin,d.current1048.pin])&&rat.retained_provider_rows===138&&rat.retained_rows_literal===true&&rat.original_route==="CLOSED_DO_NOT_REPLAY");
ck("Ratified source/type/member evidence",same(rat.observation,ad.observer_result)&&same(rat.observer_peer,ad.observer_peer)&&same(rat.current_member_readback,ad.binary_full_readback)&&same(rat.custody,ad.custody)&&same(rat.original_run,ad.origin));
ck("Ratified original scope and counts",p140.counts.total_object_bytes===77433688&&p140.counts.new_object_bytes===526200&&same(rat.counts,{prior_providers:138,admitted:2,providers:140,entered:4,rejected:2,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1048,new_public_types:5,new_ordered_audits:5}));
ck("No prior recompilation or original replay",ad.provider_recompilations===0&&rat.actual_observer_invocations===1&&rat.actual_adopter_invocations===1&&rat.original_job_log_requests===1&&rat.provider_recompilations===0);
ck("Held BaseSafety complete distinct source/type origins retained",same(p140.providers[129],p138.providers[129])&&p140.providers[129].original_run.run_id===53143451248&&p140.providers[129].imported_type_original_run.run_id===53157969285&&p140.providers[129].source_consumption_delta===0);
const readback=d.authority_checkpoint_readback.data;
ck("Actual140 authority checkpoint full path match",readback.status==="ALL_PATHS_MATCH"&&readback.mismatches===0&&readback.commit===d.authority_checkpoint&&readback.paths===151&&readback.checks.length===151&&readback.checks.every(c=>c.matched));
for(const x of [d.actual140,d.current1048,d.native15_adoption,d.native15_ratification])ck("Physical current authority "+x.pin.git_blob,readback.checks.some(c=>c.sha===x.pin.git_blob&&c.matched));
const available=new Set(p140.providers.map(p=>p.module)),byProvider=new Map(p140.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All140 original imports remain closed",p140.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
for(const x of d.targets){const a=x.API.data,p=x.peer.data,module=a.subject.module,ns=a.subject.namespace||module;
 ck(module+" explicit peer identity layout",["SUBJECT","TOP_LEVEL"].includes(x.peer_identity_layout));
 const ps=x.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
 for(const [kind,w] of Object.entries({source:x.source,driver:x.driver,API:x.API,peer:x.peer}))ck(module+" full "+kind+" bytes",same(H.textPin(w.raw),w.pin));
 ck(module+" exact API subject",same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin));
 ck(module+" complete source and driver texts",at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw);
 ck(module+" exact closed peer",p.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&same(at(p,x.peer_findings_check.path),x.peer_findings_check.expected)&&same(ps.source,x.source.pin)&&same(ps.driver,x.driver.pin)&&same(ps.API,x.API.pin));
 ck(module+" fresh source identity",!cur.excluded_source_ids.includes(x.source.pin.git_blob)&&!available.has(module));
 const im=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 ck(module+" topological imports",im.every(i=>available.has(i)||sdk.includes(i)));
 ck(module+" driver imports only reviewed module",same([...x.driver.raw.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[module]));
 const audits=at(a,x.api_ordered_audits_path),sa=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]),da=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 ck(module+" exact ordered source and type audits",same(sa,audits)&&same(da,audits));
 ck(module+" no forbidden proof commands",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(x.source.raw+"\n"+x.driver.raw));
 ck(module+" complete public-type terms",a.public_types.every(t=>x.public_type_text_fields.every(k=>typeof t[k]==="string"&&t[k].length>0)));
 ck(module+" no structure-field target",a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length===0);
 for(const node of d.closures[x.key].data.nodes){const sel=bySelected.get(node.module),prior=byProvider.get(node.module);ck(module+" current closure "+node.module,sel?same(node.source,sel.source.pin)&&same(node.imports,[...sel.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))):!!prior&&same(node.source,prior.source)&&same(node.imports,prior.imports));}
 available.add(module);
}
const m=d.manifest.data,expected={copied_providers:140,copied_object_bytes:77433688,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current140 and1048",same(m.baseline.actual140,d.actual140.pin)&&same(m.baseline.native15_adoption,d.native15_adoption.pin)&&same(m.baseline.native15_ratification,d.native15_ratification.pin)&&same(m.current_consumption,{authority:d.current1048.pin,count:1048,excluded_source_ids:cur.excluded_source_ids}));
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
ck("Exact current1048 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1048"));
const oldLoop=oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
const currentLoop=newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
ck("Entire source and full-type intake loop byte-literal",oldLoop===currentLoop);
ck("All frozen source peer adapters exact",m.build_order.every((t,i)=>t.peer_identity_layout===d.targets[i].peer_identity_layout));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current140 copy label",wf.includes("Copy140 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native16-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native16-controller.py"'));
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
ck("Complete fixed five selection",d.targets.length===5&&same(m.build_order.map(t=>t.source.git_blob),["6a039101006590557ca5d80bf482deac4719b377","2c3a0f156cabf1446c3f9b2176f80ea24902e4a4","f148d122b3e6f948a130848653384ee8a203a3a4","0e0ab8585a90600ea84a9fc096feb22448d26a0a","4222dca62af7b72b3515c32e75788b1f9384b171"]));
ck("Complete23 types and16 audits",m.counts.public_types===23&&m.counts.ordered_audits===16&&m.counts.source_bytes===51557&&m.counts.driver_bytes===12031);
ck("Exact current dependency owner join",same(m.current_parent_qualification,d.current_parent_qualification.pin)&&d.current_parent_qualification.data.counts.qualified===17&&d.current_parent_qualification.data.counts.selected_fresh===5);
ck("Historical current1044 and actual138 comparisons frozen",ctl.includes('current14["count"] == 1044')&&ctl.includes('len(set(ids14)) == 1044')&&ctl.includes('len(providers15["providers"]) == 138')&&ctl.includes('providers15["counts"]["total_object_bytes"] == 76907488'));
ck("Actual rejected sources cannot become copied providers",!p140.providers.some(p=>["4ebee9708361048024d979fc916f894c49cec62a","9746979138135f2289288004d7edaf4dd47bf031"].includes(p.source.git_blob))&&cur.excluded_source_ids.includes("4ebee9708361048024d979fc916f894c49cec62a")&&cur.excluded_source_ids.includes("9746979138135f2289288004d7edaf4dd47bf031"));
const findings=checks.filter(c=>!c.pass);
return {schema:"P196_NATIVE16_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}
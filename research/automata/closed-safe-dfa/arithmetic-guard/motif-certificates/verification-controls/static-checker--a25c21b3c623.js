function checkNative14Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o);
const ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native13_adoption.data,rat=d.native13_ratification.data,p130=d.actual130.data,p135=d.actual135.data,cur=d.current1041.data;
for(const [name,w] of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Native13 exact complete original partition",ad.schema==="P196_FINITE196_NATIVE13_ROOT_ADOPTION_V1"&&ad.status==="VERIFIED_COMPLETE_NATIVE13_PARTITION"&&ad.comparisons===1006&&same(ad.findings,[])&&ad.complete_batch);
ck("Native13 exact original run and job",ad.origin.run_id===53162233034&&ad.origin.job_id===164625192905);
ck("Native13 five source and full-type PASS dispositions",same(ad.source_dispositions.map(r=>r.status),Array(5).fill("SOURCE_AND_TYPE_PASS_CANDIDATE")));
ck("Native13 exact24 complete types and22 ordered audits",ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0)===24&&ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)===22);
ck("First130 complete rows literal",same(p135.providers.slice(0,130),p130.providers));
ck("Only five actual Native13 rows appended",same(p135.providers.slice(130),ad.source_and_type_admissions)&&p135.providers.length===135);
ck("Actual135 original object bytes",p135.providers.reduce((n,r)=>n+r.object.bytes,0)===75146040&&ad.new_original_object_bytes===2355504);
ck("Prior authority pointers retained",same(p135.retained_actual130,d.actual130.pin)&&same(p135.adoption,d.native13_adoption.pin)&&same(p135.current1041,d.current1041.pin)&&same(ad.prior_actual130,d.actual130.pin));
const ids=[...new Set([...d.current1036.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
ck("Exact current1041 real consumed-source union",cur.count===1041&&same(cur.excluded_source_ids,ids)&&new Set(ids).size===1041&&same(cur.entered_native13,ad.consumed));
ck("Closed exact other dispositions",ad.consumed.length===5&&["rejected_sources","uninvoked","unresolved_sources","no_source_entry"].every(k=>same(ad[k],[])));
ck("Current1041 authority fields",same(cur.prior_context,d.current1036.pin)&&same(cur.native13_adoption,d.native13_adoption.pin)&&same(cur.native13_observation,ad.observer_result)&&same(cur.native13_inventory,ad.inventory));
ck("Root exact135 ratification",rat.schema==="P196_FINITE196_NATIVE13_ROOT_RATIFICATION_V1"&&rat.status==="ADOPTED_EXACT_FIVE_SOURCE_AND_FULL_TYPE_PASS"&&same(rat.authority,{adoption:d.native13_adoption.pin,providers:d.actual135.pin,current:d.current1041.pin})&&rat.first130_rows_literal===true);
ck("Ratified source/type/member evidence",same(rat.evidence.observation,ad.observer_result)&&same(rat.evidence.observer_peer,ad.observer_peer)&&same(rat.evidence.member_readback,ad.binary_full_readback)&&same(rat.evidence.custody,ad.custody));
ck("Ratified original scope and counts",rat.total_object_bytes===75146040&&rat.new_object_bytes===2355504&&same(rat.counts,{prior_providers:130,admitted:5,providers:135,entered:5,rejected:0,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1041,new_public_types:24,new_ordered_audits:22}));
ck("No prior recompilation or original replay",ad.provider_recompilations===0&&rat.actual_observer_invocations===1&&rat.actual_adopter_invocations===1&&rat.current_original_job_log_requests===1);
ck("Held BaseSafety complete distinct source/type origins retained",same(p135.providers[129],p130.providers[129])&&p135.providers[129].original_run.run_id===53143451248&&p135.providers[129].imported_type_original_run.run_id===53157969285&&p135.providers[129].source_consumption_delta===0);
const available=new Set(p135.providers.map(p=>p.module)),byProvider=new Map(p135.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All135 original imports remain closed",p135.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
for(const x of d.targets){const a=x.API.data,p=x.peer.data,module=a.subject.module,ns=a.subject.namespace||module;
 for(const [kind,w] of Object.entries({source:x.source,driver:x.driver,API:x.API,peer:x.peer}))ck(module+" full "+kind+" bytes",same(H.textPin(w.raw),w.pin));
 ck(module+" exact API subject",same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin));
 ck(module+" complete source and driver texts",at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw);
 ck(module+" exact closed peer",p.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&same(at(p,x.peer_findings_check.path),x.peer_findings_check.expected)&&same(p.subject.source,x.source.pin)&&same(p.subject.driver,x.driver.pin)&&same(p.subject.API,x.API.pin));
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
const m=d.manifest.data,expected={copied_providers:135,copied_object_bytes:75146040,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current135 and1041",same(m.baseline.actual135,d.actual135.pin)&&same(m.baseline.native13_adoption,d.native13_adoption.pin)&&same(m.baseline.native13_ratification,d.native13_ratification.pin)&&same(m.current_consumption,{authority:d.current1041.pin,count:1041,excluded_source_ids:cur.excluded_source_ids}));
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
ck("Exact current1041 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1041"));
ck("Source and full-type loop literal",oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'))===newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}')));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current135 copy label",wf.includes("Copy135 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native14-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native14-controller.py"'));
ck("Always preserve current evidence",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"));
const pub=d.primary.publisher.raw;
ck("Publisher flat release consumer preflight",pub.includes('Root release must satisfy the exact flat activation_guard consumer')&&pub.includes('Object.prototype.hasOwnProperty.call(release,k)'));
ck("Publisher stage parent and absent activation checks",pub.includes('x.name==="ACTIVATE.json"')&&pub.includes('stage_commit:head')&&pub.includes('parent_sha:head'));
ck("Publisher nonforced expected-head CAS",pub.includes("expected_sha:head")&&pub.includes("force:false"));
ck("Valid flat release accepted",d.flat_release_checks.flat_pass);
ck("Historical nested release rejected",d.flat_release_checks.nested_rejected);
ck("Missing release field rejected",d.flat_release_checks.missing_rejected);
ck("Wrong release workflow rejected",d.flat_release_checks.wrong_workflow_rejected);
const findings=checks.filter(c=>!c.pass);
return {schema:"P196_NATIVE14_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}
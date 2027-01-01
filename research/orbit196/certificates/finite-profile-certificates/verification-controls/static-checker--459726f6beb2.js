function checkNative13Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o);
const ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native12_adoption.data,ha=d.held_adoption.data,p127=d.prior127.data,p129=d.actual129.data,p130=d.actual130.data,cur=d.current1036.data;
for(const [name,w] of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Native12 complete exact original partition",ad.schema==="P196_FINITE196_NATIVE12_ROOT_ADOPTION_V1"&&ad.status==="VERIFIED_COMPLETE_NATIVE12_PARTITION"&&ad.comparisons===571&&same(ad.findings,[])&&ad.complete_batch);
ck("Native12 actual run and job",ad.origin.run_id===53158405951&&ad.origin.job_id===164613153941);
ck("Native12 exact partial dispositions",same(ad.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE"]));
ck("Native12 exact five types and audits",ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0)===5&&ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)===5);
ck("First127 original provider rows literal",same(p129.providers.slice(0,127),p127.providers));
ck("Only two admitted Native12 rows appended",same(p129.providers.slice(127),ad.source_and_type_admissions)&&p129.providers.length===129);
ck("Native12 exact actual object bytes",p129.providers.reduce((n,p)=>n+p.object.bytes,0)===72576048&&ad.new_original_object_bytes===1734744);
const ids=[...new Set([...d.prior_current1033.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
ck("Exact current1036 actual entered-source union",cur.count===1036&&same(cur.excluded_source_ids,ids)&&new Set(ids).size===1036&&same(cur.entered_native12,ad.consumed));
ck("Native12 remaining scopes empty",same(ad.uninvoked,[])&&same(ad.unresolved_sources,[])&&same(ad.no_source_entry,[])&&ad.rejected_sources.length===1&&ad.consumed.length===3);
const h11=ad.historical_native11_pre_entry;
ck("Native11 zero-entry retained as history",h11.status==="CLOSED_BEFORE_ANY_SOURCE_OR_TYPE_ENTRY"&&["source_entries","type_entries","admissions","consumption_delta","actual_observer_invocations"].every(k=>h11[k]===0));
ck("Held authority exact129 and unchanged1036",same(ha.prior_actual129,d.actual129.pin)&&same(ha.prior_native12_adoption,d.native12_adoption.pin)&&same(ha.current1036,d.current1036.pin));
ck("Held source and provider replay absent",["source_consumption_delta","source_recompilations","provider_recompilations","old_failed_type_credit"].every(k=>ha[k]===0)&&same(ha.findings,[]));
const held=ha.source_and_type_admissions[0];
ck("Held exact BaseSafety object",held.module==="P196.OriginalMotifBaseSafety"&&held.object.git_blob==="f9e5d2bd08ddf3ad97511a0676e912d6bdb38b4b"&&held.object.bytes===214488);
ck("Held original Native7 complete evidence literal",same(held.source_authority.complete_subject_evidence,d.native7_adoption.data.selected_source_evidence[0]));
ck("Held distinct original source and corrected type origins",held.original_run.run_id===53143451248&&held.original_run.job_id===164566200286&&held.imported_type_original_run.run_id===53157969285&&held.imported_type_original_run.job_id===164611789595);
ck("Held corrected full type scope",held.public_types===11&&held.structure_fields===4&&held.ordered_source_audits.length===5&&same(held.ordered_source_audits,held.ordered_type_audits));
ck("Held no repeated source consumption",cur.excluded_source_ids.includes(held.source.git_blob)&&held.source_consumption_delta===0);
ck("First129 rows and sole held row literal",same(p130.providers.slice(0,129),p129.providers)&&same(p130.providers.slice(129),[held]));
ck("Actual130 complete object count and bytes",p130.providers.length===130&&p130.providers.reduce((n,p)=>n+p.object.bytes,0)===72790536);
ck("Root actual130 ratification exact",same(d.held_ratification.data.providers,d.actual130.pin)&&same(d.held_ratification.data.counts,p130.counts)&&d.held_ratification.data.source_consumption_delta===0&&same(d.held_ratification.data.findings,[]));
const available=new Set(p130.providers.map(p=>p.module)),byProvider=new Map(p130.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All130 original imports remain closed",p130.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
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
 ck(module+" complete public-type terms",a.public_types.every(t=>typeof t.complete_source_type==="string"&&t.complete_source_type.length>0&&typeof t.complete_imported_type==="string"&&t.complete_imported_type.length>0));
 ck(module+" no structure-field target",a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length===0);
 for(const node of d.closures[x.key].data.nodes){const sel=bySelected.get(node.module),prior=byProvider.get(node.module);ck(module+" current closure "+node.module,sel?same(node.source,sel.source.pin)&&same(node.imports,[...sel.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))):!!prior&&same(node.source,prior.source)&&same(node.imports,prior.imports));}
 available.add(module);
}
const m=d.manifest.data,expected={copied_providers:130,copied_object_bytes:72790536,new_sources:5,source_bytes:39866,drivers:5,driver_bytes:11296,public_types:24,ordered_audits:22};
ck("Exact frozen selected counts",same(m.counts,expected));
ck("Exact manifest current130 and1036",same(m.baseline.actual130,d.actual130.pin)&&same(m.current_consumption,{authority:d.current1036.pin,count:1036,excluded_source_ids:cur.excluded_source_ids}));
ck("Exact selected source and driver byte totals",d.targets.reduce((n,t)=>n+t.source.pin.bytes,0)===39866&&d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0)===11296);
ck("Exact selected type and audit totals",d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0)===24&&d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)===22);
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
ck("Exact current1036 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1036"));
ck("Source and full-type loop literal",oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'))===newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}')));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current130 copy label",wf.includes("Copy130 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native13-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native13-controller.py"'));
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
return {schema:"P196_NATIVE13_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}
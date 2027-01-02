function checkNative46DistinctControls(I,H){
 const checks=[],c=(name,ok)=>checks.push({name,ok:!!ok}),e=(n,a,b)=>c(n,H.equal(a,b)),D=I.documents;
 for(const[n,w]of Object.entries(D))e("whole current document "+n,H.textPin(w.raw),w.pin);
 const m=JSON.parse(D.manifest.raw),old=JSON.parse(D.prior_manifest.raw),v=JSON.parse(D.controller_inverse.raw),rt=JSON.parse(D.routing_inverse.raw),pool=JSON.parse(D.providers.raw),current=JSON.parse(D.current.raw),s=JSON.parse(D.supplier.raw),base=JSON.parse(D.authority_baseline.raw),targets=JSON.parse(D.fixed_targets.raw).build_order;
 let x=D.prior_controller.raw;e("whole inverse before",v.before,D.prior_controller.pin);e("whole inverse after",v.after,D.controller.pin);c("exact17 regions",v.regions.length===17);
 for(const[i,r]of v.regions.entries()){c("forward region "+i,x.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);x=x.slice(0,r.start_utf16)+r.after+x.slice(r.start_utf16+r.before.length);}c("whole forward inverse",x===D.controller.raw);
 for(let i=v.regions.length-1;i>=0;i--){const r=v.regions[i];c("reverse region "+i,x.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);x=x.slice(0,r.start_utf16)+r.before+x.slice(r.start_utf16+r.after.length);}c("whole reverse inverse",x===D.prior_controller.raw);
 const functions=raw=>{const a=[...raw.matchAll(/^def ([a-zA-Z0-9_]+)\(/gm)];return Object.fromEntries(a.map((q,i)=>[q[1],raw.slice(q.index,i+1<a.length?a[i+1].index:raw.length)]));};
 const before=functions(D.prior_controller.raw),after=functions(D.controller.raw);e("same function names",Object.keys(after),Object.keys(before));
 for(const n of Object.keys(after)){if(n==="validate_inputs")continue;let want=before[n];if(["write_api","activation_guard","main","preserve_current_evidence"].includes(n))want=want.replaceAll("native45","native46").replaceAll("NATIVE45","NATIVE46");if(n==="restore_qualified")want=want.replaceAll("ACTUAL221","ACTUAL225");c("retained function boundary "+n,want===after[n]);}
 c("generic full source/type/API gate literal",before.validate_inputs.slice(before.validate_inputs.lastIndexOf("    available ="))===after.validate_inputs.slice(after.validate_inputs.lastIndexOf("    available =")));
 let hist=v.regions[13].before;for(const r of v.historical_selection_freezes){c("exact historical freeze count "+r.before,hist.split(r.before).length-1===r.count);hist=hist.split(r.before).join(r.after);}
 c("historical block plus exactthree additions",v.regions[13].after===hist+D.authority_block.raw+D.physical_block.raw+D.selection_block.raw);
 c("prior manifest preloaded before its first retained selection",D.controller.raw.indexOf('prior_manifest44 = json.loads(get_blob(m["baseline"]["native44_original_manifest"]))')<D.controller.raw.indexOf('providers44 = json.loads(get_blob(m["baseline"]["actual221"]))'));
 c("current copied provider assignment",D.authority_block.raw.endsWith('    providers = providers46["providers"]\n'));
 for(const k of ["runtime","official_sdk_modules","sdk_provenance","limits","preservation","controller_syntax_preflight"])e("retained manifest "+k,m[k],old[k]);
 for(const[k,val]of Object.entries(old.baseline))e("literal historical baseline "+k,m.baseline[k],val);
 for(const[k,val]of Object.entries(base))e("current exact authority baseline "+k,m.baseline[k],val);
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])e("frozen historical44 "+field,m["historical_native44_"+suffix],old[field]);
 e("whole fixed nine targets",m.build_order,targets);e("complete counts",m.counts,{copied_providers:225,copied_object_bytes:128749088,new_sources:9,source_bytes:86704,drivers:9,driver_bytes:17299,public_types:29,ordered_audits:29});
 e("current excluded IDs",m.current_consumption.excluded_source_ids,current.excluded_source_ids);c("1177 unique IDs",current.count===1177&&new Set(current.excluded_source_ids).size===1177);e("current ledger authority",m.current_consumption.authority,D.current.pin);
 c("225 complete providers",pool.providers.length===225&&pool.providers.reduce((n,r)=>n+r.object.bytes,0)===128749088);
 e("supplier actual225 authority",s.authority,I.authority);e("supplier exact companion",m.current_parent_qualification,D.supplier.pin);
 c("supplier279 qualified22pending",s.subjects.reduce((n,t)=>n+t.qualified.length,0)===279&&s.subjects.reduce((n,t)=>n+t.pending.length,0)===22);
 const available=new Set(pool.providers.map(p=>p.module)),excludes=new Set(current.excluded_source_ids),select=(a,p)=>p.reduce((o,k)=>o[k],a);
 for(const[i,t]of targets.entries()){
  const z=I.subjects[i],api=JSON.parse(z.API.raw),peer=JSON.parse(z.peer.raw),ids=peer.subject;
  e("selected exact source "+i,t.source,H.textPin(z.source.raw));e("selected exact driver "+i,t.public_type_audit.source,H.textPin(z.driver.raw));e("selected API "+i,t.api,H.textPin(z.API.raw));e("selected peer "+i,t.peer,H.textPin(z.peer.raw));
  c("fresh selected source "+i,!excludes.has(t.source.git_blob)&&!available.has(t.module)&&t.index===i&&t.role==="new_guard_source");c("qualified ordered imports "+i,t.imports.every(n=>available.has(n)||m.official_sdk_modules.includes(n)));
  e("exact source imports "+i,[...z.source.raw.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(q=>q[1]),t.imports);e("one driver import "+i,[...z.driver.raw.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(q=>q[1]),[t.module]);
  c("whole API subject "+i,api.subject.module===t.module&&H.equal(api.subject.source,t.source)&&H.equal(api.subject.driver,t.public_type_audit.source));
  e("complete source selector "+i,select(api,t.api_source_text_path),z.source.raw);e("complete driver selector "+i,select(api,t.api_driver_text_path),z.driver.raw);
  c("exact closed source peer "+i,peer.status===t.peer_status&&H.equal(select(peer,t.peer_findings_check.path),[])&&H.equal(ids.source,t.source)&&H.equal(ids.driver,t.public_type_audit.source)&&H.equal(ids.API,t.api));
  c("complete public type count "+i,api.public_types.length===t.public_type_audit.public_type_count);e("complete ordered audits "+i,select(api,t.api_ordered_audits_path),t.audits);e("complete type driver mapping "+i,m.public_type_audits_by_module[t.module],t.public_type_audit);
  const raw=[...z.source.raw.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(q=>q[1]),names=raw.map(n=>n.includes(".")?n:t.namespace+"."+n);e("exact source audited names "+i,names,t.audits);e("exact driver audited names "+i,[...z.driver.raw.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(q=>q[1]),t.audits);
  c("retained forbidden proof gate "+i,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(z.source.raw)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(z.driver.raw));available.add(t.module);
 }
 for(const a of s.subjects){const t=targets[a.index];c("current supplier own tuple "+a.index,a.module===t.module&&H.equal(a.source,t.source)&&H.equal(a.driver,t.public_type_audit.source)&&H.equal(a.API,t.api)&&H.equal(a.peer,t.peer)&&a.peer_status===t.peer_status&&a.own_status==="SOURCE_ONLY_UNCOMPILED");
  for(const q of a.qualified){const p=q.qualification,j=p.provider_index;c("whole actual225 owner "+a.index+"/"+q.module,Number.isInteger(j)&&j>=0&&j<225&&p.status==="QUALIFIED_ACTUAL225"&&H.equal(p.authority,m.baseline.actual225)&&H.equal(p.path,["providers",j])&&H.equal(q.record,pool.providers[j])&&q.module===q.record.module&&H.equal(q.source,q.record.source)&&H.equal(q.object,q.record.object));}
  for(const q of a.pending){const p=targets[q.selected_index];c("whole selected pending owner "+a.index+"/"+q.module,!!p&&q.selected_index<a.index&&q.module===p.module&&H.equal(q.source,p.source)&&H.equal(q.driver,p.public_type_audit.source)&&H.equal(q.API,p.api)&&H.equal(q.primary_API,p.api)&&H.equal(q.peer,p.peer)&&q.peer_status===p.peer_status&&q.status==="REVIEWED_PENDING_NATIVE_SAME_SELECTION");}
 }
 for(const r of rt.rows){e("routing before identity "+r.name,H.textPin(r.full_before_utf8),r.before);e("routing after identity "+r.name,H.textPin(r.full_after_utf8),r.after);}
 e("native workflow whole inverse",rt.rows.find(r=>r.name==="workflow").full_after_utf8,D.workflow.raw);e("native publisher whole inverse",rt.rows.find(r=>r.name==="publisher").full_after_utf8,D.publisher.raw);
 let want=D.prior_workflow.raw.replaceAll("native45","native46").replaceAll("Native45","Native46").replaceAll("NATIVE45","NATIVE46").replace("Copy221 exact","Copy225 exact").replace("2097153","3145729").replace("2097152","3145728");want=want.replace(/pin=(\{[^\n]+\})/,(_,p)=>"pin="+JSON.stringify(D.controller.pin));c("exact bounded workflow successor",want===D.workflow.raw);
 c("exact publisher namespace successor",D.prior_publisher.raw.replaceAll("native45","native46").replaceAll("Native45","Native46").replaceAll("NATIVE45","NATIVE46")===D.publisher.raw);
 c("native bootstrap full encoded bound",rt.native_bootstrap.current_encoded_bound===3145728&&rt.native_bootstrap.minimum_complete_encoded_envelope_bound<=3145728&&rt.native_bootstrap.whole_controller_ast_parse&&rt.native_bootstrap.whole_controller_compile_without_execution);
 const gate=after.activation_guard;c("activation exact current peer",gate.includes('"CLOSED_COMPACT_FINITE196_NATIVE46_CONTROL"')&&gate.includes('peer["subject"]["controller"] == a["controller"]')&&gate.includes('peer["subject"]["manifest"] == MANIFEST_PIN')&&gate.includes('peer["subject"]["workflow"] == a["workflow"]')&&gate.includes('peer["findings"] == []'));
 c("activation flat Root release",gate.includes('release["controller"] == a["controller"]')&&gate.includes('release["manifest"] == MANIFEST_PIN')&&gate.includes('release["workflow"] == a["workflow"]')&&gate.includes('release["peer"] == a["peer"]')&&gate.includes('"ROOT_RELEASED_FIXED_FRESH_SOURCE_NATIVE_BATCH"'));
 c("publisher current peer before write",D.publisher.raw.indexOf('peer.status!=="CLOSED_COMPACT_FINITE196_NATIVE46_CONTROL"')<D.publisher.raw.indexOf('const ap=await IO.put'));
 c("publisher expected-head nonforce CAS",D.publisher.raw.includes('expected_sha:head,sha:cm.structuredContent.sha,force:false'));
 c("publisher sole activation file",D.publisher.raw.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'));
 c("native-only result admission",after.main.includes('usable_fresh_object')&&after.main.includes('EXPLICIT_UNINVOKED')&&after.main.includes('"automatic_retry_allowed": False'));
 e("unchanged source/type limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 const dp=JSON.parse(D.data_peer.raw);e("independent data gate current subject",[dp.subject.controller,dp.subject.manifest,dp.subject.workflow],[D.controller.pin,D.manifest.pin,D.data_workflow.pin]);c("independent data gate closed",dp.status==="CLOSED_NATIVE46_DATA_ONLY_BOUNDARY_REVIEW"&&dp.comparisons===683&&dp.findings.length===0);
 c("no gate invocation claimed",dp.execution.supplied_checker_invocations===0&&dp.execution.validate_inputs===0&&dp.execution.native===0);
 return {schema:"P196_NATIVE46_DISTINCT_COMPLETE_CONTROL_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),actual_invocations:0};
}

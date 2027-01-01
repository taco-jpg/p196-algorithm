function checkNative7Preparation(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 const m=d.manifest.data,p=d.providers.data,ad=d.adoption.data,ledger=d.ledger.data,rat=d.ratification.data;
 for(const [k,w] of Object.entries(d.artifacts))eq("whole current artifact "+k,H.textPin(w.raw),w.pin);
 eq("controller manifest literal",JSON.parse(d.controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),d.manifest.pin);
 eq("controller current counts",JSON.parse(d.controller.raw.match(/^EXPECTED_COUNTS=(.*)$/m)[1]),m.counts);
 eq("current consumed literal",d.controller.raw.match(/^CURRENT_CONSUMED_COUNT=(.*)$/m)[1],"1017");
 const defs=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((x,i)=>[x[1],s.slice(x.index,i+1<ms.length?ms[i+1].index:s.indexOf('\nif __name__ == "__main__":',x.index))]));};
 const old=defs(d.parentController.raw),now=defs(d.controller.raw),changed=Object.keys(old).filter(k=>old[k]!==now[k]);
 eq("exact changed helper set",changed,["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"]);
 for(const k of Object.keys(old).filter(k=>!changed.includes(k)))eq("literal inherited helper "+k,now[k],old[k]);
 const start='    verified = []\n    for index, target in enumerate(targets):',stop='    (OUT / "MANIFEST.json").write_bytes(raw)';
 eq("whole source/API/peer/driver/type intake loop",d.controller.raw.slice(d.controller.raw.indexOf(start),d.controller.raw.indexOf(stop)),d.parentController.raw.slice(d.parentController.raw.indexOf(start),d.parentController.raw.indexOf(stop)));
 let forward=d.controllerInverse.data.before_utf8;
 for(const e of d.controllerInverse.data.edits){eq("controller forward region "+e.index,forward.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);forward=forward.slice(0,e.start_utf16)+e.after+forward.slice(e.start_utf16+e.before.length);}
 eq("controller whole forward",forward,d.controller.raw);
 let reverse=d.controller.raw;
 for(const e of [...d.controllerInverse.data.edits].reverse()){eq("controller inverse region "+e.index,reverse.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);reverse=reverse.slice(0,e.start_utf16)+e.before+reverse.slice(e.start_utf16+e.after.length);}
 eq("controller whole inverse",reverse,d.parentController.raw);
 eq("workflow exact namespace/pin/count delta",d.parentWorkflow.raw.replaceAll("finite196-native6","finite196-native7").replace("finite196 native6","finite196 native7").replace(JSON.stringify(d.parentController.pin),JSON.stringify(d.controller.pin)).replace("Copy109 exact existing objects and verify frozen fresh Lean sources","Copy116 exact existing objects and verify frozen fresh Lean sources"),d.workflow.raw);
 eq("publisher exact namespace-only delta",d.parentPublisher.raw.replaceAll("Native6","Native7").replaceAll("native6","native7").replaceAll("NATIVE6","NATIVE7"),d.publisher.raw);
 ok("current first-only peer gate",d.controller.raw.includes('"CLOSED_COMPACT_FINITE196_NATIVE7_CONTROL"'));
 ok("publisher source/type/audit counts manifest driven",["counts.new_sources","counts.public_types","counts.ordered_audits"].every(s=>d.publisher.raw.includes(s)));
 eq("baseline current exact pins",[m.baseline.actual116,m.baseline.native6_adoption,m.baseline.current1017,m.baseline.native6_ratification],[d.providers.pin,d.adoption.pin,d.ledger.pin,d.ratification.pin]);
 eq("current116 schema/status",[p.schema,p.status],["P196_ACTUAL116_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE6_PARTITION_ADOPTED"]);
 eq("first109 qualification rows literal",p.providers.slice(0,109),d.prior109.data.providers);
 eq("seven actual append rows literal",p.providers.slice(109),ad.source_and_type_admissions);
 eq("current116 totals",[p.providers.length,p.providers.reduce((n,r)=>n+r.object.bytes,0)],[116,66441208]);
 eq("retained prior table authority",p.retained_actual109,d.prior109.pin);
 eq("new table authority",[p.adoption,p.current1017],[d.adoption.pin,d.ledger.pin]);
 eq("complete Native6 partition",[ad.schema,ad.status,ad.complete_batch,ad.findings,ad.rejected_sources,ad.uninvoked,ad.unresolved_sources,ad.no_source_entry],["P196_FINITE196_NATIVE6_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE6_PARTITION",true,[],[],[],[],[]]);
 eq("native6 original identity",[ad.origin.run_id,ad.origin.job_id],[53138552122,164550882147]);
 eq("adoption prior boundary",[ad.prior_adoption,ad.prior_actual109],[m.baseline.native5_adoption,m.baseline.actual109]);
 eq("adoption entry/admission order",ad.consumed.map(r=>r.source),ad.source_and_type_admissions.map(r=>r.source));
 eq("adoption counts",[ad.consumed.length,ad.source_and_type_admissions.length,ad.original_provider_count,ad.provider_count_after_admission,ad.provider_recompilations],[7,7,109,116,0]);
 eq("native6 original complete types/audits",[ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[80,45]);
 eq("current1017 original context",[ledger.schema,ledger.status,ledger.prior_context,ledger.native6_adoption],["P196_CURRENT_ORIGINAL1017_CONSUMPTION_V1","ROOT_ADOPTED_CURRENT_EXACT1017",m.baseline.current1010,d.adoption.pin]);
 eq("current1017 exact consumed rows",ledger.entered_native6,ad.consumed);
 eq("current1017 empty dispositions",[ledger.native6_uninvoked,ledger.native6_unresolved,ledger.native6_no_source_entry],[[],[],[]]);
 const ids=[...new Set([...d.priorLedger.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
 eq("current1017 exact sorted union",ledger.excluded_source_ids,ids);
 eq("manifest exact exclusion boundary",m.current_consumption,{authority:d.ledger.pin,count:1017,excluded_source_ids:ids});
 eq("current1017 count/uniqueness",[ledger.count,ids.length,new Set(ids).size],[1017,1017,1017]);
 eq("Root ratification",[rat.schema,rat.status,rat.adoption,rat.actual116,rat.current1017,rat.actual_observer,rat.findings],["P196_FINITE196_NATIVE6_ROOT_RATIFICATION_V1","ROOT_ADOPTED_COMPLETE_SEVEN_SOURCE_AND_TYPE_PASS_PARTITION",d.adoption.pin,d.providers.pin,d.ledger.pin,ad.observer_result,[]]);
 eq("full actual member readback",[rat.member_readback,ad.binary_full_readback,p.binary_full_readback], [m.baseline.native6_member_readback,m.baseline.native6_member_readback,{prior109:m.baseline.binary_full_readback,native6:m.baseline.native6_member_readback}]);
 const available=new Set(p.providers.map(r=>r.module)),selected=new Set(),allNodes=new Map(p.providers.map((r,i)=>[r.module,{module:r.module,source:r.source,object:r.object,imports:r.imports,qualification_document:d.providers.pin,qualification_path:["providers",i]}]));
 for(const r of p.providers)ok("current provider import closure "+r.module,r.imports.every(i=>available.has(i)||m.official_sdk_modules.includes(i)));
 for(const [i,x] of d.targets.entries()){
  const t=m.build_order[i],a=x.API.data,peer=x.peer.data,at=(o,p)=>p.reduce((v,k)=>v[k],o);
  for(const [k,w] of Object.entries(x).filter(([k,v])=>v?.raw!==undefined))eq("target full bytes "+i+" "+k,H.textPin(w.raw),w.pin);
  eq("target API subject "+i,[a.subject.module,a.subject.source,a.subject.driver],[t.module,t.source,t.public_type_audit.source]);
  eq("target source/driver whole bytes "+i,[at(a,t.api_source_text_path),at(a,t.api_driver_text_path)],[x.source.raw,x.driver.raw]);
  eq("closed peer target "+i,[peer.status,peer.findings,peer.subject.source,peer.subject.driver,peer.subject.API],[t.peer_status,[],t.source,t.public_type_audit.source,t.api]);
  ok("fresh selected identity "+i,!ids.includes(t.source.git_blob)&&!selected.has(t.source.git_blob)&&!available.has(t.module));
  const imports=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(v=>v[1].trim().split(/\s+/));
  eq("complete source imports "+i,t.imports,imports);
  ok("topological fresh import closure "+i,imports.every(n=>available.has(n)||m.official_sdk_modules.includes(n)));
  eq("single-subject driver import "+i,[...x.driver.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(v=>v[1].trim().split(/\s+/)),[t.module]);
  eq("full public count/audits "+i,[a.public_types.length,at(a,t.api_ordered_audits_path)],[t.public_type_audit.public_type_count,t.audits]);
  eq("exact source audits "+i,[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(v=>v[1].includes(".")?v[1]:t.namespace+"."+v[1]),t.audits);
  eq("exact driver audits "+i,[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(v=>v[1]),t.audits);
  ok("unchanged forbidden proof-token gate "+i,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/gm.test(x.source.raw)&&!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/gm.test(x.driver.raw));
  selected.add(t.source.git_blob);available.add(t.module);allNodes.set(t.module,{module:t.module,source:t.source,driver:t.public_type_audit.source,imports:t.imports,API:t.api,peer:t.peer,status:"FRESH_SOURCE_ONLY_NATIVE_PENDING"});
 }
 eq("frozen selected totals",m.counts,{copied_providers:116,copied_object_bytes:66441208,new_sources:4,source_bytes:30130,drivers:4,driver_bytes:10138,public_types:32,ordered_audits:18});
 eq("unchanged official runtime",m.runtime,d.parentManifest.data.runtime);eq("unchanged resource limits",m.limits,d.parentManifest.data.limits);eq("unchanged official SDK allowlist",m.official_sdk_modules,d.parentManifest.data.official_sdk_modules);
 const visited=new Set(),topo=[];function visit(name){if(visited.has(name)||m.official_sdk_modules.includes(name))return;const r=allNodes.get(name);if(!r)throw Error("missing graph "+name);visited.add(name);r.imports.forEach(visit);topo.push(r);}
 m.build_order.forEach(t=>visit(t.module));
 return{schema:"P196_FINITE196_NATIVE7_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"EXACT_DERIVATIVE_READY_FOR_ROOT_DISTINCT_CONTROL_PEER":"AUTHOR_FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,unchanged_function_bodies:23,total_functions:29,transitive_scope:topo,execution:{native_invocations:0,source_or_type_compilations:0,provider_replays:0,original_endpoint_requests:0,ref_mutations:0}};
}
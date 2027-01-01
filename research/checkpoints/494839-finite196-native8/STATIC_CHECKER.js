function checkNative8Preparation(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 const m=d.manifest.data,p=d.providers.data,ad=d.adoption.data,ledger=d.ledger.data,rat=d.ratification.data;
 for(const [k,w] of Object.entries(d.artifacts))eq("whole current artifact "+k,H.textPin(w.raw),w.pin);
 eq("controller manifest literal",JSON.parse(d.controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),d.manifest.pin);
 eq("controller current counts",JSON.parse(d.controller.raw.match(/^EXPECTED_COUNTS=(.*)$/m)[1]),m.counts);
 eq("current consumed literal",d.controller.raw.match(/^CURRENT_CONSUMED_COUNT=(.*)$/m)[1],"1021");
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
 eq("workflow exact namespace/pin/count delta",d.parentWorkflow.raw.replaceAll("native7","native8").replace(JSON.stringify(d.parentController.pin),JSON.stringify(d.controller.pin)).replace("Copy116","Copy118"),d.workflow.raw);
 eq("publisher exact namespace-only delta",d.parentPublisher.raw.replaceAll("Native7","Native8").replaceAll("NATIVE7","NATIVE8").replaceAll("native7","native8"),d.publisher.raw);
 ok("current first-only peer gate",d.controller.raw.includes('"CLOSED_COMPACT_FINITE196_NATIVE8_CONTROL"'));
 ok("publisher source/type/audit counts manifest driven",["counts.new_sources","counts.public_types","counts.ordered_audits"].every(s=>d.publisher.raw.includes(s)));
 eq("baseline current exact pins",[m.baseline.actual118,m.baseline.native7_adoption,m.baseline.current1021,m.baseline.native7_ratification],[d.providers.pin,d.adoption.pin,d.ledger.pin,d.ratification.pin]);
 eq("current118 schema/status",[p.schema,p.status],["P196_ACTUAL118_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE7_PARTITION_ADOPTED"]);
 eq("first116 qualification rows literal",p.providers.slice(0,116),d.prior116.data.providers);
 eq("two actual append rows literal",p.providers.slice(116),ad.source_and_type_admissions);
 eq("current118 totals",[p.providers.length,p.providers.reduce((n,r)=>n+r.object.bytes,0)],[118,66979016]);
 eq("retained prior table authority",p.retained_actual116,d.prior116.pin);
 eq("new table authority",[p.adoption,p.current1021],[d.adoption.pin,d.ledger.pin]);
 eq("complete Native7 partition",[ad.schema,ad.status,ad.complete_batch,ad.findings,ad.uninvoked,ad.unresolved_sources,ad.no_source_entry],["P196_FINITE196_NATIVE7_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE7_PARTITION",true,[],[],[],[]]);
 eq("native7 original identity",[ad.origin.run_id,ad.origin.job_id],[53143451248,164566200286]);
 eq("adoption prior boundary",[ad.prior_adoption,ad.prior_actual116],[m.baseline.native6_adoption,m.baseline.actual116]);
 eq("exact Native7 source/type distinctions",ad.source_dispositions.map(r=>r.status),["SOURCE_PASS_TYPE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]);
 eq("two actually admitted modules",ad.source_and_type_admissions.map(r=>r.module),["P196.OriginalMotifPrefixCycle","P196.OriginalMotifPositiveReturn"]);
 eq("adoption counts",[ad.consumed.length,ad.source_and_type_admissions.length,ad.rejected_sources.length,ad.original_provider_count,ad.provider_count_after_admission,ad.provider_recompilations],[4,2,2,116,118,0]);
 eq("native7 original complete types/audits",[ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[15,8]);
 eq("current1021 original context",[ledger.schema,ledger.status,ledger.prior_context,ledger.native7_adoption],["P196_CURRENT_ORIGINAL1021_CONSUMPTION_V1","ROOT_ADOPTED_CURRENT_EXACT1021",m.baseline.current1017,d.adoption.pin]);
 eq("current1021 exact consumed rows",ledger.entered_native7,ad.consumed);
 eq("current1021 empty dispositions",[ledger.native7_uninvoked,ledger.native7_unresolved,ledger.native7_no_source_entry],[[],[],[]]);
 const ids=[...new Set([...d.priorLedger.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
 eq("current1021 exact sorted union",ledger.excluded_source_ids,ids);
 eq("manifest exact exclusion boundary",m.current_consumption,{authority:d.ledger.pin,count:1021,excluded_source_ids:ids});
 eq("current1021 count/uniqueness",[ledger.count,ids.length,new Set(ids).size],[1021,1021,1021]);
 eq("Root ratification",[rat.schema,rat.status,rat.adoption,rat.actual118,rat.current1021,rat.observation,rat.observer_peer],["P196_FINITE196_NATIVE7_ROOT_RATIFICATION_V1","ROOT_ADOPTED_EXACT_NATIVE7_PARTITION",d.adoption.pin,d.providers.pin,d.ledger.pin,ad.observer_result,ad.observer_peer]);
 eq("full actual member readback",[rat.complete_current_member_readback,ad.binary_full_readback,p.binary_full_readback], [m.baseline.native7_member_readback,m.baseline.native7_member_readback,{prior116:d.prior116.data.binary_full_readback,native7:m.baseline.native7_member_readback}]);
 ok("held BaseSafety absent from accepted and fresh lists",!p.providers.some(r=>r.module==="P196.OriginalMotifBaseSafety")&&!m.build_order.some(r=>r.module==="P196.OriginalMotifBaseSafety"));
 const available=new Set(p.providers.map(r=>r.module)),selected=new Set(),allNodes=new Map(p.providers.map((r,i)=>[r.module,{module:r.module,source:r.source,object:r.object,imports:r.imports,qualification_document:d.providers.pin,qualification_path:["providers",i]}]));
 for(const r of p.providers.slice(116))ok("newly admitted provider import closure "+r.module,r.imports.every(i=>available.has(i)||m.official_sdk_modules.includes(i)));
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
 eq("frozen selected totals",m.counts,{copied_providers:118,copied_object_bytes:66979016,new_sources:4,source_bytes:27057,drivers:4,driver_bytes:6631,public_types:16,ordered_audits:15});
 eq("unchanged official runtime",m.runtime,d.parentManifest.data.runtime);eq("unchanged resource limits",m.limits,d.parentManifest.data.limits);eq("unchanged official SDK allowlist",m.official_sdk_modules,d.parentManifest.data.official_sdk_modules);
 const visited=new Set(),topo=[];function visit(name){if(visited.has(name)||m.official_sdk_modules.includes(name))return;const r=allNodes.get(name);if(!r)throw Error("missing graph "+name);visited.add(name);r.imports.forEach(visit);topo.push(r);}
 m.build_order.forEach(t=>visit(t.module));
 return{schema:"P196_FINITE196_NATIVE8_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"EXACT_DERIVATIVE_READY_FOR_ROOT_DISTINCT_CONTROL_PEER":"AUTHOR_FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,unchanged_function_bodies:23,total_functions:29,transitive_scope:topo,execution:{native_invocations:0,source_or_type_compilations:0,provider_replays:0,original_endpoint_requests:0,ref_mutations:0}};
}
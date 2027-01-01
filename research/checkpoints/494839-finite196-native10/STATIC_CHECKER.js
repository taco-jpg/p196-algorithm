function checkNative10Preparation(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 const m=d.manifest.data,p=d.providers.data,ad=d.adoption.data,ledger=d.ledger.data,rat=d.ratification.data;
 for(const [k,w] of Object.entries(d.artifacts))eq("whole current artifact "+k,H.textPin(w.raw),w.pin);
 eq("controller manifest literal",JSON.parse(d.controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),d.manifest.pin);
 eq("controller current counts",JSON.parse(d.controller.raw.match(/^EXPECTED_COUNTS=(.*)$/m)[1]),m.counts);
 eq("current consumed literal",d.controller.raw.match(/^CURRENT_CONSUMED_COUNT=(.*)$/m)[1],"1029");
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
 eq("workflow exact namespace/pin/count delta",d.parentWorkflow.raw.replaceAll("native9","native10").replace(JSON.stringify(d.parentController.pin),JSON.stringify(d.controller.pin)).replace("Copy121","Copy124"),d.workflow.raw);
 eq("publisher exact namespace-only delta",d.parentPublisher.raw.replaceAll("Native9","Native10").replaceAll("NATIVE9","NATIVE10").replaceAll("native9","native10"),d.publisher.raw);
 ok("current first-only peer gate",d.controller.raw.includes('"CLOSED_COMPACT_FINITE196_NATIVE10_CONTROL"'));
 ok("publisher source/type/audit counts manifest driven",["counts.new_sources","counts.public_types","counts.ordered_audits"].every(s=>d.publisher.raw.includes(s)));
 eq("baseline current exact pins",[m.baseline.actual124,m.baseline.native9_adoption,m.baseline.current1029,m.baseline.native9_ratification],[d.providers.pin,d.adoption.pin,d.ledger.pin,d.ratification.pin]);
 eq("current124 schema/status",[p.schema,p.status],["P196_ACTUAL124_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE9_PARTITION_ADOPTED"]);
 eq("first121 qualification rows literal",p.providers.slice(0,121),d.prior121.data.providers);
 eq("three actual append rows literal",p.providers.slice(121),ad.source_and_type_admissions);
 eq("current124 totals",[p.providers.length,p.providers.reduce((n,r)=>n+r.object.bytes,0)],[124,69517216]);
 eq("retained prior table authority",p.retained_actual121,d.prior121.pin);
 eq("new table authority",[p.adoption,p.current1029],[d.adoption.pin,d.ledger.pin]);
 eq("complete Native9 partition",[ad.schema,ad.status,ad.complete_batch,ad.findings,ad.uninvoked,ad.unresolved_sources,ad.no_source_entry],["P196_FINITE196_NATIVE9_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE9_PARTITION",true,[],[],[],[]]);
 eq("native9 original identity",[ad.origin.run_id,ad.origin.job_id],[53150372278,164587973515]);
 eq("adoption prior boundary",[ad.prior_adoption,ad.prior_actual121],[m.baseline.native8_adoption,m.baseline.actual121]);
 eq("exact Native9 source/type distinctions",ad.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_AND_TYPE_PASS_CANDIDATE"]);
 eq("three actually admitted modules",ad.source_and_type_admissions.map(r=>r.module),["P196.OriginalMotif196PeriodBound","P196.OriginalMotifWidthBudget","P196.OriginalMotifStateCount"]);
 eq("adoption counts",[ad.consumed.length,ad.source_and_type_admissions.length,ad.rejected_sources.length,ad.original_provider_count,ad.provider_count_after_admission,ad.provider_recompilations],[4,3,1,121,124,0]);
 eq("native9 original complete types/audits",[ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[14,14]);
 eq("current1029 original context",[ledger.schema,ledger.status,ledger.prior_context,ledger.native9_adoption],["P196_CURRENT_ORIGINAL1029_CONSUMPTION_V1","ROOT_ADOPTED_CURRENT_EXACT1029",m.baseline.current1025,d.adoption.pin]);
 eq("current1029 exact consumed rows",ledger.entered_native9,ad.consumed);
 eq("current1029 empty dispositions",[ledger.native9_uninvoked,ledger.native9_unresolved,ledger.native9_no_source_entry],[[],[],[]]);
 const ids=[...new Set([...d.priorLedger.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
 eq("current1029 exact sorted union",ledger.excluded_source_ids,ids);
 eq("manifest exact exclusion boundary",m.current_consumption,{authority:d.ledger.pin,count:1029,excluded_source_ids:ids});
 eq("current1029 count/uniqueness",[ledger.count,ids.length,new Set(ids).size],[1029,1029,1029]);
 eq("Root ratification current schema/status",[rat.schema,rat.status],["P196_FINITE196_NATIVE9_ROOT_RATIFICATION_V1","ROOT_ADOPTED_EXACT_CURRENT_NATIVE_PARTITION"]);
 eq("Root ratification authority",rat.authority,{adoption:d.adoption.pin,current1029:d.ledger.pin,actual124:d.providers.pin});
 eq("Root ratification retained prior authority",rat.prior_authority,{adoption:m.baseline.native8_adoption,current1025:m.baseline.current1025,actual121:m.baseline.actual121,ratification:m.baseline.native8_ratification});
 for(const [k,v] of Object.entries({actual_observation:ad.observer_result,actual_input:ad.observer_input,observer:ad.observer,plan:ad.observer_plan,observer_peer:ad.observer_peer,custody:ad.custody,member_readback:ad.binary_full_readback}))eq("Root ratification "+k,rat.verification[k],v);
 eq("Root actual one-shot qualification",[rat.verification.comparisons,rat.verification.findings,rat.verification.actual_observer_invocations,rat.verification.actual_data_adopter_invocations,rat.verification.original_log_acquisitions],[743,0,1,1,1]);
 eq("full actual member readback",[rat.verification.member_readback,ad.binary_full_readback,p.binary_full_readback], [m.baseline.native9_member_readback,m.baseline.native9_member_readback,{prior121:d.prior121.data.binary_full_readback,native9:m.baseline.native9_member_readback}]);
 const mi=d.manifestInverse.data;
 eq("whole manifest original bytes",mi.before.whole_utf8,d.parentManifest.raw);
 eq("whole manifest current bytes",mi.after.whole_utf8,d.manifest.raw);
 let mf=JSON.parse(mi.before.whole_utf8),mr=JSON.parse(mi.after.whole_utf8);
 for(const f of mi.fields){eq("manifest before field "+f.key,mf[f.key],f.before);mf[f.key]=f.after;eq("manifest after field "+f.key,mr[f.key],f.after);if(f.before===undefined)delete mr[f.key];else mr[f.key]=f.before;}
 eq("whole manifest forward",mf,m);eq("whole manifest inverse",mr,d.parentManifest.data);
 for(const [label,doc,parent,current] of [["workflow",d.workflowInverse.data,d.parentWorkflow,d.workflow],["publisher",d.publisherInverse.data,d.parentPublisher,d.publisher]]){
  let f=doc.before_utf8,r=doc.after_utf8;
  for(const e of doc.edits){eq(label+" forward "+e.start,f.slice(e.start,e.start+e.before.length),e.before);f=f.slice(0,e.start)+e.after+f.slice(e.start+e.before.length);}
  for(const e of [...doc.edits].reverse()){eq(label+" reverse "+e.start,r.slice(e.start,e.start+e.after.length),e.after);r=r.slice(0,e.start)+e.before+r.slice(e.start+e.after.length);}
  eq(label+" whole forward",f,current.raw);eq(label+" whole inverse",r,parent.raw);
 }
 ok("held BaseSafety absent from accepted and fresh lists",!p.providers.some(r=>r.module==="P196.OriginalMotifBaseSafety")&&!m.build_order.some(r=>r.module==="P196.OriginalMotifBaseSafety"));
 const available=new Set(p.providers.map(r=>r.module)),selected=new Set(),allNodes=new Map(p.providers.map((r,i)=>[r.module,{module:r.module,source:r.source,object:r.object,imports:r.imports,qualification_document:d.providers.pin,qualification_path:["providers",i]}]));
 for(const r of p.providers.slice(121))ok("newly admitted provider import closure "+r.module,r.imports.every(i=>available.has(i)||m.official_sdk_modules.includes(i)));
 for(const [i,x] of d.targets.entries()){
  const t=m.build_order[i],a=x.API.data,peer=x.peer.data,at=(o,p)=>p.reduce((v,k)=>v[k],o);
  for(const [k,w] of Object.entries(x).filter(([k,v])=>v?.raw!==undefined))eq("target full bytes "+i+" "+k,H.textPin(w.raw),w.pin);
  eq("target API subject "+i,[a.subject.module,a.subject.source,a.subject.driver],[t.module,t.source,t.public_type_audit.source]);
  eq("target source/driver whole bytes "+i,[at(a,t.api_source_text_path),at(a,t.api_driver_text_path)],[x.source.raw,x.driver.raw]);
  eq("closed peer target "+i,[peer.status,at(peer,t.peer_findings_check.path),peer.subject.source,peer.subject.driver,peer.subject.API],[t.peer_status,t.peer_findings_check.expected,t.source,t.public_type_audit.source,t.api]);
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
 eq("frozen selected totals",m.counts,{copied_providers:124,copied_object_bytes:69517216,new_sources:4,source_bytes:30823,drivers:4,driver_bytes:10822,public_types:26,ordered_audits:22});

 eq("exact current graph authority",m.current_parent_qualification,d.scope.pin);
 eq("current graph baseline",[d.scope.data.authority.actual124,d.scope.data.authority.current1029],[d.providers.pin,d.ledger.pin]);
 eq("CarryBudget preserved whole API snapshot",d.targets[1].API.pin,d.carryBinding.data.historical_literal_API);
 eq("CarryBudget current PortBalance parent",[d.carryBinding.data.current_parent.source,d.carryBinding.data.current_parent.driver,d.carryBinding.data.current_parent.API,d.carryBinding.data.current_parent.distinct_peer],[d.targets[0].source.pin,d.targets[0].driver.pin,d.targets[0].API.pin,d.targets[0].peer.pin]);
 eq("current graph qualification reference",d.scope.data.current_parent_bindings.CarryBudget,d.carryBinding.pin);

 eq("unchanged official runtime",m.runtime,d.parentManifest.data.runtime);eq("unchanged resource limits",m.limits,d.parentManifest.data.limits);eq("unchanged official SDK allowlist",m.official_sdk_modules,d.parentManifest.data.official_sdk_modules);
 const visited=new Set(),topo=[];function visit(name){if(visited.has(name)||m.official_sdk_modules.includes(name))return;const r=allNodes.get(name);if(!r)throw Error("missing graph "+name);visited.add(name);r.imports.forEach(visit);topo.push(r);}
 m.build_order.forEach(t=>visit(t.module));
 return{schema:"P196_FINITE196_NATIVE10_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"EXACT_DERIVATIVE_READY_FOR_ROOT_DISTINCT_CONTROL_PEER":"AUTHOR_FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,unchanged_function_bodies:23,total_functions:29,transitive_scope:topo,execution:{native_invocations:0,source_or_type_compilations:0,provider_replays:0,original_endpoint_requests:0,ref_mutations:0}};
}
function checkNative11Preparation(d,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,v)=>checks.push({name,pass:!!v});
 const m=d.manifest.data,p=d.providers.data,ad=d.adoption.data,ledger=d.ledger.data,rat=d.ratification.data;
 for(const [k,w] of Object.entries(d.artifacts))eq("whole current artifact "+k,H.textPin(w.raw),w.pin);
 eq("controller manifest literal",JSON.parse(d.controller.raw.match(/^MANIFEST_PIN=(.*)$/m)[1]),d.manifest.pin);
 eq("controller current counts",JSON.parse(d.controller.raw.match(/^EXPECTED_COUNTS=(.*)$/m)[1]),m.counts);
 eq("current consumed literal",d.controller.raw.match(/^CURRENT_CONSUMED_COUNT=(.*)$/m)[1],"1033");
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
 eq("workflow exact namespace/pin/count delta",d.parentWorkflow.raw.replaceAll("native10","native11").replace(JSON.stringify(d.parentController.pin),JSON.stringify(d.controller.pin)).replace("Copy124","Copy127"),d.workflow.raw);
 eq("publisher exact namespace-only delta",d.parentPublisher.raw.replaceAll("Native10","Native11").replaceAll("NATIVE10","NATIVE11").replaceAll("native10","native11"),d.publisher.raw);
 ok("current first-only peer gate",d.controller.raw.includes('"CLOSED_COMPACT_FINITE196_NATIVE11_CONTROL"'));
 ok("publisher source/type/audit counts manifest driven",["counts.new_sources","counts.public_types","counts.ordered_audits"].every(s=>d.publisher.raw.includes(s)));
 eq("baseline current exact pins",[m.baseline.actual127,m.baseline.native10_adoption,m.baseline.current1033,m.baseline.native10_ratification],[d.providers.pin,d.adoption.pin,d.ledger.pin,d.ratification.pin]);
 eq("current127 schema/status",[p.schema,p.status],["P196_ACTUAL127_QUALIFIED_PROVIDER_TABLE_V1","ACTUAL_COMPLETE_FINITE196_NATIVE10_PARTITION_ADOPTED"]);
 eq("first124 qualification rows literal",p.providers.slice(0,124),d.prior124.data.providers);
 eq("three actual append rows literal",p.providers.slice(124),ad.source_and_type_admissions);
 eq("current127 totals",[p.providers.length,p.providers.reduce((n,r)=>n+r.object.bytes,0)],[127,70841304]);
 eq("retained prior table authority",p.retained_actual124,d.prior124.pin);
 eq("new table authority",[p.adoption,p.current1033],[d.adoption.pin,d.ledger.pin]);
 eq("complete Native10 partition",[ad.schema,ad.status,ad.complete_batch,ad.findings,ad.uninvoked,ad.unresolved_sources,ad.no_source_entry],["P196_FINITE196_NATIVE10_ROOT_ADOPTION_V1","VERIFIED_COMPLETE_NATIVE10_PARTITION",true,[],[],[],[]]);
 eq("native10 original identity",[ad.origin.run_id,ad.origin.job_id],[53154469552,164600849323]);
 eq("adoption prior boundary",[ad.prior_adoption,ad.prior_actual124],[m.baseline.native9_adoption,m.baseline.actual124]);
 eq("exact Native10 source/type distinctions",ad.source_dispositions.map(r=>r.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]);
 eq("three actually admitted modules",ad.source_and_type_admissions.map(r=>r.module),["P196.OriginalMotifPortBalance","P196.OriginalMotifCarryBudget","P196.OriginalMotifPotentialLoss"]);
 eq("adoption counts",[ad.consumed.length,ad.source_and_type_admissions.length,ad.rejected_sources.length,ad.original_provider_count,ad.provider_count_after_admission,ad.provider_recompilations],[4,3,1,124,127,0]);
 eq("native10 original complete types/audits",[ad.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0),ad.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)],[22,18]);
 eq("current1033 original context",[ledger.schema,ledger.status,ledger.prior_context,ledger.native10_adoption],["P196_CURRENT_ORIGINAL1033_CONSUMPTION_V1","ROOT_ADOPTED_CURRENT_EXACT1033",m.baseline.current1029,d.adoption.pin]);
 eq("current1033 exact consumed rows",ledger.entered_native10,ad.consumed);
 eq("current1033 empty dispositions",[ledger.native10_uninvoked,ledger.native10_unresolved,ledger.native10_no_source_entry],[[],[],[]]);
 const ids=[...new Set([...d.priorLedger.data.excluded_source_ids,...ad.consumed.map(r=>r.source.git_blob)])].sort();
 eq("current1033 exact sorted union",ledger.excluded_source_ids,ids);
 eq("manifest exact exclusion boundary",m.current_consumption,{authority:d.ledger.pin,count:1033,excluded_source_ids:ids});
 eq("current1033 count/uniqueness",[ledger.count,ids.length,new Set(ids).size],[1033,1033,1033]);
 eq("Root ratification current schema/status",[rat.schema,rat.status],["P196_FINITE196_NATIVE10_ROOT_RATIFICATION_V1","ROOT_ADOPTED_EXACT_CURRENT_NATIVE_PARTITION"]);
 eq("Root ratification authority",rat.authority,{adoption:d.adoption.pin,current1033:d.ledger.pin,actual127:d.providers.pin});
 eq("Root ratification retained prior authority",rat.prior_authority,{adoption:m.baseline.native9_adoption,current1029:m.baseline.current1029,actual124:m.baseline.actual124,ratification:m.baseline.native9_ratification});
 for(const [k,v] of Object.entries({actual_observation:ad.observer_result,actual_input:ad.observer_input,observer:ad.observer,plan:ad.observer_plan,observer_peer:ad.observer_peer,custody:ad.custody,member_readback:ad.binary_full_readback}))eq("Root ratification "+k,rat.verification[k],v);
 eq("Root actual one-shot qualification",[rat.verification.comparisons,rat.verification.findings,rat.verification.actual_observer_invocations,rat.verification.actual_data_adopter_invocations,rat.verification.original_log_acquisitions],[743,0,1,1,1]);
 eq("full actual member readback",[rat.verification.member_readback,ad.binary_full_readback,p.binary_full_readback], [m.baseline.native10_member_readback,m.baseline.native10_member_readback,{prior124:d.prior124.data.binary_full_readback,native10:m.baseline.native10_member_readback}]);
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
 for(const r of p.providers.slice(124))ok("newly admitted provider import closure "+r.module,r.imports.every(i=>available.has(i)||m.official_sdk_modules.includes(i)));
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
 eq("frozen selected totals",m.counts,{copied_providers:127,copied_object_bytes:70841304,new_sources:3,source_bytes:28022,drivers:3,driver_bytes:7159,public_types:13,ordered_audits:13});

 eq("exact current graph authority",m.current_parent_qualification,d.scope.pin);
 eq("current graph baseline",[d.scope.data.authority.actual127,d.scope.data.authority.current1033],[d.providers.pin,d.ledger.pin]);
 eq("current graph closed roots",d.scope.data.root_modules,m.build_order.map(t=>t.module));
 const pool=new Map(p.providers.map((r,i)=>[r.module,{row:r,index:i}]));
 for(const [index,x] of d.sourceClosures.entries()){
  eq("whole immutable historical API closure "+index,H.textPin(x.raw),x.pin);
  for(const node of x.data.nodes){
   const selectedRow=m.build_order.find(r=>r.module===node.module),oldRow=pool.get(node.module);
   ok("closure node has exact selected or qualified owner "+index+" "+node.module,!!selectedRow||!!oldRow);
   const owner=selectedRow||oldRow?.row;if(!owner)continue;
   eq("closure current source "+index+" "+node.module,node.source,owner.source);
   eq("closure current import graph "+index+" "+node.module,node.imports,owner.imports);
   if(node.full_source_utf8!==undefined)eq("closure full literal source "+index+" "+node.module,H.textPin(node.full_source_utf8),node.source);
   if(oldRow)eq("qualified object in current graph "+index+" "+node.module,d.scope.data.topological_nodes.find(n=>n.module===node.module)?.object,oldRow.row.object);
  }
 }
 eq("Root Native10 adopted counts",rat.counts,{prior_providers:124,admitted:3,providers:127,entered:4,rejected:1,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1033,new_public_types:22,new_ordered_audits:18,new_object_bytes:1324088,qualified_object_bytes:70841304});
 eq("Root published current adoption checkpoint",m.baseline.native10_adoption_checkpoint,"93f9c2beb73bf7c381b1610897b6bbe0180f9862");
 const block=d.authorityAddition.data.new_authority_tail.whole_utf8;
 ok("exact appended Native10 authority block",d.controller.raw.includes(block));
 const keys=[...block.matchAll(/m\["baseline"\]\["([^"]+)"\]/g)].map(v=>v[1]);
 ok("every new authority baseline key is bound",keys.every(k=>m.baseline[k]!==undefined));
 ok("no preparatory prefix typo remains",!block.includes("current1129")&&!block.includes("current1125"));

 eq("unchanged official runtime",m.runtime,d.parentManifest.data.runtime);eq("unchanged resource limits",m.limits,d.parentManifest.data.limits);eq("unchanged official SDK allowlist",m.official_sdk_modules,d.parentManifest.data.official_sdk_modules);
 const visited=new Set(),topo=[];function visit(name){if(visited.has(name)||m.official_sdk_modules.includes(name))return;const r=allNodes.get(name);if(!r)throw Error("missing graph "+name);visited.add(name);r.imports.forEach(visit);topo.push(r);}
 m.build_order.forEach(t=>visit(t.module));
 return{schema:"P196_FINITE196_NATIVE11_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"EXACT_DERIVATIVE_READY_FOR_ROOT_DISTINCT_CONTROL_PEER":"AUTHOR_FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,unchanged_function_bodies:23,total_functions:29,transitive_scope:topo,execution:{native_invocations:0,source_or_type_compilations:0,provider_replays:0,original_endpoint_requests:0,ref_mutations:0}};
}
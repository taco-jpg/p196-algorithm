function reviewNative49AuthorityBinding(I,H){
 const checks=[],findings=[],c=(v,t,n)=>{checks.push({topic:t,check:n,pass:!!v});if(!v)findings.push({topic:t,check:n});};
 const component=JSON.parse(I.component.raw),map=JSON.parse(I.input_map.raw),saved=JSON.parse(I.author_checks.raw),base=JSON.parse(I.baseline.raw),tuple=JSON.parse(I.tuples.raw);
 const docs=Object.fromEntries(Object.entries(I.documents).map(([r,w])=>[r,JSON.parse(w.raw)]));
 for(const [k,w] of Object.entries({component:I.component,builder:I.builder,block:I.block,input_map:I.input_map,author_checks:I.author_checks,baseline:I.baseline,tuples:I.tuples}))c(H.equal(H.textPin(w.raw),w.pin),"whole-identity","complete "+k);
 for(const[k,w]of Object.entries({builder:I.builder,block:I.block,input_map:I.input_map,checks:I.author_checks,baseline:I.baseline}))c(H.equal(component[k],w.pin),"component-joins","exact component "+k);
 c(H.equal(base,map.baseline),"component-joins","whole baseline dictionary");
 c(Object.keys(map.documents).length===38&&Object.keys(I.documents).length===38,"whole-identity","exact bounded 38 documents");
 for(const[r,w]of Object.entries(I.documents)){
  c(H.equal(w.pin,map.documents[r])&&H.equal(H.textPin(w.raw),w.pin),"whole-identity","complete authority document "+r);
  c(H.equal(base[map.document_baseline_roles[r]],w.pin),"component-joins","baseline role "+r);
 }
 c(I.replay.comparisons===881&&I.replay.findings.length===0,"pure-static-reproduction","all 881 comparisons clear");
 c(H.equal(I.replay.checks,saved.checks),"pure-static-reproduction","exact ordered author check records");
 c(H.equal(H.textPin(I.replay.block),I.block.pin)&&I.replay.block===I.block.raw,"pure-static-reproduction","complete emitted authority block byte-identical");
 c(H.equal(saved.block_identity,I.block.pin)&&H.equal(saved.builder,I.builder.pin),"pure-static-reproduction","saved result exact builder and block");
 for(const[k,r]of Object.entries({providers:"providers236",current:"current1194",adoption:"adoption48",ratification:"ratification48"})){
  c(H.equal(component.authority[k],map.documents[r]),"current-authority","component exact "+k);
  c(H.equal(tuple.authority[k],map.documents[r]),"current-authority","fixed18 exact "+k);
 }
 const p=docs.providers236,a=docs.adoption48,prior=docs.prior_providers233,pa=docs.prior_adoption47,r=docs.ratification48,cur=docs.current1194;
 c(p.providers.length===236&&cur.excluded_source_ids.length===1194,"current-authority","current236 and current1194");
 c(p.providers.reduce((n,x)=>n+x.object.bytes,0)===135957416,"current-authority","whole object-byte total");
 c(H.equal(p.providers.slice(0,233),prior.providers),"retained-prefix","all233 provider rows literal");
 const hk=docs.recovery_input_map.history_keys;
 c(hk.length===240&&new Set(hk).size===240&&hk.every(k=>H.equal(a[k],pa[k])),"retained-prefix","all240 whole historical fields literal");
 c(H.equal(a.source_and_type_admissions.map(x=>x.index),[0,3,4]),"admission-and-partition","only original0/3/4 admissions");
 c(H.equal(p.providers.slice(233),a.source_and_type_admissions),"admission-and-partition","only three exact rows appended");
 c(H.equal(a.consumed.map(x=>x.index),[0,1,3,4,6])&&H.equal(a.rejected_sources.map(x=>x.index),[1,6])&&H.equal(a.uninvoked.map(x=>x.index),[2,5,7,8]),"admission-and-partition","exact five consumed two rejected four uninvoked");
 const result=docs.recovery_result;
 c(["providers","current","adoption"].every(k=>result.documents[k].raw===I.documents[{providers:"providers236",current:"current1194",adoption:"adoption48"}[k]].raw),"recovery-provenance","recovery returned literal complete authority documents");
 c(a.original_adopter_entry_outcome==="UNKNOWN"&&a.original_adopter_result===null&&a.original_adopter_replay_authorized===false,"recovery-provenance","adoption retains unknown original outcome");
 c(r.original_adopter_outcome==="UNKNOWN"&&r.original_adopter_result===null&&r.original_adopter_replay_authorized===false,"recovery-provenance","ratification retains unknown original outcome");
 c(H.equal(component.original_spent_unknown.entry,map.documents.unknown_entry)&&H.equal(component.original_spent_unknown.record,map.documents.unknown_record),"recovery-provenance","component exact unknown entry and record");
 c(component.original_spent_unknown.status==="UNKNOWN"&&component.original_spent_unknown.result===null&&component.original_spent_unknown.replay_authorized===false,"recovery-provenance","component does not promote unknown original entry");
 c(H.equal(component.separate_actual_recovery.entry,map.documents.recovery_entry)&&H.equal(component.separate_actual_recovery.result,map.documents.recovery_result)&&H.equal(component.separate_actual_recovery.receipt,map.documents.recovery_receipt),"recovery-provenance","distinct recovery pins");
 c(map.documents.unknown_entry.git_blob!==map.documents.recovery_entry.git_blob,"recovery-provenance","different original and recovery entries");
 c(component.caller.preloaded==="prior_manifest48"&&component.caller.final_statement==='providers = providers49["providers"]',"caller-and-scope","exact caller preload and final provider binding");
 c(H.equal(component.caller.manifest,map.documents.frozen_manifest48),"caller-and-scope","literal original48 manifest");
 c(component.caller.new_index_or_slicing_calls===0&&component.source_or_controller_execution===0,"caller-and-scope","no new selector classes or controller execution");
 c(I.block.raw.trimEnd().endsWith('providers = providers49["providers"]'),"caller-and-scope","emitted final provider binding");
 c(I.block.raw.includes('require(prior_manifest48 == n49_frozen_manifest48, "Caller preloads exact original Native48 manifest")'),"caller-and-scope","emitted preload equality enforced");
 c(I.block.raw.includes('require(m["runtime"] == n49_frozen_manifest48["runtime"], "Official native311 runtime retained")'),"caller-and-scope","runtime identity preserved");
 c(I.block.raw.includes('require(all(m["baseline"].get(k) == v for k,v in authority_pins49.items()), "Exact actual236 authority baseline pins")'),"caller-and-scope","every baseline pin enforced");
 c(component.status==="COMPLETE_SELECTION_INDEPENDENT_STATIC_COMPONENT_PENDING_DISTINCT_REVIEW","caller-and-scope","component remains selection-independent");
 return {schema:"P196_NATIVE49_AUTHORITY_DISTINCT_BINDING_CHECKS_V1",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],checks,findings,actual_controller_calls:0,original_helper_calls:0};
}

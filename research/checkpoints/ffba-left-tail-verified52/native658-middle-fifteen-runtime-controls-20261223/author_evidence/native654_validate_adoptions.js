function validateNative654Adoptions(plan,texts,rootState,providerFiles,H){
 const checks=[],ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);},sameId=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const prefix=JSON.parse(texts["adopted_peers/PrefixFilters_Root97_report.json"]),ten=JSON.parse(texts["adopted_peers/TenTen_Tail137_report.json"]),copy=JSON.parse(texts["adopted_peers/Copy367_Root3091_report.json"]);
 ck("Current PrefixFilters source matches full Root97",sameId(H.id(texts[plan.targets[0].source_file]),prefix.new_source));
 ck("Current TenTen source matches full Tail137",sameId(H.id(texts[plan.targets[1].source_file]),ten.subject));
 ck("Current700 core equals Root167",sameId(H.id(texts["core700.json"]),rootState.core));
 ck("Current367 closure equals Root167",sameId(H.id(texts["accepted367_closure.json"]),rootState.closure367));
 const c=JSON.parse(providerFiles["consumer_contract.json"]),pv=plan.providers[0];
 ck("Copy367 actual full source equals consumer",sameId(H.id(providerFiles[c.script]),c.script_identity));
 ck("Copy367 actual specification equals consumer",sameId(H.id(providerFiles[c.specification]),c.specification_identity));
 ck("Copy367 plan source equals actual provider",sameId(pv.source_identity,H.id(providerFiles[c.script])));
 ck("Copy367 plan consumer identity exact",sameId(pv.consumer_contract,H.id(providerFiles["consumer_contract.json"])));
 ck("Copy367 complete Root3091 source",sameId(copy.source,H.id(providerFiles[c.script])));
 ck("Copy367 complete Root3091 specification",sameId(copy.specification,H.id(providerFiles[c.specification])));
 ck("Copy367 complete Root3091 consumer",sameId(copy.consumer,H.id(providerFiles["consumer_contract.json"])));
 ck("Copy367 complete Root3091 input manifest",sameId(copy.input_manifest,H.id(providerFiles["INPUT_MANIFEST.json"])));
 for(const t of plan.targets.slice(0,2)){const p=t.source_review.complete_peer;ck("Full repair peer map identity "+t.module,sameId(H.id(texts[p.path]),p)&&p.actual_git_blob===p.git_blob&&p.full_readback_exact===true);}
 ck("Copy367 full peer map identity",sameId(H.id(texts[pv.peer.complete_map.path]),pv.peer.complete_map));
 ck("No source native credit in repair reviews",prefix.actions.compiler_calls===0&&ten.limitations.some(x=>x.includes("actual compiler")));
 return{schema:"p196-native654-final-source-provider-authority-adoption/v1",status:"PASS_NO_PROOF_REPLAY",checks_count:checks.length,checks};
}
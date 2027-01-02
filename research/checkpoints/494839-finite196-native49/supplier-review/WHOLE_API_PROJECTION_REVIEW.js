function reviewNative49ContractProjection(I,H){
 const checks=[],findings=[],c=(v,n)=>{checks.push({check:n,pass:!!v});if(!v)findings.push({check:n});},A=JSON.parse(I.API.raw),p=JSON.parse(I.projection.raw),r=p.projection,t=I.target,path=I.contract_path;
 c(H.equal(H.textPin(I.API.raw),t.API),"whole frozen API");
 c(H.equal(H.textPin(I.projection.raw),I.projection.pin),"whole compact projection");
 c(H.equal(r.API,t.API)&&r.index===t.index&&r.module===t.module,"exact projection subject");
 c(H.equal(r.contract_path,path.path)&&H.equal(path.API,t.API),"exact contract array path");
 const cs=path.path.reduce((v,k)=>v[k],A);
 c(Array.isArray(cs)&&H.equal(r.contracts,cs),"complete contract array literal to whole frozen API");
 c(I.parent_contracts.length===cs.length,"every used contract retained");
 for(let j=0;j<cs.length;j++){const row=I.parent_contracts[j];c(row.contract_index===j&&H.equal(row.historical_contract,cs[j])&&H.equal(row.retained_consumer_API,t.API),"historical full contract row "+j);}
 c(H.equal(r.complete_public_types,A.public_types)&&H.equal(t.complete_public_types,A.public_types),"complete public types literal");
 c(r.public_type_count===t.public_type_count&&A.public_types.length===t.public_type_count,"whole public type count");
 c(["source","driver","closure","peer"].every(k=>H.equal(r[k],t[k])),"exact frozen source driver closure peer");
 c(p.findings.length===0&&p.checks.length===p.comparisons&&p.checks.every(x=>x.ok===true),"retained projection preparation clear");
 c(H.equal(r.imports,t.imports)&&H.equal(r.ordered_audits,t.ordered_audits)&&r.peer_status===t.peer_status,"exact source imports audits peer status");
 return {schema:"P196_NATIVE49_HISTORICAL_API_CONTRACT_PROJECTION_REVIEW_V1",index:t.index,module:t.module,API:t.API,projection:I.projection.pin,contract_path:path.path,comparisons:checks.length,checks,findings,subject_calls:0};
}
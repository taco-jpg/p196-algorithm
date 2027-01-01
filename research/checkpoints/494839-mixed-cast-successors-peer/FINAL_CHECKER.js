function checkMixedFinalBinding(input,read,identity){
 const checks=[],pin=p=>p?({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}):null,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),doc=p=>JSON.parse(read(p.git_blob)),get=(o,path)=>path.reduce((v,k)=>v?.[k],o),ck=(id,ok)=>checks.push({id,ok:!!ok}),verify=(p,id)=>ck(id,same(identity(read(p.git_blob)),pin(p)));
 const apis=input.APIs.map(doc),q=doc(input.qualification),ad=doc(input.adoption),context=doc(input.context);
 verify(input.qualification,"qualification.identity");
 for(const [i,p]of input.parents.entries()){
 const a=doc(p.API),v=doc(p.peer.document),prefix="parent."+i+".";
 ck(prefix+"API_source",same(pin(a.subject.source),pin(p.source)));ck(prefix+"API_driver",same(pin(a.subject.driver),pin(p.driver)));
 ck(prefix+"peer_source",same(pin(get(v,p.peer.source_path)),pin(p.source)));ck(prefix+"peer_driver",same(pin(get(v,p.peer.driver_path)),pin(p.driver)));
 ck(prefix+"peer_API",same(pin(get(v,p.peer.API_path??p.peer.source_path.slice(0,-1).concat("API"))),pin(p.API)));
 for(const [j,m]of apis.entries()){const row=m.complete_source_closure.modules.find(x=>x.module===p.module);if(row)ck(prefix+"current_closure."+j,same(pin(row.source),pin(p.source))&&row.object==null);}
 }
 for(const [i,s]of q.subjects.entries()){
 const a=apis[i],p=s.current_contact,pa=doc(p.API),pr=doc(p.peer.document),prefix="qualification.subject."+i+".";
 ck(prefix+"source",same(pin(s.source),pin(a.subject.source)));ck(prefix+"driver",same(pin(s.driver),pin(a.subject.driver)));ck(prefix+"API",same(pin(s.API),pin(input.APIs[i])));
 ck(prefix+"source_bytes_unchanged",s.source_unchanged&&s.driver_unchanged&&s.API_bytes_preserved);
 ck(prefix+"peer",same(pin(get(pr,p.peer.source_path)),pin(p.source))&&same(pin(get(pr,p.peer.driver_path)),pin(p.driver))&&same(pin(get(pr,p.peer.API_path)),pin(p.API)));
 ck(prefix+"parent_API",same(pin(pa.subject.source),pin(p.source))&&same(pin(pa.subject.driver),pin(p.driver)));
 ck(prefix+"historical_fields_explicit",s.historical_field_qualification.includes("historical provenance only"));
 for(const [j,b]of s.private_adapter_bindings.entries()){
 const d=get(pa,b.current_donor_declaration_locator),local=a.own_declarations.find(x=>x.name===b.name),id=prefix+"private."+j+".";
 ck(id+"exact_current_API",same(pin(b.current_donor_API),pin(p.API))&&same(pin(b.current_donor_source),pin(p.source)));
 ck(id+"literal",!!d&&!!local&&d.full_declaration===local.full_declaration);
 ck(id+"exact_extent",!!d&&same([d.source_start_utf16,d.source_end_utf16],b.current_donor_extent_utf16)&&read(p.source.git_blob).slice(...b.current_donor_extent_utf16)===d.full_declaration);
 ck(id+"identity",!!d&&same(identity(d.full_declaration),pin(b.literal_declaration_identity)));
 }
 for(const [j,b]of s.full_contract_bindings.entries()){
 const d=get(pa,b.current_owner_declaration_locator),c=a.direct_defining_contracts.contracts[b.contract_index],id=prefix+"contract."+j+".";
 ck(id+"exact_current_API",same(pin(b.current_owner_API),pin(p.API))&&same(pin(b.current_owner_source),pin(p.source)));
 ck(id+"complete_contract",!!d&&!!c&&d.full_header===c.full_header&&d.full_declaration===c.full_declaration&&d.qualified_name===b.qualified_name);
 ck(id+"exact_extent",!!d&&same([d.source_start_utf16,d.source_end_utf16],b.current_owner_extent_utf16));
 }
 }
 const hist=doc(input.original_prior_delta),oldOriginal=doc(apis[0].historical_API);
 ck("original.prior_source_peer",hist.subjects[2].source.git_blob===oldOriginal.subject.source.git_blob&&hist.subjects[2].driver.git_blob===apis[0].subject.driver.git_blob);
 ck("original.old_uninvoked",ad.uninvoked[1].module===apis[0].subject.module&&ad.uninvoked[1].source.git_blob===oldOriginal.subject.source.git_blob);
 for(const [i,a]of apis.entries())ck("fresh_unconsumed."+i,!context.excluded_source_ids.includes(a.subject.source.git_blob));
 const core=doc(input.actual_body_review);ck("actual.body_core",core.comparisons===69&&core.findings.length===0);
 for(const [i,f]of doc(input.qualification_map).files.entries())verify(f,"qualification.delivery."+i);
 return {schema:"P196_MIXED_DISTINCT_FINAL_BINDING_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source:0,driver:0,provider:0,original_endpoint:0,ref:0}};
}

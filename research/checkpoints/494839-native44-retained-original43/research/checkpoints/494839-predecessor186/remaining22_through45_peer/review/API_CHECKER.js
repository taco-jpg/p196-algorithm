function compareRemaining22API(I,H) {
 const sourceDocs=new Map([...I.guard_sources,...Object.values(I.refs),...I.sources].map(x=>[x.pin.git_blob,x]));
 const checks=[];const ck=(name,pass,details)=>{checks.push({name,pass,...(details===undefined?{}:{details})});if(!pass)throw Error(name);};
 for(const d of [...I.comparison.own,...I.comparison.called]){
  const source=sourceDocs.get(d.source.git_blob);ck("API_source_present:"+d.qualified_name,!!source,d.source);
  const p=source.text.indexOf(d.full);ck("API_full_exact_unique:"+d.qualified_name,p>=0&&source.text.indexOf(d.full,p+1)<0);
  ck("API_signature_body_exact:"+d.qualified_name,d.type+d.separator+d.body===d.full);
  ck("API_decl_pin:"+d.qualified_name,JSON.stringify(H.pin(d.full))===JSON.stringify(d.full_pin));
  ck("API_type_pin:"+d.qualified_name,JSON.stringify(H.pin(d.type))===JSON.stringify(d.type_pin));
  ck("API_body_pin:"+d.qualified_name,JSON.stringify(H.pin(d.body))===JSON.stringify(d.body_pin));
  ck("API_byte_start:"+d.qualified_name,H.utf8(source.text.slice(0,p)).length===d.start_byte);
  ck("API_byte_end:"+d.qualified_name,H.utf8(source.text.slice(0,p+d.full.length)).length===d.end_byte);
 }
 return {schema:"p196-remaining22-through45-complete-api-byte-comparison-v1",status:"PASS",checks,counts:{checks:checks.length,own:I.comparison.own.length,called:I.comparison.called.length},source_identities:[...sourceDocs.values()].map(x=>({pin:x.pin,module:x.row?.module||x.module||x.namespace})),subject_invocations:0};
}

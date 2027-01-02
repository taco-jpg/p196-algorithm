function checkStrip42ConsumerResolution(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),eq=H.equal,J=o=>JSON.stringify(o,null,2)+"\n";
 const A=JSON.parse(I.API.raw),P=JSON.parse(I.peer.raw),S=JSON.parse(I.strip.API.raw),SP=JSON.parse(I.strip.peer.raw),providers=JSON.parse(I.providers.raw).providers;
 ck("complete unchanged primary API",eq(H.textPin(I.API.raw),I.API.pin));
 ck("complete unchanged own source",eq(H.textPin(A.subject.full_source_utf8),A.subject.source));
 ck("complete unchanged own driver",eq(H.textPin(A.subject.full_driver_utf8),A.subject.driver));
 ck("retained full peer subject",eq(P.subject.source,A.subject.source)&&eq(P.subject.driver,A.subject.driver)&&eq(P.subject.API,I.API.pin));
 ck("new Strip complete API",eq(H.textPin(I.strip.API.raw),I.strip.API.pin));
 ck("new Strip standard closed peer",SP.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&eq(SP.subject.source,S.subject.source)&&eq(SP.subject.driver,S.subject.driver)&&eq(SP.subject.API,I.strip.API.pin)&&SP.findings.length===0);
 ck("new Strip full source exact",eq(H.textPin(S.subject.full_source_utf8),S.subject.source));
 ck("actual211 authority literal",providers.length===211&&eq(H.textPin(I.providers.raw),I.providers.pin));
 const B={},D={};
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 const put=(o,p,v)=>{const k=p[p.length-1],t=at(o,p.slice(0,-1));t[k]=v;};
 for(const k of ["CONTRACTS","CLOSURE","QUALIFICATION"]){
  const z=I.documents[k];B[k]=JSON.parse(z.before.raw);D[k]=JSON.parse(z.after.raw);
  ck(k+" entire original identity",eq(H.textPin(z.before.raw),z.before.pin));
  ck(k+" entire effective identity",eq(H.textPin(z.after.raw),z.after.pin));
  let forward=JSON.parse(z.before.raw);
  for(let n=0;n<z.patches.length;n++){const p=z.patches[n];ck(k+" forward patch "+n,eq(at(forward,p.path),p.before));put(forward,p.path,p.after);}
  ck(k+" whole forward inverse",J(forward)===z.after.raw);
  let reverse=JSON.parse(z.after.raw);
  for(let n=z.patches.length-1;n>=0;n--){const p=z.patches[n];ck(k+" reverse patch "+n,eq(at(reverse,p.path),p.after));put(reverse,p.path,p.before);}
  ck(k+" whole reverse inverse",J(reverse)===z.before.raw);
  ck(k+" subject stays literal",eq(B[k].subject,D[k].subject));
 }
 const stripModule=S.subject.module;
 for(let j=0;j<D.CONTRACTS.contracts.length;j++){
  const a=B.CONTRACTS.contracts[j],b=D.CONTRACTS.contracts[j];
  if(b.module===stripModule){
   const d=S.own_declarations.find(x=>x.name===b.name);
   ck(b.name+" current complete supplier body",!!d&&b.full_header===d.full_header&&b.full_declaration===d.full_declaration&&eq(b.header_identity,d.header_identity)&&eq(b.declaration_identity,d.declaration_identity));
   ck(b.name+" literal imported header",a.full_header===b.full_header);
   ck(b.name+" current supplier extent",S.subject.full_source_utf8.slice(b.source_start_utf16,b.source_end_utf16)===b.full_declaration&&eq(b.source,S.subject.source));
   ck(b.name+" current supplier resolution",eq(b.current_qualification.API,I.strip.API.pin)&&eq(b.current_qualification.peer,I.strip.peer.pin));
  }else if(I.minimal_resolution&&b.module==="P196.OriginalMotifScalarPrefixMinimal"){
   const a0={...a},b0={...b};delete a0.current_qualification;delete b0.current_qualification;
   ck(b.name+" unchanged Minimal body",eq(a0,b0));
   ck(b.name+" transitive Minimal adjunct",eq(b.current_qualification.current_parent_qualification,I.minimal_resolution.pin));
  }else ck(b.name+" unaffected complete contract",eq(a,b));
 }
 for(let j=0;j<D.CONTRACTS.whole_sources.length;j++){
  const a=B.CONTRACTS.whole_sources[j],b=D.CONTRACTS.whole_sources[j];
  if(b.module===stripModule)ck("whole current Strip owner",b.full_source_utf8===S.subject.full_source_utf8&&eq(b.source,S.subject.source));
  else if(I.minimal_resolution&&b.module==="P196.OriginalMotifScalarPrefixMinimal")ck("whole Minimal owner source unchanged",b.full_source_utf8===a.full_source_utf8&&eq(b.source,a.source)&&eq(b.current_qualification.current_parent_qualification,I.minimal_resolution.pin));
  else ck("whole unaffected owner "+b.module,eq(a,b));
 }
 ck("all graph topology and counts literal",eq(B.CLOSURE.edges,D.CLOSURE.edges)&&eq(B.CLOSURE.standard_edges,D.CLOSURE.standard_edges)&&eq(B.CLOSURE.topological_order,D.CLOSURE.topological_order)&&eq(B.CLOSURE.counts,D.CLOSURE.counts));
 const owners=[];
 for(let j=0;j<D.CLOSURE.nodes.length;j++){
  const a=B.CLOSURE.nodes[j],b=D.CLOSURE.nodes[j];
  ck(b.module+" complete owner source identity",eq(H.textPin(b.full_source_utf8),b.source));
  if(b.module===stripModule)ck("exact current Strip graph node",b.full_source_utf8===S.subject.full_source_utf8&&eq(b.source,S.subject.source)&&eq(b.qualification.API,I.strip.API.pin)&&eq(b.qualification.peer,I.strip.peer.pin)&&b.object===null);
  else if(I.minimal_resolution&&b.module==="P196.OriginalMotifScalarPrefixMinimal"){
   const aa={...a},bb={...b};delete aa.qualification;delete bb.qualification;
   ck("unchanged transitive Minimal source node",eq(aa,bb)&&eq(b.qualification.current_parent_qualification,I.minimal_resolution.pin));
  }else ck(b.module+" unaffected graph node",eq(a,b));
  if(b.object){
   const ix=providers.findIndex(p=>p.module===b.module),p=providers[ix];
   ck(b.module+" exact retained actual211 owner",!!p&&eq(p.source,b.source)&&eq(p.object,b.object));
   owners.push({module:b.module,authority:I.providers.pin,path:["providers",ix],source:b.source,object:b.object});
  }
 }
 ck("retained qualified rows literal",eq(B.QUALIFICATION.bindings,D.QUALIFICATION.bindings));
 ck("all effective pending parent modules retained",eq(B.QUALIFICATION.pending.map(x=>x.module),D.QUALIFICATION.pending.map(x=>x.module)));
 for(const p of D.QUALIFICATION.pending){const c=D.CLOSURE.nodes.find(x=>x.module===p.module);ck(p.module+" effective pending qualification matches graph",!!c&&eq(c.source,p.source)&&eq(c.qualification.API,p.API)&&eq(c.qualification.peer,p.peer));}
 ck("own source has no qualified object",D.CLOSURE.nodes.find(x=>x.module===A.subject.module)?.object===null);
 return{schema:"P196_ADDITIVE_CURRENT_PARENT_RESOLUTION_CHECK_V1",subject:{module:A.subject.module,source:A.subject.source,driver:A.subject.driver,API:I.API.pin},comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),actual211_owner_joins:owners,execution:{source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}
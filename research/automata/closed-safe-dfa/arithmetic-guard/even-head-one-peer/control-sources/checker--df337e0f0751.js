function checkHeadOnePeer(I,H,parse){
 const {api,index,source,driver,cache,inverses,correctedHeaders,sdk}=I;
 const rows=[];const c=(n,p)=>rows.push({name:n,pass:!!p});const e=(n,a,b)=>c(n,H.equal(a,b));const p=(n,t,v)=>e(n,H.textPin(t),v);
 p("source.identity",source,api.subject.source);p("driver.identity",driver,api.public_type_audit.source);
 e("index.source",api.subject.source,index.subject.source);e("index.driver",api.public_type_audit.source,index.subject.driver);
 c("api.source_literal",api.source_text===source);c("api.driver_literal",api.public_type_audit.source_text===driver);
 const own=parse(source,api.subject.module,H);c("own.count",own.length===33);c("public.count",own.filter(d=>d.visibility==="public").length===24);
 for(let i=0;i<own.length;i++){
  const x=own[i],a=api.own_declarations[i];
  c("own."+i+".name",x.name===a.name);c("own."+i+".header",x.full_header===a.header);
  c("own."+i+".header_hash",H.textPin(a.header).sha256===a.header_sha256);
  c("own."+i+".offset",x.source_start_utf16===a.source_utf16_start);
  c("own."+i+".visibility",(x.visibility==="private")===a.private);
  c("own."+i+".type",x.return_type===a.result_type);
 }
 const canon=s=>s.replace(/\s+/g," ").trim();
 const examples=[...driver.matchAll(/^example([\s\S]*?)(?=\nexample|\n#print axioms)/gm)].map(m=>m[1]);
 const pub=api.own_declarations.filter(d=>!d.private);c("driver.examples",examples.length===24);
 for(let i=0;i<pub.length;i++){
  const a=pub[i],x=examples[i]||"",at=x.indexOf(":="),expected=a.binders.join(" ")+" : "+a.result_type;
  c("driver."+i+".full_type",canon(x.slice(0,at))===canon(expected));
  c("driver."+i+".application",canon(x.slice(at+2))===canon("@"+a.full_name+" "+a.variables.join(" ")));
 }
 const audits=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>api.subject.module+"."+m[1].trim());
 const da=[...driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 e("audits.source",audits,api.ordered_audits);e("audits.driver",da,api.ordered_audits);
 c("audits.count",audits.length===18);c("driver.child_namespace",driver.includes("namespace "+api.subject.module+".ImportedTypeAudit"));
 c("driver.noncomputable",driver.includes("noncomputable section"));
 c("source.no_unchecked_terms",!/\b(sorry|admit|native_decide)\b/.test(source));
 const cl=api.complete_source_closure;c("closure.count",cl.modules.length===32);const edges=[];
 for(const m of cl.modules){
  p("module."+m.module+".source",m.source_text,m.source);
  const ims=[...m.source_text.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  e("module."+m.module+".imports",ims,m.imports);
  for(const im of ims)edges.push([m.module,im]);
  if(m.module!==api.subject.module){
   const r=cache.restored_rows.find(r=>r.module===m.module);c("provider."+m.module+".present",!!r);
   if(r){e("provider."+m.module+".source",m.source,r.source);e("provider."+m.module+".object",m.object,r.object);}
  }else c("closure.own_source",m.source_text===source);
 }
 e("graph.literal_edges",edges.map(x=>x.join("|")).sort(),[...cl.graph.project_edges,...cl.graph.sdk_edges].map(x=>x.join("|")).sort());
 const order=cl.graph.topological_order;c("graph.unique_complete_order",new Set(order).size===32&&cl.modules.every(m=>order.includes(m.module)));
 for(const [f,t] of cl.graph.project_edges)c("topology."+f+"->"+t,order.indexOf(t)<order.indexOf(f));
 const contracts=api.direct_defining_contracts.contracts;c("contracts.count",contracts.length===36);
 for(let i=0;i<contracts.length;i++){
  const d=contracts[i],m=cl.modules.find(m=>m.module===d.module);c("contract."+i+".module",!!m);if(!m)continue;
  e("contract."+i+".source",d.source,m.source);
  c("contract."+i+".whole_region",m.source_text.slice(d.source_utf16_start,d.source_utf16_start+d.whole_declared_region.length)===d.whole_declared_region);
  c("contract."+i+".region_hash",H.textPin(d.whole_declared_region).sha256===d.region_sha256);
  c("contract."+i+".historical_header_hash",H.textPin(d.header).sha256===d.header_sha256);
  const fix=correctedHeaders.find(x=>x.i===i),proof=d.whole_declared_region.indexOf(":= by");
  if(proof>=0)c("contract."+i+".complete_effective_header",(fix?.new||d.header)===d.whole_declared_region.slice(0,proof).trimEnd());
 }
 c("header.correction_count",correctedHeaders.length===1&&correctedHeaders[0].i===12);
 c("sdk.replicate_exact_header",sdk.includes(api.direct_defining_contracts.standard_list_lemma.header));
 for(let i=0;i<inverses.length;i++){
  const v=inverses[i];p("inverse."+i+".old",v.old_text,v.old_source);p("inverse."+i+".new",v.new_text,v.new_source);
  if(i)c("inverse.chain."+i,inverses[i-1].new_text===v.old_text);
 }
 c("inverse.current",inverses.at(-1).new_text===source);
 const findings=rows.filter(x=>!x.pass).map(x=>x.name);
 return{schema:"even-head-one-independent-static-checks-v1",checks:rows,check_count:rows.length,findings,finding_count:findings.length,execution:{lean:0,provider:0,certificate:0,trajectory:0,original_endpoints:0}};
}
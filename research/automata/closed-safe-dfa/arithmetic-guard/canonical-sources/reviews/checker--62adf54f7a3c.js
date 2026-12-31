function extract(raw,module,pin){
 const re=/^(?:@\[[^\]\n]+\]\s+)?(?:(private|protected)\s+)?(?:(noncomputable)\s+)?(def|theorem|lemma|abbrev|structure|inductive|instance)\s+([A-Za-z0-9_]+)/gm;
 const matches=[...raw.matchAll(re)];
 return matches.map((m,i)=>{
  let block=raw.slice(m.index,matches[i+1]?.index??raw.length);
  const stop=block.search(/\n(?:\/--|\/-!|#print axioms|end(?:\s|$))/);if(stop>=0)block=block.slice(0,stop);
  block=block.trimEnd();
  let depth=0,cut=block.length;
  for(let j=m[0].length;j<block.length;j++){const ch=block[j];if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;else if(depth===0&&(block.slice(j,j+2)===":="||/^where\b/.test(block.slice(j)))){cut=j;break;}}
  const header=block.slice(0,cut).trimEnd(),start=header.replace(/^@\[[^\]\n]+\]\s+/,""),prefix=(m[1]?m[1]+" ":"")+(m[2]?m[2]+" ":"")+m[3]+" "+m[4],rest=start.slice(prefix.length).trim();
  depth=0;let colon=-1;for(let j=0;j<rest.length;j++){if("([{".includes(rest[j]))depth++;else if(")]}".includes(rest[j]))depth--;else if(rest[j]===":"&&depth===0){colon=j;break;}}
  const binders=colon>=0?rest.slice(0,colon).trim():"",return_type=colon>=0?rest.slice(colon+1).trim():rest;
  return {module,source:pin,name:module+"."+m[4],local_name:m[4],kind:m[3],visibility:m[1]||"public",header,binders,return_type,full_type:binders?"∀ "+binders+",\n  "+return_type:return_type,source_start_utf16:m.index,source_end_utf16:m.index+block.length,complete_declaration:block};
 });
}

function checkSafePair(x,H) {
 const checks=[];
 const add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail?{detail}: {})});
 const eq=(id,a,b)=>add(id,H.equal(a,b));
 const pin=(id,raw,p)=>eq(id,H.textPin(raw),p);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
 const audits=(s,ns)=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
 function header(s) {
  let depth=0;
  for(let j=0;j<s.length;j++){
   const ch=s[j];if("([{".includes(ch))depth++;else if(")]}".includes(ch))depth--;
   else if(depth===0&&(s.slice(j,j+2)===":="||/^where\b/.test(s.slice(j))||/^\n\s*\|/.test(s.slice(j))))return s.slice(0,j).trimEnd();
  }return s.trimEnd();
 }
 function examples(s){
  const starts=[...s.matchAll(/^example\b/gm)];
  return starts.map((m,i)=>header(s.slice(m.index,starts[i+1]?.index??s.length)));
 }
 const originalAPI=JSON.stringify(x.api,null,2)+"\n";
 const a=JSON.parse(originalAPI),c=x.closure,idx=x.index,mods=new Map(c.modules.map(m=>[m.module,m]));
 eq("overlay.original_api",H.textPin(originalAPI),x.overlay.original_api);
 for(const f of x.overlay.fields) {
  let obj=a;for(const key of f.path.slice(0,-1))obj=obj[key];
  const key=f.path.at(-1);eq("overlay.before."+key,obj[key],f.before);obj[key]=f.after;
 }
 const resolvedAPI=JSON.stringify(a,null,2)+"\n",ov=x.overlay.exact_text_inverse,at=ov.before_start_utf16;
 eq("overlay.resolved_identity",H.textPin(resolvedAPI),x.overlay.predicted_resolved_api);
 eq("overlay.forward_span",originalAPI.slice(at,at+ov.before.length),ov.before);
 eq("overlay.reverse_span",resolvedAPI.slice(at,at+ov.after.length),ov.after);
 eq("overlay.exact_forward",originalAPI.slice(0,at)+ov.after+originalAPI.slice(at+ov.before.length),resolvedAPI);
 eq("overlay.exact_reverse",resolvedAPI.slice(0,at)+ov.before+resolvedAPI.slice(at+ov.after.length),originalAPI);
 eq("overlay.corrected_interval",x.overlay.fields.map(f=>f.after),[3681,4686]);
 const ownNames=new Set(a.subjects.map(s=>s.module));
 eq("api.counts",{sources:a.subjects.length,declarations:a.own_declarations.length,contracts:a.direct_defining_contracts.length,modules:c.modules.length,providers:a.current_provider_catalogue.length,pending:a.current_pending_prerequisites.length,audits:a.ordered_audits.length},{sources:2,declarations:13,contracts:45,modules:35,providers:30,pending:3,audits:12});
 eq("api.source_bytes",a.subjects.reduce((n,s)=>n+s.source.bytes,0),10022);
 eq("api.no_source_execution",a.source_execution,0);eq("api.no_provider_replay",a.provider_replay,0);eq("api.outside_guard12",a.outside_Guard12,true);
 eq("index.api",idx.api,x.pins.api);eq("index.closure",idx.closure,x.pins.closure);
 eq("index.inverse",idx.inverse,x.pins.addition);eq("index.resolution",idx.resolution,x.pins.correction);
 eq("api.graph_equals_closure",a.graph,c.graph);eq("api.closure",a.complete_source_closure.container,x.pins.closure);eq("api.closure_json_path",a.complete_source_closure.json_path,["modules"]);eq("api.closure_module_count",a.complete_source_closure.module_count,35);
 eq("api.guard11_adoption",a.current_Guard11_adoption,x.pins.adoption);
 eq("api.monitor_api",a.monitor_parent_api,x.pins.monitor_api);
 eq("api.source_resolution",a.source_resolution,x.pins.correction);
 eq("index.author_checks",idx.checks,x.pins.author_checks);
 const graphEdges=[],sdkEdges=[];
 for(const m of c.modules) {
  pin("module.identity."+m.module,m.source_text,m.source);
  eq("module.imports."+m.module,imports(m.source_text),m.imports);
  for(const im of m.imports)(mods.has(im)?graphEdges:sdkEdges).push([m.module,im]);
 }
 const edgeSort=es=>es.map(e=>JSON.stringify(e)).sort();
 eq("graph.project_edges",edgeSort(graphEdges),edgeSort(c.graph.project_edges));
 eq("graph.sdk_edges",edgeSort(sdkEdges),edgeSort(c.graph.sdk_edges));
 eq("graph.sdk_exact",sdkEdges,[["P196.Foundations.LychrelDigitSums","Std"]]);
 eq("graph.unique_modules",new Set(c.modules.map(m=>m.module)).size,35);
 eq("graph.topology_set",[...c.graph.topological_order].sort(),[...mods.keys()].sort());
 const order=new Map(c.graph.topological_order.map((m,i)=>[m,i]));
 add("graph.topological_order",graphEdges.every(([m,im])=>order.get(im)<order.get(m)));
 const reached=new Set(),visit=m=>{if(reached.has(m))return;reached.add(m);for(const im of mods.get(m)?.imports||[])if(mods.has(im))visit(im);};
 for(const root of c.graph.roots)visit(root);
 eq("graph.exact_reachable",[...reached].sort(),[...mods.keys()].sort());
 eq("graph.root_modules",c.graph.roots,[...ownNames]);
 eq("graph.missing",c.graph.missing,[]);eq("graph.cycles",c.graph.cycles,[]);
 const allAudit=[],allDriverAudit=[];
 for(let i=0;i<a.subjects.length;i++) {
  const s=a.subjects[i],dr=a.public_type_drivers[i],decls=a.own_declarations.filter(d=>d.module===s.module);
  pin("subject.identity."+i,s.source_text,s.source);
  eq("subject.closure_text."+i,s.source_text,mods.get(s.module)?.source_text);
  eq("subject.index_source."+i,s.source,idx.sources[i].source);
  eq("subject.index_driver."+i,dr.source,idx.sources[i].driver);
  eq("subject.exact_readback."+i,s.source_text,x.sources[i]);
  eq("driver.exact_readback."+i,dr.source_text,x.drivers[i]);
  pin("driver.identity."+i,dr.source_text,dr.source);
  const ex=examples(dr.source_text);
  eq("driver.example_count."+i,ex.length,decls.length);
  eq("driver.public_type_count."+i,dr.public_type_count,decls.length);
  eq("driver.import."+i,imports(dr.source_text),[s.module]);
  add("driver.noncomputable."+i,dr.source_text.includes("noncomputable section"));
  add("driver.child_namespace."+i,dr.source_text.includes("namespace "+s.module+"\n"));
  for(let j=0;j<decls.length;j++)eq("driver.full_type."+decls[j].qualified_name,norm(ex[j]||""),norm(decls[j].full_header.replace(/^(?:def|theorem|lemma)\s+\S+/,"example")));
  const au=audits(s.source_text,s.module),da=audits(dr.source_text,s.module);
  eq("driver.audits."+i,da,au);eq("driver.audit_metadata."+i,da,dr.ordered_audits);
  allAudit.push(...au);allDriverAudit.push(...da);
  add("source.no_admitted_proofs."+i,!/\b(?:sorry|admit|native_decide)\b/.test(s.source_text));
  add("source.no_new_axiom."+i,!/^\s*axiom\b/m.test(s.source_text));
  add("source.original_caller."+i,!/\bW20\b|W20Scalar|Construction/.test(s.source_text));
 }
 eq("ordered.source_audits",allAudit,a.ordered_audits);eq("ordered.driver_audits",allDriverAudit,a.ordered_audits);
 for(const [family,ds] of [["own",a.own_declarations],["contract",a.direct_defining_contracts]]) for(const d of ds) {
  const m=mods.get(d.module),label=family+"."+d.qualified_name;
  add(label+".module",!!m);
  eq(label+".source",d.source,m?.source);
  eq(label+".literal_interval",m?.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  eq(label+".complete_header",header(d.full_declaration),d.full_header);
  pin(label+".header_identity",d.full_header,d.header_identity);
  pin(label+".body_identity",d.full_declaration,d.declaration_identity);
 }
 const oldAuthorities=new Map(x.baseline.providers.map(p=>[p.module,p]));
 const newAuthorities=new Map(x.adoption.accepted.map(p=>[p.module,p]));
 eq("guard11.adopted_modules",x.adoption.accepted.map(p=>p.module).sort(),["P196.OriginalArithmeticGuard.OddNearFullAllParity","P196.OriginalArithmeticGuard.EvenCollarFamily","P196.OriginalArithmeticGuard.CanonicalGrowingEntry"].sort());
 for(const p of a.current_provider_catalogue){
  const au=newAuthorities.get(p.module)||oldAuthorities.get(p.module);
  add("provider.authority."+p.module,!!au);
  eq("provider.source."+p.module,p.source,au?.source);
  eq("provider.object."+p.module,p.object,au?.object);
  eq("provider.closure."+p.module,p.source,mods.get(p.module)?.source);
  add("provider.actual_status."+p.module,/PASS/.test(p.status)&&/PASS/.test(au?.status||""));
 }
 eq("providers.unique",new Set(a.current_provider_catalogue.map(p=>p.module)).size,30);
 for(const p of a.current_pending_prerequisites) {
  eq("pending.closure."+p.module,p.source,mods.get(p.module)?.source);
  eq("pending.no_promotion."+p.module,p.status,"SOURCE_ONLY_UNCOMPILED");
 }
 eq("pending.exact_sources",a.current_pending_prerequisites.map(p=>p.source.git_blob).sort(),["f44e9c0775c0634a118b950d0176562481dadafc","f8bf11275d3edecc048b6ced9b8bdb426d4f33e2","62871ce3323ce2194841ef299cbe38bcee139fec"].sort());
 eq("closure.status_partition",c.modules.filter(m=>!ownNames.has(m.module)).map(m=>m.module).sort(),a.current_provider_catalogue.concat(a.current_pending_prerequisites).map(m=>m.module).sort());
 const corr=x.correction;
 pin("correction.before_identity",corr.before_text,corr.before);pin("correction.after_identity",corr.after_text,corr.after);
 let f=corr.before_text;for(const op of corr.source_replacements){eq("correction.unique_before."+op.reason,f.split(op.before).length-1,1);f=f.replace(op.before,op.after);}
 eq("correction.forward",f,corr.after_text);
 let r=corr.after_text;for(const op of [...corr.source_replacements].reverse())r=r.replace(op.after,op.before);eq("correction.reverse",r,corr.before_text);
 eq("correction.current_source",corr.after_text,x.sources[0]);
 eq("correction.change_count",corr.source_replacements.length,2);
 const beforeSource=extract(corr.before_text,a.subjects[0].module,corr.before),afterSource=extract(corr.after_text,a.subjects[0].module,corr.after);
 eq("correction.declaration_count",beforeSource.length,8);
 for(let i=0;i<beforeSource.length;i++){
  eq("correction.header."+beforeSource[i].local_name,beforeSource[i].header,afterSource[i].header);
  eq("correction.body."+beforeSource[i].local_name,beforeSource[i].complete_declaration,afterSource[i].complete_declaration);
 }
 pin("correction.driver_before",corr.driver.before_text,corr.driver.before);pin("correction.driver_after",corr.driver.after_text,corr.driver.after);
 let df=corr.driver.before_text;for(const op of corr.driver.replacements)df=df.replace(op.before,op.after);eq("correction.driver_forward",df,corr.driver.after_text);
 let dr=corr.driver.after_text;for(const op of [...corr.driver.replacements].reverse())dr=dr.replace(op.after,op.before);eq("correction.driver_reverse",dr,corr.driver.before_text);
 eq("correction.current_driver",corr.driver.after_text,x.drivers[0]);
 eq("correction.driver_change_count",corr.driver.replacements.length,1);
 add("correction.selective_open",x.sources[0].includes("open P196.OriginalArithmeticGuard (intersection intersection_accepts ready_foldPrefix stepWord_foldPrefix)\n")&&!/^open P196\.OriginalArithmeticGuard$/m.test(x.sources[0]));
 for(const sub of x.addition.subjects){
  eq("addition.empty_before."+sub.module,sub.before_text,"");eq("addition.empty_reverse."+sub.module,sub.reverse_result,"");
  eq("addition.literal."+sub.module,sub.after_text,mods.get(sub.module)?.source_text);pin("addition.identity."+sub.module,sub.after_text,sub.after);
 }
 eq("monitor.closed_peer_source",x.monitorPeer.source,mods.get("P196.OriginalArithmeticGuard.CurrentBadComplement")?.source);
 eq("monitor.closed_peer_findings",x.monitorPeer.open_findings,0);
 eq("monitor.native_pending",x.monitorPeer.status,"CLOSED_SOURCE_ONLY_UNCOMPILED");
 eq("monitor.no_replay",x.monitorPeer.source_or_provider_execution,0);
 const namedPins=new Map();
 for(const [k,p] of Object.entries(x.pins))if(p?.git_blob)namedPins.set(p.git_blob,p);
 for(const s of a.subjects)namedPins.set(s.source.git_blob,s.source);
 for(const d of a.public_type_drivers)namedPins.set(d.source.git_blob,d.source);
 eq("map.path_count",x.map.length,12);eq("map.unique_paths",new Set(x.map.map(r=>r.path)).size,12);
 for(const row of x.map){eq("map.sha."+row.path,row.sha,row.pin.git_blob);eq("map.mode."+row.path,[row.mode,row.type],["100644","blob"]);eq("map.current_pin."+row.path,row.pin,namedPins.get(row.sha));}
 eq("author.check_count",x.authorChecks.checks.length,x.authorChecks.comparisons);eq("author.open_findings",x.authorChecks.open_findings,0);
 for(let i=0;i<x.works.length;i++)eq("work.current_source."+i,x.works[i].source,a.subjects[i].source);
 return {schema:"P196_SAFE_CANONICAL_DISTINCT_STATIC_CHECKS_V1",comparisons:checks.length,open_findings:checks.filter(c=>!c.pass).length,checks,source_execution:0,provider_execution:0,original_endpoint_requests:0};
}
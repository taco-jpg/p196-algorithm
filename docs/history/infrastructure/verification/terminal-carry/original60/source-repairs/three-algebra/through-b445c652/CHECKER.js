function inventoryLeanText(raw,module,P){
 const pattern=/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|instance|elab)\s+([^\s(:]+)/gm;
 const starts=[...raw.matchAll(pattern)],ns=(raw.match(/^namespace ([^\n]+)$/m)||[])[1]||"";
 return starts.map((m,i)=>{const start=m.index,next=i+1<starts.length?starts[i+1].index:raw.length;let end=next;
 const between=raw.slice(start,next),tail=between.search(/^(?:#print axioms|end(?:\s|$))/m);if(tail>=0)end=start+tail;
 const full=raw.slice(start,end),kind=m[2];let cut;
 if(kind==="theorem"||kind==="lemma"){const x=full.match(/:=\s*by\b/);cut=x?x.index:full.indexOf(":=");}
 else if(kind==="structure"){const x=full.match(/\bwhere\b/);cut=x?x.index:full.indexOf(":=");}
 else cut=full.indexOf(":=");
 return{module,name:m[3],qualified_name:ns?ns+"."+m[3]:m[3],kind,visibility:m[1]||"public",full_type:cut<0?full.trimEnd():full.slice(0,cut).trimEnd(),full_declaration:full,source_start_utf16:start,declaration_identity:P.textPin(full)};
 });
}

function checkThreeMeasuredRepairs(input,P,inventory){
 const checks=[],findings=[];const ck=(name,ok)=>{const x={name,pass:!!ok};checks.push(x);if(!ok)findings.push(x);};
 const A=input.api,G=A.import_graph,byModule=new Map(G.nodes.map(n=>[n.module,n])),whole=new Map(A.whole_sources.map(w=>[w.module,w])),registry=new Map(input.registry.map(r=>[r.module,r])),selection=new Map(input.selection.subjects.map(r=>[r.module,r]));
 ck("subjects.three",A.subjects.length===3);ck("roots.exact",P.equal(G.roots,A.subjects.map(s=>s.module)));
 const own=new Set(G.roots);
 for(const s of A.subjects){
  const e=input.evidence.failures.find(x=>x.index===s.original60_index),delta=input.inverse.subjects.find(x=>x.index===s.original60_index);
  ck("source.hash:"+s.original60_index,P.equal(P.textPin(s.full_source),s.source));
  ck("before.hash:"+s.original60_index,P.equal(P.textPin(delta.before.raw),s.original_source));
  ck("before.original:"+s.original60_index,delta.before.raw===e.records["SOURCE.lean.txt"].raw);
  ck("after.inverse:"+s.original60_index,delta.after.raw===s.full_source);
  ck("one.operation:"+s.original60_index,delta.operations.length===1);
  let raw=delta.before.raw;for(const op of delta.operations){ck("operation.anchor:"+s.original60_index,raw.slice(op.offset_utf16,op.offset_utf16+op.remove.length)===op.remove);raw=raw.slice(0,op.offset_utf16)+op.insert+raw.slice(op.offset_utf16+op.remove.length);}ck("whole.forward:"+s.original60_index,raw===s.full_source);
  for(const op of delta.reverse_operations){ck("reverse.anchor:"+s.original60_index,raw.slice(op.offset_utf16,op.offset_utf16+op.remove.length)===op.remove);raw=raw.slice(0,op.offset_utf16)+op.insert+raw.slice(op.offset_utf16+op.remove.length);}ck("whole.reverse:"+s.original60_index,raw===delta.before.raw);
  const old=inventory(delta.before.raw,s.module,P),now=inventory(s.full_source,s.module,P);
  ck("decl.count:"+s.original60_index,old.length===now.length);
  let changed=0;
  for(let j=0;j<old.length;j++){ck("decl.name:"+s.original60_index+":"+j,old[j].name===now[j].name);ck("decl.type:"+s.original60_index+":"+j,old[j].full_type===now[j].full_type);const equal=old[j].full_declaration===now[j].full_declaration;ck("decl.scope:"+s.original60_index+":"+j,equal||old[j].name===s.repair.theorem);if(!equal)changed++;}
  ck("only.one.proof:"+s.original60_index,changed===1);
  for(const[name,r]of Object.entries(e.records))ck("evidence.hash:"+s.original60_index+":"+name,P.equal(P.textPin(r.raw),r.identity));
  const receipt=JSON.parse(e.records["RECEIPT.json"].raw),marker=JSON.parse(e.records["SOURCE_CONSUMED.json"].raw);
  ck("receipt.rejected:"+s.original60_index,receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&receipt.adoptable_object===false);
  ck("receipt.source:"+s.original60_index,P.equal(receipt.source,s.original_source)&&P.equal(marker.target.source,s.original_source));
  ck("marker.entry:"+s.original60_index,marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false);
  ck("limits:"+s.original60_index,P.equal(marker.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
  for(const f of ["imports","options","audits","literal_ordered_audits"])ck("metadata:"+s.original60_index+":"+f,P.equal(s[f],e[f])&&P.equal(s[f],marker.target[f]));
  ck("literal.imports:"+s.original60_index,P.equal([...s.full_source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),s.imports));
  ck("literal.options:"+s.original60_index,P.equal([...s.full_source.matchAll(/^set_option .+$/gm)].map(m=>m[0]),s.options));
  ck("literal.audits:"+s.original60_index,P.equal([...s.full_source.matchAll(/^#print axioms .+$/gm)].map(m=>m[0]),s.literal_ordered_audits));
  ck("no.trust.escape:"+s.original60_index,!/\bsorry\b|\badmit\b|\baxiom\b|native_decide|\bunsafe\b/.test(s.full_source));
 }
 for(const w of A.whole_sources){ck("whole.source:"+w.module,P.equal(P.textPin(w.full_source),w.source));ck("whole.graph:"+w.module,P.equal(byModule.get(w.module)?.source,w.source));ck("whole.imports:"+w.module,P.equal([...w.full_source.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),w.imports));}
 for(const d of [...A.own_declarations,...A.direct_definition_contracts]){const w=whole.get(d.module);ck("contract.source:"+d.qualified_name,!!w&&P.equal(d.source,w.source));ck("contract.offset:"+d.qualified_name,w?.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);ck("contract.body:"+d.qualified_name,P.equal(P.textPin(d.full_declaration),d.declaration_identity));}
 const edges=[],sdk=[];
 for(const n of G.nodes){ck("node.unique:"+n.module,G.nodes.filter(x=>x.module===n.module).length===1);for(const to of n.imports){if(to==="Std"||to==="Lean")sdk.push({from:n.module,to});else{edges.push({from:n.module,to});ck("edge.exists:"+n.module+"->"+to,byModule.has(to));ck("topological:"+n.module+"->"+to,G.order.indexOf(to)<G.order.indexOf(n.module));}}
 if(!own.has(n.module)){const r=registry.get(n.module)||selection.get(n.module);ck("provider.source:"+n.module,P.equal(r?.source,n.source));ck("provider.imports:"+n.module,P.equal(r?.imports,n.imports));ck("provider.status:"+n.module,registry.has(n.module)?n.status==="ACCEPTED1038_EXACT_SOURCE_RESTORE_ONLY":n.status==="SELECTED_ORIGINAL60_OUTCOME_QUALIFICATION_PENDING");}}
 const order=a=>a.map(e=>e.from+" -> "+e.to).sort();ck("edges.exact",P.equal(order(edges),order(G.project_edges)));ck("sdk.exact",P.equal(order(sdk),order(G.sdk_edges)));ck("edges.unique",new Set(order(edges)).size===edges.length);ck("sdk.unique",new Set(order(sdk)).size===sdk.length);ck("no.unbound.modules",G.nodes.every(n=>own.has(n.module)||registry.has(n.module)||selection.has(n.module)));
 ck("count.headers",A.own_declarations.length===66);ck("count.audits",A.subjects.reduce((s,x)=>s+x.audits.length,0)===46);ck("count.graph",G.nodes.length===99&&edges.length===148&&sdk.length===5);ck("count.contracts",A.direct_definition_contracts.length===19);ck("count.whole",A.whole_sources.length===59);ck("count.accepted",A.accepted_provider_boundary.length===95);ck("count.selected",A.selected_original60_dependency_boundary.length===1);
 for(const r of A.accepted_provider_boundary)ck("accepted.complete.row:"+r.module,P.equal(r.source,registry.get(r.module)?.source)&&P.equal(r.object,registry.get(r.module)?.object)&&P.equal(r.provider,registry.get(r.module)?.provider));
 return{schema:"P196_ORIGINAL60_THREE_REPAIRS_STATIC_CHECKS_V1",count:checks.length,checks,findings,qualification:"Own text/hash/JSON comparison only. No Lean, source, certificate, compiler or provider execution."};
}

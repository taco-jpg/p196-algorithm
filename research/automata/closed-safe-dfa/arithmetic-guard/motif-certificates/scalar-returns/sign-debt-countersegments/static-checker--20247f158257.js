
const D=I.documents,R=[],ck=(label,ok)=>R.push({label,ok:!!ok});
const can=x=>Array.isArray(x)?x.map(can):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,can(x[k])])):x;
const eq=(a,b)=>JSON.stringify(can(a))===JSON.stringify(can(b)),norm=s=>s.replace(/\s+/g,"");
const imports=s=>[...H.maskLean(s).matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
for(const[k,p]of Object.entries(I.manifest.documents))ck("whole document "+k,eq(H.textPin(I.raws[k]),p));
ck("whole source",eq(H.textPin(I.source),I.manifest.source));ck("whole driver",eq(H.textPin(I.driver),I.manifest.driver));
ck("current185 providers",I.providers.providers.length===185);ck("current1114 registry",I.current.count===1114);
ck("ratified provider table",eq(I.ratification.providers,I.manifest.authority.providers));ck("ratified entered registry",eq(I.ratification.current,I.manifest.authority.current));ck("ratified adoption",eq(I.ratification.adoption,I.manifest.authority.adoption));
const ds=D.DECLARATIONS.declarations,parsed=H.contractDeclarations(I.source),ts=D.TYPES.types,own=D.DECLARATIONS.module;
ck("21 complete declarations",ds.length===21&&parsed.length===21);ck("19 private declarations",ds.filter(d=>d.private).length===19);ck("2 public types",ts.length===2);
for(let i=0;i<ds.length;i++){const d=ds[i],p=parsed[i];ck("name "+i,d.name===p.name);ck("privacy "+d.name,d.private===p.private);ck("header "+d.name,d.full_header===p.full_header);ck("declaration "+d.name,d.full_declaration===p.full_declaration);ck("extent "+d.name,I.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("header hash "+d.name,eq(H.textPin(d.full_header),d.header_identity));ck("declaration hash "+d.name,eq(H.textPin(d.full_declaration),d.declaration_identity));ck("byte start "+d.name,H.textPin(I.source.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);ck("byte end "+d.name,H.textPin(I.source.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);}
for(const t of ts){const d=ds.find(d=>d.name===t.name);ck("full public header "+t.name,d.full_header===t.complete_source_type);ck("full imported type "+t.name,norm(t.complete_imported_type)===norm(H.typeFromHeader(d.full_header)));ck("full example "+t.name,I.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);ck("example type prefix "+t.name,t.complete_imported_example.startsWith("example : "+t.complete_imported_type));ck("type hash "+t.name,eq(H.textPin(t.complete_imported_type),t.type_identity));ck("example hash "+t.name,eq(H.textPin(t.complete_imported_example),t.example_identity));ck("source type extent "+t.name,I.source.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type);}
const sa=[...I.source.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]),da=[...I.driver.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(m=>m[1]);
ck("source ordered audits",eq(sa,D.TYPES.ordered_axiom_audits));ck("driver ordered audits",eq(da,sa));ck("two audits",sa.length===2);
ck("driver imports own only",eq(imports(I.driver),[own]));
for(const key of["CONTRACTS","SDK"]){const P=D[key];
 for(const o of P.whole_sources)ck(key+" whole defining source "+o.module,eq(H.textPin(o.full_source_utf8),o.source));
 for(const c of P.contracts){const name=c.qualified_name??"anonymous-instance-"+c.index,o=P.whole_sources.find(o=>o.module===c.module);
  ck(key+" owner "+name,!!o&&eq(o.source,c.source));ck(key+" complete header "+name,c.full_declaration.startsWith(c.full_header)&&c.full_header.length>10);
  ck(key+" declaration extent "+name,o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  ck(key+" full header hash "+name,eq(H.textPin(c.full_header),c.header_identity));ck(key+" full declaration hash "+name,eq(H.textPin(c.full_declaration),c.declaration_identity));
  ck(key+" byte start "+name,H.textPin(o.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);ck(key+" byte end "+name,H.textPin(o.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
  if(key==="SDK")ck("official SDK4.19 "+name,/leanprover\/lean4\/(?:blob\/)?v4\.19\.0\//.test(c.official_url));
  else{const p=I.providers.providers.find(p=>p.module===c.module);ck("qualified project source "+name,!!p&&eq(p.source,c.source));ck("qualified project object "+name,!!p&&eq(p.object,c.current_qualification.object));ck("qualified project authority "+name,eq(c.current_qualification.authority,I.manifest.authority.providers));}
 }
}
ck("26 project contracts",D.CONTRACTS.contracts.length===26&&D.CONTRACTS.whole_sources.length===7);
ck("11 SDK contracts",D.SDK.contracts.length===11&&D.SDK.whole_sources.length===6);
const nodes=D.CLOSURE.nodes,order=D.CLOSURE.topological_order;ck("20 module cone",nodes.length===20&&D.CLOSURE.counts.qualified_providers===19&&D.CLOSURE.counts.pending_parents===0);
for(const n of nodes){ck("closure whole source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));ck("closure literal imports "+n.module,eq(imports(n.full_source_utf8),n.imports));
 if(n.module!==own){const pi=I.providers.providers.findIndex(p=>p.module===n.module),p=I.providers.providers[pi];ck("qualified node source "+n.module,!!p&&eq(n.source,p.source));ck("qualified node object "+n.module,!!p&&eq(n.object,p.object));ck("qualified node locator "+n.module,n.qualification.path==="providers["+pi+"]");ck("qualified node authority "+n.module,eq(n.qualification.authority,I.manifest.authority.providers));}
 else{ck("own source exact",eq(n.source,I.manifest.source));ck("own object absent",n.object===null);}}
const edgeKeys=es=>es.map(e=>e.from+"->"+e.to).sort(),actualEdges=nodes.flatMap(n=>n.imports.filter(m=>nodes.some(q=>q.module===m)).map(m=>({from:n.module,to:m})));
ck("exact import edges",eq(edgeKeys(actualEdges),edgeKeys(D.CLOSURE.edges)));
for(const e of D.CLOSURE.edges)ck("topological edge "+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
ck("fresh own module absent from authority",!I.providers.providers.some(p=>p.module===own));ck("fresh source absent from entered registry",!JSON.stringify(I.current).includes(I.manifest.source.git_blob));
for(const name of["P196.OriginalMotifScalarGrowthDebt","P196.OriginalMotifScalarFlatDebt"]){const p=I.providers.providers.find(p=>p.module===name);ck("actual Native30 admitted debt "+name,!!p&&p.source.git_blob===(name.endsWith("GrowthDebt")?"dad09b674cc4c9ebd9b60251b871879f899015b6":"ce0747f45823585b762f66f67fe0fa60e849d3e5"));}
const fields=["overflow","port","finish","outLeft","outMotif","outRight","bridge","added","leftAdded","rightAdded","added_split","start_valid","prefixPath","loop","suffix","terminal","left_layout","bridge_layout","right_layout","center_layout"];
const edges=ds.filter(d=>/^(positive|negative)Edge[0-3]$/.test(d.name));ck("eight complete edge definitions",edges.length===8);
for(const e of edges){for(const f of fields)ck("complete edge field "+e.name+"."+f,new RegExp("^    "+f+" :=","m").test(e.full_declaration));ck("eight literal transitions "+e.name,(e.full_declaration.match(/have (?:hp[0-3]|hl|hs[0-2]) : Transition/g)??[]).length===8);ck("eight literal emit equalities "+e.name,(e.full_declaration.match(/have (?:ep[0-3]|el|es[0-2]) : emit/g)??[]).length===8);ck("explicit prefix path "+e.name,e.full_declaration.includes("have hprefix : PairPath"));ck("explicit closed loop "+e.name,e.full_declaration.includes("have hloop : PairPath"));ck("explicit suffix path "+e.name,e.full_declaration.includes("have hsuffix : PairPath"));}
const render=new Function("return ("+I.renderer+");")(),rendered=render(D.LITERAL_TRACES);ck("exact fixed-data source rendering",rendered.source===I.source);ck("two fixed branches",Object.keys(D.LITERAL_TRACES).length===2);
ck("all-exponent soundness directly reused",ds.find(d=>d.name==="ffgf_sound").full_declaration.match(/motif_edge_sound/g).length===4);
ck("correct accumulated exponent",ds.find(d=>d.name==="ffgf_sound").full_declaration.includes("motif_edge_sound e3 (k+1)"));
ck("whole source addition",D.ADDITION.full_after_utf8===I.source);ck("whole driver addition",D.ADDITION.full_driver_utf8===I.driver);
ck("full packet source",D.SOURCE_PACKET.full_source_utf8===I.source);ck("full packet driver",D.SOURCE_PACKET.full_driver_utf8===I.driver);
ck("whole prior packet retained",D.SOURCE_PACKET_INVERSE.before_utf8===I.raws.INITIAL_SOURCE_PACKET);
ck("whole new packet inverse",D.SOURCE_PACKET_INVERSE.after_utf8===I.raws.SOURCE_PACKET);
ck("source/driver unchanged through packet completion",D.INITIAL_SOURCE_PACKET.full_source_utf8===I.source&&D.INITIAL_SOURCE_PACKET.full_driver_utf8===I.driver);
ck("renderer before identity",eq(H.textPin(D.RENDERER_INVERSE.before_utf8),D.RENDERER_INVERSE.before));
ck("renderer after identity",eq(H.textPin(D.RENDERER_INVERSE.after_utf8),D.RENDERER_INVERSE.after));
ck("renderer correction exact",D.RENDERER_INVERSE.before_utf8.replace(D.RENDERER_INVERSE.region.before,D.RENDERER_INVERSE.region.after)===I.renderer);
for(const o of D.REUSE.whole_sources)ck("whole pattern donor "+o.module,eq(H.textPin(o.full_source_utf8),o.source));
ck("no false literal-private-copy credit",D.REUSE.records.every(r=>r.literal_body_claim===false&&r.imported_private_name===false));
ck("no proof placeholder",!/\b(sorry|admit|native_decide|axiom)\b/.test(H.maskLean(I.source)));
ck("closed rows not evaluated",D.SOURCE_PACKET.execution.grid_evaluations===0&&D.SOURCE_PACKET.execution.source_compiler_invocations===0);
return{schema:"P196.ScalarSignDebtCountersegments.StaticChecks.v1",comparisons:R.length,findings:R.filter(r=>!r.ok),records:R,counts:{declarations:21,public_types:2,ordered_audits:2,complete_edges:8,project_contracts:26,SDK_contracts:11,qualified_imports:19},execution:{native_invocations:0,source_compiler_invocations:0,driver_compiler_invocations:0,grid_evaluations:0,transducer_searches:0,original_endpoint_requests:0,ref_mutations:0}};

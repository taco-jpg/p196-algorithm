export function verifyMinimalSourceClosure(input) {
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);

 const inspectClosure = function inspectClosure(input){
 const normalize=s=>s.replace(/\s+/g," ").trim();
 const binders=header=>{
   let s=header.replace(/^(?:theorem\s+\S+|example)\s*/,""),pos=0,names=[];
   while(pos<s.length){while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;const open=s[pos];if(open===":")break;if(!"({[".includes(open||"\0"))throw Error("unexpected binder "+s.slice(pos,pos+30));const close={"(":")","{":"}","[":"]"}[open];let depth=1,j=pos+1;for(;j<s.length&&depth;j++){if(s[j]===open)depth++;else if(s[j]===close)depth--;}if(depth)throw Error("unclosed binder");const body=s.slice(pos+1,j-1);if(open==="("){const pre=body.slice(0,body.indexOf(":"));names.push(...pre.trim().split(/\s+/).filter(Boolean));}pos=j;}
   return names;
 };
 const rows=[];
 for(const r of input.records){
  const a=JSON.parse(input.texts[r.api]),list=a.public_endpoints||a.endpoints||[a], audit=input.texts[r.audit],source=input.texts[r.source];
  const examples=[...audit.matchAll(/^example\b/gm)].map(m=>{const end=audit.indexOf(":=",m.index);return audit.slice(m.index,end).trim();});
  const es=list.map((e,i)=>{
   const q=e.qualified||e.qualified_name||e.fully_qualified_name||e.endpoint||(a.module+"."+e.name),short=q.split(".").at(-1);
   const h=e.complete_public_type||e.full_public_type||e.full_type||e.full_source_header;
   const clean=h.replace(/\s*:=([\s\S]*)$/,"").trim();
   const at=source.indexOf("theorem "+short),end=source.indexOf(":=",at);
   const sourceHeader=source.slice(at,end).trim();
   const expectedCount=e.explicit_argument_count??(Array.isArray(e.explicit_arguments)?e.explicit_arguments.length:e.explicit_arguments);
   const args=binders(sourceHeader);
   return {endpoint:q,short,arguments:args,count:args.length,expectedCount,apiHeaderExact:sourceHeader===clean,apiHeaderNormalized:normalize(sourceHeader)===normalize(clean),auditHeaderExact:normalize(sourceHeader.replace(/^theorem\s+\S+/,"example"))===normalize(examples[i]||""),auditCallsEndpoint:new RegExp("\\b"+short+"\\b").test(audit),full_type:sourceHeader};
  });
  rows.push({module:r.module,source:r.source,api:r.api,audit:r.audit,endpoints:es,example_count:examples.length,print_names:[...source.matchAll(/^#print axioms\s+(.+)$/gm)].map(x=>x[1])});
 }
 return rows;
};
 const checks=[],assert=(ok,name,details)=>{if(!ok)throw Error(name);checks.push({name,pass:true,details});};
 const rows=inspectClosure({records:input.records,texts:input.texts});
 const pins=[...new Set(input.records.flatMap(r=>[r.source,r.api,r.audit]))];
 for(const pin of pins) if(git(input.texts[pin])!==pin)throw Error("Git identity "+pin);
 assert(pins.length===39,"39 immutable source/API/audit identities",{count:pins.length});
 const fresh=new Set(input.records.map(r=>r.module)),ordered=new Map(input.records.map((r,i)=>[r.module,i]));
 const parseImports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 for(const r of input.records){const parsed=parseImports(input.texts[r.source]);if(JSON.stringify(parsed)!==JSON.stringify(input.imports[r.module]))throw Error("source imports "+r.module);}
 assert(true,"13 source imports match exact DAG",{count:input.records.length});
 for(const r of input.records)for(const dep of input.imports[r.module]||[])if(fresh.has(dep)&&ordered.get(dep)>=ordered.get(r.module))throw Error("topological order "+r.module+" -> "+dep);
 assert(true,"fresh topological order has no forward edges",{modules:input.records.map(r=>r.module)});
 const found=new Set(),witnesses={};function walk(m,path){if(!m.startsWith("P196."))return;if(found.has(m))return;found.add(m);witnesses[m]=path.concat(m);if(!input.sources[m]||!input.imports[m])throw Error("unresolved dependency "+m);for(const dep of input.imports[m])walk(dep,path.concat(m));}walk(input.target,[]);
 const old=[...found].filter(m=>!fresh.has(m)).sort();
 assert(found.size===42&&fresh.size===13&&old.length===29,"complete 42-module closure partitions 13 fresh and 29 accepted",{total:found.size,fresh:fresh.size,accepted:old.length});
 assert([...fresh].every(m=>found.has(m)),"every fresh module is necessary under unchanged literal imports",{root:input.target,witness_paths:witnesses});
 const endpoints=rows.flatMap(r=>r.endpoints);
 assert(endpoints.length===20&&endpoints.reduce((n,e)=>n+e.count,0)===373,"20 full selected audit headers retain 373 explicit arguments",{counts:endpoints.map(e=>e.count)});
 assert(endpoints.every(e=>e.count===e.expectedCount&&e.apiHeaderExact),"all full API types byte-match source headers",{count:endpoints.length});
 assert(endpoints.every(e=>e.auditHeaderExact&&e.auditCallsEndpoint)&&rows.every(r=>r.example_count===r.endpoints.length),"all full imported audit examples preserve source types",{count:endpoints.length});
 assert(rows.every(r=>r.print_names.length===r.endpoints.length&&r.print_names.every((n,i)=>n.split(".").at(-1)===r.endpoints[i].short)),"source axiom-print schedule matches selected audit schedule",{counts:rows.map(r=>r.print_names.length)});
 const canonical=new Map(input.canonical.map(x=>[x.module,x.sha]));
 assert([...fresh].every(m=>!canonical.has(m)),"all 13 fresh canonical module paths absent at checkpoint185",{checkpoint:input.checkpoint});
 assert(old.every(m=>canonical.get(m)===input.sources[m]),"all 29 accepted canonical sources match checkpoint185",{checkpoint:input.checkpoint});
 assert(pins.every(pin=>input.paths[pin]&&input.paths[pin].length),"all 39 inventory blobs physically anchored in checkpoint185",{count:pins.length});
 assert(input.frozen7.every(m=>!found.has(m)),"none of the seven current pending roots is in the import closure",{count:input.frozen7.length});
 const geo=input.records.find(r=>r.module.endsWith(".ZeroGapNineFifteenFiveRowGeometry")),api=JSON.parse(input.texts[geo.api]);
 const helper=api.support_declarations.find(x=>x.name==="actual_five_columns");
 assert(helper&&helper.explicit_arguments===21&&input.texts[geo.source].includes(helper.full_public_type)&&!rows.find(r=>r.module===geo.module).endpoints.some(e=>e.short===helper.name),"additional public 21-argument columns helper recorded separately from three original geometry audits",{source:geo.source,helper:helper.qualified,explicit_arguments:21});
 assert(input.sources["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry"]==="ea4012b96675e27403b6cdb61553cc9f2f7bcc42"&&input.sources["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenDoubleGrowthGeometry"]==="feb16ddf6b8e450faddb664f55e033895ee58117","selected public/full geometry versions retained",{});
 return {schema:"p196-outer-five-second-growth-minimal-closure-mechanical-v1",status:"SOURCE_INVENTORY_ONLY_NATIVE_PENDING",checks,check_count:checks.length,source_api_audit_git_ids:pins,topological_fresh:input.records.map(r=>r.module),accepted_closure:old,witness_paths:witnesses,all_edges:[...found].flatMap(m=>input.imports[m].map(d=>({from:m,to:d,kind:d.startsWith("P196.")?"project":"standard-library"}))),full_endpoints:rows};
}

// Static text, JSON, import and identity review only. This file does not invoke Lean, a provider, a classifier, a certificate, a controller or a workflow.
function utf8Bytes(text) {
  return Array.from(unescape(encodeURIComponent(text)), c => c.charCodeAt(0));
}
function utf8ByteLength(text) { return utf8Bytes(text).length; }
function sha256Text(text) {
  const b=utf8Bytes(text),bits=b.length*8;
  b.push(128);while(b.length%64!==56)b.push(0);
  for(let i=7;i>=0;i--)b.push(Math.floor(bits/2**(8*i))&255);
  const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<b.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++){const j=off+4*i;w[i]=((b[j]<<24)|(b[j+1]<<16)|(b[j+2]<<8)|b[j+3])>>>0;}
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}
    let[a,c,d,e,f,g,j,l]=h;
    for(let i=0;i<64;i++){const t1=(l+(r(f,6)^r(f,11)^r(f,25))+((f&g)^((~f)&j))+k[i]+w[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;l=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
    const v=[a,c,d,e,f,g,j,l];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return h.map(x=>x.toString(16).padStart(8,"0")).join("");
}
function parseModule(source) {
  const declarations=[...source.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure)\s+([^\s(:]+)/gm)];
  return {imports:[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),
    options:[...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),
    audits:[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),
    declarations:declarations.map((m,i)=>{const block=source.slice(m.index,i+1<declarations.length?declarations[i+1].index:source.length).trimEnd(),cut=block.indexOf(" := ");return {name:m[2],kind:m[1],header:cut<0?block.split("\n")[0]:block.slice(0,cut+3),full_block:block};})};
}

export function reviewQ15Static(api, inverse, registry, fetched) {
const H={sha256Text,utf8ByteLength};

const checks=[];
function check(topic,name,ok,detail=null){checks.push({topic,name,ok:!!ok,...(detail===null?{}:{detail})});}
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const imports=s=>[...s.matchAll(/^import[ \t]+(\S+)[ \t]*$/gm)].map(x=>x[1]);
const options=s=>[...s.matchAll(/^set_option[ \t]+([^\n]+)$/gm)].map(x=>x[1]);
const audits=s=>[...s.matchAll(/^#print axioms[ \t]+([^\n]+)$/gm)].map(x=>"#print axioms "+x[1]);
const whole=new Map(api.whole_sources.map(x=>[x.module,x]));
const closure=new Map(api.import_closure.map(x=>[x.module,x]));
const order=new Map(api.import_order.map((x,i)=>[x,i]));
const regSource=new Map(registry.map(x=>[x.source.git_blob,x]));
check("counts","whole sources",api.whole_sources.length===112);
check("counts","recursive modules",api.import_closure.length===195);
check("counts","own declarations",api.own_declarations.length===24);
check("counts","called contracts",api.called_declarations.length===27);
check("counts","whole module uniqueness",whole.size===api.whole_sources.length);
check("counts","closure module uniqueness",closure.size===api.import_closure.length);
check("counts","dependency order unique completeness",order.size===closure.size&&api.import_order.length===closure.size);
for(const w of api.whole_sources){
 check("whole_sources",w.module+" bytes",H.utf8ByteLength(w.full_source)===w.source.bytes);
 check("whole_sources",w.module+" SHA256",H.sha256Text(w.full_source)===w.source.sha256);
 check("whole_sources",w.module+" imports",eq(imports(w.full_source),w.imports));
 const c=closure.get(w.module);
 check("whole_sources",w.module+" closure identity",!!c&&eq(w.source,c.source));
}
for(const c of api.import_closure){
 check("imports",c.module+" dependency order entry",order.has(c.module));
 for(const dep of c.imports){
  const sdk=api.sdk_imports.includes(dep);
  check("imports",c.module+" -> "+dep+" resolves",sdk||closure.has(dep));
  if(!sdk)check("imports",c.module+" -> "+dep+" topological",order.get(dep)<order.get(c.module));
 }
 const accepted=regSource.get(c.source.git_blob);
 if(accepted){
  check("accepted",c.module+" exact current registry row",accepted.module===c.module&&eq(accepted.source,c.source)&&eq(accepted.imports,c.imports));
 }
}
const actualEdges=api.import_closure.flatMap(c=>c.imports.map(to=>({from:c.module,to,sdk:api.sdk_imports.includes(to)})));
check("imports","complete ordered edges",eq(api.import_edges,actualEdges));
for(const sub of api.subjects){
 const w=whole.get(sub.module);
 check("subjects",sub.module+" exact fetched bytes",fetched[sub.module]===sub.full_source);
 check("subjects",sub.module+" complete whole source",!!w&&w.full_source===sub.full_source&&eq(w.source,sub.source));
 check("subjects",sub.module+" imports",eq(imports(sub.full_source),sub.imports));
 check("subjects",sub.module+" options",eq(options(sub.full_source),sub.options));
 check("subjects",sub.module+" literal audits",eq(audits(sub.full_source),sub.literal_ordered_audits));
 const ns=sub.full_source.match(/^namespace[ \t]+(\S+)[ \t]*$/m)?.[1];
 check("subjects",sub.module+" qualified audits",eq(audits(sub.full_source).map(x=>ns+"."+x.slice("#print axioms ".length)),sub.audits));
 check("subjects",sub.module+" no unproved/runtime bypass tokens",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(sub.full_source.replace(/^#print axioms[^\n]*$/gm,"")));
 check("subjects",sub.module+" no executable commands",!/^#(eval|reduce|check)\b/m.test(sub.full_source));
 const names=[...sub.full_source.matchAll(/^(?:(?:private|protected|noncomputable)[ \t]+)*(?:def|abbrev|theorem|lemma|structure|inductive|instance)[ \t]+([^\s(:=]+)/gm)].map(x=>x[1]);
 check("subjects",sub.module+" own declaration name order",eq(names,api.own_declarations.filter(d=>d.module===sub.module).map(d=>d.name)));
}
for(const [group,decls] of [["own",api.own_declarations],["direct",api.called_declarations],["retained",api.inherited_supplier_contracts]]){
 const keys=new Set();
 for(const d of decls){
  const key=d.module+"::"+d.qualified_name;
  check("contracts",group+" "+key+" unique",!keys.has(key));keys.add(key);
  const w=whole.get(d.module);
  check("contracts",group+" "+key+" defining file",!!w&&eq(w.source,d.source));
  check("contracts",group+" "+key+" whole declaration",!!w&&w.full_source.includes(d.full_declaration));
  if(Number.isInteger(d.source_start_utf16))check("contracts",group+" "+key+" exact recorded offset",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  check("contracts",group+" "+key+" full type prefix",d.full_declaration.startsWith(d.full_type));
  const ident=d.declaration_identity;
  check("contracts",group+" "+key+" declaration bytes",!!ident&&H.utf8ByteLength(d.full_declaration)===ident.bytes);
  check("contracts",group+" "+key+" declaration SHA256",!!ident&&H.sha256Text(d.full_declaration)===ident.sha256);
 }
}
check("aliases","binding total",api.private_helper_bindings.length===17);
check("aliases","four direct aliases",api.private_helper_bindings.filter(x=>x.direct_current_consumer).length===4);
for(const p of api.private_helper_bindings){
 const bw=whole.get(p.binding_module),tw=whole.get(p.target_module),t=p.target;
 check("aliases",p.alias+" binding full bytes",!!bw&&eq(bw.source,p.binding_source)&&bw.full_source.includes(p.full_binding));
 check("aliases",p.alias+" target full declaration",!!tw&&!!t&&eq(tw.source,t.source)&&tw.full_source.includes(t.full_declaration));
 check("aliases",p.alias+" target private",t?.visibility==="private"&&t?.qualified_name===p.target_qualified_name);
 check("aliases",p.alias+" target names in binding",p.full_binding.includes(String.fromCharCode(96)+p.target_module)&&p.full_binding.includes(String.fromCharCode(96)+p.target_qualified_name));
 for(const consumer of p.consumer_modules||[]){
  check("aliases",p.alias+" consumer "+consumer+" resolves",closure.has(consumer));
 }
}
check("inverse","two addition operations",inverse.operations.length===2);
for(const op of inverse.operations){
 const sub=api.subjects.find(s=>s.source.git_blob===op.new_source.git_blob);
 check("inverse",op.path+" add exact new bytes",op.operation==="ADD_SOURCE_FILE"&&op.old_content===null&&!!sub&&op.new_content===sub.full_source&&op.path===sub.relative_source);
 check("inverse",op.path+" inverse exact identity",op.inverse.operation==="DELETE_ADDED_SOURCE_FILE_IF_EXACT_CONTENT"&&eq(op.inverse.required_source,op.new_source));
}
check("inverse","no parent mutation",eq(inverse.preservation.modified_parent_sources,[])&&inverse.preservation.all_parent_whole_sources_byte_identical===true&&inverse.preservation.native_selection_modified===false);
return {checks,totals:{checks:checks.length,pass:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length},failures:checks.filter(c=>!c.ok)};

}

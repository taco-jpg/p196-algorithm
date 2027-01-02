/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}


function parseLeanDeclarations(raw,module,namespace,pin,H){
 const comments=[];let i=0;
 while(i<raw.length){
  if(raw.slice(i,i+2)==="--"){let j=raw.indexOf("\n",i);if(j<0)j=raw.length;comments.push([i,j]);i=j;continue;}
  if(raw.slice(i,i+2)==="/-"){let depth=1,j=i+2;while(j<raw.length&&depth){if(raw.slice(j,j+2)==="/-"){depth++;j+=2;}else if(raw.slice(j,j+2)==="-/"){depth--;j+=2;}else j++;}comments.push([i,j]);i=j;continue;}
  i++;
 }
 const inside=p=>comments.some(([a,b])=>a<=p&&p<b);
 const matches=[...raw.matchAll(/^(private\s+)?(noncomputable\s+)?(theorem|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)].filter(m=>!inside(m.index));
 const output=[];
 for(let n=0;n<matches.length;n++){
  const m=matches[n],start=m.index;let end=n+1<matches.length?matches[n+1].index:raw.length;
  for(const regex of [/^#print axioms /gm,/^end(?:\s|$)/gm]){regex.lastIndex=start+1;const z=regex.exec(raw);if(z&&z.index<end)end=z.index;}
  let changed=true;while(changed){changed=false;while(end>start&&/\s/.test(raw[end-1]))end--;const c=comments.find(([a,b])=>a>=start&&b===end);if(c){end=c[0];changed=true;}}
  const declaration=raw.slice(start,end),kind=m[3],name=m[4];let marker;
  if(kind==="theorem")marker=/:\=\s*by\b/.exec(declaration)?.index;
  else marker=declaration.indexOf(":=");
  if(marker==null||marker<0){const assignment=declaration.indexOf(":=");if(assignment>=0)marker=assignment;else{const p=declaration.indexOf("\n  |");marker=p>=0?p:declaration.indexOf(" where");if(marker<0)marker=declaration.length;}}
  const header=declaration.slice(0,marker).trimEnd();
  output.push({index:output.length,module,namespace,name,qualified_name:namespace+"."+name,kind,private:!!m[1],visibility:m[1]?"private":"public",source:pin,source_start_utf16:start,source_end_utf16:end,full_header:header,full_declaration:declaration,header_identity:H.textPin(header),declaration_identity:H.textPin(declaration),source_start_byte:H.textPin(raw.slice(0,start)).bytes,source_end_byte:H.textPin(raw.slice(0,end)).bytes});
 }
 return output;
}

function extractSDK(w,token,namespace,qualifiedName,H){
 const raw=w.full_source_utf8,esc=token.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const m=new RegExp("\\b(theorem|def|abbrev)\\s+"+esc+"(?=\\s|:|\\{)","g").exec(raw);if(!m)throw Error("SDK declaration "+token);
 let start=raw.lastIndexOf("\n",m.index)+1;
 for(;;){let end=start;while(end>0&&/\\s/.test(raw[end-1])&&raw[end-1]!=="\n")end--;const prevEnd=start-1,prevStart=raw.lastIndexOf("\n",prevEnd-1)+1;if(prevEnd<0)break;const line=raw.slice(prevStart,prevEnd).trim();if(line.startsWith("@[")&&line.endsWith("]"))start=prevStart;else break;}
 const tail=raw.slice(m.index+1),boundary=/\n(?=(?:@\[[^\n]*|(?:protected\s+|private\s+|noncomputable\s+)*(?:theorem|def|abbrev|instance|inductive|structure)\b|\/--|\/-!|--|end\b|namespace\b|section\b|variable\b|attribute\b))/g.exec(tail);
 let end=boundary?m.index+1+boundary.index:raw.length;while(end>start&&/\s/.test(raw[end-1]))end--;
 const full=raw.slice(start,end);let cut=full.indexOf(":=");if(cut<0){cut=full.indexOf("\n  |");if(cut<0)cut=full.length;}
 const header=full.slice(0,cut).trimEnd(),name=token;
 return{module:w.module,namespace,name,qualified_name:qualifiedName,kind:m[1],source:w.source,source_start_utf16:start,source_end_utf16:end,full_header:header,full_declaration:full,header_identity:H.textPin(header),declaration_identity:H.textPin(full),source_start_byte:H.textPin(raw.slice(0,start)).bytes,source_end_byte:H.textPin(raw.slice(0,end)).bytes,official_url:w.official_url??"https://github.com/leanprover/lean4/blob/v4.19.0/src/"+w.module.replaceAll(".","/")+".lean",qualification:"Exact official Lean v4.19.0 full declaration, including leading attributes."};
}

function verifyZeroRightPeer(D,H,parse,extractSDK) {
 const a=D.API,c=D.CLOSURE,source=D.source.raw,driver=D.driver.raw,checks=[];
 const eq=H.equal, ck=(label,ok,details)=>{const r={label,ok:!!ok};if(!ok&&details!==undefined)r.details=details;checks.push(r);};
 const norm=s=>s.replace(/\s+/g," ").trim();
 const imp=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 const audits=s=>[...s.matchAll(/^#print axioms\s+([^\s]+)/gm)].map(m=>m[1]);
 const doc=p=>JSON.parse(D.raws[p.git_blob]);
 const pin=(label,p,raw)=>ck(label,typeof raw==="string"&&eq(H.textPin(raw),p));
 const sourceDecls=parse(source,a.subject.module,a.subject.namespace,D.source.pin,H);
 const publicDecls=sourceDecls.filter(r=>!r.private);
 const sourceType=r=>{
  const tail=r.full_header.replace(new RegExp("^theorem\\s+"+r.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\s*"),"");
  let dep=0,at=-1;
  for(let i=0;i<tail.length;i++){const ch=tail[i];if("({[⟨".includes(ch))dep++;else if(")}]⟩".includes(ch))dep--;else if(ch===":"&&dep===0){at=i;break;}}
  if(at<0)throw Error("public header colon "+r.name);
  return "∀ "+tail.slice(0,at).trim()+", "+tail.slice(at+1).trim();
 };
 pin("subject.source",a.subject.source,source);pin("subject.driver",a.subject.driver,driver);
 ck("API whole source",a.whole_source_utf8===source);
 ck("API whole driver",a.complete_public_type_driver.whole_utf8===driver);
 ck("driver source pin",eq(a.complete_public_type_driver.source,D.driver.pin));
 ck("exact module import",eq(imp(driver),[a.subject.module]));
 ck("own declaration count",sourceDecls.length===a.counts.own_declarations);
 ck("public declaration count",publicDecls.length===3&&publicDecls.length===a.counts.public_types);
 ck("private declaration count",sourceDecls.filter(x=>x.private).length===a.counts.private_declarations);
 ck("no structures",!sourceDecls.some(r=>r.kind==="structure")&&a.counts.structures===0);
 ck("source audit order",eq(audits(source),a.ordered_audits));
 ck("driver audit order",eq(audits(driver),a.ordered_audits));
 ck("API source audit order",eq(a.source_ordered_audits,a.ordered_audits));
 ck("public type order",eq(publicDecls.map(x=>x.qualified_name),a.public_type_order));
 ck("public audits exhaustive",eq(publicDecls.map(x=>x.qualified_name),a.ordered_audits));
 ck("no admissions or evaluator",!/\b(?:sorry|admit|native_decide)\b|^#eval\b/m.test(source+"\n"+driver));
 ck("no unsupported by_contra tactic",!/^\s*by_contra\b/m.test(source));
 const declar=doc(a.declaration_document),types=doc(a.public_type_document),contracts=doc(a.contract_document),sdk=doc(a.standard_library_reuse.document),add=doc(a.whole_addition_inverse),reuse=doc(a.reuse);
 ck("declaration document mirror",eq(declar.declarations,a.own_declarations));
 ck("type document mirror",eq(types.types,a.public_types));
 ck("whole type driver",types.whole_driver_utf8===driver);
 ck("type document audits",eq(types.ordered_qualified_audits,a.ordered_audits));
 ck("project contract mirror",eq(contracts.contracts,a.direct_defining_contracts));
 ck("SDK contract mirror",eq(sdk.contracts,a.standard_library_reuse.complete_contracts));
 for(let i=0;i<sourceDecls.length;i++){
  const r=sourceDecls[i],q=a.own_declarations[i];
  ck("own "+i+" name/order",r.name===q?.name&&r.private===q.private);
  for(const k of ["full_header","full_declaration","source_start_utf16","source_end_utf16","source_start_byte","source_end_byte","header_identity","declaration_identity"])ck("own "+i+" "+k,eq(r[k],q?.[k]));
 }
 const examples=[...driver.matchAll(/^example\s*:/gm)].map(m=>m.index),auditAt=driver.indexOf("#print axioms");
 ck("complete example count",examples.length===3);
 for(let i=0;i<publicDecls.length;i++){
  const r=publicDecls[i],t=a.public_types[i],end=i+1<examples.length?examples[i+1]:auditAt,example=driver.slice(examples[i],end).trim();
  ck("type "+i+" full source header",t.full_source_header===r.full_header);
  ck("type "+i+" all quantified parameters",norm(sourceType(r))===norm(t.full_public_type));
  ck("type "+i+" exact example",t.full_imported_example===example);
  const z=example.lastIndexOf(":=");
  ck("type "+i+" exact imported conclusion",norm(example.slice(0,z).replace(/^example\s*:/,""))===norm(t.full_public_type));
  ck("type "+i+" exact imported theorem",norm(example.slice(z+2))==="@"+r.qualified_name);
  ck("type "+i+" source extent",t.source_start_utf16===r.source_start_utf16&&t.source_end_utf16===r.source_end_utf16);
  ck("type "+i+" driver extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===example);
  pin("type "+i+" header hash",t.header_identity,t.full_source_header);
  pin("type "+i+" type hash",t.type_identity,t.full_public_type);
  pin("type "+i+" example hash",t.example_identity,t.full_imported_example);
  ck("type "+i+" exact audit command",t.audit_command==="#print axioms "+r.qualified_name);
 }
 for(const [tag,p]of Object.entries({declarations:a.declaration_document,types:a.public_type_document,contracts:a.contract_document,SDK:a.standard_library_reuse.document,closure:a.complete_source_closure,addition:a.whole_addition_inverse,reuse:a.reuse}))pin("document "+tag,p,D.raws[p.git_blob]);
 ck("full source addition",add.before.source_utf8===""&&add.after.source_utf8===source);
 ck("full driver addition",add.before.driver_utf8===""&&add.after.driver_utf8===driver);
 ck("addition subject source",eq(add.subject.source,D.source.pin));
 ck("addition subject driver",eq(add.subject.driver,D.driver.pin));
 const byModule=new Map(c.nodes.map(n=>[n.module,n]));
 ck("closure unique modules",byModule.size===c.nodes.length);
 ck("closure root",c.root===a.subject.module);
 ck("closure own source",eq(byModule.get(c.root)?.source,D.source.pin));
 const historical=D.authority143.providers,current=D.authority145.providers;
 ck("actual145 provider count",current.length===145);
 ck("actual143 provider count",historical.length===143);
 ck("all143 retained provider rows literal",eq(current.slice(0,143),historical));
 const qualifiedCurrent=[];
 let oldQualified=0,oldPending=0;
 for(const n of c.nodes){
  const raw=D.raws[n.source.git_blob];
  pin("closure "+n.module+" whole source",n.source,raw);
  ck("closure "+n.module+" embedded source",raw===n.full_source_utf8);
  ck("closure "+n.module+" actual imports",eq(imp(raw),n.imports));
  const old=historical.find(p=>p.module===n.module&&eq(p.source,n.source));
  const cur=current.find(p=>p.module===n.module&&eq(p.source,n.source));
  if(n.module===c.root)ck("own remains uncompiled",n.object===null&&/OWN_SOURCE_ONLY/.test(n.status));
  else if(old){
   oldQualified++;
   ck("qualified "+n.module+" object",eq(n.object,old.object));
   ck("qualified "+n.module+" original scope",eq(n.qualification.complete_original_scope,old));
   ck("qualified "+n.module+" locator",eq(n.qualification.authority,D.authority143Pin)&&eq(n.qualification.path,["providers",historical.indexOf(old)]));
  }else{
   oldPending++;
   ck("pending "+n.module+" no object credit",n.object===null);
   ck("pending "+n.module+" exact current source",a.current_parent_bindings.some(p=>p.module===n.module&&eq(p.source,n.source)));
  }
  if(cur)qualifiedCurrent.push({module:n.module,source:n.source,object:cur.object,qualification:{document:D.authority145Pin,path:["providers",current.indexOf(cur)]}});
 }
 ck("historical qualified count",oldQualified===a.counts.qualified_providers&&oldQualified===c.counts.qualified_imported);
 ck("historical pending count",oldPending===a.counts.pending_parents&&oldPending===c.counts.pending_imported);
 ck("full graph count",c.nodes.length===a.counts.closure_modules&&c.nodes.length===c.counts.project_modules);
 const edges=c.nodes.flatMap(n=>n.imports.filter(x=>x.startsWith("P196.")).map(to=>({from:n.module,to}))),std=c.nodes.flatMap(n=>n.imports.filter(x=>!x.startsWith("P196.")).map(to=>({from:n.module,to})));
 ck("literal project import graph",eq(edges,c.edges));
 ck("literal SDK import graph",eq(std,c.standard_edges));
 const order=new Map(c.topological_order.map((m,i)=>[m,i]));
 ck("topology complete",order.size===byModule.size&&[...byModule.keys()].every(m=>order.has(m)));
 for(const e of edges)ck("topology "+e.from+" -> "+e.to,order.has(e.to)&&order.get(e.to)<order.get(e.from));
 const seen=new Set(),visit=m=>{if(seen.has(m))return;seen.add(m);for(const t of byModule.get(m)?.imports||[])if(t.startsWith("P196."))visit(t);};visit(c.root);
 ck("closure no unused or absent project node",eq([...seen].sort(),[...byModule.keys()].sort()));
 for(const w of contracts.whole_suppliers){
  pin("supplier "+w.module+" raw",w.source,D.raws[w.source.git_blob]);
  ck("supplier "+w.module+" full text",w.full_source_utf8===D.raws[w.source.git_blob]);
  ck("supplier "+w.module+" current source",eq(byModule.get(w.module)?.source,w.source));
 }
 for(const [i,r]of contracts.contracts.entries()){
  const w=contracts.whole_suppliers.find(w=>w.module===r.module&&eq(w.source,r.source)),raw=w?.full_source_utf8;
  ck("project "+i+" owner",typeof raw==="string"&&eq(byModule.get(r.module)?.source,r.source));
  if(typeof raw!=="string")continue;
  ck("project "+i+" full extent",raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck("project "+i+" byte extent",H.textPin(raw.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(raw.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
  pin("project "+i+" full header hash",r.header_identity,r.full_header);pin("project "+i+" full declaration hash",r.declaration_identity,r.full_declaration);
  const p=parse(raw,r.module,r.namespace,r.source,H).find(q=>q.name===r.name);
  ck("project "+i+" independent full header",p?.full_header===r.full_header);
  ck("project "+i+" independent full declaration",p?.full_declaration.split(/\n(?=instance\b)/)[0].trimEnd()===r.full_declaration);
  ck("project "+i+" private visibility",p?.private===r.private);
  if(r.private)ck("project "+i+" no imported private invocation",!source.includes(r.qualified_name));
 }
 for(const w of sdk.whole_sources){
  pin("SDK whole "+w.module,w.source,D.raws[w.source.git_blob]);
  ck("SDK "+w.module+" full text",w.full_source_utf8===D.raws[w.source.git_blob]);
  ck("SDK "+w.module+" official fixed release",["https://github.com/leanprover/lean4/blob/v4.19.0/src/","https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/"].some(base=>w.official_url===base+w.module.replaceAll(".","/")+".lean"));
 }
 for(const [i,r]of sdk.contracts.entries()){
  const w=sdk.whole_sources.find(w=>w.module===r.module&&eq(w.source,r.source)),raw=w?.full_source_utf8;
  ck("SDK "+i+" defining owner",typeof raw==="string");
  if(typeof raw!=="string")continue;
  ck("SDK "+i+" literal full declaration",raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck("SDK "+i+" byte extent",H.textPin(raw.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(raw.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
  pin("SDK "+i+" header hash",r.header_identity,r.full_header);pin("SDK "+i+" declaration hash",r.declaration_identity,r.full_declaration);
  let x;try{const token=/\b(?:theorem|def|abbrev)\s+([^\s:{]+)/.exec(r.full_header)?.[1];x=extractSDK(w,token,r.namespace,r.qualified_name,H);}catch(e){ck("SDK "+i+" independent extraction",false,String(e));continue;}
  ck("SDK "+i+" complete header with attributes",x.full_header===r.full_header,{name:r.qualified_name,expected:x.full_header,actual:r.full_header});
  ck("SDK "+i+" complete declaration",x.full_declaration===r.full_declaration,{name:r.qualified_name});
 }
 for(const [i,r]of reuse.literal_private_adapters.entries()){
  const raw=D.raws[r.donor.source.git_blob],other=raw?.slice(r.donor.start_utf16,r.donor.end_utf16),own=source.slice(r.consumer.start_utf16,r.consumer.end_utf16);
  ck("adapter "+i+" exact defining donor",other===r.donor.full_declaration);
  ck("adapter "+i+" exact local declaration",own===other);
  pin("adapter "+i+" donor hash",r.donor.declaration_identity,other);
  pin("adapter "+i+" own hash",r.consumer.declaration_identity,own);
  ck("adapter "+i+" private local owner",sourceDecls.some(x=>x.private&&x.name===r.name&&x.full_declaration===own));
 }
 const parentJoins=[];
 for(const p of a.current_parent_bindings){
  const pa=doc(p.API),ps=pa.subject;
  ck("parent "+p.module+" source",eq(ps.source,p.source));
  ck("parent "+p.module+" driver",eq(ps.driver,p.driver));
  if(p.peer){
   const pr=doc(p.peer);
   ck("parent "+p.module+" peer source",eq(pr.subject.source,p.source));
   ck("parent "+p.module+" peer driver",eq(pr.subject.driver,p.driver));
   ck("parent "+p.module+" peer API",eq(pr.subject.API,p.API));
   ck("parent "+p.module+" closed findings",pr.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&Array.isArray(pr.findings)&&pr.findings.length===0);
   parentJoins.push({module:p.module,source:p.source,driver:p.driver,API:p.API,peer:p.peer});
  }else{
   ck("sole provisional parent is Normal",D.role==="edge"&&p.module==="P196.OriginalMotifZeroRightNormalForm"&&p.API.git_blob===D.normalAPI.git_blob);
   parentJoins.push({module:p.module,source:p.source,driver:p.driver,API:p.API,peer:null,scope:"Same review pair; final Normal peer binds additively before Edge release."});
  }
 }
 ck("project count",contracts.contracts.length===a.counts.project_contracts);
 ck("whole supplier count",contracts.whole_suppliers.length===a.counts.whole_project_suppliers);
 ck("SDK count",sdk.contracts.length===a.counts.standard_contracts);
 ck("whole SDK count",sdk.whole_sources.length===a.counts.whole_standard_suppliers);
 const placements=[...D.MAP.placements,...D.APPEND.placements],paths=new Set();
 for(const [i,p]of placements.entries()){
  ck("delivery "+i+" unique ordinary path",!paths.has(p.path)&&p.path.startsWith(D.MAP.prefix+"/")&&!p.path.includes(".."));
  paths.add(p.path);pin("delivery "+i+" full readback",p.pin,D.raws[p.pin.git_blob]);
 }
 ck("author map source",eq(D.MAP.subject.source,D.source.pin));
 ck("author map driver",eq(D.MAP.subject.driver,D.driver.pin));
 ck("author map API",eq(D.MAP.API,D.APIpin));
 ck("append exact main map",eq(D.APPEND.MAP,D.MAPpin));
 return {schema:"P196_FRONTIER_ZERO_RIGHT_INDEPENDENT_STATIC_CHECKS_V1",role:D.role,subject:{source:D.source.pin,driver:D.driver.pin,API:D.APIpin},comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok),checks,current_qualified:qualifiedCurrent,current_pending_modules:c.nodes.filter(n=>n.module!==c.root&&!qualifiedCurrent.some(q=>q.module===n.module)).map(n=>n.module),parent_joins:parentJoins,native_invocations:0,source_invocations:0,imported_type_invocations:0,original_endpoint_requests:0,ref_mutations:0};
}

function verifyPacket(descriptor, raws) {
 const read=p=>JSON.parse(raws[p.git_blob]);
 const D={role:descriptor.role,API:read(descriptor.API),APIpin:descriptor.API,CLOSURE:read(descriptor.closure),
 source:{raw:raws[descriptor.source.git_blob],pin:descriptor.source},driver:{raw:raws[descriptor.driver.git_blob],pin:descriptor.driver},
 MAP:read(descriptor.author_MAP),MAPpin:descriptor.author_MAP,APPEND:read(descriptor.author_APPEND),raws,
 authority143:read(descriptor.historical143),authority143Pin:descriptor.historical143,
 authority145:read(descriptor.current145),authority145Pin:descriptor.current145,normalAPI:descriptor.Normal_API};
 return verifyZeroRightPeer(D,{textPin,equal},parseLeanDeclarations,extractSDK);
}

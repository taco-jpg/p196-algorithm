
function utf8(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function padded(a){const b=a.slice(),n=a.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);return b;}
function hex(words){return words.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(a){const p=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,q;if(i<20){f=(b&c)|(~b&d);q=0x5a827999;}else if(i<40){f=b^c^d;q=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);q=0x8f1bbcdc;}else{f=b^c^d;q=0xca62c1d6;}const t=(rol(a,5)+f+e+q+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}h[0]=(h[0]+a)|0;h[1]=(h[1]+b)|0;h[2]=(h[2]+c)|0;h[3]=(h[3]+d)|0;h[4]=(h[4]+e)|0;}return hex(h);}
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],p=padded(a),ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ro(x,7)^ro(x,18)^(x>>>3))+w[i-16]+(ro(y,17)^ro(y,19)^(y>>>10))+w[i-7])|0;}let [a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])|0;}return hex(h);}
function textPin(raw){const b=utf8(raw);return{git_blob:sha1(utf8("blob "+b.length+"\0").concat(b)),bytes:b.length,sha256:sha256(b)};}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object"){const o={};for(const k of Object.keys(v).sort())o[k]=canon(v[k]);return o;}return v;}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}

function verifySaturationPacket(x) {
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass,actual=null,expected=null)=>checks.push({id,pass:!!pass,actual,expected});
 const checkPin=(id,raw,pin)=>check(id,eq(textPin(raw),pin),textPin(raw),pin);
 const norm=s=>s.replace(/\s+/g," ").trim();
 checkPin("source.identity",x.source,x.subject.source);
 checkPin("driver.identity",x.driver,x.subject.driver);
 check("source.declarations.count",x.declarations.declarations.length===10);
 check("source.public.count",x.declarations.declarations.filter(d=>!d.private).length===3);
 check("types.count",x.types.types.length===3);
 check("driver.examples.count",(x.driver.match(/^example\b/gm)||[]).length===3);
 check("source.audits.count",(x.source.match(/^#print axioms /gm)||[]).length===3);
 check("driver.audits.count",(x.driver.match(/^#print axioms /gm)||[]).length===3);
 check("source.forbidden.tokens.absent",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b)/.test(x.source));
 check("driver.forbidden.tokens.absent",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b)/.test(x.driver));
 for(const d of x.declarations.declarations){
  check("declaration."+d.index+".slice",x.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  check("declaration."+d.index+".header",d.full_declaration.startsWith(d.full_header));
  checkPin("declaration."+d.index+".header.identity",d.full_header,d.header_identity);
  checkPin("declaration."+d.index+".body.identity",d.full_declaration,d.declaration_identity);
  check("declaration."+d.index+".owner",eq(d.source,x.subject.source));
 }
 for(const t of x.types.types){
  const d=x.declarations.declarations.find(d=>d.qualified_name===t.qualified_name);
  check("type."+t.index+".own.header",d?.full_header===t.full_header);
  check("type."+t.index+".source",eq(t.source,x.subject.source));
  check("type."+t.index+".example",x.driver.includes(t.complete_example));
  checkPin("type."+t.index+".example.identity",t.complete_example,t.example_identity);
  check("type."+t.index+".source.audit",x.source.includes("#print axioms "+d.name+"\n"));
  check("type."+t.index+".driver.audit",x.driver.includes("#print axioms "+t.qualified_name+"\n"));
  check("type."+t.index+".finite.premises",!t.full_header.includes("ActualProfile")&&!t.full_header.includes("hLow"));
  const body=t.full_header.replace(/^theorem\s+\S+/,"").trim();
  let depth=0,split=-1;
  for(let i=0;i<body.length;i++){if("([{".includes(body[i]))depth++;if(")]}".includes(body[i]))depth--;if(depth===0&&body[i]===":"){split=i;break;}}
  check("type."+t.index+".complete.quantified.example",norm(t.complete_example)===norm("example : ∀ "+body.slice(0,split).trim()+", "+body.slice(split+1).trim()+" := "+d.name));
 }
 const donor=x.contracts.contracts.find(c=>c.module==="P196.CarrySwitchOriginalSuppliedPeriodicTail"&&c.name==="realizes_fits");
 const own=x.declarations.declarations.find(d=>d.name==="realizes_fits");
 check("private.realizes_fits.literal",own.full_declaration===donor.full_declaration);
 const byModule=new Map(x.contracts.whole_sources.map(w=>[w.module,w]));
 for(const [i,w]of x.contracts.whole_sources.entries())checkPin("project.whole."+i,w.full_source_utf8,w.source);
 for(const r of x.contracts.contracts){
  const w=byModule.get(r.module);
  check("contract."+r.index+".owner",!!w&&eq(r.source,w.source));
  check("contract."+r.index+".slice",w?.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  check("contract."+r.index+".header",r.full_declaration.startsWith(r.full_header));
  checkPin("contract."+r.index+".header.identity",r.full_header,r.header_identity);
  checkPin("contract."+r.index+".body.identity",r.index<26?r.full_declaration:r.full_declaration+"\n",r.declaration_identity);
 }
 const stdBy=new Map(x.standard.whole_sources.map(w=>[w.source.git_blob,w]));
 for(const[i,w]of x.standard.whole_sources.entries())checkPin("sdk.whole."+i,w.full_source_utf8,w.source);
 for(const r of x.standard.contracts){
  const w=stdBy.get(r.source.git_blob);
  check("sdk."+r.index+".slice",w?.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  check("sdk."+r.index+".complete.theorem",/\b(?:theorem|def|abbrev)\b/.test(r.full_header)&&r.full_declaration.startsWith(r.full_header));
  checkPin("sdk."+r.index+".header.identity",r.full_header,r.header_identity);
  checkPin("sdk."+r.index+".body.identity",r.full_declaration+"\n",r.declaration_identity);
 }
 const nodes=x.closure.nodes,indices=new Map(nodes.map(n=>[n.module,n.index]));
 check("graph.count",nodes.length===85);
 check("graph.unique",indices.size===nodes.length);
 check("graph.qualified.count",nodes.filter(n=>n.qualified_provider).length===79);
 check("graph.archived.pending.count",nodes.filter(n=>n.status.startsWith("EXISTING_SATURATION")).length===4);
 check("graph.native.held",x.closure.native_eligible===false);
 for(const n of nodes){
  check("graph."+n.index+".order",x.closure.topological_order[n.index]===n.module);
  if(n.qualified_provider){
   const pos=n.qualified_provider.path[1],r=x.current106.providers[pos];
   check("graph."+n.index+".provider.module",r?.module===n.module);
   check("graph."+n.index+".provider.source",eq(r?.source,n.source));
   check("graph."+n.index+".provider.scope",eq(r,n.original_scope_row));
   check("graph."+n.index+".provider.imports",eq(r.imports,n.imports));
  }
  for(const m of n.imports.filter(m=>m.startsWith("P196.")))check("graph.edge."+n.module+"."+m,indices.has(m)&&indices.get(m)<n.index);
 }
 const imports=raw=>[...raw.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
 check("own.imports",eq(imports(x.source),nodes.find(n=>n.module===x.subject.module).imports));
 check("driver.import",eq(imports(x.driver),[x.subject.module]));
 check("parity.peer.subject.source",eq(x.parityPeer.subject.source,x.parityAPI.subject.source));
 check("parity.peer.subject.driver",eq(x.parityPeer.subject.driver,x.parityAPI.subject.driver));
 check("parity.peer.status",x.parityPeer.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING");
 for(const f of x.addition.files){
  checkPin("addition."+f.kind+".before",f.before_utf8,f.before);
  checkPin("addition."+f.kind+".after",f.after_utf8,f.after);
  check("addition."+f.kind+".empty.before",f.before_utf8==="");
  check("addition."+f.kind+".current",f.after_utf8===x[f.kind]);
 }
 const inv=x.driverInverse;
 checkPin("driver.inverse.before",inv.before.whole_utf8,inv.before.pin);
 checkPin("driver.inverse.after",inv.after.whole_utf8,inv.after.pin);
 const region=inv.regions[0],before=inv.before.whole_utf8,after=inv.after.whole_utf8;
 check("driver.inverse.forward",before.slice(0,region.start_utf16)+region.after+before.slice(region.start_utf16+region.before.length)===after);
 check("driver.inverse.reverse",after.slice(0,region.start_utf16)+region.before+after.slice(region.start_utf16+region.after.length)===before);
 check("driver.inverse.source.unchanged",eq(inv.source_unchanged,x.subject.source));
 check("driver.inverse.example.suffix.literal",before.slice(before.indexOf("example :"))===after.slice(after.indexOf("example :")));
 return {schema:"P196_SATURATED_PERIOD_BOUND_AUTHOR_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_METADATA_ONLY":"FAIL_STATIC",comparisons:checks.length,failures:checks.filter(c=>!c.pass),checks,execution:{cloud_javascript_static:1,lean_source_invocations:0,imported_type_invocations:0,provider_replays:0,original_endpoint_requests:0}};
}

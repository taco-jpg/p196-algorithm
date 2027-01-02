function checkNinePrefix(d) {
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

const H={textPin,equal},records=[];
const ck=(id,pass)=>records.push({id,pass:!!pass});
const ex=(function(raw,declaredName){
 const esc=declaredName.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:@\\[[^\\n]*\\][ \\t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\\s+)*(?:theorem|def|structure|inductive|abbrev|axiom)\\s+"+esc+"(?=[\\s{(:])","gm");
 const m=re.exec(raw);if(!m)throw Error("declaration not found "+declaredName);
 let start=m.index;
 const prev=raw.slice(0,start),attrStart=prev.lastIndexOf("\n@[")+1;
 if(attrStart>0){const a=prev.slice(attrStart);let d=0,ended=-1,str=false;for(let i=1;i<a.length;i++){if(a[i]==='"'&&a[i-1]!=="\\"){str=!str;continue;}if(str)continue;if(a[i]==="[")d++;if(a[i]==="]"){d--;if(d===0){ended=i+1;break;}}}if(ended>0&&a.slice(ended).trim()==="")start=attrStart;}
 const rest=raw.slice(m.index+m[0].length);
 const bound=/\n(?:\/-|@\[|#print|end(?:\s|$)|namespace\s|section(?:\s|$)|(?:@\[[^\n]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|def|structure|inductive|abbrev|axiom|instance|class|opaque)\b)/.exec(rest);
 let end=bound?m.index+m[0].length+bound.index:raw.length;
 while(end>start&&/\s/.test(raw[end-1]))end--;
 const declaration=raw.slice(start,end);
 let depth=0,str=false,sep=-1;for(let i=0;i<declaration.length;i++){const ch=declaration[i];if(ch==='"'&&declaration[i-1]!=="\\"){str=!str;continue;}if(str)continue;if("([{".includes(ch))depth++;if(")]}".includes(ch))depth--;if(depth===0){if(declaration.slice(i,i+2)===":="){sep=i;break;}if(/\s/.test(declaration[i-1]||" ")&&declaration.slice(i,i+5)==="where"&&!/[A-Za-z0-9_]/.test(declaration[i+5]||"")){sep=i;break;}if(ch==="|"&&(i===0||/[\n ]/.test(declaration[i-1]))){sep=i;break;}}}
 if(sep<0)throw Error("header boundary "+declaredName);
 const header=declaration.slice(0,sep).trimEnd();
 return{source_start_utf16:start,source_end_utf16:end,source_start_byte:H.textPin(raw.slice(0,start)).bytes,source_end_byte:H.textPin(raw.slice(0,end)).bytes,full_header:header,full_declaration:declaration,header_identity:H.textPin(header),declaration_identity:H.textPin(declaration)};
});
const src=d.source.raw,drv=d.driver.raw;
ck("source exact full bytes",H.equal(H.textPin(src),d.source.pin));
ck("driver exact full bytes",H.equal(H.textPin(drv),d.driver.pin));
ck("single exact direct import",JSON.stringify([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.OriginalMotifNineRightDefect"]));
const names=[...src.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
ck("eighteen complete declarations",names.length===18&&H.equal(names,d.declarations.declarations.map(x=>x.name)));
for(const r of d.declarations.declarations){
 const actual=ex(src,r.name);
 ck("own whole declaration "+r.name,r.full_declaration===actual.full_declaration);
 ck("own complete header "+r.name,r.full_header===actual.full_header);
 ck("own extents "+r.name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>r[k]===actual[k]));
 ck("own hashes "+r.name,H.equal(r.header_identity,actual.header_identity)&&H.equal(r.declaration_identity,actual.declaration_identity));
 ck("own identity "+r.name,H.equal(r.source,d.source.pin));
}
const pub=d.declarations.declarations.filter(x=>!x.private);
ck("three public types",pub.length===3&&d.types.types.length===3);
function typeOf(header,name){
 const s=header.replace(new RegExp("^theorem "+name+"\\s*"),"");let depth=0,at=-1;
 for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]===":"&&depth===0){at=i;break;}}
 if(at<0)return "";
 return "∀ "+s.slice(0,at).trimEnd()+", "+s.slice(at+1).trimStart();
}
const flat=s=>s.replace(/\s+/g,"");
for(const t of d.types.types){
 const r=pub.find(r=>r.name===t.name);
 ck("full source type "+t.name,!!r&&t.complete_source_type===r.full_header);
 ck("quantified imported type "+t.name,!!r&&flat(typeOf(r.full_header,r.name))===flat(t.complete_imported_type));
 ck("complete example slice "+t.name,drv.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
 ck("type/example hashes "+t.name,H.equal(H.textPin(t.complete_imported_type),t.type_identity)&&H.equal(H.textPin(t.complete_imported_example),t.example_identity));
 ck("complete theorem RHS "+t.name,t.complete_imported_example.endsWith("@"+t.qualified_name));
 ck("type source identity "+t.name,H.equal(t.source,d.source.pin));
}
const audit=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
ck("source driver API audit order",H.equal(audit(src),d.types.ordered_axiom_audits)&&H.equal(audit(drv),d.types.ordered_axiom_audits));
ck("three fully qualified audits",audit(src).length===3&&audit(src).every(n=>n.startsWith(d.module+".")));
ck("no proof escapes",!/^\s*(?:axiom|unsafe|partial)\b|\b(?:sorry|admit|native_decide)\b/m.test(src));
const providers=d.providers.providers;
ck("current164 count",providers.length===164&&d.providers.counts.providers===164);
ck("first163 provider rows literal",H.equal(providers.slice(0,163),d.priorProviders.providers));
for(const n of d.closure.nodes){
 ck("closure whole source "+n.module,H.equal(H.textPin(n.full_source_utf8),n.source));
 ck("closure actual imports "+n.module,H.equal([...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(m=>m[1]),n.imports));
 if(n.module===d.module){ck("own cone node source",H.equal(n.source,d.source.pin)&&n.full_source_utf8===src);ck("own cone no admission",n.object===null&&n.qualification===null);continue;}
 if(n.qualification.path){
  const i=providers.findIndex(r=>r.module===n.module),r=providers[i];
  ck("provider index "+n.module,i>=0&&H.equal(n.qualification.path,["providers",i]));
  ck("provider authority "+n.module,H.equal(n.qualification.authority,d.authority.providers));
  ck("provider full retained scope "+n.module,H.equal(n.qualification.complete_original_scope,r));
  ck("provider source object "+n.module,H.equal(n.source,r.source)&&H.equal(n.object,r.object));
 }else{
  ck("sole current pending parent",n.module==="P196.OriginalMotifNineRightDefect");
  ck("pending source API peer",H.equal(n.source,d.pending.source)&&H.equal(n.qualification.API,d.pending.API)&&H.equal(n.qualification.source_peer,d.pending.peer));
  ck("pending has no object",n.object===null);
 }
}
ck("exact closure count",d.closure.nodes.length===26&&d.closure.counts.qualified_parents===24&&d.closure.counts.pending_parents===1);
const cm=new Map(d.closure.nodes.map(n=>[n.module,n]));
for(const n of d.closure.nodes)for(const im of n.imports)ck("exact import edge "+n.module+" -> "+im,im.startsWith("P196.")?cm.has(im)&&d.closure.edges.some(e=>e.from===n.module&&e.to===im):d.closure.standard_edges.some(e=>e.from===n.module&&e.to===im));
for(const w of d.contracts.whole_sources)ck("whole project owner "+w.module,H.equal(H.textPin(w.full_source_utf8),w.source));
for(const r of d.contracts.contracts){
 const w=d.contracts.whole_sources.find(w=>w.module===r.module),n=cm.get(r.module),actual=ex(w.full_source_utf8,r.name);
 ck("project public visibility "+r.qualified_name,!r.private&&r.visibility==="PUBLIC_IMPORTED");
 ck("project complete declaration "+r.qualified_name,r.full_declaration===actual.full_declaration);
 ck("project full header "+r.qualified_name,r.full_header===actual.full_header);
 ck("project extents "+r.qualified_name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>r[k]===actual[k]));
 ck("project hashes "+r.qualified_name,H.equal(r.header_identity,actual.header_identity)&&H.equal(r.declaration_identity,actual.declaration_identity));
 ck("project current owner "+r.qualified_name,!!n&&H.equal(r.source,n.source));
 const q=n.qualification;
 ck("project exact qualification "+r.qualified_name,q.path?H.equal(r.current_qualification,{authority:d.authority.providers,path:q.path}):H.equal(r.current_qualification,q));
}
for(const w of d.SDK.whole_sources)ck("whole official SDK "+w.module,H.equal(H.textPin(w.full_source_utf8),w.source)&&w.official_url.includes("leanprover/lean4")&&w.official_url.includes("v4.19.0"));
for(const r of d.SDK.contracts){
 const w=d.SDK.whole_sources.find(w=>w.module===r.module),actual=ex(w.full_source_utf8,r.name);
 ck("SDK full declaration "+r.qualified_name,r.full_declaration===actual.full_declaration);
 ck("SDK complete attributed header "+r.qualified_name,r.full_header===actual.full_header);
 ck("SDK extents "+r.qualified_name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>r[k]===actual[k]));
 ck("SDK hashes "+r.qualified_name,H.equal(r.header_identity,actual.header_identity)&&H.equal(r.declaration_identity,actual.declaration_identity));
}
for(const r of d.reuse.records){
 const w=d.reuse.whole_sources.find(w=>w.module===r.donor_module),a=ex(src,r.name),b=ex(w.full_source_utf8,r.name);
 ck("reuse whole donor "+r.name,H.equal(H.textPin(w.full_source_utf8),r.donor_source));
 ck("literal complete proof "+r.name,a.full_declaration===b.full_declaration);
 ck("reuse own donor extents "+r.name,H.equal(a,r.own_complete_declaration)&&H.equal(b,r.donor_complete_declaration));
 ck("private copy not import "+r.name,r.imported===false&&r.whole_declaration_literal===true);
}
ck("twelve literal copied declarations",d.reuse.records.length===12);
ck("whole source addition",d.addition.source.full_before_utf8===""&&d.addition.source.full_after_utf8===src&&H.equal(d.addition.source.after,d.source.pin));
ck("whole driver addition",d.addition.driver.full_before_utf8===""&&d.addition.driver.full_after_utf8===drv&&H.equal(d.addition.driver.after,d.driver.pin));
ck("retained complete same-left hypotheses",pub[1].full_header.includes("(hleft : a.left = c.left)")&&pub[2].full_header.includes("(hleft : (f 0).left = (g 0).left)"));
ck("retained both full frame returns",pub[2].full_header.includes("(hfreturn : f p = f 0)")&&pub[2].full_header.includes("(hgreturn : g q = g 0)"));
return {schema:"P196_NINE_PREFIX_DETERMINISM_STATIC_CHECKS_V1",status:records.every(x=>x.pass)?"STATIC_COMPARISONS_CLOSED":"STATIC_FINDINGS",scope:"Pure full-byte, source/type/contract/closure comparisons. No Lean elaboration or kernel qualification.",subject:{source:d.source.pin,driver:d.driver.pin},comparisons:records.length,findings:records.filter(x=>!x.pass),records,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,grid_evaluations:0,ref_mutations:0};
}

function reviewNinePrefixRoot(d,A,W,H){
 const r=checkNinePrefix(d),base=r.comparisons,eq=(id,a,b)=>r.records.push({id:"ROOT "+id,pass:H.equal(a,b)}),ck=(id,v)=>eq(id,!!v,true);
 for(const[k,w]of Object.entries(W))if(w.raw&&w.pin)eq("whole input "+k,H.textPin(w.raw),w.pin);
 eq("API source",A.subject.source,d.source.pin);eq("API driver",A.subject.driver,d.driver.pin);
 eq("complete source",A.subject.full_source_utf8,d.source.raw);eq("complete driver",A.subject.full_driver_utf8,d.driver.raw);
 eq("embedded declarations",A.own_declarations,d.declarations.declarations);eq("embedded public types",A.public_types,d.types.types);
 eq("embedded project contracts",A.direct_defining_contracts,d.contracts.contracts);eq("driver text",A.complete_public_type_driver,d.driver.raw);
 eq("audit order",A.ordered_axiom_audits,d.types.ordered_axiom_audits);
 for(const[k,n]of [["complete_declarations","DECLARATIONS"],["used_defining_contracts","CONTRACTS"],["standard_library_contracts","SDK"],["dependency_closure","CLOSURE"]])eq("metadata locator "+k,A[k].document,W[n].pin);
 for(const[k,n]of [["full_type_packet","TYPES"],["whole_addition","ADDITION"],["literal_reuse","REUSE"],["current_qualification","qualification"],["source_packet","packet"]])eq("metadata pin "+k,A[k],W[n].pin);
 eq("author checker",A.static_checks.checker,W.checker.pin);eq("author inputs",A.static_checks.inputs,W.inputs.pin);
 eq("whole current authority",A.current_authority,d.authority);
 const q=W.qualification.data;
 eq("qualification current authority",q.current_authority,d.authority);eq("qualification count",q.counts,{modules:26,qualified_parents:24,pending_parents:1,own:1});
 for(const row of q.qualified_parent_rows){const i=d.providers.providers.findIndex(p=>p.module===row.module);eq("retained provider "+row.module,row.complete_original_scope,d.providers.providers[i]);eq("provider index "+row.module,row.path,["providers",i]);}
 eq("one pending owner",q.pending_parent_rows.length,1);
 eq("pending reviewed source",W.pendingAPI.data.subject.source,d.pending.source);eq("pending peer source",W.pendingPeer.data.subject.source,d.pending.source);eq("pending peer API",W.pendingPeer.data.subject.API,d.pending.API);eq("pending findings",W.pendingPeer.data.findings,[]);
 ck("pending source explicitly unentered in prior failed run",W.zeroEntry.data.source_dispositions.some(z=>H.equal(z.source,d.pending.source)&&z.status==="EXPLICIT_UNINVOKED"&&z.consumed===false));
 const p=W.packet.data,inv=W.packetInverse.data,pub=d.declarations.declarations.filter(z=>!z.private);
 eq("packet complete source",p.full_source_utf8,d.source.raw);eq("packet complete driver",p.complete_public_type_driver,d.driver.raw);eq("packet source",p.source,d.source.pin);eq("packet driver",p.driver,d.driver.pin);eq("packet audit order",p.ordered_axiom_audits,d.types.ordered_axiom_audits);
 for(const row of p.public_declarations){const decl=pub.find(v=>v.name===row.name);eq("packet whole public declaration "+row.name,row.full_declaration,decl.full_declaration);eq("packet full public header "+row.name,row.full_header,decl.full_header);eq("packet actual byte extents "+row.name,[row.start_byte,row.end_byte],[H.textPin(d.source.raw.slice(0,decl.source_start_utf16)).bytes,H.textPin(d.source.raw.slice(0,decl.source_end_utf16)).bytes]);eq("packet declaration hash "+row.name,row.complete_declaration_identity,H.textPin(decl.full_declaration));}
 eq("whole metadata before",H.textPin(inv.full_before_utf8),inv.before);eq("whole metadata after",H.textPin(inv.full_after_utf8),inv.after);eq("metadata after current packet",inv.after,W.packet.pin);eq("metadata source unchanged",inv.source,d.source.pin);eq("metadata driver unchanged",inv.driver,d.driver.pin);eq("no source changes",inv.source_changes,0);
 eq("full public names",pub.map(v=>v.name),["nine_prefix_determines_carries","nine_same_left_same_prefix","returned_nine_same_left_same_schedule"]);
 for(const s of ["e.port.low =","e.port.high = 1 - e.port.low","a.left.reverse.getD j 0","e.overflow ="])ck("exact quotient endpoint "+s,pub[0].full_header.includes(s));
 for(const s of ["(hleft : a.left = c.left)","e.overflow = v.overflow","e.port = v.port","e.outLeft = v.outLeft"])ck("same literal prefix "+s,pub[1].full_header.includes(s));
 for(const s of ["(p q : Nat) (hp : 0 < p) (hq : 0 < q)","(hfreturn : f p = f 0) (hgreturn : g q = g 0)","(hleft : (f 0).left = (g 0).left)","n ≤ p → n ≤ q","(hnp : n < p) (hnq : n < q)"])ck("complete common horizon "+s,pub[2].full_header.includes(s));
 ck("no forced equal periods",!pub[2].full_header.includes("p = q"));
 eq("counts",[A.counts.declarations,A.counts.full_public_types,A.counts.axiom_audits,A.counts.qualified_parents,A.counts.pending_parents,A.counts.source_bytes,A.counts.driver_bytes],[18,3,3,24,1,12683,2150]);
 r.schema="P196_NINE_PREFIX_DETERMINISM_ROOT_CHECKS_V1";r.comparisons=r.records.length;r.independent_root_checks=r.comparisons-base;r.findings=r.records.filter(z=>!z.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";return r;
}

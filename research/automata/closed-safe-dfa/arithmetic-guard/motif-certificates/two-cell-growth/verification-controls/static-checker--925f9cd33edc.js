
function utf8(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function padded(a){const b=a.slice(),n=a.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);return b;}
function hex(words){return words.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(a){const p=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,q;if(i<20){f=(b&c)|(~b&d);q=0x5a827999;}else if(i<40){f=b^c^d;q=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);q=0x8f1bbcdc;}else{f=b^c^d;q=0xca62c1d6;}const t=(rol(a,5)+f+e+q+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}h[0]=(h[0]+a)|0;h[1]=(h[1]+b)|0;h[2]=(h[2]+c)|0;h[3]=(h[3]+d)|0;h[4]=(h[4]+e)|0;}return hex(h);}
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],p=padded(a),ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ro(x,7)^ro(x,18)^(x>>>3))+w[i-16]+(ro(y,17)^ro(y,19)^(y>>>10))+w[i-7])|0;}let [a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])|0;}return hex(h);}
function textPin(raw){const b=utf8(raw);return{git_blob:sha1(utf8("blob "+b.length+"\0").concat(b)),bytes:b.length,sha256:sha256(b)};}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object"){const o={};for(const k of Object.keys(v).sort())o[k]=canon(v[k]);return o;}return v;}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}


function maskLean(raw){let a=raw.split(""),i=0,depth=0,str=false;while(i<raw.length){if(depth){if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth++;i+=2;}else if(raw.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";depth--;i+=2;}else{if(raw[i]!=="\n"&&raw[i]!=="\r")a[i]=" ";i++;}}else if(str){if(raw[i]==="\\"){i+=2;}else if(raw[i]==='"'){str=false;i++;}else i++;}else if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth=1;i+=2;}else if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n"){a[i]=" ";i++;}}else if(raw[i]==='"'){str=true;i++;}else i++;}if(depth)throw Error("unclosed comment");return a.join("");}

function contractDeclarations(raw) {
 const mask=maskLean(raw);
 const re=/^(?:(?:@\[[^\]]*\])[ \t]*(?:\r?\n[ \t]*)?)*(?:(?:private|noncomputable|protected|unsafe|partial)\s+)*(?:theorem|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm;
 const ms=[...mask.matchAll(re)];
 return ms.map((m,k)=>{
  let stop=k+1<ms.length?ms[k+1].index:mask.length;
  const tail=mask.slice(m.index,stop);
  const endCmd=tail.search(/^#(?:print|eval|check)|^end(?:\s|$)|^namespace\s|^open\s|^set_option\s|^attribute\s|^instance\b/gm);
  if(endCmd>=0)stop=m.index+endCmd;
  let end=stop;while(end>m.index&&/\s/.test(mask[end-1]))end--;
  let depth=0,headerEnd=-1;
  for(let j=m.index;j<end-1;j++){
   if("([{".includes(mask[j]))depth++;
   if(")]}".includes(mask[j]))depth--;
   if(depth===0&&(mask.slice(j,j+2)===":="||mask.slice(j,j+5)==="where")){headerEnd=j;break;}
   if(depth===0&&mask[j]==="\n"&&/^[ \t]*\|/.test(mask.slice(j+1))){headerEnd=j;break;}
  }
  if(headerEnd<0)throw Error("header delimiter: "+m[1]);
  while(headerEnd>m.index&&/\s/.test(raw[headerEnd-1]))headerEnd--;
  return {name:m[1],private:/\bprivate\s/.test(m[0]),source_start_utf16:m.index,source_end_utf16:end,full_header:raw.slice(m.index,headerEnd),full_declaration:raw.slice(m.index,end)};
 });
}

function typeFromHeader(h){const m=/^(?:theorem|def|abbrev)\s+[A-Za-z_][A-Za-z0-9_'.]*\s*/.exec(h);if(!m)throw Error(h);let rest=h.slice(m[0].length),d=0,at=-1;for(let i=0;i<rest.length;i++){if("([{".includes(rest[i]))d++;if(")]}".includes(rest[i]))d--;if(d===0&&rest[i]===":"){at=i;break;}}if(at<0)throw Error("colon "+h);const b=rest.slice(0,at).trim(),t=rest.slice(at+1).trim();return b?"∀ "+b+",\n    "+t:t;}



const R=[],ck=(name,ok)=>R.push({name,ok:!!ok}),B=INPUT,A=B.API,P=B.previous,S=A.whole_source_utf8,D=A.complete_public_type_driver;
ck("source hash",equal(textPin(S),A.subject.source));ck("driver literal",D===P.complete_public_type_driver&&equal(textPin(D),P.subject.driver));
ck("diagnostic hash",equal(textPin(B.diagnostic.raw),B.diagnostic.pin));
let f=B.inverse.before.whole_source_utf8,r=B.inverse.after.whole_source_utf8;
for(const x of B.inverse.replacements){ck("unique repair before",f.split(x.before).length===2);ck("unique repair after",r.split(x.after).length===2);f=f.replace(x.before,x.after);r=r.replace(x.after,x.before);}
ck("whole forward",f===S);ck("whole reverse",r===P.whole_source_utf8);
const ds=contractDeclarations(S),os=contractDeclarations(P.whole_source_utf8);ck("five declarations",ds.length===5);
for(let i=0;i<ds.length;i++){const d=ds[i],o=os[i],m=B.declarations.declarations[i];ck("header "+i,d.full_header===o.full_header);ck("other body "+i,d.name==="two_cell_growth_loop"||d.full_declaration===o.full_declaration);ck("body "+i,m.full_declaration===d.full_declaration);ck("source "+i,equal(m.source,A.subject.source));ck("extent "+i,S.slice(m.source_start_utf16,m.source_end_utf16)===m.full_declaration);ck("byte start "+i,textPin(S.slice(0,m.source_start_utf16)).bytes===m.source_start_byte);ck("byte end "+i,textPin(S.slice(0,m.source_end_utf16)).bytes===m.source_end_byte);ck("header hash "+i,equal(textPin(m.full_header),m.header_identity));ck("body hash "+i,equal(textPin(m.full_declaration),m.declaration_identity));}
for(const t of B.types.types){const o=P.public_types.find(x=>x.qualified_name===t.qualified_name);ck("public type "+t.index,t.full_public_type===o.full_public_type);ck("example "+t.index,t.full_imported_example===o.full_imported_example&&D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);ck("type source "+t.index,equal(t.source,A.subject.source));ck("example hash "+t.index,equal(textPin(t.full_imported_example),t.example_identity));}
const aud=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);ck("two ordered audits",aud(S).length===2&&equal(aud(S),aud(D))&&equal(aud(S),B.types.ordered_qualified_audits));
for(const c of B.contracts.contracts){const s=B.contracts.whole_sources.find(x=>x.module===c.module),o=P.direct_defining_contracts.find(x=>x.qualified_name===c.qualified_name),q=c.current_qualification,p=B.providers.providers[q.path[1]];ck("literal contract "+c.index,c.full_header===o.full_header&&c.full_declaration===o.full_declaration);ck("contract extent "+c.index,s.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck("contract body hash "+c.index,equal(textPin(c.full_declaration),c.declaration_identity));ck("contract header hash "+c.index,equal(textPin(c.full_header),c.header_identity));ck("contract source "+c.index,equal(c.source,s.source));ck("contract scope "+c.index,p.module===c.module&&equal(q.complete_original_scope,p));ck("contract authority "+c.index,equal(q.authority,A.current_authority.providers));}
for(const n of B.closure.nodes){ck("node bytes "+n.module,equal(textPin(n.full_source_utf8),n.source));ck("imports "+n.module,equal([...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),n.imports));if(n.module===A.subject.module){ck("own pending",n.object===null&&equal(n.source,A.subject.source));continue;}const q=n.qualification,p=B.providers.providers[q.path[1]];ck("provider "+n.module,p.module===n.module&&equal(p.source,n.source));ck("object "+n.module,equal(p.object,n.object));ck("scope "+n.module,equal(q.complete_original_scope,p));ck("authority "+n.module,equal(q.authority,A.current_authority.providers));}
for(const e of B.closure.edges)ck("edge "+e.from+" "+e.to,B.closure.nodes.findIndex(n=>n.module===e.to)<B.closure.nodes.findIndex(n=>n.module===e.from));
ck("SDK unchanged",equal(A.standard_library_reuse,P.standard_library_reuse));ck("15 qualified",B.closure.nodes.length===16&&B.closure.counts.qualified_imported===15);
ck("addition",B.addition.after.source_utf8===S&&B.addition.after.driver_utf8===D);
ck("packet",B.packet.whole_source_utf8===S&&B.packet.whole_driver_utf8===D&&B.packet.counts.source_bytes===textPin(S).bytes);
ck("current counts",A.counts.source_bytes===5039&&A.counts.public_types===2&&A.counts.ordered_audits===2);
ck("explicit witness",S.includes("rename_i t")&&S.includes("refine ⟨emit s x t.high, ?_⟩"));
ck("no forbidden tokens",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(maskLean(S)));
return{schema:"P196_TWO_CELL_NATIVE23_REPAIR_CHECKS_V1",status:R.every(x=>x.ok)?"PASS":"FINDINGS",comparisons:R.length,findings:R.filter(x=>!x.ok),records:R,execution:{native_invocations:0,compiler_invocations:0}};

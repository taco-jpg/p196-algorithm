const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function textPin(s){const a=utf8(s);return {bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
;return {textPin,b64decode,sha256,gitBlob};})();
const U=(()=>{function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}
;return p196TwelveTools;})()(H);





function build(I){
 const checks=[];function ck(ok,label,evidence){if(!ok)throw Error(label);checks.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 U.exactPin(I.helpers.raw,I.helpers.pin,"literal balance helpers");
 U.exactPin(I.core.raw,I.core.pin,"whole234 source");
 U.exactPin(I.core.audit_raw,I.core.audit_pin,"whole234 audit");
 U.exactPin(I.core.data_raw,I.core.data_pin,"saved234 data");
 const hs=I.helpers.names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}));
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const source="import "+I.core.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n"+hs.map(h=>h.raw).join("\n")+"\n"+I.endpoint.header+" := by\n"+I.endpoint.proof+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),fq=I.module+"."+I.endpoint.name,coreSig=U.signature(I.core.raw,I.core.endpoint);
 const example="example"+sig.header.slice(("theorem "+I.endpoint.name).length)+" := by\n  exact @"+fq+" "+sig.names.join(" ")+"\n";
 const audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\n"+example+"\n#print axioms "+fq+"\n";
 ck(sig.names.length===38,"complete38 explicit caller names",sig.names);
 ck(U.balanced(sig.header),"balanced complete public statement");
 ck(U.signature(example,"","example").source_type===sig.source_type,"literal full38 audit statement");
 ck(example.includes("exact @"+fq+" "+sig.names.join(" ")),"all38 audit arguments applied");
 ck((source.match(/^import /gm)||[]).length===1&&source.startsWith("import "+I.core.module+"\n"),"sole exact234 dependency");
 ck((source.match(/^theorem /gm)||[]).length===1,"one public endpoint");
 ck((source.match(/^#print axioms /gm)||[]).length===0&&(audit.match(/^#print axioms /gm)||[]).length===1,"source0/audit1 reporting");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source),"ordinary Lean proof");
 for(const h of hs)ck(U.decl(source,h.name)===h.raw,"literal helper "+h.name,H.textPin(h.raw));
 ck(coreSig.names.length===21&&coreSig.returnType===I.core.return_type,"exact current234 full21 API");
 ck(sig.returnType.startsWith("("+coreSig.returnType+")"),"entire234 result retained first");
 ck(source.includes("SevenSeventeenEightZeroBackFuture.three_growing_seven_seventeen_eight_zero_back"),"exact full21 theorem called");
 ck(source.includes("have hUse := hCore")&&source.includes("exact ⟨hCore,"),"same full21 record preserved after projections");
 ck(sig.binderText.includes("backCarry u (N+3) i=0 ∧ backCarry r (N+3) i=0"),"current reflectedDUR000 inlet");
 ck(sig.binderText.includes("q (i-1)=7 ∧ backCarry q (N+3) (i-1)=0"),"exact previousQ7/back0 inlet");
 ck(sig.binderText.includes("hSNotSeventeen : s i≠17"),"only the needed S17 exclusion is explicit");
 ck(!sig.names.includes("m"),"no extra older M phase premise");
 ck(source.includes("have hQValue : q i=9")&&source.includes("have hSValue : s i=16"),"new actual Q9/S16 result");
 ck(source.includes("have hQNextBack : backCarry q (N+3) (i+1)=0"),"Q following reflected carry is derived rather than assumed");
 const saved=JSON.parse(I.core.data_raw),base=saved.valid_core,rows=[],necessary=[],survivors=[];
 ck(base.length===16,"reuse only16 saved234 core rows; no original304 classifier replay");
 for(let n=0;n<base.length;n++)for(const au of [0,1])for(const ar of [0,1])for(const aq of [0,1]){
  const z=base[n],d=z.values[3],dn=z.next[3],db=z.backs[3],ad=z.after[3];
  const u=2*d+1+ad-10*(dn+db),un=Math.floor((u+1)/10),ub=Math.floor((u+au)/10);
  const r=2*u+1+au-10*(un+ub),rn=Math.floor((r+1)/10),rb=Math.floor((r+ar)/10);
  const q=2*r+1+ar-10*(rn+rb),qn=Math.floor(q/10),qb=Math.floor((q+aq)/10),s=q%10+7+qb;
  const bounds=[u,r,q,s].every(x=>0<=x&&x<=18),before=bounds&&ub===0&&rb===0&&Math.floor((7+qb)/10)===0;
  const premise=before&&s!==17,row={core_row:n,after:[au,ar,aq],values:[u,r,q,s],next:[un,rn,qn],backs:[ub,rb,qb],pre_guard:before,premise};
  rows.push(row);if(before)necessary.push(row);
  if(premise){ck(u===9&&r===9&&q===9&&s===16&&un===1&&rn===1&&qn===0&&qb===0&&au===0&&ar===0&&aq===0,"Q7 following correlated frame "+survivors.length,row);survivors.push(row);}
 }
 ck(rows.length===128&&necessary.length===32&&survivors.length===16,"complete128 new lifts,32 pre-guard rows,16 guarded rows");
 ck(new Set(necessary.map(x=>x.values[3])).size===2,"pre-guard S16/17 split retained in DATA");
 ck(survivors.every(x=>x.values[3]===16),"guard fixes the intended S16 result");
 ck(new Set(survivors.map(x=>base[x.core_row].values[0])).size===2,"both matched F4/F13 alternatives remain");
 const findings=[
 "The source imports the exact234 module and returns the complete full21 core record on the same functions.",
 "Four primitive balance helpers are copied literally from the existing baeb carrier.",
 "The new current reflectedDUR000 case is distinct from234's contradictory001 case.",
 "Previous Q is7 with reflected0, and current Q lower0 remains explicit.",
 "D9 and its actual zero following reflected carry give U9; the U zero reflected carry gives R9.",
 "The R zero reflected carry fixes its following bit0 and yields Q9.",
 "Growing Q from previous7 gives S16 or17 depending only on its actual current reflected bit.",
 "The visible S!=17 premise fixes S16 and Q current/following reflected carries0.",
 "All current and following lower carries are retained together with the inherited F4/F13 phase relation.",
 "The same old core record is retained before projections; no witness or row is selected again.",
 "Both F4 and F13 survive, and no older M phase appears in the public domain.",
 "The128 new lifts use only the saved16 core rows; the earlier304 cases and old graph are not recomputed.",
 "The intended actual branch is229's second F19seven/Q19seven/S19fourteen family at the next index.",
 "The actual owner must derive strict next room and S!=17 from its retained lowerS1 and full guard; this packet adds no actual caller.",
 "Every imported example applies all38 arguments; source0/audit1 reporting is explicit.",
 "The234 parent remains author-only pending independent/native review; no status is promoted.",
 "No actual196 occurrence, actual24 edit, native execution, old census, provider or ref change is claimed.",
 "SOURCE_ONLY_UNCOMPILED with independent and native verification pending."
 ];
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.endpoint.name,fully_qualified_name:fq,argument_count:38,arguments:sig.names,statement:sig.source_type,literal_audit:audit}]});
 out.data=U.json({schema:"p196-support-235-local-lifts-v1",scope:"Only the new Qprevious7/current reflectedDUR000 continuation, lifted from the saved234 core rows; no old classifier replay.",source_data:I.core.data_pin,rows,necessary_before_guard:necessary,survivors});
 out.provenance=U.json({schema:"p196-support-235-provenance-v1",foundation:I.foundation,literal_helpers:hs.map(h=>({name:h.name,source:h.source,copy:H.textPin(h.raw)})),core:{source:I.core.pin,audit:I.core.audit_pin,packet:I.core.packet,reproduction:I.core.reproduction,status:I.core.status},scope:I.scope,history:I.history});
 out.report=U.json({schema:"p196-support-235-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_suite:0,old_classifier:0,old_census:0,actual24_edits:0}});
 return out;
}
return build(input);

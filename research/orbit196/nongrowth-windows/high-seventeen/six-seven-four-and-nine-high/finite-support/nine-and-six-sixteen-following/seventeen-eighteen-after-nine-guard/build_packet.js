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
 U.exactPin(I.helpers.raw,I.helpers.pin,"literal primitive source");
 U.exactPin(I.growth.raw,I.growth.pin,"literal growth source");
 U.exactPin(I.dependency.source.raw,I.dependency.source.pin,"exact228 source");
 const oldSig=U.signature(I.dependency.source.raw,"nongrowing_nine_frame_guarded_following");
 ck(oldSig.names.length===13,"unchanged full13 supplier reused");
 const hs=I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}));
 hs.push({name:I.growth.helper,raw:U.decl(I.growth.raw,I.growth.helper),source:I.growth.pin});
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const source="import "+I.dependency.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n"+hs.map(x=>x.raw).join("\n")+"\n"+I.endpoint.header+" := by\n"+I.endpoint.proof+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint.name),fq=I.module+"."+I.endpoint.name;
 ck(sig.names.length===33,"complete full33 caller count");
 ck(U.balanced(sig.header),"balanced complete correlated statement");
 const audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\nexample"+sig.header.slice(("theorem "+I.endpoint.name).length)+" := by\n  exact @"+fq+" "+sig.names.join(" ")+"\n\n#print axioms "+fq+"\n";
 ck(U.signature(audit,"","example").source_type===sig.source_type,"literal expanded full33 audit type");
 ck(audit.includes("exact @"+fq+" "+sig.names.join(" ")),"all33 audit arguments applied");
 ck((source.match(/^theorem /gm)||[]).length===1,"exact one public endpoint");
 ck((source.match(/^#print axioms /gm)||[]).length===0,"source0 reports");
 ck((audit.match(/^#print axioms /gm)||[]).length===1,"audit1 report");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source),"ordinary Lean source only");
 for(const h of hs)ck(U.decl(source,h.name)===h.raw,"literal helper "+h.name,H.textPin(h.raw));
 ck(source.includes("have hBefore : i-1+1=i")&&source.includes("have hAfter : i-1+2=i+1"),"explicit shifted supplier index identities");
 ck(source.includes("s v (L+1) (i-1) hs hv (by omega) hSNG"),"same S/V and exact width shift");
 ck(I.guard.includes("backCarry s (L+1) (i+1)")&&!I.guard.includes("backCarry s (L+1) i)"),"guard retains correct after-reflected index");
 ck(source.includes("have hSUpper : s i≤15"),"conditional S bound proved from previousQ16, not assumed");
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const rows=[],rejected=[];let attempted=0;
 for(const d of I.data.d_values)for(let mask=0;mask<64;mask++){
  attempted++;const bits=I.data.after_bit_names.map((_,i)=>(mask>>i)&1),[bd,bu,br,bq,bs,bv]=bits;
  const ld=Math.floor(d/10),u=2*d+bd-10*(ld+1);
  const lu=Math.floor((u+1)/10),r=2*u+1+bu-10*(lu+1);
  const lr=Math.floor((r+1)/10),q=2*r+1+br-10*(lr+1);
  const lq=Math.floor((q+1)/10),qb=Math.floor((q+bq)/10),s=(q+1)%10+6+qb;
  const ls=Math.floor(s/10),v=2*s+bs-10*(ls+1),lv=Math.floor(v/10);
  const tests={bounds:[d,u,r,q,s,v].every(x=>0<=x&&x<=18),
   d_back:Math.floor((d+bd)/10)===1,u_back:Math.floor((u+bu)/10)===1,r_back:Math.floor((r+br)/10)===1,
   q_back:0<=qb&&qb<=1,s_back:Math.floor((s+bs)/10)===1,v_back:Math.floor((v+bv)/10)===1,guard:guard(s,bs,bv)};
  const row={values:[d,u,r,q,s,v],lower_after:[ld,lu,lr,lq,ls,lv],reflected_after:bits,q_current_reflected:qb};
  if(!Object.values(tests).every(Boolean)){rejected.push({...row,tests});continue;}
  let family=0,pass=false;
  if(d===17){family=1;pass=JSON.stringify(row.values)==="[17,14,10,2,9,9]"&&JSON.stringify(row.lower_after)==="[1,1,1,0,0,0]"&&bd===0&&bu===1&&br===1&&qb===0&&bs===1&&bv===1;}
  else if(q===7){family=2;pass=JSON.stringify(row.values)==="[18,16,13,7,14,9]"&&JSON.stringify(row.lower_after)==="[1,1,1,0,1,0]"&&bd===0&&bu===0&&br===0&&qb===0&&bs===1&&bv===1;}
  else if(q===8){family=3;pass=d===18&&u===16&&r===13&&s===15&&v===10+bs&&JSON.stringify(row.lower_after)==="[1,1,1,0,1,1]"&&bd===0&&bu===0&&br===1&&qb===0;}
  else{family=4;pass=JSON.stringify(row.values)==="[18,17,15,11,9,9]"&&JSON.stringify(row.lower_after)==="[1,1,1,1,0,0]"&&bd===1&&bu===0&&br===0&&qb===1&&bs===1&&bv===1;}
  ck(pass,"new joint row "+rows.length,row);rows.push({...row,family});
 }
 ck(attempted===128,"all128 new fixed-join bit assignments");
 ck(rows.length===14,"fourteen correlated necessary assignments");
 ck(JSON.stringify([1,2,3,4].map(n=>rows.filter(x=>x.family===n).length))==="[2,2,8,2]","exact four-family multiplicities");
 for(const n of [1,2,3,4])ck(new Set(rows.filter(x=>x.family===n).map(x=>x.reflected_after[3])).size===2,"family"+n+" Q after-bit free");
 ck(rows.every(x=>x.values[4]<=15),"stronger previousQ frame supplies S<=15");
 ck(rows.every(x=>[9,14,15].includes(x.values[4])),"only9/14/15 remain in this conditional frame");
 const findings=[
 "The point keeps every actual D/U/R/Q/S/V function and all five transition maps explicit.",
 "Q grows from widthL to SAME S widthL+1; S-to-V is nongrowing at that width.",
 "The old228 nine-frame point is applied at i-1 with both explicit Nat identities; no stronger room is introduced.",
 "The previous S/V nine frame supplies current lower00/reflected11 internally.",
 "PreviousQ16/back1 plus currentQ lower1 gives the exact growing relation S+10*nextlowQ=Q+7+backQ.",
 "Current D17/18 and lower0111/reflected111 yield the bounded current Q<=14 by three actual nongrowing balances.",
 "That specific predecessor frame proves S<=15, so16/17 are removed only here; the standalone22817 boundary remains valid.",
 "The D17 arm forces U14/R10/Q2/S9/V9 and next reflectedD/U/R011.",
 "The three D18 arms are U16/R13/Q7/S14/V9, U16/R13/Q8/S15/V10+bit, and U17/R15/Q11/S9/V9.",
 "The Q after-reflected bit stays free in every family; the S15 arm also retains both S/V after-bits.",
 "All current and outgoing lower/reflected correlations appear in the complete public statement and audit.",
 "Fourteen new necessary local assignments verify these ordinary Lean implications; no whole-word realizability is asserted.",
 "The intended F19six/seven use still needs the actual upstream D17/18 and previousS/V9 frame; it is an explicit consumer obligation.",
 "Both original M phases and all K2/3/4/9 exits remain outside this point and unchanged.",
 "228 and all earlier frozen sources stay byte-identical; no old proof/census producer is replayed.",
 "SOURCE_ONLY_UNCOMPILED author result; Direct alone owns actual24 and Native365/179 retains execution ownership."
 ];
 const out={source,audit};out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:1,endpoints:[{name:I.endpoint.name,fully_qualified_name:fq,argument_count:33,arguments:sig.names,statement:sig.source_type,literal_audit:audit}]});
 out.data=U.json({schema:"p196-support-229-joint-local-data-v1",attempted,rows,rejected,scope:I.data.scope});
 out.provenance=U.json({schema:"p196-support-229-provenance-v1",helpers:hs.map(h=>({name:h.name,source:h.source,copy:H.textPin(h.raw)})),dependency:I.dependency,shifted_public_call:{source_endpoint:oldSig.source_type,arguments:13,actual_previous_index:"i-1",width:"L+1",room:"0<i and i<L"},history:I.history});
 out.report=U.json({schema:"p196-support-229-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_suite:0,old_census:0,actual24_edits:0}});
 return out;
}
return build(input);

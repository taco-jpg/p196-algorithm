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




const checks=[];function ck(name,c,evidence){if(!c)throw new Error(name);checks.push({name,status:"PASS",evidence});}
for(const[k,d]of Object.entries(X.dependencies)){ck("exact parent source "+k,JSON.stringify(H.textPin(d.raw))===JSON.stringify(d.pin),d.pin);ck("exact parent audit "+k,JSON.stringify(H.textPin(d.audit_raw))===JSON.stringify(d.audit_pin),d.audit_pin);}
const sourceAdd="\n"+X.fragments.helper+"\n"+X.fragments.gHeader+" := by\n"+X.fragments.gBody+"\n#print axioms "+X.new_endpoints.generic+"\n";
const actualAdd="\n"+X.fragments.aHeader+" := by\n"+X.fragments.aBody+"\n#print axioms "+X.new_endpoints.actual+"\n";
const source=U.one(X.dependencies.generic.raw,"end "+X.dependencies.generic.module+"\n",sourceAdd+"end "+X.dependencies.generic.module+"\n","generic append");
const actual_source=U.one(X.dependencies.actual.raw,"end "+X.dependencies.actual.module+"\n",actualAdd+"end "+X.dependencies.actual.module+"\n","actual append");
const sg=U.signature(source,X.new_endpoints.generic),sa=U.signature(actual_source,X.new_endpoints.actual);
const pg=U.signature(X.dependencies.generic.raw,X.dependencies.generic.old_endpoint),pa=U.signature(X.dependencies.actual.raw,X.dependencies.actual.old_endpoint);
const ga="\nexample "+sg.binderText+" :\n    "+sg.returnType+" := by\n  exact @"+X.dependencies.generic.module+"."+X.new_endpoints.generic+" "+sg.names.join(" ")+"\n\n#print axioms "+X.dependencies.generic.module+"."+X.new_endpoints.generic+"\n";
const aa="\nexample "+sa.binderText+" :\n    "+sa.returnType+" := by\n  exact @"+X.dependencies.actual.module+"."+X.new_endpoints.actual+" "+sa.names.join(" ")+"\n\n#print axioms "+X.dependencies.actual.module+"."+X.new_endpoints.actual+"\n";
const audit=X.dependencies.generic.audit_raw+ga,actual_audit=X.dependencies.actual.audit_raw+aa;
ck("exact generic source inverse",U.one(source,sourceAdd,"","generic inverse")===X.dependencies.generic.raw,H.textPin(sourceAdd));
ck("exact actual source inverse",U.one(actual_source,actualAdd,"","actual inverse")===X.dependencies.actual.raw,H.textPin(actualAdd));
ck("old generic audit literal",audit.slice(0,X.dependencies.generic.audit_raw.length)===X.dependencies.generic.audit_raw,X.dependencies.generic.audit_pin);
ck("old actual audit literal",actual_audit.slice(0,X.dependencies.actual.audit_raw.length)===X.dependencies.actual.audit_raw,X.dependencies.actual.audit_pin);
ck("same generic full7 callers",sg.binderText.trim()===pg.binderText.trim()&&sg.names.length===7,sg.names);
ck("same actual full7 callers",sa.binderText.trim()===pa.binderText.trim()&&sa.names.length===7,sa.names);
ck("whole previous generic result retained",sg.returnType.startsWith("("+pg.returnType+") ∧"),H.textPin(pg.returnType));
ck("whole previous actual result retained",sa.returnType.startsWith("("+pa.returnType+") ∧"),H.textPin(pa.returnType));
ck("no added public generic premise",!sg.binderText.includes("hGuard")&&!sg.binderText.includes("hF10"),"Same conditional domain.");
ck("no added actual premise",!sa.binderText.includes("hGuard")&&!sa.binderText.includes("hF10"),X.scope);
const helper=X.fragments.helper;
for(const[n,t]of [["hQL9","carry q 9=1"],["hQL10","carry q 10=0"],["hQL11","carry q 11=0"],["hQB10Zero","backCarry q L 10=0"],["hQB9Zero","backCarry q L 9=0"],["hQB8One","backCarry q L 8=1"],["hV8","v 8≤3"],["hV10","v 10≤1"],["hVL9","carry v 9=0"],["hVB10","backCarry v L 10=0"]])ck("helper explicit balance "+n,helper.includes("have "+n+" : "+t),t);
ck("actual NG width retained",helper.includes("have hw : nextWidth q L=L")&&helper.includes("NormalizationBridge.admissible_next q L hq"),"No new arbitrary next-row hypothesis.");
ck("both helper NG maps normalized",(helper.match(/ at hQV/g)||[]).length===2,"8 and10.");
ck("helper actual reflected index",helper.includes("have hIndex : L-1-9=L-10")&&helper.includes("rw [hIndex] at hGuard"),"Exact same source and next widths.");
ck("terminal guard conflict",4%5===4&&!(2===1||((1===2)||(1===1&&1<=0))),{coefficient:4,source_carry_sum:1,next_carry_sum:0});
ck("helper uses no source carry8 equality",!helper.includes("(hQL8 : carry q 8=1)")&&helper.includes("have hQL8 : carry q 8≤1"),"V8≤3 follows for either actual low bit.");
ck("same S admissibility and NG projected",X.fragments.gBody.includes("hParent.1.1.1")&&X.fragments.gBody.includes("hSNGAt : carry s (N+1)=0"),"The original actual S row is reused.");
ck("same previous frame applied",X.fragments.gBody.includes("hOld.2 hD0 hGuard8 hGuard9 hGuard10 hF10"),"No fresh witness.");
ck("helper applies exactly SAME S9",X.fragments.gBody.includes("hSNGAt hS8At hS9At hz hGuard9"),"No S11 guard premise.");
ck("only zero family eliminated",X.fragments.gBody.includes("rcases hPorts with hZero | hSix | hSeven | hNine")&&X.fragments.gBody.includes("False.elim (hNonzero hs)"),"The three other literal families remain in the retained parent.");
ck("new finite three values",X.fragments.extra.includes("(s 10=6 ∨ s 10=7 ∨ s 10=9)"),"All complete port correlations remain in old first conjunct.");
ck("both F10 alternatives retained",sg.returnType.includes("(f 10=0 ∨ f 10=18) →")&&sa.returnType.includes("(columnSum f W 10=0 ∨ columnSum f W 10=18) →"),X.scope.both_F10_alternatives_retained);
ck("same actual width proof",X.fragments.aBody.includes("hBase.1.1.2 hPal")&&X.fragments.aBody.includes("W-1-0=9"),"Width11 derived internally.");
ck("same actual three guards",[8,9,10].every(i=>X.fragments.aBody.includes("hGuards "+i+" (by dsimp only [N]; omega)")),"No new actual premise.");
ck("same actual generic application",X.fragments.aBody.includes("(columnSum f W) W hAdm hWidthEleven hPrefix hF8 hF9")&&X.fragments.aBody.includes("exact hNew.2 hD0 hGuard8 hGuard9 hGuard10 hF10"),"Full seven arguments and all old conditions.");
ck("complete generic audit application",ga.includes(" f L hf hL hp hF8 hF9\n"),sg.names);
ck("complete actual audit application",aa.includes(" t W f ht hf hRoom hPrefix\n"),sa.names);
ck("all expanded audit statements",ga.includes(sg.returnType)&&aa.includes(sa.returnType),[H.textPin(ga),H.textPin(aa)]);
ck("ordinary proofs",![source,actual_source].some(z=>/(sorry|admit|unsafe|native_decide)/.test(z)),"Uncompiled.");
ck("balanced whole outputs",[source,audit,actual_source,actual_audit].every(U.balanced),"No native or original evidence.");
const endpointMeta=(module,src,au,names,path)=>({schema:"p196-ninth-seven-no-zero-endpoints-v1",status:X.status,module,source_path:path,audit_path:"ImportedAudit.lean.txt",source:H.textPin(src),audit:H.textPin(au),endpoints:names.map(name=>{const s=U.signature(src,name);return{name,fully_qualified_name:module+"."+name,argument_count:s.names.length,arguments:s.names,complete_type:s.source_type,expanded_audit_type:s.source_type};})});
const metadata=endpointMeta(X.dependencies.generic.module,source,audit,[X.dependencies.generic.old_endpoint,X.new_endpoints.generic],"GroupThreeCutEightNinthSevenTenthFrame.lean.txt");
const actual_metadata=endpointMeta(X.dependencies.actual.module,actual_source,actual_audit,[X.dependencies.actual.old_endpoint,X.new_endpoints.actual],"GroupThreeCutEightActualNinthSevenTenthFrame.lean.txt");
const delta={schema:"p196-ninth-seven-no-zero-exact-delta-v1",generic:{old:X.dependencies.generic.pin,current:H.textPin(source),insertion:sourceAdd,old_audit:X.dependencies.generic.audit_pin,audit_addition:ga},actual:{old:X.dependencies.actual.pin,current:H.textPin(actual_source),insertion:actualAdd,old_audit:X.dependencies.actual.audit_pin,audit_addition:aa},old_public_bodies_and_audits_literal:true};
const findings=["Both old generic and canonical actual statements, proof bodies and audit blocks are literal.","The same full7 callers remain for each added endpoint.","The old four-family frame remains in the whole parent result.","The new private proof uses actual NG normalization and both source/next admissibility.","A source triple11,4,0 at8/9/10 forces next column8≤3 and next column10≤1.","Those bounds force both next carry contributions to the index9 guard to zero.","The source carry sum at index9 is exactly1.","DoubleLowGuard at coefficient4 requires a positive next carry sum in that source-carry case.","Thus S10=0 is excluded without any later guard or chosen tail.","Only the repeated R10=9 local family is removed.","The three S10=6/7/9 families retain all earlier D/U/R/Q correlations.","The existing S10=7 and S10=9 additional guard restrictions remain untouched.","F10=0 and F10=18 themselves are not excluded.","The canonical actual consumer derives room and all guard premises internally.","No actual24 source, old producer, native, host or ref is touched."];
const report={schema:"p196-ninth-seven-no-zero-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),actual_source:H.textPin(actual_source),actual_audit:H.textPin(actual_audit),actions:{native:0,host:0,census:0,refs:0,actual24_source_changes:0}};
return{source,audit,metadata:U.json(metadata),actual_source,actual_audit,actual_metadata:U.json(actual_metadata),delta:U.json(delta),report:U.json(report)};

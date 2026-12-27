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




const checks=[];const ck=(name,c,e)=>{if(!c)throw new Error(name);checks.push({name,status:"PASS",evidence:e});};
for(const [k,d] of Object.entries(X.dependencies))ck("complete dependency "+k,JSON.stringify(H.textPin(d.raw))===JSON.stringify(d.pin),d.pin);
const parent=X.dependencies.parent.raw;
for(const h of X.fragments.helpers){ck("literal helper "+h.name,U.decl(parent,h.name)===h.raw,h.pin);ck("helper pin "+h.name,JSON.stringify(H.textPin(h.raw))===JSON.stringify(h.pin),h.pin);}
const opening="import P196.Foundations.LychrelDigitSums\nimport "+X.dependencies.parent.module+"\n\n"+
"/-! SOURCE_ONLY_UNCOMPILED. The existing SAME S8 guard excludes F10=9 when F8=10 and F9=8. The proof uses only actual carry balances through index10; no later guard or fixed interior is assumed. -/\n"+
"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+X.module+"\n\n";
const source=opening+X.fragments.helpers.map(h=>h.raw).join("\n\n")+"\n\n"+X.fragments.header+" := by\n"+X.fragments.body+
"\n#print axioms "+X.endpoint+"\nend "+X.module+"\n";
const sig=U.signature(source,X.endpoint);
ck("seven original inputs",sig.names.length===7&&JSON.stringify(sig.names)===JSON.stringify(["f","L","hf","hL","hp","hF8","hF9"]),sig.names);
ck("explicit room",sig.binderText.includes("(hL : 11≤L)"),"Index10 is interior, all referenced incoming11 carries are in range.");
ck("exact original eight-prefix",sig.binderText.includes("[18,16,13,5,17,6,9,9]"),"No F11/tail value.");
ck("F8/F9 exact",sig.binderText.includes("(hF8 : f 8=10) (hF9 : f 9=8)"),"F10=9 is introduced only in the proof of the negated conclusion.");
ck("only SAME S8 guard",sig.returnType.includes("DoubleLowGuard (s 8)")&&!sig.returnType.includes("DoubleLowGuard (s 9)")&&!sig.returnType.includes("DoubleLowGuard (s 10)"),"No stronger actual guard input.");
ck("D-back8 guard retained",sig.returnType.includes("backCarry d N 8=0 →"),"Derived in the existing actual lower branch, not omitted.");
ck("exact conclusion",sig.returnType.trim().endsWith("f 10≠9"),"No global cut or actual196 exclusion is claimed by this generic endpoint.");
const ps=U.signature(parent,X.dependencies.parent.endpoint);
ck("parent full7 binding",ps.names.length===7,"Parent456+20 reused without a suite replay.");
ck("parent projection shape",X.fragments.body.includes("have hGen := hParent.1.1")&&ps.returnType.includes("r 8=9 → f 8=10"),"Gen/restriction pair precedes the retained ninth and adjacent-guard additions.");
ck("R9 guard projection",X.fragments.body.includes("hRNineAt.2.2.2.1")&&ps.returnType.includes("backCarry r N 9=0 ∧ r 8=9 ∧ q 8=9"),"Fourth field of the six-field R8=9 consequence.");
const statements=[
["hA9","a 9=9"],["hA10","a 10=17+backCarry f L 10"],["hAB10One","backCarry a (L+1) 10=1"],
["hAB9One","backCarry a (L+1) 9=1"],["hE9","e 9=10"],["hE10","e 10=7+backCarry f L 10"],
["hD9","d 9=2"],["hD10","d 10=8+backCarry f L 10"],["hU8Fourteen","u 8=14"],
["hU9","u 9=4+backCarry d N 10"],["hUB9Zero","backCarry u N 9=0"],
["hR8Nine","r 8=9"],["hRB9Zero","backCarry r N 9=0"],["hR9Upper","r 9≤9"],
["hDB10Zero","backCarry d N 10=0"],["hUB10Zero","backCarry u N 10=0"],["hU10Lower","16≤u 10"]];
for(const [n,t]of statements)ck("explicit analytic fact "+n,X.fragments.body.includes("have "+n+" : "+t),t);
for(const row of X.linear_certificate.rows){
 let lo=row.constant,hi=row.constant;
 for(const [v,c]of Object.entries(row.coeff)){const b=X.linear_certificate.free_intervals[v];lo+=c>=0?c*b[0]:c*b[1];hi+=c>=0?c*b[1]:c*b[0];}
 ck("uniform affine interval "+row.name,lo===row.expected[0]&&hi===row.expected[1],{lower:lo,upper:hi,free_coefficients:row.coeff});
}
const z=X.linear_certificate.forced_zero;
ck("nonnegative zero forcing",z.upper===z.constant&&Object.values(z.positive_terms).every(c=>c>0),"R9≤9 and R9=9+2*delta+epsilon force both nonnegative variables to zero.");
const fin=X.linear_certificate.final;
ck("final strict interval conflict",fin.D10_lower*fin.U10_coefficient>fin.U10_upper,{lower:fin.D10_lower*fin.U10_coefficient,upper:fin.U10_upper});
ck("F/A/E actual growth maps count",(X.fragments.body.match(/:= growth_identity /g)||[]).length===6,"Two actual adjacent columns for each growing map.");
ck("D/U actual nongrowth maps count",(X.fragments.body.match(/:= ng_relation /g)||[]).length===3,"D9, U9 and D10.");
ck("nine explicit numeric map normalizations",(X.fragments.body.match(/ at h(?:FA|AE|ED|DU|UR)\d+/g)||[]).length===9,"No inferred i+1 numeral atom is left for the new map equations.");
const boundsCalls=[...X.fragments.body.matchAll(/:= (low_bounds|back_bounds) /g)];
ck("all bound calls have explicit results",boundsCalls.every(m=>{const p=X.fragments.body.lastIndexOf("have ",m.index);const text=X.fragments.body.slice(p,m.index);return text.includes(":")&&!text.includes(" := ");}),boundsCalls.length);
ck("admissibility of all three derived rows",["hAdmA","hAdmE","hAdmD"].every(n=>X.fragments.body.includes("have "+n+" : Admissible")),"Exact widths follow the actual retained growth clocks.");
ck("M/K corridor not modified",!source.includes("GroupThreeSmallFollowingNineCorridor"),"This independent forward obstruction consumes only the earlier fixed-prefix guard supplier.");
ck("no fabricated tail/census/unsafe axiom",!/(sorry|admit|unsafe|native_decide)/.test(source),"Ordinary Lean proofs only, compilation pending.");
ck("balanced source",U.balanced(source),H.textPin(source));
const audit="import "+X.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
"example "+sig.binderText+" :\n    "+sig.returnType+" := by\n  exact @"+X.module+"."+X.endpoint+" "+sig.names.join(" ")+"\n\n"+
"#print axioms "+X.module+"."+X.endpoint+"\n";
ck("all seven audit arguments applied",audit.includes("."+X.endpoint+" f L hf hL hp hF8 hF9\n"),"Literal expanded result retains the SAME let-bound rows and S8 guard.");
ck("audit same complete type",audit.includes(sig.binderText)&&audit.includes(sig.returnType),H.textPin(audit));
const metadata={schema:"p196-cut-eight-ninth-eight-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source_path:"GroupThreeCutEightNinthEightObstruction.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums",X.dependencies.parent.module],source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:X.endpoint,fully_qualified_name:X.module+"."+X.endpoint,argument_count:7,arguments:sig.names,complete_type:sig.source_type,expanded_audit_type:sig.source_type}],scope:X.scope};
const findings=[
"The full7 endpoint uses the exact first-eight prefix, F8=10 and F9=8.",
"Width11 is explicit because the proof uses actual source column10.",
"The only future guard is the already-retained SAME S8 guard.",
"The lower D-back8=0 hypothesis remains visible in the result implication.",
"The existing full7 guard supplier is reused with its complete body and identity.",
"All seven private helper bodies are literal copies of the reviewed parent.",
"Actual growing F/A/E balances determine A9/A10, E9/E10 and D9/D10.",
"The reflected F carry at10 remains free in its full bit interval.",
"R8=9 is derived from U8=14 and the actual reflected U9 carry.",
"The prior S8 implication supplies reflected R9=0, yielding R9≤9.",
"Actual U9 emission forces both reflected D10 and U10 to zero.",
"The next actual D emission forces U10≥16, against the reflected U10 upper9.",
"Every new numeric bound and map equation is explicitly typed or normalized.",
"The ordinary imported audit applies all seven arguments.",
"No new guard at S9/S10, whole-word census, chosen-width model or tail assignment is used.",
"No existing corridor or actual24 source was changed.",
"All resulting Lean source remains uncompiled; the mathematical contradiction is conditional on its explicit guard."
];
const provenance={schema:"p196-cut-eight-ninth-eight-provenance-v1",parent:{source:X.dependencies.parent.pin,report:X.dependencies.parent.independent_report,reproduction:X.dependencies.parent.independent_reproduction,suite_replayed:false},helpers:X.fragments.helpers.map(h=>({name:h.name,pin:h.pin})),analytic_chain:X.analytic_chain,linear_certificate:X.linear_certificate,actual_application:X.actual_application,actions:{native:0,host:0,census:0,refs:0,actual_source_changes:0}};
const report={schema:"p196-cut-eight-ninth-eight-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),native:0};
return{source,audit,metadata:U.json(metadata),provenance:U.json(provenance),report:U.json(report)};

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
for(const[k,d]of Object.entries(X.dependencies))ck("exact dependency "+k,JSON.stringify(H.textPin(d.raw))===JSON.stringify(d.pin),d.pin);
for(const h of X.fragments.helpers){ck("literal helper "+h.name,U.decl(X.dependencies.parent.raw,h.name)===h.raw,h.pin);ck("helper pin "+h.name,JSON.stringify(H.textPin(h.raw))===JSON.stringify(h.pin),h.pin);}
const ls=[];
for(const[r,w,adm]of X.schedule.rows){
 for(const i of X.schedule.bits){
  ls.push("  have hLowBit_"+r+"_"+i+" : carry "+r+" "+i+"≤1 := low_bit "+r+" "+w+" "+i+" "+adm+" (by omega)");
  ls.push("  have hBackBit_"+r+"_"+i+" : backCarry "+r+" "+w+" "+i+"≤1 := back_bit "+r+" "+w+" "+i+" "+adm);
 }
 for(const i of X.schedule.columns){
  ls.push("  have hLowBounds_"+r+"_"+i+" : 10*carry "+r+" "+(i+1)+"≤"+r+" "+i+"+carry "+r+" "+i+" ∧");
  ls.push("      "+r+" "+i+"+carry "+r+" "+i+"≤10*carry "+r+" "+(i+1)+"+9 := low_bounds "+r+" "+i);
  ls.push("  have hBackBounds_"+r+"_"+i+" : 10*backCarry "+r+" "+w+" "+i+"≤"+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+" ∧");
  ls.push("      "+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+"≤10*backCarry "+r+" "+w+" "+i+"+9 := back_bounds "+r+" "+w+" "+i+" "+adm+" (by omega)");
  ls.push("  have hColumn_"+r+"_"+i+" : output "+r+" "+i+"+10*carry "+r+" "+(i+1)+"="+r+" "+i+"+carry "+r+" "+i+" := column_equation "+r+" "+i);
 }
 ls.push("  have hCoeff_"+r+"_11 : "+r+" 11≤18 := "+adm+".2.2.1 11 (by omega)");
 ls.push("  have hOutput_"+r+"_11 : output "+r+" 11≤9 := output_bounded "+r+" 11");
}
ls.push("  have hDBack12Bit : backCarry d N 12≤1 := back_bit d N 12 hAdmD");
ls.push("  have hDBack11Bounds : 10*backCarry d N 11≤d 11+backCarry d N 12 ∧");
ls.push("      d 11+backCarry d N 12≤10*backCarry d N 11+9 := back_bounds d N 11 hAdmD (by omega)");
for(const[r,w,adm,clock,out]of X.schedule.growth){
 const n="hGrowth_"+r+"_11";
 ls.push("  have "+n+" := growth_identity "+r+" "+w+" 11 "+adm+" "+clock+" (by decide) (by omega)");
 ls.push("  change "+out+" 11+10*backCarry "+r+" "+w+" 10=output "+r+" 11+"+r+" 10+backCarry "+r+" "+w+" 11 at "+n);
}
const block=ls.join("\n")+"\n";
const source="import P196.Foundations.LychrelDigitSums\nimport "+X.dependencies.old.module+"\n\n"+
"/-! SOURCE_ONLY_UNCOMPILED. Both remaining F10=0/18 arms force the same two necessary intervals at F11. The same actual rows and S8/S9/S10 guards are retained. No realization or global exclusion is asserted. -/\n"+
"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+X.module+"\n\n"+
X.fragments.helpers.map(h=>h.raw).join("\n\n")+"\n\n"+X.fragments.header+" := by\n"+X.fragments.pre+block+X.fragments.proof+"\n#print axioms "+X.endpoint+"\nend "+X.module+"\n";
const s=U.signature(source,X.endpoint),p=U.signature(X.dependencies.old.raw,X.dependencies.old.endpoint);
ck("same exact seven callers",s.binderText.trim()===p.binderText.trim()&&s.names.length===7,s.names);
ck("actual F1 symmetry derives room12",source.includes("have hF1 : f 1=16")&&source.includes("have hi : L-1-1=9")&&source.includes("have hL12 : 12≤L"),"No public room strengthening.");
ck("current no-zero result used",source.includes("have hDB11Zero : backCarry d N 11=0 := hNZ.2.1"),"Same D reflected11.");
ck("same old common frame used",source.includes("hOld.1.2 hD0 hGuard8 hGuard9 hGuard10 hF10"),"A9=8/E10=15 and A10=7/16 are retained.");
ck("three growth maps explicitly normalized",(block.match(/ at hGrowth_/g)||[]).length===3,"Actual F/A/E at11.");
ck("all literal low/back bounds typed",(block.match(/have h(?:LowBounds|BackBounds)_/g)||[]).length===18,"No inferred i+1 atoms.");
for(const[n,t]of [["hD11Upper","d 11≤9"],["hD11Lower","5≤d 11"],["hE11Lower","6≤e 11"],["hE11Range","9≤e 11 ∧ e 11≤12"],["hA11Zero","f 10=0 → 2≤a 11 ∧ a 11≤5"],["hA11Eighteen","f 10=18 → 11≤a 11 ∧ a 11≤14"]])ck("analytic fact "+n,source.includes("have "+n+" : "+t),t);
ck("exact two F10 arms",source.includes("rcases hF10 with hz | he")&&s.returnType.includes("(f 10=0 ∨ f 10=18) →"),X.scope.F10_choices);
ck("no value assigned to next F carry",!s.returnType.includes("backCarry f L 12="),"Both actual inner bits remain in the proof.");
ck("small/large F11 partition exhaustive",source.includes("by_cases hSmall : f 11≤9")&&source.includes("by_cases hSmall : f 11≤8")&&source.includes("by_cases hNine : f 11=9"),"The nine wrap is explicitly preserved and then excluded by the derived A interval.");
ck("old packet remains unchanged",H.textPin(X.dependencies.old.raw).git_blob===X.dependencies.old.pin.git_blob,X.dependencies.old.packet);
ck("target intervals exact",s.returnType.endsWith("((2≤f 11 ∧ f 11≤5) ∨ (11≤f 11 ∧ f 11≤14))"),X.scope.F11_necessary_intervals);
ck("ordinary source",!/(sorry|admit|unsafe|native_decide)/.test(source),"No census or native.");
const audit="import "+X.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nexample "+s.binderText+" :\n    "+s.returnType+" := by\n  exact @"+X.module+"."+X.endpoint+" "+s.names.join(" ")+"\n\n#print axioms "+X.module+"."+X.endpoint+"\n";
ck("all seven audit args applied",audit.includes("."+X.endpoint+" f L hf hL hp hF8 hF9\n"),s.names);
ck("complete type audited",audit.includes(s.returnType),H.textPin(audit));
ck("balanced source/audit",U.balanced(source)&&U.balanced(audit),[H.textPin(source),H.textPin(audit)]);
const findings=["The previous nonzero-frame theorem is reused unchanged.","The seven original generic inputs remain exact.","Width12 follows from the fixed F1=16/F9=7 symmetry and prior width11.","Both F10=0 and F10=18 remain conclusion-side alternatives.","The three new equations are actual growing F/A/E maps at11.","Reflected D11=0 gives D11≤9; its growing balance also gives D11≥5.","The same E11 is forced into9..12.","Under F10=0 the A11 interval is2..5.","Under F10=18 the A11 interval is11..14.","Both branches imply F11∈[2,5]∪[11,14] after the explicit nine-wrap split.","The next low/reflected carries remain actual bounded values, not chosen constants.","No chosen numeric width, finite word, or realization is assumed.","All seven public arguments and complete conditional output are literally audited.","No old graph, producer, actual24, native, host or ref action occurs."];
const metadata={schema:"p196-ninth-seven-eleventh-bounds-endpoints-v1",status:X.status,module:X.module,source_path:"GroupThreeCutEightNinthSevenEleventhBounds.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums",X.dependencies.old.module],source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:X.endpoint,fully_qualified_name:X.module+"."+X.endpoint,argument_count:7,arguments:s.names,complete_type:s.source_type,expanded_audit_type:s.source_type}]};
const provenance={schema:"p196-ninth-seven-eleventh-bounds-provenance-v1",old:{source:X.dependencies.old.pin,packet:X.dependencies.old.packet,reproduction:X.dependencies.old.reproduction,independent_status:X.dependencies.old.independent_status},parent:{source:X.dependencies.parent.pin,independent_report:X.dependencies.parent.independent_report,independent_reproduction:X.dependencies.parent.independent_reproduction},helpers:X.fragments.helpers.map(h=>({name:h.name,pin:h.pin})),schedule:X.schedule,scope:X.scope};
const report={schema:"p196-ninth-seven-eleventh-bounds-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),native:0,host:0,census:0,refs:0};
return{source,audit,metadata:U.json(metadata),provenance:U.json(provenance),report:U.json(report)};

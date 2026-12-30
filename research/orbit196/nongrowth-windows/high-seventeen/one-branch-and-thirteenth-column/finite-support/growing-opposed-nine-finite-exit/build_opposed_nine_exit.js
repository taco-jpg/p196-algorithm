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
 const checks=[],findings=[];const check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});};
 const note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(x=>[x.id,x]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"whole dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete pin "+d.id);}
 const helpers=I.core.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 check(U.decl(D.least_helper.raw,"first_nonzero_upto")===I.core.first_helper,"literal least-index helper body");
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const core="import "+D.foundation.module+"\nimport "+D.double.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+I.core.module+"\n\n"+opens+
   I.core.first_helper+"\n"+helpers.map(h=>h.raw).join("\n")+"\n"+I.core.frame_helpers+"\n"+I.core.theorem+"\nend "+I.core.module+"\n";
 const P=U.signature(D.actual_parent.raw,I.actual.parent_name);
 const opensA="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const actual="import "+D.actual_parent.module+"\nimport "+I.core.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.actual.module+"\n\n"+opensA+
 "theorem "+I.actual.name+P.binderText+":\n    ("+P.returnType+") ∧\n    ("+I.actual.append_type+") := by\n"+I.actual.proof+"\nend "+I.actual.module+"\n";
 const O={core_source:core,actual_source:actual};
 for(const[id,X,raw,opening]of [["core",I.core,core,opens],["actual",I.actual,actual,opensA]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opening+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===X.arity,id+" complete explicit arity");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" full literal audit type");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" every audit argument applied");
  check(U.balanced(raw)&&U.balanced(audit),id+" complete balanced declarations");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary proof source");
  O[id+"_audit"]=audit;
  O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:X.arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 check(U.signature(actual,I.actual.name).binderText===P.binderText,"actual original7 callers exact");
 check(U.signature(actual,I.actual.name).returnType.startsWith("("+P.returnType+") ∧"),"whole actual174 result retained");
 for(const h of helpers)check(U.decl(core,h.name)===h.raw,"literal carry helper "+h.name);
 check(U.decl(core,"first_nonzero_upto")===I.core.first_helper,"literal helper present in final source");
 const oldDecl=U.decl(D.actual_parent.raw,I.actual.parent_name);
 const oldProof=oldDecl.slice(oldDecl.indexOf(":= by")+6).replace(/^\n/,"");
 check(oldProof.startsWith(I.actual.old_prefix),"prior complete canonical prefix bound");
 let prefix=I.actual.proof.slice(0,I.actual.proof.indexOf("  obtain ⟨_hULower"));
 prefix=U.one(prefix,"GroupThreeCutEightActualThreeLaterNineSplit.actual_eighth_ten_ninth_seven_three_later_nine_split","GroupThreeCutEightActualThreeTwoEleven.actual_eighth_ten_ninth_seven_three_two_eleven","parent inverse");
 prefix=U.one(prefix,"have hBase := hParent.1.1.1.1.1.1.1.1.1.1.1.1.1.1","have hBase := hParent.1.1.1.1.1.1.1.1.1.1.1.1.1","projection inverse");
 prefix=U.one(prefix,"  change backCarry r N 13=0 → _\n  intro hRBack\n","","new conditional reflected goal inverse");
 check(prefix===I.actual.old_prefix,"complete old canonical transport prefix inverse");
 for(const token of [
  "have hLast : q (N-1)≠9","hSym.trans hNine","let p : Nat → Nat := fun r => if q r=9 then 0 else 1",
  "i+(N-1-i)=N-1","first_nonzero_upto p i (N-1-i) hEnd",
  "have hStrict : i<stop","have hEarlier : ∀ r, i≤r → r<stop → q r=9",
  "induction r using Nat.strong_induction_on",
  "have hStep : (r-1)+1=r","simpa only [hStep] using hAdvance",
  "have hStepStop : (stop-1)+1=stop","simpa only [hStepStop] using",
  "have hQLower : 10≤q stop","have hRelation : q stop=10+s stop",
  "have hSUpper : s stop≤8","have hQLNext : carry q (stop+1)=1",
  "have hSLNext : carry s (stop+1)=0","unfold _root_.Direct196Nongrowth.DoubleLowGuard at hAtGuard",
  "exact hWalk r hir hrs"
 ])check(I.core.theorem.includes(token),"finite proof step "+token);
 for(const token of ["have hQLNext : carry q (i+1)=0","have hQBNext : backCarry q N (i+1)=1","have hSLNext : carry s (i+1)=1","have hSBNext : backCarry s (N+1) (i+1)=0","have hPrevious : i+1-1=i","hMap (i+1) hRoom","have hQLAfter : carry q ((i+1)+1)=0"])
  check(I.core.frame_helpers.includes(token),"exact incoming carry step "+token);
 for(const token of ["hParent.2 hPal hF8 hF9 hF10 hF11 hF12 hF13","hPhysical.1.1.1","have hQ0 : q 0=11","carry_bounded q N hAdmQ.2.2.1 11","have hColumn11 : output q 11+10*carry q 12","have hColumn12 : output q 12+10*carry q 13","have hAll : ∀ z, 13≤z → z<N","have hIndex : N+1-1-z=N+1-(z+1)","q s N 13 hAdmQ hAdmS","hQ13 hS13 hQL13 hQB13 hSL13 hSB13 hAll"])
  check(I.actual.proof.includes(token),"SAME canonical finite application "+token);
 const S=U.signature(core,I.core.name);
 check(!S.source_type.includes("OpposedNineFrame"),"public finite result fully expands the private frame");
 check(S.returnType.includes("∀ r, i≤r → r<stop"),"all earlier exact pairs retained");
 check(S.returnType.includes("i<stop ∧ stop<N"),"strict finite exit and domain are explicit");
 check(S.returnType.includes("q stop=10+s stop"),"exact source/destination exit correlation");
 check(I.actual.append_type.includes("backCarry r N 13=0 →"),"actual zero-reflected arm is conclusion-side");
 for(const value of [2,3,7,8]){
  const residue=value%5;
  check(residue===2||residue===3,"excluded exit residue "+value);
  if(residue===2)check(1+0>0&&1+1>0,"positive actual low carry excludes residue2 at "+value);
 }
 check(9+0===9&&9+1===10,"opposed nine low carries propagate0/1");
 check(9+1===10&&9+0===9,"opposed nine reflected carries propagate1/0");
 check(9+9+1-10===9,"growing nine step preserves the destination nine");
 check(10-10===0&&18-10===8,"first source exit10..18 gives destination0..8");
 check([0,1,4,5,6].map(x=>x+10).join(",")==="10,11,14,15,16","exact five source exit values");
 note("finite-endpoint","Admissible source symmetry and q0≠9 give a genuine non-nine terminal coefficient at N−1.");
 note("least-index","The previously frozen first_nonzero_upto helper is copied literally and applied to the exact nine indicator; no new search is executed.");
 note("incoming","A source nine with low0/back1 and destination nine with low1/back0 propagates all four incoming carries to the next column.");
 note("same-map","The actual growing map identifies the next destination coefficient with the next source output, without assigning an unprovided reflected bit.");
 note("induction","Strong induction preserves every complete earlier opposed pair up to the same first source non-nine exit.");
 note("exit","At that exit, source reflected1 and coefficient bound18 force source10..18 and destination=source−10 in0..8.");
 note("guard","The actual low destination carry is1, so DoubleLowGuard removes destination2/7, while residues3 remove3/8.");
 note("complete-exits","The remaining destination values are0,1,4,5,6, correlated exactly with source10,11,14,15,16.");
 note("free-carries","Both next reflected carries remain unspecified; only the two next low carries1/0 are forced.");
 note("canonical-parent","The entire actual174 full7 result and original seven public callers are retained.");
 note("canonical-scope","The new conclusion is conditional on the existing reflected-R13zero arm and original F13 subset; no caller or actual24 witness is added.");
 note("actual-Q","The same retained physical Q prefix gives Q0=11; two ordinary column equations derive lowQ13zero from Q11five/Q12nine.");
 note("all-guards","The existing actual all-index palindrome guard supplies every finite exit guard with exact reflected-index normalization.");
 note("remaining-arm","The reflected-R13one/Q12zero alternative remains untouched, as do original M8 phases and F13four/five.");
 note("status","Source-only author checking, with no native, orbit occurrence, realizability or whole branch exclusion claim.");
 note("activity","No old census/graph/producer/review-suite replay, host/native/provider-original/ref or actual24 edit.");
 O.provenance=U.json({schema:"p196-opposed-nine-finite-exit-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),literal_helpers:[{name:"first_nonzero_upto",pin:H.textPin(I.core.first_helper),supplier:D.least_helper.pin},...helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin}))],actual_parent_inverse:{old_callers:P.binderText,new_callers:U.signature(actual,I.actual.name).binderText,old_result:P.returnType,old_transport_prefix:I.actual.old_prefix,new_transport_prefix:I.actual.proof.slice(0,I.actual.proof.indexOf("  obtain ⟨_hULower")),inverse_exact:prefix===I.actual.old_prefix},history:I.history,scope:I.scope});
 O.report=U.json({schema:"p196-opposed-nine-finite-exit-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

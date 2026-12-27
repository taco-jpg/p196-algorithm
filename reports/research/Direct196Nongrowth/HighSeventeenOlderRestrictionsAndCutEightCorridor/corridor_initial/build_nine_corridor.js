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




const X=INPUT,checks=[];function ck(n,p){if(!p)throw Error(n);checks.push({name:n,pass:true});}
for(const[n,d]of Object.entries(X.dependencies))for(const k of["bytes","sha256","git_blob"])ck(n+" "+k,H.textPin(d.raw)[k]===d.pin[k]);
for(const h of X.helpers){const parent=h.name==="first_nonzero_upto"?X.dependencies.first_nonzero_parent.raw:X.dependencies.helper_parent.raw;ck(h.name+" literal copy",h.raw===U.decl(parent,h.name));ck(h.name+" exact fragment",U.json(h.pin)===U.json(H.textPin(h.raw)));}
const imports=["P196.Foundations.LychrelDigitSums"];
const header="import "+imports[0]+"\n\n/-! SOURCE_ONLY_UNCOMPILED. A closed same-row nine corridor has one repeat and five correlated small exits. The finite endpoint requires its explicit outer coefficient inequality and keeps every earlier complete carry frame. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+X.module+"\n\n";
const source=header+X.helpers.map(h=>h.raw.trimEnd()+"\n\n").join("")+X.endpoints.map(e=>"theorem "+e.name+e.binder+":\n    "+e.return_type+" := by\n"+e.proof+"\n\n#print axioms "+e.name+"\n\n").join("")+"end "+X.module+"\n";
let audit="import "+X.module+"\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
const endpoints=[];
for(const e of X.endpoints){const s=U.signature(source,e.name),names=s.names.join(" ");ck(e.name+" exact arity",s.names.length===e.arity);ck(e.name+" exact binders",s.binderText===e.binder);ck(e.name+" complete return",s.returnType===e.return_type);const a="\nexample"+e.binder+":\n    "+e.return_type+" := by\n  exact "+X.module+"."+e.name+" "+names+"\n\n#print axioms "+X.module+"."+e.name+"\n";audit+=a;ck(e.name+" full literal application",a.includes("exact "+X.module+"."+e.name+" "+names));endpoints.push({name:e.name,fully_qualified_name:X.module+"."+e.name,argument_count:e.arity,arguments:s.names,complete_type:s.source_type,expanded_audit_type:s.source_type});}
ck("Foundation-only module",source.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
const point=X.endpoints[0],finite=X.endpoints[1],p=point.proof,f=finite.proof;
ck("outer inequality absent from point",!point.binder.includes("hOuterNotNine"));
ck("outer inequality explicit in finite",finite.binder.includes("(hOuterNotNine : m 0≠9)"));
for(const n of["hMK","hKJ","hJC","hCB","hBF"]){ck("point map "+n,point.binder.includes("("+n+" : nextColumns"));ck("finite complete map "+n,finite.binder.includes("("+n+" : ∀ r, r<N+1 →"));}

for(const[n,t]of[
 ["previous M nine","(hPrevious : m (i-1)=9)"],["M low one","(hMLow : carry m i=1)"],["M reflected zero","(hMBack : backCarry m N i=0)"],
 ["lower0100","(hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=0)"],
 ["reflected1011","backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0"],["correct grown width","(hk : Admissible (N+1) k)"]])ck(n,point.binder.includes(t));
for(const[n,t]of[
 ["derive previous reflected zero","have hPrevBack : backCarry m N (i-1)=0"],
 ["use actual M emission","rw [hMK] at gm"],["derive M upper9","have hMUpper : m i≤9"],
 ["small exact K offset","have hKHere : k i=m i+10"],["exclude M0/1","have hMLower2 : 2≤m i"],["derive M upper4","have hMUpper4 : m i≤4"],
 ["cycle complete next bits","hMBackNext"],["M2 exact K12","have hKTwelve : k i=12"],["M3 exact K13","have hKThirteen : k i=13"],["M4 exact K14","have hKFourteen : k i=14"],
 ["M3 affine F","have hFForm : f i=4*backCarry j (N+1) (i+1)+2*backCarry c (N+1) (i+1)+backCarry b (N+1) (i+1)"],
 ["M4 affine F","have hFForm : f i=8+4*backCarry j (N+1) (i+1)+2*backCarry c (N+1) (i+1)+backCarry b (N+1) (i+1)"]
])ck(n,p.includes(t));
ck("six correlated family count",X.scope.total_correlated_families===6&&X.scope.cycle_families===1&&X.scope.exit_families===5);
for(const n of["hMNine","hMTwo","hMThree","hMFour"])ck("point branch "+n,p.includes("intro "+n));
ck("free M inner at small exits",!point.return_type.slice(point.return_type.indexOf("(m i=2 →")).includes("backCarry m N (i+1)="));
ck("cycle complete lower next",point.return_type.includes("carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0"));
ck("cycle complete reflected next",point.return_type.includes("backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0"));
for(const[n,t]of[
 ["same M symmetry terminal","have hLast : m (N-1)≠9"],
 ["literal bounded first exit","first_nonzero_upto (fun r => if m r=9 then 0 else 1) i (N-1-i) hEnd"],
 ["new exit before width","have hCutRoom : cut<N"],["all prior M nines","have hBeforeNine : ∀ r, i≤r → r<cut → m r=9"],
 ["inclusive frame induction","have hFramesByOffset : ∀ d, i+d≤cut"],["ordinary finite induction","induction d with"],
 ["normalized successor index","have hIndex : i+Nat.succ d=(i+d)+1"],["same point used along interval","have hPoint := small_following_nine_corridor_step"],
 ["complete terminal point","have hStop := small_following_nine_corridor_step"],
 ["three actual terminal M choices","have hSmallExit : m cut=2 ∨ m cut=3 ∨ m cut=4"],
 ["whole terminal point retained","refine ⟨cut,hLower,hCutRoom,hSmallExit,?_,hStop⟩"]
])ck(n,f.includes(t));
const substituted=U.replaceNames(point.return_type,{i:"cut"});
ck("whole terminal port literal",finite.return_type.endsWith("("+substituted+")"));
ck("all earlier six rows literal",finite.return_type.includes("m r=9 ∧ k r=9 ∧ j r=9 ∧ c r=9 ∧ b r=9 ∧ f r=9"));
ck("earlier exact lower/reflected frames",finite.return_type.includes("carry m r=1 ∧ backCarry m N r=0")&&finite.return_type.includes("backCarry b (N+1) r=1"));
for(const n of["column_equation","next_column_overflow_interior","back_column_equation"])ck("public Foundation "+n,X.dependencies.foundation.raw.includes("theorem "+n));
ck("both endpoint names unique",X.endpoints.every(e=>(source.match(new RegExp("^theorem "+e.name+"\\b","gm"))||[]).length===1));
ck("complete source delimiters",U.balanced(source));ck("complete audit delimiters",U.balanced(audit));
ck("no proof holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source.replace(/\/-![\s\S]*?-\//g,"")));
ck("actual source unchanged",X.scope.actual_source_changes===0);

const metadata={schema:"p196-small-following-nine-corridor-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source_path:"GroupThreeSmallFollowingNineCorridor.lean.txt",audit_path:"ImportedAudit.lean.txt",imports,source:H.textPin(source),audit:H.textPin(audit),endpoints};
const findings=[
"The Foundation-only point has full30 ordinary arguments and consumes five actual maps at one index.",
"Previous M9 plus current reflectedM0 derives the previous reflected carry0 internally.",
"Actual M growth gives K=outputM+9; reflectedM0 bounds current M by9.",
"The nongrowing K/J/C/B balances exclude M0/1 and M5/6/7/8 without a scalar census.",
"All six correlated families are retained: one complete nine repeat and five small exits.",
"The M9 family preserves all next lower/reflected carries, enabling a same-row corridor.",
"M2 fixes K/J/C/B/F=12/4/9/9/9 with its complete carry ports.",
"M3 retains the J6 exact F9 arm and J7 affine F0..7 arm.",
"M4 retains the J8 affine F8..15 arm and J9 exact F9 arm.",
"Every small exit leaves the next reflected M carry free; the M8 ancestry phases are not changed.",
"The finite full31 endpoint explicitly adds m0!=9 and uses complete maps of the same functions.",
"Symmetry supplies a terminal non-nine at N-1; the literal reviewed bounded-search helper selects a first exit.",
"Ordinary offset induction transports the full carry frame through every earlier complete nine row.",
"The new first exit lies in [i,N) and has M2/3/4 with the entire point conclusion retained.",
"The new exit is distinct from the original matchedStop; no witness identification is made.",
"The intended actual entry is index11 under existing stop8/F8=10/F9=8; its M0=10 table join remains for a later actual attachment.",
"No actual24 source is changed while Direct/Root own its current successor.",
"Author source/API DATA only, with no Lean compilation, independent verdict, model search or old producer replay."];
const provenance={schema:"p196-small-following-nine-corridor-provenance-v1",foundation:X.dependencies.foundation.pin,helper_parent:X.dependencies.helper_parent.pin,first_nonzero_parent:X.dependencies.first_nonzero_parent.pin,helpers:X.helpers.map(h=>({name:h.name,source:h.source,fragment:h.pin})),scope:X.scope,qualifications:X.qualifications};
const report={schema:"p196-small-following-nine-corridor-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:H.textPin(source),audit:H.textPin(audit),actions:{native:0,host:0,provider_original:0,refs:0,census:0,actual_source_mutations:0}};
return{source,audit,metadata:U.json(metadata),provenance:U.json(provenance),scope:U.json(X.scope),report:U.json(report)};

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
 const checks=[],findings=[],check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});},note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete pin "+d.id);}
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const C=U.signature(D.core_parent.raw,I.core.parent_name),P=U.signature(D.consumer_parent.raw,I.consumer.parent_name);
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const core="import "+D.core_parent.module+"\nimport "+D.one_ray.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace "+I.core.module+"\n\n"+opens+
  helpers.map(h=>h.raw).join("\n")+"\n"+"theorem "+I.core.name+C.binderText+":\n    ("+C.returnType+") ∧\n    ("+I.core.append_type+") := by\n"+I.core.proof+"\nend "+I.core.module+"\n";
 const consumer="import "+D.consumer_parent.module+"\nimport "+I.core.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace "+I.consumer.module+"\n\n"+opens+
  "theorem "+I.consumer.name+P.binderText+":\n    ("+P.returnType+") ∧\n    ("+I.consumer.append_type+") := by\n"+I.consumer.proof+"\nend "+I.consumer.module+"\n";
 const O={core_source:core,consumer_source:consumer};
 for(const[id,X,raw,B]of [["core",I.core,core,C],["consumer",I.consumer,consumer,P]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===X.arity,id+" exact arity");
  check(s.binderText===B.binderText,id+" entire caller unchanged");
  check(s.returnType.startsWith("("+B.returnType+") ∧"),id+" whole parent conclusion retained");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" literal full audit");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" every audit argument applied");
  check(U.balanced(raw)&&U.balanced(audit),id+" syntax delimiters");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary proof");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:X.arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of helpers)check(U.decl(core,h.name)===h.raw,"literal helper "+h.name);
 check(D.one_ray.raw.includes("theorem growing_matched_nine_ray_impossible"),"exact existing one-ray supplier");
 const ray=U.signature(D.one_ray.raw,"growing_matched_nine_ray_impossible");
 check(ray.names.length===14,"existing ray full14 interface");
 check(ray.source_type.includes("carry m i=0")||ray.source_type.includes("carry m i = 0"),"one-ray actual low0 requirement");
 check((I.core.proof.match(/GrowingMatchedNineFiniteRay\.growing_matched_nine_ray_impossible/g)||[]).length===1,"one exact ray call");
 check(!I.core.proof.includes("q 0≠9")&&!I.core.proof.includes("m 0≠9"),"no new outer premise");
 for(const token of [
 "hMLNext,hKLNext,hJLNext,hCLNext,hBLNext","have hKBNext","have hJBNext","have hCBNext","have hBBNext",
 "have hKNextUpper : k (i+1)≤10","have hKNextLower : 9≤k (i+1)",
 "have hKLAfter : carry k (i+2)=1","have hBNextLower : 9≤b (i+1)",
 "have hKNext : k (i+1)=10","have hJNextForm : j (i+1)=1+backCarry k (N+1) (i+2)",
 "have hJLAfter : carry j (i+2)=0","have hCNextForm : c (i+1)=2*j (i+1)+backCarry j (N+1) (i+2)",
 "have hBNextForm : b (i+1)=2*c (i+1)+backCarry c (N+1) (i+2)",
 "have hKBAfter : backCarry k (N+1) (i+2)=1","have hMNext : m (i+1)=9",
 "have hMLAfter : carry m (i+2)=0","have hMBAfter : backCarry m N (i+2)=1",
 "have hAfterRoom : i+2<N","by_cases hBoundary : i+2=N","simpa only [hBoundary] using hMLAfter",
 "have hPreviousAfter : i+2-1=i+1","have hThirdIndex : i+2+1=i+3",
 "have hKAfter : k (i+2)=9","have hMAfter : m (i+2)=9",
 "(fun r hr => hMK r (by omega)) hAfterRoom",
 "hMAfter hKAfter hMLAfter hMBAfter hKBAfter"
 ])check(I.core.proof.includes(token),"analytic carry/ray step "+token);
 for(const q of ["k","j","c","b"]){
  check(I.core.proof.includes("have hLow_"+q+"_next :"),"typed low shift "+q);
  check(I.core.proof.includes("have hBack_"+q+"_next :"),"typed reflected shift "+q);
 }
 check(I.core.proof.includes("have hMColumnNext :")&&I.core.proof.includes("have hMColumnAfter :"),"both M equations typed");
 let inverse=I.consumer.proof;
 inverse=U.one(inverse,"GroupThreeMatchedSevenThreeFifteenNext.matched_seven_three_fifteen_next","GroupThreeMatchedSevenThreePairedWraps.matched_seven_three_paired_wraps","parent inverse");
 inverse=U.one(inverse,"hMKAll hBFSecond hThirdRoom hBFThird hFourthRoom hBFFourth hFifthRoom\n    hSixthRoom hBFFifth","hMKAll hBFSecond hThirdRoom hBFThird hFourthRoom hBFFourth hFifthRoom","old caller inverse");
 inverse=U.one(inverse,"have hPairs := hOld.1.2 hSeven","have hPairs := hOld.2 hSeven","old projection inverse");
 inverse=U.one(inverse,"GrowingNineZeroFifteenNoThirteen.growing_nine_zero_fifteen_not_thirteen","GrowingNineZeroFifteenFollowing.growing_nine_zero_fifteen_following","point inverse");
 const begin=inverse.indexOf("    refine ⟨hNew.2,?_⟩"),end=inverse.indexOf("  · have hEleven := hElevenPorts.1",begin);
 check(begin>=0&&end>begin,"complete new return block bounded");
 inverse=inverse.slice(0,begin)+"    simpa only [hNextIndex] using hNew\n"+inverse.slice(end);
 check(inverse===I.consumer.old_proof,"exact whole consumer proof inverse");
 check(I.consumer.append_type.includes("f (i+5)=4 ∨ f (i+5)=9"),"complete forward/older join exposed");
 let match=0;
 for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){
  const v=4+8*a+4*b+2*c+d;
  if(v===13){match++;check(a===1&&b===0&&c===0&&d===1,"thirteen correlated reflected assignment");}
 }
 check(match===1,"unique thirteen reflected tuple1001");
 check(2*9+1+1-20===0,"K9 boundary emits J0");
 check(2*0+1<=1&&2*1+1<9,"K9 boundary cannot emit reflected-Bone");
 check(2*1+1===3&&2*3+1<9,"next Kbackzero gives B≤7");
 check(9+0===9&&9+1===10,"derived M9 low0 and reflected1 persist");
 check(9+9+1-10===9,"next growing matched-nine identity");
 note("current-parent","The entire176 point and matched consumer remain literal in the new full30/full39 statements.");
 note("thirteen","The exact affine F formula forces reflected K/J/C/B at the next column to1001.");
 note("following-boundary","Knext9 would emit J0 and then B≤3, contradicting actual reflected-Bone; hence Knext10.");
 note("low-carries","The previously proved outgoing J/C/B lows are allzero and are kept exactly in the new equations.");
 note("next-K-back","Bnext≥9 forces the next-next K reflected bitone through J/C balances.");
 note("matched-nine","The growing map then forces Mnext9 with low0/back1 and subsequently Mafter=Kafter=9.");
 note("room","If the new source index were exactly N, its derived low carryzero would contradict the original growing carryone. Thus room is internally derived.");
 note("ray","The existing full14 one-ray theorem is applied once to the SAME M/K and actual all-column map; it is not reclassified or reproved.");
 note("correlation","The new exclusion is F14≠13 only in the retained F11three/F12two/F13fifteen actual family.");
 note("four-nine","Combined conclusion-side with177’s five-value forward result, existing F≥4 andF≠18 leave exactlyF14four orF14nine.");
 note("remaining","Other F12/F13/S13 branches and both original M8 phases remain unchanged.");
 note("normalization","All function-index shifts at i+1/i+2/i+3 have explicit equalities and typed equations.");
 note("audit","Every full30/full39 audit argument is applied; all original callers and exact proof inverses are retained.");
 note("status","Author source/data only, independent/native pending; no actual occurrence or global exclusion claim.");
 note("activity","No old graph/census/review suite, host/native/provider/ref or original actual24 edit.");
 O.provenance=U.json({schema:"p196-three-fifteen-no-thirteen-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),inverse:{core_old_type:C.source_type,consumer_old_type:P.source_type,whole_consumer_proof_exact:inverse===I.consumer.old_proof,old_consumer_proof:I.consumer.old_proof},history:I.history});
 O.report=U.json({schema:"p196-three-fifteen-no-thirteen-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

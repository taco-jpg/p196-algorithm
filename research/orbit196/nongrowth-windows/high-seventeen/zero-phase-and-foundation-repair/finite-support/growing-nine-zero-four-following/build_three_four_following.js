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
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"whole dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete pin "+d.id);}
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const C=U.signature(D.core_parent.raw,I.core.parent_name),P=U.signature(D.consumer_parent.raw,I.consumer.parent_name);
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const core="import "+D.core_parent.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace "+I.core.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+
  "theorem "+I.core.name+C.binderText+I.core.extra_binders+":\n    ("+C.returnType+") ∧\n    ("+I.core.append_type+") := by\n"+I.core.start+I.core.common_equations+I.core.finish+"\nend "+I.core.module+"\n";
 const consumer="import "+D.consumer_parent.module+"\nimport "+I.core.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace "+I.consumer.module+"\n\n"+opens+
  "theorem "+I.consumer.name+P.binderText+I.consumer.extra_binders+":\n    ("+P.returnType+") ∧\n    ("+I.consumer.append_type+") := by\n"+I.consumer.proof+"\nend "+I.consumer.module+"\n";
 const O={core_source:core,consumer_source:consumer};
 for(const[id,X,raw,B]of [["core",I.core,core,C],["consumer",I.consumer,consumer,P]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===X.arity,id+" arity");
  check(s.binderText===B.binderText+X.extra_binders,id+" whole caller plus one map");
  check(s.returnType.startsWith("("+B.returnType+") ∧"),id+" whole parent result");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" literal full audit");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" complete applied audit");
  check(U.balanced(raw)&&U.balanced(audit),id+" delimiter scope");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary proof");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:X.arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of helpers)check(U.decl(core,h.name)===h.raw,"literal helper "+h.name);
 check(D.core_parent.raw.includes(I.core.common_equations),"complete next-equation block copied literally");
 check(I.core.extra_binders.includes("hBFNext : nextColumns b (N+1) (i+1)=f (i+1)"),"point only adds actual next B→F");
 check(I.consumer.extra_binders.includes("hBFSixth : nextColumns b (N+1) (i+6)=f (i+6)"),"matched only adds actual sixth B→F");
 for(const token of ["have hKBNext","have hJBNext","have hCBNext","have hBBNext"])
  check(I.core.start.includes(token),"zero reflected inlet "+token);
 for(const token of [
 "have eq_b :","simpa only [hAfterIndex] using hRaw_b",
 "have hKUpper : k (i+1)≤9","have hJUpper : j (i+1)≤9",
 "have hCUpper : c (i+1)≤9","have hBUpper : b (i+1)≤9",
 "have hKSmall : k (i+1)≤8","have hJNine : j (i+1)=9",
 "have hCSmall : c (i+1)≤4","have hJSmall : j (i+1)≤2",
 "have hKZero : k (i+1)=0","have hMBackZero : backCarry m N (i+1)=0",
 "have hMNextZero : m (i+1)=0","have hMLAfter : carry m (i+2)=0",
 "have hJNextForm","have hCNextForm","have hBNextForm","have hFNextForm"
 ])check(I.core.finish.includes(token),"new four-arm proof "+token);
 check(I.core.append_type.includes("8≤f (i+1)"),"explicit useful following lower bound");
 check(I.core.append_type.includes("carry m (i+2)=0 ∧ carry k (i+2)=0 ∧ carry j (i+2)=0"),"complete zero outgoing low frame");
 let p=I.consumer.proof;
 p=U.one(p,"GroupThreeMatchedSevenThreeFourNine.matched_seven_three_four_nine","GroupThreeMatchedSevenThreePairedWraps.matched_seven_three_paired_wraps","parent inverse");
 p=U.one(p,"hMKAll hBFSecond hThirdRoom hBFThird hFourthRoom hBFFourth hFifthRoom\n    hSixthRoom hBFFifth","hMKAll hBFSecond hThirdRoom hBFThird hFourthRoom hBFFourth hFifthRoom","caller inverse");
 p=U.one(p,"intro hSeven hThree hTwo hFifteen hFour","intro hSeven hThree hTwo hFifteen","guard inverse");
 p=U.one(p,"have hPairs := hOld.1.1.2 hSeven","have hPairs := hOld.2 hSeven","pair inverse");
 const newBlock="    have hAfterIndex : (i+5)+2=i+7 := by omega\n    have hBFAtNext : nextColumns b (N+1) ((i+5)+1)=f ((i+5)+1) := by\n      simpa only [hNextIndex] using hBFSixth\n    have hNew := GrowingNineZeroFourFollowing.growing_nine_zero_four_following";
 p=U.one(p,newBlock,"    have hNew := GrowingNineZeroFifteenFollowing.growing_nine_zero_fifteen_following","point/map inverse");
 p=U.one(p,"hPrevious hML hMB hCurrentLow hCurrentBack hBFAtNext","hPrevious hML hMB hCurrentLow hCurrentBack","map argument inverse");
 p=U.one(p,"    simpa only [hNextIndex,hAfterIndex] using hNew.2 hFour","    simpa only [hNextIndex] using hNew","return inverse");
 check(p===I.consumer.old_proof,"exact complete matched proof inverse");
 check(2*9+1-10===9&&2*9>=18,"K9 boundary would make inadmissible reflected-zero C");
 check(2*1+1===3&&2*3>=6&&2*6>9,"K positive would exceed the reflected-zero B bound");
 check(2*(2+2*1+1)===10,"affine C/B ports remain correlated, not independently free");
 check(2*4===8,"actual next B lower4 gives F lower8");
 check(2*(4+4+2+1)+1===23,"formula alone is not a realizability claim; admissibility bounds remain retained");
 note("parent","Entire178 full30/full39 source results are retained.");
 note("inlets","Current Ffour fixes all four next K/J/C/B reflected carries tozero through the exact parent affine formula.");
 note("K-nine","The nine boundary would emit Jnine and C at leasteighteen, contradicting actual C reflectedzero.");
 note("zero-source","The next balances force Kzero and, through the SAME growing M→K, Mzero with reflectedMzero.");
 note("correlation","Next J/C/B/F have the explicit nested affine expressions in the four subsequent actual reflected bits.");
 note("lower-bound","The actual B→F equation exposes Fnext≥8; the bits remain correlated with all admissibility constraints.");
 note("low-frame","Every outgoing M/K/J/C/B low carry iszero.");
 note("single-map","The only new point/consumer input is the corresponding next actual B→F equality; room was already present.");
 note("same-history","The original matched index and all six functions remain exact; no reselection or additional actual24 caller.");
 note("other-arm","F14nine and its179 future alternatives stay unchanged, as do both old M8 phases.");
 note("normalization","The new B equation and consumer shift use explicit typed indices i+1/i+2 and i+6/i+7.");
 note("status","Author source/data checking only; independent and native verification pending.");
 note("activity","No old census/graph/producer/source suite, host/native/ref or original actual24 edit.");
 O.provenance=U.json({schema:"p196-three-four-following-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),inverse:{old_core_type:C.source_type,old_consumer_type:P.source_type,common_equations_literal:D.core_parent.raw.includes(I.core.common_equations),matched_proof_exact:p===I.consumer.old_proof,old_consumer_proof:I.consumer.old_proof},history:I.history});
 O.report=U.json({schema:"p196-three-four-following-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

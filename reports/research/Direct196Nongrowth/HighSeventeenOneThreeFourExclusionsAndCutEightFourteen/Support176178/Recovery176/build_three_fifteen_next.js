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
 const helpers=I.core.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const core="import "+D.foundation.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+I.core.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+I.core.theorem+"\nend "+I.core.module+"\n";
 const P=U.signature(D.parent.raw,I.consumer.parent_name);
 const consumer="import "+D.parent.module+"\nimport "+I.core.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace "+I.consumer.module+"\n\n"+opens+
  "theorem "+I.consumer.name+P.binderText+I.consumer.extra_binders+":\n    ("+P.returnType+") ∧\n    ("+I.consumer.append_type+") := by\n"+I.consumer.proof+"\nend "+I.consumer.module+"\n";
 const O={core_source:core,consumer_source:consumer};
 for(const [id,X,raw] of [["core",I.core,core],["consumer",I.consumer,consumer]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===X.arity,id+" explicit arity");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" full literal audit type");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" complete applied audit");
  check(U.balanced(raw)&&U.balanced(audit),id+" all delimiter scopes");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary proof");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:X.arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 const CS=U.signature(consumer,I.consumer.name),PS=U.signature(core,I.core.name);
 check(CS.binderText===P.binderText+I.consumer.extra_binders,"all original37 callers retained");
 check(CS.returnType.startsWith("("+P.returnType+") ∧"),"entire paired-wrap parent retained");
 check(CS.names.slice(0,P.names.length).join(" ")===P.names.join(" "),"original argument order exact");
 check(CS.names.slice(P.names.length).join(" ")==="hSixthRoom hBFFifth","only next room and B→F map appended");
 check(I.consumer.append_type.startsWith("f i=7 → f (i+2)=3 → f (i+3)=2 → f (i+4)=15 →"),"new guards conclusion-side");
 check(!PS.source_type.includes("Palindrome")&&!PS.source_type.includes("orbit"),"physical point has no orbit claim");
 check(!PS.source_type.includes("f i=15"),"physical point consumes actual carry frame, no unused F-history assumption");
 for(const h of helpers)check(U.decl(core,h.name)===h.raw,"literal helper "+h.name);
 for(const token of [
  "have hPrevSucc : i-1+1=i","have hPreviousBack : backCarry m N (i-1)=0",
  "rw [hMK i (by omega)] at hGrowth","have hKLower : 9≤k i",
  "have hKNineImpossible : k i≠9","have hKTenLower : 10≤k i",
  "have hJSmall : j i≤8","have hCSmall : c i≤4","have hJSmallOne : j i≤1",
  "have hKTen : k i=10","have hMZero : m i=0","have hJForm",
  "have hCForm","have hBForm","have hFForm","have hNotEighteen : f i≠18",
  "have hKBNext : backCarry k (N+1) (i+1)=1","have hJBNext : backCarry j (N+1) (i+1)=1",
  "have hPreviousIndex : i+1-1=i","have hNextIndex : i+1+1=i+2",
  "have hKNextUpper : k (i+1)≤10","have hKNextLower : 9≤k (i+1)",
  "have hKLSecond : carry k (i+2)=1","have hJNextUpper : j (i+1)≤2",
  "have hJNextLower : 9≤j (i+1)"
 ])check(I.core.theorem.includes(token),"analytic point step "+token);
 for(const token of [
  "have hThirdIndex : (i+2)+1=i+3","have hFourthIndex : (i+2)+2=i+4",
  "have hFifthIndex : (i+2)+3=i+5","have hPairs := hOld.2 hSeven hThree",
  "hFuture","have hCBackThird","have hBBackThird",
  "have hPreviousIndex : i+5-1=i+4","have hNextIndex : (i+5)+1=i+6",
  "have hCurrentLow","have hCurrentBack","m k j c b f N (i+5)",
  "hMGrow hKNG hJNG hCNG hBNG hMKAll hKJ hJC hCB hBFFifth",
  "simpa only [hNextIndex] using hNew"
 ])check(I.consumer.proof.includes(token),"SAME older application "+token);
 let eighteen=0;
 for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){
  const F=4+8*a+4*b+2*c+d;
  if(F===18){eighteen++;check(a===1&&b===1&&c===1&&d===0,"eighteen exact next reflected ports");}
  check((F===18)===(a===1&&b===1&&c===1&&d===0),"complete four-bit affine identity "+[a,b,c,d].join(""));
 }
 check(eighteen===1,"exactly one affine eighteen assignment");
 check(2*9+0+1-10===9,"K9 would emit J9");
 check(2*9+1+0-10===9,"J9 would emit C9");
 check(2*9===18&&18>9,"C9 contradicts reflected-B zero");
 check(2*10+1+1-20===2&&9>2,"next K10 upper versus reflected-J lower contradiction");
 check(9+1===10&&10+1<=19,"next K9/10 both have outgoing low carry one");
 note("point-domain","Admissible SAME M,N and K/J/C/B,N+1, growing M→K, four nongrowth clocks, explicit same-row maps and next-column room.");
 note("incoming","Previous M9 with reflected current M0 gives reflected previous M0; the current growing output is K=output M+9.");
 note("nine-boundary","K9 forces J9,C9 and B18, contradicting the actual reflected-Bzero bound. No nine boundary is silently discarded.");
 note("current-frame","The remaining balances force M0,K10, J equal next K reflected bit and exact affine C/B/F formulas.");
 note("eighteen-port","F18 determines the unique next reflected tuple1110.");
 note("following-contradiction","M current0 gives next K≤10, next Kback1 gives K≥9, and lowK1 forces next J≤2 against next Jback1.");
 note("low-frame","The result retains all five outgoing actual low carries: M/K/J/C/B=0/1/0/0/0.");
 note("parent","The entire frozen full37 paired-wrap parent is returned unchanged before the additive result.");
 note("SAME-witness","The consumer uses the original M/K/J/C/B/F, index and every old map; it adds only explicit next room and B→F at the next column.");
 note("guard","The new consequence is conditional on existing F9seven,F11three,F12two,F13fifteen, without a public branch premise.");
 note("future-bound","F13fifteen itself supplies the earlier future range, so no additional range hypothesis is required.");
 note("retained","The F12eleven arm and both original M8 phases remain in the whole parent; no actual occurrence claim is made.");
 note("normalization","All newly shifted indices used across function applications are given explicit equalities before arithmetic.");
 note("status","Author source/data validation only; native and independent source review remain pending.");
 note("activity","No old graph, census, producer, source suite, native, host, ref or actual24 edit.");
 O.provenance=U.json({schema:"p196-three-fifteen-next-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),parent_inverse:{old_binders:P.binderText,new_binders:CS.binderText,old_result:P.returnType,appended_binders:I.consumer.extra_binders,old_names:P.names,exact:true},history:I.history});
 O.report=U.json({schema:"p196-three-fifteen-next-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,actual24_edits:0,old_census:0,old_suites:0}});
 return O;
}
return build(input);

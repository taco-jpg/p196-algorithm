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
 const checks=[],findings=[];const check=(v,n)=>{if(!v)throw Error(n);checks.push({name:n,pass:true});};
 const note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"exact dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"whole dependency pins "+d.id);}
 const helpers=I.helpers.map(n=>({name:n,raw:U.decl(D.helpers.raw,n)}));
 const P=U.signature(D.point_parent.raw,I.core.parent_name);
 let bounds="",records=[];
 for(const r of I.new_bound_rows){
 const q=r.q,W=r.W,ha=r.ha;
 const lines=[
 "  have hBack_"+q+"_next : backCarry "+q+" "+W+" (i+1)≤1 := back_bit "+q+" "+W+" (i+1) "+ha+"\n",
 "  have hBack_"+q+"_after : backCarry "+q+" "+W+" (i+2)≤1 := back_bit "+q+" "+W+" (i+2) "+ha+"\n",
 "  have hCoeff_"+q+"_next : "+q+" (i+1)≤18 := "+ha+".2.2.1 (i+1) (by omega)\n",
 "  have hLow_"+q+"_next : 10*carry "+q+" (i+2)≤"+q+" (i+1)+carry "+q+" (i+1) ∧\n      "+q+" (i+1)+carry "+q+" (i+1)≤10*carry "+q+" (i+2)+9 := by\n    simpa only [hNextIndex] using (low_bounds "+q+" (i+1))\n",
 "  have hReflected_"+q+"_next : 10*backCarry "+q+" "+W+" (i+1)≤"+q+" (i+1)+backCarry "+q+" "+W+" (i+2) ∧\n      "+q+" (i+1)+backCarry "+q+" "+W+" (i+2)≤10*backCarry "+q+" "+W+" (i+1)+9 := by\n    simpa only [hNextIndex] using (back_bounds "+q+" "+W+" (i+1) "+ha+" (by omega))\n"
 ];
 for(const raw of lines){bounds+=raw;records.push({row:q,raw});}
 }
 const opening="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const make=(mod,imports,body)=>imports.map(m=>"import "+m).join("\n")+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+mod+"\n\n"+opening+body+"\nend "+mod+"\n";
 const pointDecl="theorem "+I.core.name+P.binderText+I.core.suffix+":\n    ("+P.returnType+") ∧\n    ("+I.core.result+") := by\n"+I.core.start+bounds+I.core.finish;
 const point=make(I.core.module,[D.point_parent.module],helpers.map(h=>h.raw).join("\n")+"\n"+pointDecl);
 const CP=U.signature(D.consumer_parent.raw,I.consumer.parent_name);
 const consumerDecl="theorem "+I.consumer.name+CP.binderText+I.consumer.suffix+":\n    ("+CP.returnType+") ∧\n    ("+I.consumer.result+") := by\n"+I.consumer.proof;
 const consumer=make(I.consumer.module,[D.consumer_parent.module,I.core.module],consumerDecl);
 const O={point_source:point,consumer_source:consumer};
 for(const [id,mod,name,src,arity]of [["point",I.core.module,I.core.name,point,36],["consumer",I.consumer.module,I.consumer.name,consumer,34]]){
  const s=U.signature(src,name),full=mod+"."+name;
  const audit="import "+mod+"\n\n"+opening+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===arity,id+" full arity");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" full literal audit type");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" all audit arguments applied");
  check(U.balanced(src)&&U.balanced(audit),id+" balanced delimiters");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b/.test(src),id+" ordinary source");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:mod,source:H.textPin(src),audit:H.textPin(audit),endpoints:[{name,fully_qualified_name:full,argument_count:arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of helpers)check(U.decl(point,h.name)===h.raw,"literal helper "+h.name);
 for(const r of records)check(point.includes(r.raw),"typed exact next-column bound "+r.row+" "+records.indexOf(r));


 const ps=U.signature(point,I.core.name),cs=U.signature(consumer,I.consumer.name);
 check(ps.binderText===P.binderText,"point current36 callers byte-identical");
 check(cs.binderText===CP.binderText,"matched current34 callers byte-identical");
 check(ps.returnType.startsWith("("+P.returnType+") ∧"),"whole point36 parent retained");
 check(cs.returnType.startsWith("("+CP.returnType+") ∧"),"whole matched34 parent retained");
 check(I.core.suffix===""&&I.consumer.suffix==="","no added public caller");
 for(const t of [
 "hOld.1.1 hInterval","hNextIndex : i+1+1=i+2","hPreviousIndex : i+1-1=i"
 ])check(I.core.start.includes(t),"exact shared preparation "+t);
 for(const t of [
 "have hMTwo : m i=2","have hKTwelve : k i=12",
 "rcases hValues with hFThree | hFFour",
 "have hCNextFourteen : 14≤c (i+1)",
 "have hJNextSeventeen : 17≤j (i+1)",
 "have hKNextEight : k (i+1)=8",
 "m (i+1)=6+9*backCarry m N (i+1)",
 "have hBAlternatives",
 "have hNoEighteen : f (i+1)≠18 := hNotEighteen hFFour",
 "have hCNextThree : c (i+1)≤3",
 "have hKCases : k (i+1)=9 ∨ k (i+1)=10",
 "m (i+1)=7+9*backCarry m N (i+1)",
 "m (i+1)=8+9*backCarry m N (i+1)",
 "carry m (i+2)=backCarry m N (i+1)"
 ])check(I.core.finish.includes(t),"authored analytic step "+t);
 for(const t of ["hOld.1.1.1.1.1.2.1","hOld.1.1.1.1.2.1","hOld.1.1.1.2 hSeven","exact hPoint.2 hValues hNotEighteen"])
 check(I.consumer.proof.includes(t),"exact SAME matched application "+t);
 check(I.consumer.result==="f i=7 →\n    "+U.replaceNames(I.core.result,{i:"(i+2)"}),"whole correlated result substituted at SAME index");
 check(!I.core.result.includes("backCarry m N (i+1)=0")&&!I.core.result.includes("backCarry m N (i+1)=1"),"M reflected next bit remains the actual free carry");
 check(!I.core.result.includes("backCarry m N (i+2)="),"M after reflected bit unassigned");
 check(2*8+1===17&&2*17-20===14&&2*14+1-20===9,"F3 affine constants17/14/9");
 check(2*9+1+1-20===0,"F4 K9 emits J0");
 check(2*10+1-20===1,"F4 K10 emits J1");
 check(2*(2*0+0)+1===1&&2*(2*1+0)+1===5,"F4 B constants1/5");
 check(2*1===2&&2*5===10,"F4 nextF constants2/10");
 note("scope","Exact original36 and34 callers and whole current parent conclusions remain unchanged.");
 note("current","Current F3/F4 forces SAME M2,K12. No new older function or witness is selected.");
 note("three-current","F3 gives J4,C10,B1 and reflected K/J/C/B next=0/1/1/1.");
 note("three-next","The complete actual balances force next K8,J17or18,C14..17 and B9..16.");
 note("three-M","Next M=6+9*actual reflected M, so both6 and15 remain, with the SAME matching low carry.");
 note("three-wrap","Bnext9 retains the genuine Fnext9/backBafter1/lowBafter0 boundary. Larger B values retain the exact output balance.");
 note("four-current","F4 gives J5,C11,B2 and reflected K/J/C/B next=1/0/0/0.");
 note("four-exclusion","The F4 branch uses only the explicit conclusion-side nextF≠18, separately supplied by canonical166; it is not a new original caller.");
 note("four-next","Excluding nextF18 forces Cnext≤3 and exactly Knext9 or10, with Jnext0 or1 respectively.");
 note("four-M","The two F4 rows retain Mnext7or16 and8or17 through the SAME actual reflected carry.");
 note("ports","Every remaining next J/C/B/F coefficient is an explicit affine expression in the existing reflected K/J/C/B carries.");
 note("room","The same original next-column maps and next room suffice; no i+2 map or future width assumption is added.");
 note("consumer","The complete result is attached at original index i+2 through the exact current matched34 supplier.");
 note("free-boundary","No value is assigned to the following M reflected bit, and no M8 phase is excluded.");
 note("realizability","These are necessary local alternatives, without any claim that a finite or actual196 trajectory realizes them.");
 note("status","Author source/data checks only; independent review and native compilation remain pending.");
 note("activity","No host/native/provider-original/ref, old census/graph/producer, prior-suite replay or actual24 mutation.");
 O.provenance=U.json({schema:"p196-following-three-four-ports-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helper_copies:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),typed_records:records,whole_parent_inverse:{point:{old_type:P.returnType,current_type:ps.returnType,old_callers:P.binderText,current_callers:ps.binderText},consumer:{old_type:CP.returnType,current_type:cs.returnType,old_callers:CP.binderText,current_callers:cs.binderText}},history:I.history,scope:I.scope});
 O.report=U.json({schema:"p196-following-three-four-ports-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,census:0,old_suite:0,actual24_edits:0}});return O;
}
return build(input);

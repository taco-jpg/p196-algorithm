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
 const checks=[],findings=[];const check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});};const note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"whole dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete pin "+d.id);}
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const opening="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n",O={},inverse={};
 for(const id of ["point","consumer"]){
  const X=I[id],P=U.signature(D[id+"_parent"].raw,X.parent_name);
  const imports=id==="point"?[D.point_parent.module,D.zero_ray.module,D.one_ray.module]:[D.consumer_parent.module,I.point.module];
  const source=imports.map(m=>"import "+m).join("\n")+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+X.module+"\n\n"+opening+
   (id==="point"?helpers.map(h=>h.raw).join("\n")+"\n":"")+
   "theorem "+X.name+P.binderText+X.suffix+":\n    ("+P.returnType+") ∧\n    ("+X.result+") := by\n"+X.proof+"\nend "+X.module+"\n";
  const s=U.signature(source,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opening+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===X.arity,id+" complete arity");
  check(s.binderText===P.binderText+X.suffix,id+" exact old callers plus explicit room/maps");
  check(s.returnType.startsWith("("+P.returnType+") ∧"),id+" entire old result retained");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" full literal audit type");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" every audit argument applied");
  check(U.balanced(source)&&U.balanced(audit),id+" balanced complete declarations");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b/.test(source),id+" ordinary Lean source");
  O[id+"_source"]=source;O[id+"_audit"]=audit;
  O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:X.arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
  inverse[id]={old_callers:P.binderText,new_callers:s.binderText,exact_suffix:X.suffix,old_result:P.returnType,new_result:s.returnType};
 }
 for(const h of helpers)check(U.decl(O.point_source,h.name)===h.raw,"literal helper "+h.name);

 const bound=I.borrowed_bound_block;
 check(H.textPin(bound.raw).git_blob===bound.pin.git_blob,"complete borrowed bound block");
 check(D.point_parent.raw.includes(bound.raw),"bound block literally in parent169");
 check(I.point.proof.includes(bound.raw),"bound block literally reused in current proof");
 const ray0=U.signature(D.zero_ray.raw,"growing_matched_nine_zero_ray_impossible");
 const ray1=U.signature(D.one_ray.raw,"growing_matched_nine_ray_impossible");
 check(ray0.names.length===14&&ray1.names.length===14,"both exact ray suppliers have14 explicit arguments");
 check(ray0.names.join(" ")==="m k N i hm hk hi hGrow hMK hMNine hKNine hLow hMBack hKBack","zero ray exact argument order");
 check(ray1.names.join(" ")==="m k N i hm hk hGrow hMap hi hM hK hLow hBackM hBackK","one ray exact argument order");
 check(ray0.returnType==="False"&&ray1.returnType==="False","ray results are contradictions");
 for(const token of [
 "hOld.1.1.2 (Or.inl hThree) hNotFour","have hLower := hOld.1.2 hThree",
 "have hBFrame : carry b (i+2)=1",
 "have hThirdPrevious : i+3-1=i+2","have hFourthIndex : i+3+1=i+4",
 "hMKAll (i+3) (by omega)","have hKUpper : k (i+2)≤16",
 "have hMColumnThird","have hKBackThirdBounds",
 "have hKCases : k (i+2)=5 ∨ k (i+2)=7",
 "have hFNine : f (i+2)=9",
 "have hMNextFifteen : m (i+1)=15",
 "have hMNine : m (i+2)=9",
 "have hKBackThird : backCarry k (N+1) (i+3)=1",
 "GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible",
 "m k N (i+3) hm hk hThirdRoom hMGrow hMKAll",
 "hMThird hKThird hMLowThird hMBackThird hz",
 "have hJEleven : j (i+2)=11","have hCThree : c (i+2)=3",
 "have hKCases : k (i+2)=15 ∨ k (i+2)=16",
 "have hMNextSix : m (i+1)=6",
 "GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible",
 "(fun r hr => hMKAll r (by omega)) hThirdRoom",
 "hMThird hKThird hMLowThird hMBackThird ho",
 "have hJTwelve : j (i+2)=12",
 "have hFBound : 3≤f (i+2) ∧ f (i+2)≤9"
 ])check(I.point.proof.includes(token),"new analytic proof step "+token);
 for(const q of ["m","k","j","c","b"]){
  check(I.point.proof.includes("have hLow_"+q),"normalized current lower carry "+q);
  check(I.point.proof.includes("have hBack_"+q),"normalized current reflected carry "+q);
 }
 for(const q of ["k","j","c","b"])check(I.point.proof.includes("have eq_"+q),"SAME current non-growing equation "+q);
 for(const token of ["have hEarlier := hOld.1","hEarlier.1.1.1.1.1.1.1.2.1","hEarlier.1.1.1.1.1.1.2.1","hEarlier.1.1.1.1.1.2 hSeven","hBFAtFourth","(by omega) hMKAll","exact hPoint.2 hThree hNext hFuture"])
  check(I.consumer.proof.includes(token),"SAME matched application "+token);
 check(I.consumer.result==="f i=7 →\n    "+U.replaceNames(I.point.result,{i:"(i+2)"}),"entire result transported at exact index+2");
 check(I.point.suffix==="\n    (hThirdRoom : i+3<N)\n    (hMKAll : ∀ r, r<N+1 → nextColumns m N r=k r)","point only adds explicit next room and full actual growth map");
 check(I.consumer.suffix==="\n    (hFifthRoom : i+5<N)","matched consumer adds only required room");
 check(I.point.result.includes("m (i+1)=15")&&I.point.result.includes("m (i+1)=6"),"both later M12 wraps retained as correlated alternatives");
 check(I.point.result.includes("backCarry m N (i+2)=0")&&I.point.result.includes("backCarry m N (i+2)=1"),"both later reflected phases kept with their distinct rows");
 check(D.future_actual_context.raw.includes("actual_eighth_ten_ninth_seven_three_two_eleven"),"exact saved canonical future supplier bound");
 check(!/\bby_contra\b/.test(O.point_source+O.consumer_source),"no unavailable bare contradiction tactic");
 const arithmetic=[];
 const algebra=(name,ok,statement)=>{check(ok,name);arithmetic.push({name,statement});};
 algebra("previousF2 bits",2+20===2*(9+2),"Fnext2 balance forces K/J/C/B reflected-after bits0/1/0/0.");
 algebra("previousF11 bits",11+20===2*(9+4+2)+1,"Fnext11 balance forces K/J/C/B reflected-after bits1/1/0/1.");
 algebra("growth lower and upper",6-1===5&&9+6+1===16,"Kafter=outputMafter+6-backMnext+backMafter lies in[5,16].");
 algebra("two K7 row",2*7===14&&2*14+1-20===9,"K7 forces J14,C9 with reflected J-next0.");
 algebra("two K7 nextF9",2*9+1-10===9,"C9/B9 carry wrap gives Fafter9, outside both permitted next ranges.");
 algebra("two growth wrap",5===0+15-10+0&&9+1===10,"K5 forces precedingM15, currentM9, low1/reflected0.");
 algebra("two zero-ray entrance",9===0+9+0&&9+1===10,"If reflectedKthird0, next M/K are9 with the exact low1/back0 ray inlet.");
 algebra("two surviving J11",2*5+1===11,"The zero ray excludes reflectedKthird0 and leaves Jafter11.");
 algebra("two Jback1 bad",2*11+1+1-20===4&&2*4+1===9&&2*9+1-10===9,"J reflected-next1 gives C4/B9/F9, excluded by the future ranges.");
 algebra("two final affine",2*3+1===7&&2*7+1===15,"Surviving C3 yields B7or8 and F15+2*backCthird+backBthird.");
 algebra("eleven K9 bad",2*9+1-10===9&&2*9+1+1-20===0,"K9/J9 forces C0 and B≤2, contrary to B reflected-after1.");
 algebra("eleven K15 bad",2*15+1-20===11&&2*11+1+1-20===4&&2*10+1+1-20===2,"K15 ultimately gives Fafter≤2, below both permitted ranges.");
 algebra("eleven growth wrap",16===9+6+1&&9+0===9,"K16 forces precedingM6, currentM9, low0/reflected1.");
 algebra("eleven one-ray entrance",9+10===9+9+1,"If reflectedKthird1, next M/K are9 with the exact low0/back1 ray inlet.");
 algebra("eleven surviving J12",2*16-20===12,"The one ray excludes reflectedKthird1 and leaves Jafter12.");
 algebra("eleven final affine",2*12+1-20===5&&2*5+1===11&&2*11+1-20===3,"C5+backJ gives B11+2*backJ+backC and F3+4*backJ+2*backC+backB.");
 algebra("eleven range intersection",3+4+2+1===10&&10<12,"The affine upper10 and retained [3,9]or[12,17] ranges imply Fafter≤9.");
 note("domain","The full42 physical parent and full36 matched parent are retained literally as first conjuncts.");
 note("new-inputs","Only point i+3<N and the full SAME M→K map are added; the matched consumer already owns that map and adds only i+5<N.");
 note("future-interface","Both future ranges are explicit conclusion-side implications, supplied by the separately frozen actual172 result.");
 note("two-current","Fnext2 forces exact reflected K/J/C/B after bits0/1/0/0.");
 note("two-ray","Kafter5 forces Mnext15 and Mafter9 low1/back0. A zero reflected K-next would enter the existing zero-ray contradiction one column later.");
 note("two-exit","The remaining row is K/J/C=5/11/3, B7or8 and F15/16/17, with all actual inner bits and low carries retained.");
 note("eleven-current","Fnext11 forces exact reflected K/J/C/B after bits1/1/0/1.");
 note("eleven-ray","Kafter16 forces Mnext6 and Mafter9 low0/back1. A one reflected K-next would enter the existing one-ray contradiction one column later.");
 note("eleven-exit","The remaining row is K/J=16/12, C5+backJ, B11+2*backJ+backC and F in[3,9].");
 note("no-new-ray-proof","The two exact existing full14 ray theorems are applied without copying or re-proving their finite inductions.");
 note("same-functions","The consumer uses the original m,k,j,c,b,f and original index+2, with literal copied previous-column and map transport.");
 note("earlier-phases","Neither original M8 alternative is removed or equated; only later M12/M13 carries become correlated with F12.");
 note("scope","The statements are necessary conditional constraints and do not establish finite realization, actual196 occurrence or branch completion.");
 note("verification","Ordinary Lean source and complete applied audits are constructed; the present report is author source/data checking, not compilation or kernel acceptance.");
 note("activity","No host/native/provider-original/ref, prior graph/census, old review-suite execution or actual24 edit.");
 O.provenance=U.json({schema:"p196-three-paired-wraps-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helper_copies:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),borrowed_bound_block:bound,whole_parent_inverse:inverse,ray_calls:{zero:{supplier:D.zero_ray.pin,type:ray0.source_type},one:{supplier:D.one_ray.pin,type:ray1.source_type}},new_arithmetic:arithmetic,history:I.history,scope:I.scope});
 O.report=U.json({schema:"p196-three-paired-wraps-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

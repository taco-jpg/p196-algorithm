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
 const checks=[];function ck(ok,label,evidence){if(!ok)throw Error(label);checks.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 U.exactPin(I.helpers.raw,I.helpers.pin,"literal helper source");
 U.exactPin(I.prior219.raw,I.prior219.pin,"existing219 interface source");
 const hs=I.helpers.names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}));
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const source="import "+I.foundation.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n"+hs.map(x=>x.raw).join("\n")+"\n"+I.endpoints.map(e=>e.header+" := by\n"+e.proof).join("\n")+"\nend "+I.module+"\n";
 const sigs=I.endpoints.map(e=>U.signature(source,e.name));
 const examples=sigs.map((sig,k)=>"example"+sig.header.slice(("theorem "+I.endpoints[k].name).length)+" := by\n  exact @"+I.module+"."+I.endpoints[k].name+" "+sig.names.join(" ")+"\n");
 const audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\n"+examples.join("\n")+"\n"+I.endpoints.map(e=>"#print axioms "+I.module+"."+e.name).join("\n")+"\n";
 for(let k=0;k<sigs.length;k++){
  const sig=sigs[k],e=I.endpoints[k];
  ck(sig.names.length===e.arity,"full"+e.arity+" explicit caller count "+e.name,sig.names);
  ck(U.balanced(sig.header),"balanced statement "+e.name);
  ck(U.signature(examples[k],"","example").source_type===sig.source_type,"literal complete imported type "+e.name);
  ck(examples[k].includes("exact @"+I.module+"."+e.name+" "+sig.names.join(" ")),"all full arguments applied "+e.name);
 }
 ck(source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(source.match(/^import /gm)||[]).length===1,"Foundation-only exact import");
 ck((source.match(/^theorem /gm)||[]).length===2,"exact two public endpoints");
 ck((source.match(/^#print axioms /gm)||[]).length===0,"source0 reports");
 ck((audit.match(/^#print axioms /gm)||[]).length===2,"audit2 reports");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source),"ordinary Lean with no unavailable tactic");
 for(const h of hs)ck(U.decl(source,h.name)===h.raw,"literal helper "+h.name,H.textPin(h.raw));
 const oldSig=U.signature(I.prior219.raw,I.prior219.endpoint);
 ck(oldSig.names.length===12&&oldSig.binderText.includes("hLow : carry s i=0"),"held219 has the different lowerS0 inlet");
 ck(sigs[0].binderText.includes("hLow : carry s i=1 ∧ carry v i=0"),"new guarded small point has exact lowerSV10");
 ck(sigs[0].binderText.includes("hBack : backCarry s N i=0 ∧ backCarry v N i=0"),"new small point retains both zero reflected carries");
 ck(sigs[0].binderText.includes("hGuard"),"new small point explicitly requires the same-column guard");
 ck(sigs[1].binderText.includes("hRoom : i+1<L"),"strict next Q column room is explicit");
 ck(sigs[1].binderText.includes("hs : Admissible (L+1) s")&&sigs[1].binderText.includes("hv : Admissible (L+1) v"),"S/V share exact grown widthL+1");
 ck(sigs[1].binderText.includes("hQS : nextColumns q L (i+1)=s (i+1)"),"actual next growing map is explicit");
 ck(sigs[1].binderText.includes("nextColumns s (L+1) i=v i")&&sigs[1].binderText.includes("nextColumns s (L+1) (i+1)=v (i+1)"),"both actual S->V maps are explicit");
 ck(sigs[1].binderText.includes("hCurrent : q i=18 ∧ s i=12")&&sigs[1].binderText.includes("hLow : carry s i=0 ∧ carry v i=1"),"exact Q18/S12 and lowerSV01 inlet");
 ck(!sigs[1].binderText.includes("backCarry q")&&!sigs[1].binderText.includes("carry q (i+1)"),"Q lower/reflected carries are not added caller assumptions");
 ck(source.includes("have hNotNine : s i≠9"),"S9 reflected boundary handled explicitly");
 ck(source.includes("have hAfterIndex : i+1+1=i+2")&&source.includes("have hPreviousIndex : i+1-1=i"),"explicit current/next index identities");
 ck(source.includes("have hQAfter : carry q (i+2)=0 ∨ carry q (i+2)=1"),"small explicit Q carry partition");
 ck(source.includes("have hLarge : 8≤s (i+1)"),"actual growing lower bound stated before contradiction");
 const guard=(x,l,b,vl,vb)=>{const a=l+b,t=vl+vb;return x%5===0||(x%5===1&&2*a+t<=5)||(x%5===2&&a===0&&t<=1)||(x%5===4&&(a===2||(a===1&&1<=t)));};
 const smallRows=[],validSmall=[];
 for(let s=0;s<=18;s++)for(const sb of [0,1])for(const vb of [0,1]){
   const sn=Math.floor((s+1)/10),v=2*s+1+sb-10*sn,vn=Math.floor(v/10);
   const tests={target_bounds:0<=v&&v<=18,source_reflected:Math.floor((s+sb)/10)===0,target_reflected:Math.floor((v+vb)/10)===0,guard:guard(s,1,sb,0,vb)};
   const premise=Object.values(tests).every(Boolean),conclusion=s<=4&&sn===0&&vn===0&&v<=9&&v===2*s+1+sb;
   if(premise){ck(conclusion,"guarded lower1 zero-back implication row "+validSmall.length,{s,v,sb,vb,sn,vn});validSmall.push({s,v,sb,vb,sn,vn});}
   smallRows.push({s,v,sb,vb,sn,vn,tests,premise,conclusion});
 }
 ck(smallRows.length===76,"all76 reduced source-coefficient/after-bit valuations");
 const boundary=smallRows.find(x=>x.s===9&&x.sb===0&&x.vb===0);
 ck(!!boundary&&boundary.v===9&&boundary.tests.target_bounds&&boundary.tests.source_reflected&&boundary.tests.target_reflected&&!boundary.tests.guard,"S9/V9 boundary satisfies carry equations and fails precisely the guard",boundary);
 const initial=[];
 for(const sb of [0,1])for(const vb of [0,1]){
  const allowed=guard(12,0,sb,1,vb),sourceNext=1,currentBack=1,v=24+sb-10*(sourceNext+currentBack),vNext=Math.floor((v+1)/10);
  if(allowed)ck(sb===0&&vb===0&&v===4&&vNext===0,"S12 current guard gives reflected00 and lower-next10",{sb,vb,v,vNext});
  initial.push({sb,vb,guard:allowed,v,vNext});
 }
 ck(initial.filter(x=>x.guard).length===1,"only the derived00 reflected inlet survives the first guard");
 const growth=[];
 for(let q=0;q<=18;q++)for(const qb of [0,1]){
  const qNext=Math.floor((q+1)/10),qBack=Math.floor((q+qb)/10),s=(q+1)%10+8+qBack;
  const balance=s+10*(qNext+1)===q+18+1+qBack;
  ck(balance&&s>=8,"Q18 growing next lower bound "+growth.length,{q,qb,qNext,qBack,s});
  growth.push({q,qb,qNext,qBack,s,balance});
 }
 ck(growth.length===38&&Math.min(...growth.map(x=>x.s))===8,"complete38 Q-next valuations retain the exact lower8 boundary");
 ck(growth.every(x=>x.s>4),"growing lower8 contradicts guarded upper4");
 const findings=[
 "The new module imports only the exact accepted Foundation path and copies four already-reviewed private balance helpers literally.",
 "Existing219 full12 requires lowerS0; its interface is recorded but it is neither misapplied nor reproved.",
 "The new full12 point handles lowerS1/lowerV0 with actual reflected S/V00 and an explicit same-column guard.",
 "Reflected S0 gives S<=9; the S9 boundary forces V9 and both following reflected carries0.",
 "That S9 boundary contradicts the residue4 guard with source inlet1 and target inlet0.",
 "The remaining actual nongrowing balance gives S<=4, following S/V lower00 and the exact target expression.",
 "The full16 composition preserves one actual Q widthL, grown S/V widthL+1, and strict i+1<L.",
 "Its first guard at S12 with lowerSV01 forces the actual following reflected carries00.",
 "S12 and its exact S->V map then derive V4 and following lowerSV10 internally.",
 "The full12 point is applied at the same next index using the second guard and both actual maps.",
 "Q18 itself derives Q next lower1 and current reflected1; neither is a new caller hypothesis.",
 "The growing next balance, split only on its actual next carry0/1, forces Snext>=8.",
 "The contradiction is upper4 versus lower8 on the same S next column, without any free-tail completion or guessed port.",
 "The76 reduced small-frame valuations and38 growing valuations validate the new bounded arithmetic only; the Root1408 extension and all old producers are untouched.",
 "All12/16 audit arguments are applied; source0/audit2 reporting is explicit.",
 "Both guards and the exact room requirement remain visible for Direct386's separate actual24 attachment.",
 "No actual196 reachability, actual24 edit, compiler result, old proof replay, census or ref mutation is claimed.",
 "SOURCE_ONLY_UNCOMPILED; independent source and native verification remain pending."
 ];
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:2,endpoints:I.endpoints.map((e,k)=>({name:e.name,fully_qualified_name:I.module+"."+e.name,argument_count:e.arity,arguments:sigs[k].names,statement:sigs[k].source_type,literal_example:examples[k]}))});
 out.data=U.json({schema:"p196-support-233-local-arithmetic-v1",scope:"Only the new guarded lower1 zero-reflected small-frame implication and the Q18-next lower8 bound. No old graph, actual row history or Root1408 producer is executed.",small_cases:smallRows,small_valid:validSmall,initial_guard_cases:initial,growing_cases:growth});
 out.provenance=U.json({schema:"p196-support-233-provenance-v1",foundation:I.foundation,literal_helpers:hs.map(h=>({name:h.name,source:h.source,copy:H.textPin(h.raw)})),existing219_interface:{source:I.prior219.pin,endpoint:I.prior219.endpoint,statement:oldSig.source_type,review:I.prior219.independent_review,scope:I.prior219.scope},scope:I.scope,history:I.history});
 out.report=U.json({schema:"p196-support-233-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_suite:0,old_classifier:0,old_census:0,actual24_edits:0}});
 return out;
}
return build(input);

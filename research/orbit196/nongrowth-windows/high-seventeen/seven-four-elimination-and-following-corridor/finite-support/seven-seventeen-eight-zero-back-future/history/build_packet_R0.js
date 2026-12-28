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
 U.exactPin(I.helpers.raw,I.helpers.pin,"four balance helpers");
 U.exactPin(I.matched.raw,I.matched.pin,"literal matched helper carrier");
 const hs=[...I.matched.helper_names.map(name=>({name,raw:U.decl(I.matched.raw,name),source:I.matched.pin})),...I.helpers.names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}))];
 ck(new Set(hs.map(h=>h.name)).size===8,"eight distinct literal private helpers");
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const source="import "+I.foundation.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n"+hs.map(x=>x.raw).join("\n")+"\n"+I.endpoints.map(e=>e.header+" := by\n"+e.proof).join("\n")+"\nend "+I.module+"\n";
 const sigs=I.endpoints.map(e=>U.signature(source,e.name));
 const examples=sigs.map((s,k)=>"example"+s.header.slice(("theorem "+I.endpoints[k].name).length)+" := by\n  exact @"+I.module+"."+I.endpoints[k].name+" "+s.names.join(" ")+"\n");
 const audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\n"+examples.join("\n")+"\n"+I.endpoints.map(e=>"#print axioms "+I.module+"."+e.name).join("\n")+"\n";
 for(let k=0;k<sigs.length;k++){
  const s=sigs[k],e=I.endpoints[k];
  ck(s.names.length===e.arity,"complete full"+e.arity+" caller count "+e.name,s.names);
  ck(U.balanced(s.header),"balanced full statement "+e.name);
  ck(U.signature(examples[k],"","example").source_type===s.source_type,"literal imported full type "+e.name);
  ck(examples[k].includes("exact @"+I.module+"."+e.name+" "+s.names.join(" ")),"all arguments applied "+e.name);
 }
 ck(source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(source.match(/^import /gm)||[]).length===1,"Foundation-only exact import");
 ck((source.match(/^theorem /gm)||[]).length===2,"two public endpoints");
 ck((source.match(/^#print axioms /gm)||[]).length===0&&(audit.match(/^#print axioms /gm)||[]).length===2,"source0/audit2 report convention");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source),"ordinary Lean source");
 for(const h of hs)ck(U.decl(source,h.name)===h.raw,"literal helper "+h.name,H.textPin(h.raw));
 ck(source.includes("physical_matched_growing_offset f N i 7 4 0"),"exact matched14 use base7 offset4 phase0");
 ck(source.includes("have hACases : carry a (i+1)=0 ∨ carry a (i+1)=1"),"explicit small A-next carry partition");
 ck(source.includes("have hEMin : 7≤e i"),"E lower bound is derived before the next-carry argument");
 ck(source.includes("have hDMax : d i≤9"),"actual D reflected0 gives the upper9 bound internally");
 ck(source.includes("have hEValue : e i=10")&&source.includes("have hDValue : d i=9")&&source.includes("have hAValue : a i=11"),"A11/E10/D9 derived in the correct order");
 ck(sigs[0].binderText.includes("hPrevious : f (i-1)=7 ∧ a (i-1)=17 ∧ e (i-1)=8"),"new previous7/17/8 profile is exact");
 ck(sigs[0].binderText.includes("hDBack : backCarry d (N+3) i=0"),"current D reflected0 is an explicit physical inlet");
 ck(sigs[1].binderText.includes("backCarry d (N+3) i=0 ∧")&&sigs[1].binderText.includes("backCarry u (N+3) i=0 ∧ backCarry r (N+3) i=1"),"consumer uses exact current reflectedDUR001");
 ck(sigs[1].binderText.includes("hPreviousQ : q (i-1)=8 ∧ backCarry q (N+3) (i-1)=0"),"consumer previousQ8/back0 is explicit");
 ck(sigs[1].binderText.includes("hSNotEight : s i≠8"),"same-column forbidden residue appears as a visible caller");
 ck(!sigs[0].binderText.includes("m :")&&!sigs[1].binderText.includes("m :"),"no older M phase restriction added");
 const coreCases=[],validCore=[];
 for(let f=0;f<=18;f++)for(const af of [0,1])for(const aa of [0,1])for(const ae of [0,1])for(const ad of [0,1]){
   const fn=Math.floor(f/10),bf=Math.floor((f+af)/10),a=f%10+7+bf;
   const an=Math.floor((a+1)/10),ba=Math.floor((a+aa)/10),e=(a+1)%10+7+ba;
   const en=Math.floor(e/10),be=Math.floor((e+ae)/10),d=e%10+8+be;
   const dn=Math.floor((d+1)/10),bd=Math.floor((d+ad)/10);
   const values=[f,a,e,d],backs=[bf,ba,be,bd],next=[fn,an,en,dn],after=[af,aa,ae,ad];
   const bounds=values.every(x=>0<=x&&x<=18)&&backs.every(x=>0<=x&&x<=1)&&next.every(x=>0<=x&&x<=1);
   const previous=[Math.floor((7+bf)/10)===0,Math.floor((17+ba)/10)===1,Math.floor((8+be)/10)===0];
   const balance=[a+10*fn===f+7+bf,e+10*(an+1)===a+17+1+ba,d+10*en===e+8+be];
   const premise=bounds&&previous.every(Boolean)&&balance.every(Boolean)&&bd===0;
   const conclusion=a===11&&e===10&&d===9&&f===4+9*bf&&fn===bf&&an===1&&en===1&&dn===1&&ba===1&&be===1&&ad===0;
   const row={values,backs,next,after,bounds,previous,balance,premise,conclusion};
   coreCases.push(row);
   if(premise){ck(conclusion,"three-growing zero-D-back implication "+validCore.length,row);validCore.push(row);}
 }
 ck(coreCases.length===304,"all304 reduced new-core coefficient/after-bit valuations");
 ck(validCore.length===16,"all16 new-core necessary rows");
 ck(new Set(validCore.map(x=>x.values[0])).size===2,"both F4/F13 matched alternatives retained");
 const consumerCases=[],validConsumer=[];
 for(let n=0;n<validCore.length;n++)for(const au of [0,1])for(const ar of [0,1])for(const aq of [0,1]){
   const z=validCore[n],d=z.values[3],dn=z.next[3],db=z.backs[3],ad=z.after[3];
   const u=2*d+1+ad-10*(dn+db),un=Math.floor((u+1)/10),ub=Math.floor((u+au)/10);
   const r=2*u+1+au-10*(un+ub),rn=Math.floor((r+1)/10),rb=Math.floor((r+ar)/10);
   const q=2*r+1+ar-10*(rn+rb),qn=Math.floor(q/10),qb=Math.floor((q+aq)/10),s=q%10+8+qb;
   const bounds=[u,r,q,s].every(x=>0<=x&&x<=18),premise=bounds&&ub===0&&rb===1&&Math.floor((8+qb)/10)===0;
   const row={core_row:n,after:[au,ar,aq],values:[u,r,q,s],next:[un,rn,qn],backs:[ub,rb,qb],premise};
   consumerCases.push(row);
   if(premise){ck(u===9&&r===9&&q===0&&s===8&&un===1&&rn===1&&qn===0&&au===0&&ar===1&&qb===0,"same Q8 predecessor forces forbidden S8 row "+validConsumer.length,row);validConsumer.push(row);}
 }
 ck(consumerCases.length===128&&validConsumer.length===32,"complete128 consumer valuations and32 pre-guard necessary rows");
 ck(validConsumer.every(x=>x.values[3]===8),"no consumer row satisfies the explicit S!=8 guard");
 ck(new Set(validConsumer.map(x=>x.after[2])).size===2,"Q reflected-after bit was not fixed to reach the contradiction");
 const findings=[
 "The new Foundation-only module has full21 and full38 endpoints, with all59 imported-audit arguments applied.",
 "Eight literal helper bodies are pinned; the matched-offset14 arithmetic is reused without reclassification.",
 "The first point uses actual previous F/A/E7/17/8, lowerFAED0101 and previous reflectedFAE010.",
 "Current D reflected0 derives D<=9; no extra numerical upper bound is a caller.",
 "The first growing balance gives A in7..17. An explicit A-next0/1 split derives E>=7.",
 "The next growing balance then forces E10/D9 and A11, with all three outgoing A/E/D lower carries1.",
 "The exact matched14 call at base7/offset4 preserves both F4 and F13 through the actual reflected F carry.",
 "D9 reflected0 also forces its following reflected carry0, retained in the public result.",
 "The full38 consumer uses the same actual D->U->R->Q->S maps, not independent scalar replacements.",
 "Its current reflectedDUR001 and lowerDURQ1110 force U9, R9, Q0 with their exact carry ports.",
 "The actual preceding Q8/reflected0 and growing Q map force SAME S8.",
 "The visible S!=8 premise closes this exact row; it is not a global prefix or arbitrary-history exclusion.",
 "Neither older M phase appears as an extra premise, so both original M8 possibilities are preserved by scope.",
 "The304 core and128 following valuations test only the new finite local balance implications, without replaying prior230 or229 classifications.",
 "The following Q reflected bit remains free in every pre-guard necessary row.",
 "The intended original join targets only229's third F19seven/Q19eight/S19fifteen family, after Direct derives strict next room and the actual S20 guard.",
 "All parent source packets stay unchanged and author/native qualifications are retained.",
 "SOURCE_ONLY_UNCOMPILED; no actual24 edit, native execution, old census, provider or ref action."
 ];
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(source),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:2,endpoints:I.endpoints.map((e,k)=>({name:e.name,fully_qualified_name:I.module+"."+e.name,argument_count:e.arity,arguments:sigs[k].names,statement:sigs[k].source_type,literal_example:examples[k]}))});
 out.data=U.json({schema:"p196-support-234-local-balances-v1",scope:"New seven/seventeen/eight zero-D-back frame and its exact Q8-predecessor consumer only; no old source/census replay or realization claim.",core_cases:coreCases,valid_core:validCore,consumer_cases:consumerCases,valid_consumer:validConsumer});
 out.provenance=U.json({schema:"p196-support-234-provenance-v1",foundation:I.foundation,literal_helpers:hs.map(h=>({name:h.name,source:h.source,copy:H.textPin(h.raw)})),matched_original:I.matched.original,parents:I.parents,scope:I.scope,history:I.history});
 out.report=U.json({schema:"p196-support-234-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_suite:0,old_census:0,actual24_edits:0}});
 return out;
}
return build(input);

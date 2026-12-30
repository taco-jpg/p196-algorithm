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
 const items=[];function ck(ok,label,evidence){if(!ok)throw Error(label);items.push({label,pass:true,...(evidence===undefined?{}:{evidence})});}
 U.exactPin(I.helpers.raw,I.helpers.pin,"old helper source");
 U.exactPin(I.double.raw,I.double.pin,"exact Double source");
 ck(I.foundation.module==="P196.Foundations.LychrelDigitSums","real Foundation module");
 ck(I.foundation.api_excerpt.startsWith("theorem admissible_next"),"held public admissibility transition");
 const helpers=I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name),source:I.helpers.pin}));
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 const pre="import "+I.foundation.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.module+"\n\n"+opens+"\nopen Direct196Nongrowth\n\n";
 const source=pre+helpers.map(h=>h.raw).join("\n")+"\n"+I.boundary_helpers+"\n"+I.endpoints.map(e=>e.header+" := by\n"+e.proof).join("\n")+"\nend "+I.module+"\n";
 let audit="import "+I.module+"\n\n"+opens+"\nopen P196.Direct196Nongrowth\n\n";
 const endpoints=[];
 for(const e of I.endpoints){
  const sig=U.signature(source,e.name);
  ck(sig.names.length===e.arity,e.name+" explicit arity");
  const fq=I.module+"."+e.name;
  const body="example"+sig.header.slice(("theorem "+e.name).length)+" := by\n  exact @"+fq+(sig.names.length?" "+sig.names.join(" "):"")+"\n\n#print axioms "+fq+"\n";
  audit+=body+"\n";
  const at=U.signature(body,"","example");
  ck(at.source_type===sig.source_type,e.name+" full imported type exact");
  ck(body.includes("exact @"+fq+(sig.names.length?" "+sig.names.join(" "):"")),e.name+" complete audit application");
  endpoints.push({name:e.name,fully_qualified_name:fq,argument_count:e.arity,arguments:sig.names,statement:sig.source_type,literal_audit:body});
 }
 for(const h of helpers)ck(U.decl(source,h.name)===h.raw,"literal primitive "+h.name,H.textPin(h.raw));
 ck(source.startsWith("import P196.Foundations.LychrelDigitSums\n"),"only supplied Foundation import");
 ck((source.match(/^import /gm)||[]).length===1,"no extra project dependency");
 ck((source.match(/^theorem /gm)||[]).length===2,"complete full13/full0 public set");
 ck((source.match(/^#print axioms /gm)||[]).length===0,"source0 reports");
 ck((audit.match(/^#print axioms /gm)||[]).length===2,"audit2 reports");
 ck(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(source),"ordinary Lean source only");
 ck(source.includes("s (i+1)=17 ∧ v (i+1)=14"),"17 boundary retained");
 ck(!I.guard.includes("backCarry s L (i+1)"),"following guard uses after-reflected index");
 ck(I.guard.includes("backCarry s L (i+2)")&&I.guard.includes("backCarry v L (i+2)"),"both correct guard after indices");
 ck(source.includes("have hIndex : i+1+1=i+2"),"explicit next-index alias");
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&1<=t)));
 const rows=[],rejected=[];let attempted=0;
 for(let a=9;a<=18;a++)for(let bs=0;bs<=1;bs++)for(let bv=0;bv<=1;bv++){
  attempted++;const ls=Math.floor(a/10),v=2*a+bs-10*(ls+1),lv=Math.floor(v/10);
  const tests={source_reflected:Math.floor((a+bs)/10)===1,target_admissible:0<=v&&v<=18,target_reflected:Math.floor((v+bv)/10)===1,guard:guard(a,bs,bv)};
  const row={s_next:a,v_next:v,source_after_lower:ls,target_after_lower:lv,source_after_reflected:bs,target_after_reflected:bv};
  if(Object.values(tests).every(Boolean)){
   let match=false;
   if(a===9)match=v===9&&ls===0&&lv===0&&bs===1&&bv===1;
   if(a===14)match=v===9&&ls===1&&lv===0&&bs===1&&bv===1;
   if(a===15)match=v===10+bs&&ls===1&&lv===1;
   if(a===16)match=v===12+bs&&ls===1&&lv===1;
   if(a===17)match=v===14&&ls===1&&lv===1&&bs===0;
   ck(match,"following correlated row "+rows.length,row);rows.push(row);
  }else rejected.push({...row,tests});
 }
 ck(attempted===40,"all40 new current-mask candidates");
 ck(rows.length===12,"twelve retained current-mask rows");
 ck(JSON.stringify([...new Set(rows.map(r=>r.s_next))])===JSON.stringify([9,14,15,16,17]),"exact five next values");
 ck(rows.filter(r=>r.s_next===17).length===2,"17 retains both target after-bits");
 const carry=q=>{const c=[0];for(const a of q)c.push(Math.floor((a+c[c.length-1])/10));return c;};
 const advance=q=>{const c=carry(q),d=q.map((a,i)=>(a+c[i])%10);if(c[q.length]!==0)throw Error("Unexpected boundary growth");return {carry:c,digits:d,next:d.map((a,i)=>a+d[d.length-1-i])};};
 const S=I.finite_word,st=advance(S),V=st.next,vt=advance(V);
 const admissible=q=>q.length>0&&q[0]>0&&q.every((a,i)=>0<=a&&a<=18&&a===q[q.length-1-i]&&(i!==q.length-1-i||a%2===0));
 ck(admissible(S),"complete finite S admissible");
 ck(admissible(V),"complete finite V admissible");
 ck(JSON.stringify(V)==="[3,9,14,1,1,14,9,3]","complete finite actual S-to-V word");
 ck(st.carry[8]===0&&vt.carry[8]===0,"both actual nongrowth clocks");
 for(let i=0;i<8;i++){
  ck(st.carry[i+1]===Math.floor((S[i]+st.carry[i])/10),"finite S carry "+i);
  ck(vt.carry[i+1]===Math.floor((V[i]+vt.carry[i])/10),"finite V carry "+i);
  ck(V[i]===st.digits[i]+st.digits[7-i],"finite S-to-V map "+i);
 }
 ck(S[1]===9&&V[1]===9&&S[2]===17&&V[2]===14,"finite original and next coefficients");
 ck(st.carry[1]===0&&vt.carry[1]===0&&st.carry[2]===0&&vt.carry[2]===0,"finite lower inlets00/00");
 ck(st.carry[7]===1&&vt.carry[7]===1&&st.carry[6]===1&&vt.carry[6]===1,"finite reflected inlets11/11");
 ck(st.carry[2]+st.carry[5]===0&&vt.carry[2]+vt.carry[5]===0,"finite next guard inlets exactly0/0");
 ck(guard(S[2],st.carry[2]+st.carry[5],vt.carry[2]+vt.carry[5]),"actual finite17 guard");
 ck(source.includes("NormalizationBridge.admissible_next nineBoundarySource 8"),"public Foundation carries complete admissibility transport");
 ck(source.includes("nineBoundarySource_admissible,hV"),"finite source certificate uses both whole admissibilities");
 const findings=[
 "The original current frame forces lower00 and reflected11 at the following index before any guard use.",
 "The following guard uses lowerS(i+1)+backS(i+2) and lowerV(i+1)+backV(i+2).",
 "The corrected exact following values are9/14/15/16/17. Eighteen is excluded;17 is retained.",
 "The9 repeat has both next lower bits0 and after-reflected bits1.",
 "The14 exit gives target9 with lower10 and after-reflected11.",
 "The15/16 exits preserve both after-reflected bits, with target10+bit or12+bit.",
 "The17 exit forces the source after-reflected bit0, target14, and leaves the target after-bit free.",
 "The public premise expands the exact established DoubleLowGuard arithmetic; no guard transport is assumed.",
 "The Foundation-only point has13 explicit arguments and does not require a target nongrowth clock beyond the supplied target admissibility.",
 "The source transition maps are explicit on the SAME S/V functions.",
 "The finite8-column certificate proves that the previously proposed exclusion of17 was false in this local domain.",
 "The exact finite S/V words are one fixed counterexample, not a graph or ancestor search and not an actual196 witness.",
 "All five primitive helpers are literal; the finite admissibility step reuses public Foundation admissible_next.",
 "Both full13/full0 types and applied imported examples are complete; source0/audit2 is explicit.",
 "No old census, graph, producer, source suite, host, native, ref or actual24 edit occurred.",
 "The preliminary non-source17 claim and the canceled pre-dispatch write are retained as history."
 ];
 const out={source,audit:audit.trimEnd()+"\n"};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:H.textPin(out.source),audit:H.textPin(out.audit),source_print_axioms:0,imported_audit_print_axioms:2,endpoints});
 out.data=U.json({schema:"p196-support-228-exact-new-local-check-v1",attempted,rows,rejected,finite_counterexample:{S,V,W:vt.next,source_carry:st.carry,target_carry:vt.carry},scope:I.data_scope});
 out.provenance=U.json({schema:"p196-support-228-provenance-v1",helpers:helpers.map(h=>({name:h.name,source:h.source,copy:H.textPin(h.raw)})),foundation:I.foundation,double:I.double.pin,expanded_guard:I.guard,history:I.history});
 out.report=U.json({schema:"p196-support-228-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:items.length,findings:findings.length,items,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return out;
}
return build(input);

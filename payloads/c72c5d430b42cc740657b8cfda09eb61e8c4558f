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
 const checks=[],findings=[];
 function check(ok,label){if(!ok)throw Error(label);checks.push({label,pass:true});}
 function note(label,text){findings.push({label,text});}
 check(I.status==="SOURCE_ONLY_UNCOMPILED","explicit source-only status");
 check(I.foundation.module==="P196.Foundations.LychrelDigitSums","exact accepted Foundation module name");
 U.exactPin(I.helpers.raw,I.helpers.pin,"held literal helper source");
 for(const dep of I.dependencies)U.exactPin(dep.raw,dep.pin,"held context "+dep.id);
 const helpers=I.helper_names.map(name=>({name,raw:U.decl(I.helpers.raw,name)}));
 check(helpers.length===7,"seven existing helper declarations only");
 const header="import "+I.foundation.module+"\n\n"+
  "set_option autoImplicit false\nset_option Elab.async false\n"+
  "set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  "namespace "+I.module+"\n\n"+
  "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "open Direct196Nongrowth\n\n";
 const source=header+helpers.map(x=>x.raw).join("\n")+"\n"+
  I.endpoints.map(x=>x.header+" := by\n"+x.proof).join("\n")+
  "\nend "+I.module+"\n";
 const records=I.endpoints.map(endpoint=>{
  const sig=U.signature(source,endpoint.name);
  check(sig.names.length===endpoint.arity,"exact full"+endpoint.arity+" "+endpoint.name);
  check(sig.header===endpoint.header+" ","literal endpoint type "+endpoint.name);
  check(sig.names.every(x=>/^[A-Za-z][A-Za-z0-9]*$/.test(x)),"all explicit named arguments "+endpoint.name);
  const full=I.module+"."+endpoint.name;
  const example="example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n";
  const audited=U.signature(example,"","example");
  check(audited.source_type===sig.source_type,"complete literal imported type "+endpoint.name);
  check(audited.names.join(" ")===sig.names.join(" "),"complete applied imported arguments "+endpoint.name);
  check(example.includes("exact @"+full+" "+sig.names.join(" ")),"no unapplied theorem audit "+endpoint.name);
  return {name:endpoint.name,fully_qualified_name:full,argument_count:sig.names.length,arguments:sig.names,statement:sig.source_type,literal_example:example};
 });
 const audit="import "+I.module+"\n\n"+
  "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
  "open P196.Direct196Nongrowth\n\n"+
  records.map(r=>r.literal_example+"\n#print axioms "+r.fully_qualified_name+"\n").join("\n");
 check((source.match(/^import /gm)||[]).length===1,"Foundation-only source import");
 check((source.match(/^theorem /gm)||[]).length===2,"two public endpoints only");
 check((source.match(/^#print axioms /gm)||[]).length===0,"zero source axiom reports");
 check((audit.match(/^#print axioms /gm)||[]).length===2,"two imported axiom reports");
 check(!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(source),"no placeholder, new axiom, native evaluator or bare contradiction tactic");
 check(audit.includes("open P196.Direct196Nongrowth")&&!audit.includes("\nopen Direct196Nongrowth\n"),"qualified imported audit namespace");
 for(const helper of helpers)check(U.decl(source,helper.name)===helper.raw,"literal helper "+helper.name);
 const point=U.decl(source,I.endpoints[0].name),guard=U.decl(source,I.endpoints[1].name);
 for(const token of [
  "(hRoom : 0<i ∧ i+1<N)",
  "(hCurrent : f i=10 ∧ a i=9 ∧ e i=18 ∧ d i=12)",
  "(hLow : carry a i=0 ∧ carry d i=0 ∧ carry u i=1 ∧ carry r i=1)",
  "(hABack : backCarry a (N+1) i=0)",
  "(hPreviousQ : q (i-1)=0)",
  "(hNextF : f (i+1)=9)",
  "(hFBack : backCarry f N (i+1)=1)"
 ])check(point.includes(token),"exact point premise "+token);
 for(const token of [
  "have hPreviousIndex : i+1-1=i := by omega",
  "have hBeforeIndex : i-1+1=i := by omega",
  "have hAfterIndex : i+1+1=i+2 := by omega",
  "rw [hPreviousIndex,hFA] at hFAGrowth",
  "rw [hPreviousIndex,hAE] at hAEGrowth",
  "rw [hPreviousIndex,hED] at hEDGrowth",
  "rw [hQS] at hQSGrowth",
  "have hQPreviousLowBit",
  "have hQBackPrevious : backCarry q (N+3) (i-1)=0 := by omega",
  "have hQLow : carry q i=0 := by omega"
 ])check(point.includes(token),"explicit index/carry transport "+token);
 for(const name of ["hFColumnNext","hAColumnNext","hEColumnNext","hEBackNextBounds","hDBackNextBounds","hDLowNextBounds","hDUNextBalance","hUBackNextBounds","hULowNextBounds","hURNextBalance","hRBackNextBounds"]){
  const p=point.indexOf("have "+name+" :");
  check(p>=0,"typed next fact "+name);
  const z=point.indexOf("\n  have ",p+1);
  const block=point.slice(p,z<0?undefined:z);
  check(block.includes("simpa only [hAfterIndex"),"normalized next fact "+name);
 }
 const fullArgs=records[0].arguments.slice(0,-1).join(" ");
 check(guard.includes(fullArgs.split(" ").slice(0,18).join(" ")),"same functions widths admissibilities and room in consumer");
 check(guard.includes("hFA hAE hED hDU hUR hRQ hQS hCurrent hLow hABack hPreviousQ hNextF hOne"),"all same point fields in guarded application");
 check(records[1].statement.includes("(i+2<N → f (i+2)≤9)"),"additional coefficient room is conclusion-side only");
 check(!U.signature(source,I.endpoints[1].name).binderText.includes("i+2<N"),"no stronger room caller");
 check(guard.includes("hSNotThree hForced.1"),"same S-index contradiction");
 check(guard.includes("have hAfter : backCarry f N (i+2)=0 := by omega"),"second reflected zero forced from F-next nine");
 const bits=[0,1],rows=[];
 const valid=(x)=>Number.isInteger(x)&&x>=0&&x<=18;
 const backOK=(v,b,bb)=>10*b<=v+bb&&v+bb<=10*b+9;
 const lowOK=(v,l,ll)=>10*ll<=v+l&&v+l<=10*ll+9;
 for(let mask=0;mask<256;mask++){
  const b=Array.from({length:8},(_,n)=>(mask>>n)&1);
  const [fl,el,ab2,eb2,db2,ub2,rb2,qb1]=b;
  const cur={f:10,a:9,e:18,d:12,u:5,r:11,q:3,s:3};
  const nxt={f:9,a:1,e:10,d:10,u:1+db2,r:2*(1+db2)+ub2};
  const lo={f:[fl,1,1],a:[0,0,0],e:[el,1,1],d:[0,1,1],u:[1,0,0],r:[1,1,0],q:[0,0]};
  const ba={f:[1,1,1],a:[0,0,ab2],e:[1,1,eb2],d:[1,1,db2],u:[0,0,ub2],r:[1,0,rb2],q:[0,qb1]};
  let ok=true;
  for(const q of ["f","a","e","d","u","r"]){
   ok=ok&&valid(cur[q])&&valid(nxt[q])&&lowOK(cur[q],lo[q][0],lo[q][1])&&lowOK(nxt[q],lo[q][1],lo[q][2]);
   ok=ok&&backOK(cur[q],ba[q][0],ba[q][1])&&backOK(nxt[q],ba[q][1],ba[q][2]);
  }
  ok=ok&&lowOK(cur.q,0,0)&&backOK(cur.q,0,qb1);
  const growth=(q)=>((nxt[q]+lo[q][1])%10)+cur[q]+ba[q][1]-10*ba[q][0];
  ok=ok&&growth("f")===nxt.a&&growth("a")===nxt.e&&growth("e")===nxt.d;
  const ng0=(q)=>2*cur[q]+lo[q][0]+ba[q][1]-10*(lo[q][1]+ba[q][0]);
  const ng1=(q)=>2*nxt[q]+lo[q][1]+ba[q][2]-10*(lo[q][2]+ba[q][1]);
  ok=ok&&ng0("d")===cur.u&&ng1("d")===nxt.u&&ng0("u")===cur.r&&ng1("u")===nxt.r&&ng0("r")===cur.q;
  ok=ok&&cur.s===cur.q+0+0&&nxt.u<=2&&nxt.r<=5&&cur.s%5===3;
  check(ok,"new local fixed-frame balance "+mask);
  rows.push({mask,free_bits:b,current:cur,following:nxt,lower:lo,reflected:ba});
 }
 check(rows.length===256,"all256 declared free-bit assignments checked");
 check(new Set(rows.map(x=>x.following.u)).size===2,"both following U1/2 choices retained");
 check(new Set(rows.map(x=>x.following.r)).size===4,"all following R2/3/4/5 choices retained");
 const findingsData=[
 ["inlet","The exact original branch supplies F/A/E/D10/9/18/12, lower A/D/U/R0011, reflected A0, preceding Q0 and following F9. No older M or K value is assumed in the new point."],
 ["first-growth","Under following reflectedF1, current F10 forces lowerFnext1/reflectedFcurrent1; output of following F9 is zero, so actual growing F-to-A gives A-next1."],
 ["A-reflection","Current A9/reflectedA0 forces next reflectedA0; current lowerA0 forces next lowerA0. Thus the actual A-to-E growing equation gives E-next10."],
 ["third-growth","Current E18 forces next lowerE1/current reflectedE1; E-next10 forces next reflectedE1 and output1, yielding D-next10."],
 ["D-to-U","Current D12/lowerD0 and D-next10 force U-current5 and U-next=1+actual reflectedDafter, preserving both values1/2."],
 ["U-to-R","The small actual U-next forces its reflected bit zero; both U balances give R-current11 and R-next<=5."],
 ["R-to-Q","The small actual R-next forces its reflected bit zero; current R lowerone and the actual nongrowing map give Q-current3."],
 ["Q-previous","Preceding Q0 derives current lowerQ0 and preceding reflectedQ0 internally from the public forward/reflected bounds. Neither is an extra caller."],
 ["Q-to-S","Current Q3 has reflectedQ0 and output3; the actual growing Q-to-S equation yields SAME S-current3."],
 ["guard","Only the SAME S-current !=3 is required for the consumer. An actual palindrome or DoubleLowGuard application must establish this within its own exact range."],
 ["next-reflection","The guarded conclusion first forces following reflectedF0. Following F9 then forces the next reflectedF0, with no assumption on a distant tail."],
 ["room","The base room is exactly0<i and i+1<N. The later F coefficient bound keeps i+2<N as an implication in the conclusion."],
 ["free-ports","The new local DATA checks256 free-bit assignments and retains U1/2 and R2..5. It does not claim symmetric-word or orbit realizability."],
 ["old-corridor","The reviewed54b87 corridor has lower0100/reflected1011 and does not match224's1100/0011 inlet. No repetition or K-exit exclusion is asserted here."],
 ["scope","Foundation-only, source-only/uncompiled. Direct alone owns any actual24 integration. Both original M phases and every possible later K exit are preserved."],
 ["audit","Both full38 imported examples reproduce the full statements, explicitly apply all38 arguments, and emit two axiom reports; the source emits zero."],
 ["activity","No old graph/census, author producer, old proof suite, host, native, ref or actual24 source action."]
 ];
 for(const x of findingsData)note(...x);
 const out={source,audit};
 out.metadata=U.json({schema:"p196-source-endpoints-v1",status:I.status,module:I.module,source:H.textPin(source),audit:H.textPin(audit),endpoints:records,source_print_axioms:0,imported_audit_print_axioms:2});
 out.data=U.json({schema:"p196-support-225-local-balances-v1",scope:I.data.scope,free_bits:I.data.free_bits,rows,complete_assignments:256});
 out.provenance=U.json({schema:"p196-support-225-provenance-v1",foundation:I.foundation,helpers:helpers.map(x=>({name:x.name,source:I.helpers.pin,declaration:H.textPin(x.raw)})),dependencies:I.dependencies.map(({id,pin,scope})=>({id,pin,scope})),ownership:I.ownership,history:I.history});
 out.report=U.json({schema:"p196-support-225-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,H.textPin(v)])),activity:I.history});
 return out;
}
return build(input);

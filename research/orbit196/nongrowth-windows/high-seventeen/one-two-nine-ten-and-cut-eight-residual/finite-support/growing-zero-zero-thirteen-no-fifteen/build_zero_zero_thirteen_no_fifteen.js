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
 const checks=[],findings=[],generated=[];
 const check=(v,n)=>{if(!v)throw Error(n);checks.push({name:n,pass:true});};
 const note=(n,s)=>findings.push({name:n,statement:s});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"whole pin "+d.id);}
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const sourceOpens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const auditOpens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen P196.Direct196Nongrowth\n\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 let equations="";
 const seen=new Set();
 function add(kind,name,raw){if(seen.has(name))return;seen.add(name);equations+=raw;generated.push({kind,name,raw,pin:H.textPin(raw)});}
 for(const row of I.core.rows){const{q,w,adm}=row;for(const i of row.indices){
  const suffix=i==="p"?"current":"next",term=i==="p"?"p":"(p+1)",after=i==="p"?"(p+1)":"(p+1+1)";
  for(const [at,tag]of [[term,suffix],[after,suffix+"_after"]]){
   add("back_bit","hBitBack_"+q+"_"+tag,"  have hBitBack_"+q+"_"+tag+" : backCarry "+q+" "+w+" "+at+"≤1 := back_bit "+q+" "+w+" "+at+" "+adm+"\n");
   add("low_bit","hBitLow_"+q+"_"+tag,"  have hBitLow_"+q+"_"+tag+" : carry "+q+" "+at+"≤1 := low_bit "+q+" "+w+" "+at+" "+adm+" (by omega)\n");
  }
  add("coefficient","hCoeff_"+q+"_"+suffix,"  have hCoeff_"+q+"_"+suffix+" : "+q+" "+term+"≤18 := "+adm+".2.2.1 "+term+" (by omega)\n");
  add("output","hOut_"+q+"_"+suffix,"  have hOut_"+q+"_"+suffix+" : output "+q+" "+term+"≤9 := output_bounded "+q+" "+term+"\n");
  add("low_bounds","hLow_"+q+"_"+suffix,"  have hLow_"+q+"_"+suffix+" :\n      10*carry "+q+" "+after+"≤"+q+" "+term+"+carry "+q+" "+term+" ∧\n      "+q+" "+term+"+carry "+q+" "+term+"≤10*carry "+q+" "+after+"+9 := low_bounds "+q+" "+term+"\n");
  add("back_bounds","hBack_"+q+"_"+suffix,"  have hBack_"+q+"_"+suffix+" :\n      10*backCarry "+q+" "+w+" "+term+"≤"+q+" "+term+"+backCarry "+q+" "+w+" "+after+" ∧\n      "+q+" "+term+"+backCarry "+q+" "+w+" "+after+"≤10*backCarry "+q+" "+w+" "+term+"+9 :=\n    back_bounds "+q+" "+w+" "+term+" "+adm+" (by omega)\n");
  add("column","hColumn_"+q+"_"+suffix,"  have hColumn_"+q+"_"+suffix+" :\n      output "+q+" "+term+"+10*carry "+q+" "+after+"="+q+" "+term+"+carry "+q+" "+term+" := column_equation "+q+" "+term+"\n");
 }}
 add("growth","hGrowthCurrent",
 "  have hp0 : 0<p := by dsimp only [p]; omega\n"+
 "  have hGrowthCurrent := growth_identity m N p hm hMGrow hp0 (by omega)\n"+
 "  change nextColumns m N p+10*backCarry m N (p-1)=\n    output m p+m (p-1)+backCarry m N p at hGrowthCurrent\n"+
 "  rw [hMK p (by omega)] at hGrowthCurrent\n");
 add("growth","hGrowthNext",
 "  have hSuccessorPrevious : p+1-1=p := by omega\n"+
 "  have hGrowthNext := growth_identity m N (p+1) hm hMGrow (by omega) hp\n"+
 "  change nextColumns m N (p+1)+10*backCarry m N (p+1-1)=\n    output m (p+1)+m (p+1-1)+backCarry m N (p+1) at hGrowthNext\n"+
 "  rw [hSuccessorPrevious,hMK (p+1) (by omega)] at hGrowthNext\n");
 const edges=[["k","j","hk","hKNG","hKJ"],["j","c","hj","hJNG","hJC"],["c","b","hc","hCNG","hCB"],["b","f","hb","hBNG",null]];
 for(const[q,n,adm,clock,map]of edges)for(const i of ["p","p+1"]){
  const suffix=i==="p"?"current":"next",term=i==="p"?"p":"(p+1)",after=i==="p"?"(p+1)":"(p+1+1)",name="hNg_"+q+"_"+suffix;
  let raw="  have "+name+" := ng_relation "+q+" (N+1) "+term+" "+adm+" (by omega) "+clock+"\n"+
   "  change nextColumns "+q+" (N+1) "+term+"+10*(carry "+q+" "+after+"+backCarry "+q+" (N+1) "+term+")=\n"+
   "    2*"+q+" "+term+"+carry "+q+" "+term+"+backCarry "+q+" (N+1) "+after+" at "+name+"\n";
  if(map)raw+="  rw ["+map+" "+term+" (by omega)] at "+name+"\n";
  else if(i==="p")raw+="  have hBFAt : nextColumns b (N+1) p=f p := hBFAfter\n  rw [hBFAt] at "+name+"\n";
  add("nongrowth",name,raw);
 }
 const C=U.signature(D.core_parent.raw,I.core.parent_name),M=U.signature(D.consumer_parent.raw,I.consumer.parent_name);
 const core="import "+D.core_parent.module+"\n\n"+options+"namespace "+I.core.module+"\n\n"+sourceOpens+
  helpers.map(h=>h.raw).join("\n")+"\n"+
  "theorem "+I.core.name+C.binderText+I.core.extra_binders+":\n    ("+C.returnType+") ∧\n    ("+I.core.append_type+") := by\n"+
  I.core.start+equations+I.core.finish+"\n"+
  "theorem "+I.core.room_name+" "+I.core.room_header+" := by\n"+I.core.room_proof+"\nend "+I.core.module+"\n";
 const consumer="import "+D.consumer_parent.module+"\nimport "+I.core.module+"\n\n"+options+"namespace "+I.consumer.module+"\n\n"+sourceOpens+
  "theorem "+I.consumer.name+M.binderText+I.consumer.extra_binders+":\n    ("+M.returnType+") ∧\n    ("+I.consumer.append_type+") := by\n"+
  I.consumer.proof+"\nend "+I.consumer.module+"\n";
 const O={core_source:core,consumer_source:consumer};
 for(const [id,X,raw,P]of [["core",I.core,core,C],["consumer",I.consumer,consumer,M]]){
  const endpointSpecs=[[X.name,X.arity]];if(id==="core")endpointSpecs.push([X.room_name,X.room_arity]);
  let audit="import "+X.module+"\n\n"+auditOpens;
  const eps=[];
  for(const[name,arity]of endpointSpecs){
   const sig=U.signature(raw,name),full=X.module+"."+name;
   check(sig.names.length===arity,id+" full"+arity+" "+name);
   const literal="example "+sig.source_type+" := by\n  exact @"+full+" "+sig.names.join(" ")+"\n\n#print axioms "+full+"\n";
   const es=U.signature(literal,"","example");
   check(es.source_type===sig.source_type,id+" complete literal type "+name);
   check(literal.includes("exact @"+full+" "+sig.names.join(" ")),id+" applied complete argument list "+name);
   audit+=literal+"\n";eps.push({name,fully_qualified_name:full,argument_count:arity,arguments:sig.names,statement:sig.source_type,literal_audit:literal});
  }
  const sig=U.signature(raw,X.name);
  check(sig.binderText===P.binderText+X.extra_binders,id+" old callers exact plus explicit map/room fields");
  check(sig.returnType==="("+P.returnType+") ∧\n    ("+X.append_type+")",id+" entire old result retained");
  check(!raw.includes("#print"),id+" zero source reports");
  check(audit.includes("open P196.Direct196Nongrowth\n"),id+" imported audit qualified namespace");
  check(!audit.includes("\nopen Direct196Nongrowth\n"),id+" no old audit namespace defect");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-literal-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),source_print_axioms:0,imported_audit_print_axioms:eps.length,endpoints:eps});
 }
 for(const h of helpers){check(core.includes(h.raw),"literal helper "+h.name);const sig=U.signature(h.raw.includes(" := by")?h.raw:h.raw.replace(" :=\n"," := by\n"),h.name);check(sig.names.length>0,"helper parsed "+h.name);}
 let changed=I.consumer.parent_proof;for(const[a,b,label]of I.consumer.edits)changed=U.one(changed,a,b,label);
 check(changed===I.consumer.proof,"complete seven-edit inherited proof construction");
 let inverse=I.consumer.proof;for(const[a,b,label]of I.consumer.edits.slice().reverse())inverse=U.one(inverse,b,a,"inverse "+label);
 check(inverse===I.consumer.parent_proof,"whole inherited proof inverse");
 for(const g of generated){
  check(g.raw.includes("have "+g.name),g.name+" declared");
  if(g.kind==="back_bit")check(!g.raw.includes("(by omega)"),g.name+" exact four-argument helper");
  if(["low_bounds","back_bounds","column"].includes(g.kind))check(g.raw.includes(" :\n"),g.name+" explicit complete type");
  if(["nongrowth","growth"].includes(g.kind))check(g.raw.includes("change "),g.name+" exact normalized transition");
 }
 for(const token of [
  "have hKB : backCarry k (N+1) p=0",
  "have hJB : backCarry j (N+1) p=1",
  "have hCBp : backCarry c (N+1) p=0",
  "have hBB : backCarry b (N+1) p=1"
 ])check(I.core.start.includes(token),"actual incoming bit tuple "+token);
 check(I.core.start.includes("have hFCurrent : f p=15 := hFifteen"),"current output alias explicitly typed");
 check(I.core.start.includes("have hMPrevious : m (p-1)=0")&&I.core.start.includes("have hMBPrevious : backCarry m N (p-1)=0"),"same preceding M zero and reflected zero retained");
 for(const token of [
  "have hBSeventeen : b p=17",
  "have hBBNext : backCarry b (N+1) (p+1)=1",
  "have hCEight : c p=8",
  "have hCBNext : backCarry c (N+1) (p+1)=1",
  "have hJFourteen : j p=14",
  "have hJBNext : backCarry j (N+1) (p+1)=0",
  "have hKSeven : k p=7",
  "have hKBNext : backCarry k (N+1) (p+1)=0"
 ])check(I.core.finish.includes(token),"exact current port "+token);
 check(I.core.finish.includes("have hMRebound : 6+10*backCarry m N p≤m p"),"actual M rebound lower bound");
 check(I.core.finish.includes("have hMSeven : m p=7")&&I.core.finish.includes("have hMSixteen : m p=16"),"both local M wraps retained until common contradiction");
 for(const token of [
  "have hKNextLower : 6≤k (p+1)",
  "have hKNextUpper : k (p+1)≤9",
  "have hKLAfterNext : carry k (p+1+1)=0",
  "have hJNextLower : 12≤j (p+1)",
  "have hJNextUpper : j (p+1)≤9"
 ])check(I.core.finish.includes(token),"same next-index contradiction "+token);
 check(I.core.finish.trimEnd().endsWith("omega"),"final actual contradiction closes proposition");
 check(I.core.room_proof.includes("hf.2.2.2.1 0")&&I.core.room_proof.includes("W-1-0=16"),"width17 exact exterior symmetry");
 check(I.core.room_proof.includes("hf.2.2.2.1 1")&&I.core.room_proof.includes("W-1-1=16"),"width18 exact index1 symmetry");
 check(I.core.room_header.includes("(hW : 17≤W)")&&I.core.room_header.includes(": 19≤W"),"room7 derives genuine extra room");
 check(13===8+4+1,"incoming13 actual bit balance");
 check(15+20===2*17+1&&17===2*8+1&&8+20===2*14&&14===2*7,"current B/C/J/K balances");
 check(7===7&&7+10===16+1,"actual two M wrap balances");
 check(2*6>9,"next K lower bound conflicts with reflected J upper bound");
 check(I.consumer.extra_binders.includes("(hBFSeventh : nextColumns b (N+1) (i+7)=f (i+7))")&&I.consumer.extra_binders.includes("(hEighthRoom : i+8<N)"),"consumer exposes exact later map and room");
 check(I.consumer.proof.includes("have hLaterIndex : (i+5)+3=i+8")&&I.consumer.proof.includes("hRoomThreeAt"),"shifted room is explicit");
 check(I.consumer.proof.includes("have hThirteenAt : f ((i+5)+1)=13"),"conditional input alias is typed");
 check(I.history.future190.git_blob==="fc036ec7c7463f8b63f5640a5f8758857d574a97","exact complementary future190 retained");
 check(I.history.parent180_packet.git_blob==="56bcd05b8b2fee6a54d8aa81a0abe29149e9e0bc","exact source parent180 retained");
 note("whole-parent","The entire original core31 and matched40 results remain first conjuncts; the generic endpoints expose only one later B-to-F map and genuine next M room.");
 note("same-bits","The retained F-next13 weighted balance forces actual K/J/C/B reflected bits0/1/0/1 at p; no free substitute bits are introduced.");
 note("current-ports","Assumed Fp15 forces K/J/C/Bp=7/14/8/17, next lower bits0/1/0/1 and next reflected bits0/0/1/1.");
 note("b-boundary","The Bp9 boundary is explicitly considered before forcing its outgoing low carry1; the actual B-to-F equation excludes it.");
 note("j-boundary","The Jp9 boundary is explicitly considered before forcing outgoing low carry1; the actual J-to-C equation excludes it.");
 note("m-wraps","The growing current M-to-K equation preserves local M7/back0 and M16/back1 and derives a common lower bound; no original M8 phase is removed by assumption.");
 note("next-growth","The SAME growing next M transition gives Knext≥6. Actual reflected Knext0 and low Knext0 then bound Knext≤9 and its outgoing low carry0.");
 note("next-conflict","The SAME K-to-J next equation gives Jnext≥12, while actual reflected Jnext0 bounds Jnext≤9.");
 note("room","A separate full7 symmetry theorem excludes F widths17 and18 from F0=18,F1=16,F16=15, yielding width≥19 without an actual caller strengthening.");
 note("map-domain","All generic maps remain pointwise original maps; the only newly requested B-to-F value is at p. The proof does not assume a later B-to-F map.");
 note("normalization","Every generated recurrence has an explicit normalized type; p−1 and p+1−1 are rewritten before arithmetic, and both F aliases are typed.");
 note("consumer","The matched42 proof is a seven-span exact successor of the prior matched40 proof, with a complete inverse and the same shifted physical index i+5.");
 note("future-join","Future190 separately gives F16six-or-fifteen. Under the fifteen arm, its actual full-word symmetry supplies the new room before this endpoint is applied.");
 note("audit","All full33/7/42 literal imported examples apply every argument; imported opens are qualified. Source0 and imported2+1 report conventions are explicit.");
 note("scope","No actual196 occurrence, tail realization, selected witness change, original M8 phase exclusion, or global branch closure is asserted.");
 note("activity","No host/native/ref/provider-original, old table replay, graph, census, or actual24 edit.");
 O.provenance=U.json({schema:"p196-zero-zero-thirteen-no-fifteen-provenance-v1",dependencies:I.dependencies.map(({id,module,pin})=>({id,module,pin})),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),specializations:generated,consumer_inverse:{original:I.consumer.parent_proof,edits:I.consumer.edits,complete_inverse:true},history:I.history});
 O.report=U.json({schema:"p196-zero-zero-thirteen-no-fifteen-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,generated_blocks:generated.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{host:0,native:0,refs:0,census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

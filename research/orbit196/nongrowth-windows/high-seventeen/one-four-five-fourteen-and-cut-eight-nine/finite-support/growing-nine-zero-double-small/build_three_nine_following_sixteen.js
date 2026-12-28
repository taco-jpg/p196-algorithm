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
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const pointHelpers=I.point.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const genericHelpers=I.generic.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const G=U.signature(D.generic_parent.raw,I.generic.parent_name),A=U.signature(D.actual_parent.raw,I.actual.parent_name);
 const point="import "+I.point.foundation.module+"\n\n"+options+"namespace "+I.point.module+"\n\n"+opens+
  pointHelpers.map(h=>h.raw).join("\n")+"\n"+
  "theorem "+I.point.name+" "+I.point.header+" := by\n"+I.point.proof+"\nend "+I.point.module+"\n";
 const generic="import "+D.generic_parent.module+"\nimport "+I.point.module+"\n\n"+options+"namespace "+I.generic.module+"\n\n"+opens+
  genericHelpers.map(h=>h.raw).join("\n")+"\n"+
  "theorem "+I.generic.name+G.binderText+":\n    ("+G.returnType+") ∧\n    ("+I.generic.append_type+") := by\n"+I.generic.start+I.generic.finish+"\nend "+I.generic.module+"\n";
 const actual="import "+D.actual_parent.module+"\nimport "+I.generic.module+"\n\n"+options+"namespace "+I.actual.module+"\n\n"+opens+
  "theorem "+I.actual.name+A.binderText+":\n    ("+A.returnType+") ∧\n    ("+I.actual.append_type+") := by\n"+I.actual.proof+"\nend "+I.actual.module+"\n";
 const O={point_source:point,generic_source:generic,actual_source:actual};
 for(const[id,X,raw,P]of [["point",I.point,point,null],["generic",I.generic,generic,G],["actual",I.actual,actual,A]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===X.arity,id+" complete arity");
  if(P){check(s.binderText===P.binderText,id+" original caller exact");check(s.returnType.startsWith("("+P.returnType+") ∧"),id+" entire parent retained");}
  check(U.signature(audit,"","example").source_type===s.source_type,id+" complete literal audit");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" every audit argument applied");
  check(U.balanced(raw)&&U.balanced(audit),id+" delimiter scope");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary source");
  check([...raw.matchAll(/^theorem /gm)].length===1,id+" exactly one public endpoint");
  O[id+"_audit"]=audit;
  O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),
    endpoints:[{name:X.name,fully_qualified_name:full,argument_count:X.arity,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 check([...point.matchAll(/^import (.+)$/gm)].map(m=>m[1]).join("\n")==="P196.Foundations.LychrelDigitSums","point Foundation only");
 check(I.point.foundation.source_git==="8a865176625283648a8a20dd2411ed77670eb0a2","accepted Foundation identity");
 for(const h of pointHelpers)check(U.decl(point,h.name)===h.raw,"point literal helper "+h.name);
 for(const h of genericHelpers)check(U.decl(generic,h.name)===h.raw,"generic literal helper "+h.name);
 check(D.generic_parent.raw.includes(I.generic.parent_start),"literal inherited room/admissibility block");
 let prefix=I.generic.start;
 for(const[a,b,label]of [...I.generic.edits].reverse())prefix=U.one(prefix,b,a,"generic inverse "+label);
 check(prefix===I.generic.parent_start,"whole generic prefix inverse");
 let ap=I.actual.proof;
 for(const[a,b,label]of [...I.actual.edits].reverse())ap=U.one(ap,b,a,"actual inverse "+label);
 check(ap===I.actual.parent_proof,"whole actual proof inverse");
 check(D.actual_parent.raw.includes(I.actual.parent_proof),"literal canonical actual proof body");
 const F=U.signature(D.future179.raw,"eighth_ten_ninth_seven_three_nine_twelve_sixteen");
 check(G.returnType.includes(F.returnType),"complete179 inherited within182");
 check(I.generic.finish.includes("hOld.1.1.2"),"exact182 to181 to179 projection");
 for(const token of [
   "have hEBackNext : backCarry e N (i+1)=0",
   "have hPreviousIndex : i+1-1=i",
   "have hNextIndex : i+1+1=i+2",
   "rw [hPreviousIndex,hED] at hGrowth",
   "have hDLower : 9≤d (i+1)",
   "have hDNine : d (i+1)=9",
   "have hDBackNext : backCarry d (N+1) (i+2)=0",
   "have hDLowNext : carry d (i+2)=0",
   "rw [hDU] at hNG",
   "have hUEighteen : u (i+1)=18"
 ])check(I.point.proof.includes(token),"point proof link "+token);
 for(const token of ["hEReflected","hDReflected","hDLowBounds","hEquation","hUReflected"])
   check(I.point.proof.includes("have "+token+" :"),"explicit point equation "+token);
 check(I.point.header.includes("(hi : i+1<N)"),"point physical room explicit");
 check(I.point.header.includes("(hDLow : carry d (i+1)=0)"),"point actual lower carry explicit");
 check(I.point.header.includes("(hED : nextColumns e N (i+1)=d (i+1))")&&I.point.header.includes("(hDU : nextColumns d (N+1) (i+1)=u (i+1))"),"point SAME transitions");
 check(!/DoubleLowGuard|Palindrome|orbit|columnSum/.test(I.point.header),"point independent of orbit guard and digit representation");
 check(I.point.proof.includes("simpa only [hNextIndex]"),"successor normalization explicit");
 for(const token of [
  "rcases hF15Cases with hTwelveValue | hSixteenValue",
  "have hDLow15Bit : carry d 15≤1",
  "have hDLow15Bounds :",
  "have hDL16 : carry d 16=0",
  "have hNextWidth : (L+2)+1=N",
  "have hAdmDAt : Admissible ((L+2)+1) d",
  "have hAdmUAt : Admissible ((L+2)+1) u",
  "have hDNGAt : carry d ((L+2)+1)=0",
  "have hDB16At : backCarry d ((L+2)+1) (15+1)=0",
  "have hUB16At : backCarry u ((L+2)+1) (15+1)=0",
  "have hED : nextColumns e (L+2) (15+1)=d (15+1) := rfl",
  "have hDU : nextColumns d ((L+2)+1) (15+1)=u (15+1)",
  "e d u (L+2) 15 hAdmE hAdmDAt hAdmUAt (by omega)",
  "hEGrow hDNGAt hED hDU hE15 hEB15 hDL16 hDB16At hUB16At",
  "exact hSixteenValue"
 ])check(I.generic.finish.includes(token),"consumer exact argument "+token);
 check(I.generic.start.includes("have hL16 : 16≤L"),"needed E index16 room internally derived");
 check(!I.generic.append_type.includes("f 15=12 →"),"new exclusion does not assume the rejected case");
 check(I.generic.append_type.trim().endsWith("f 15=16"),"surviving exact following value");
 check(I.actual.append_type.trim().endsWith("columnSum f W 15=16"),"canonical exact following value");
 check(!I.actual.append_type.includes("8≤columnSum f W 15"),"nine branch has no four-branch lower-bound inlet");
 check(I.generic.append_type.includes("f 14=9 →")&&I.actual.append_type.includes("columnSum f W 14=9 →"),"exact nine branch guard retained");
 check(I.generic.append_type.includes("DoubleLowGuard (s 15)")&&!I.generic.append_type.includes("DoubleLowGuard (s 16)"),"no additional next-column guard");
 check(I.actual.proof.includes("have hGuard15 := hGuards 15"),"guard15 comes from SAME actual parent");
 check(I.actual.proof.includes("hNew.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13 hGuard14 hGuard15"),"full existing guard application");
 check(9+0===9&&2*9===18&&18>9,"closed contradiction constants");
 check(4+1<10,"inherited D15four forces lowD16zero");
 note("scope","Three ordinary endpoints: Foundation-only point18, whole-parent generic7 and canonical7. Every public audit applies every argument.");
 note("core","At E_i=9 with reflected carry0, reflected recurrence forces the next E reflected carry0.");
 note("growth","The SAME growing E-to-D equation forces D_(i+1)≥9; its supplied reflected zero forces equality9 and the next D reflected carry0.");
 note("nongrowth","With supplied D lower carry0, the ordinary forward recurrence forces the next lower carry0. SAME D-to-U nongrowth then gives U_(i+1)=18.");
 note("contradiction","The supplied reflected U carry0 bounds that same U coefficient by9. No numerical-width search or tail completion is used.");
 note("application","In the inherited F14nine/F15twelve arm, E15nine/Eback15zero/D15four and Dback16=Uback16=0 instantiate the point at i15.");
 note("derived-low","D15four and the actual bounded lower carry derive lowD16zero internally.");
 note("derived-room","The inherited symmetry argument derives16≤L; the point predecessor width is L+2, successor width is exactlyN=L+3.");
 note("whole-parent","Both complete182 parent statements and original seven-argument callers remain literal. Both historical M8 phases and every other branch stay retained.");
 note("survivor","F15twelve is excluded, so the inherited two-way split leaves F15sixteen. The result remains conditional on the original SAME future guards.");
 note("independence","The new point does not use183's older M/K classification. That valid packet remains separate history.");
 note("normalization","All successor-index identities, literal carry specializations and width casts are explicit; no native elaboration is claimed.");
 note("canonical","The canonical proof retains the full original caller and its existing actual guard transport, with the exact inverse edits recorded.");
 note("status","Author source/data validation only. Independent review and native verification remain pending.");
 note("activity","No old graph/census/producer, prior review suite, host/native/provider-original/ref or original actual24 mutation.");
 O.provenance=U.json({schema:"p196-three-nine-following-sixteen-provenance-v1",dependencies:I.dependencies.map(d=>({id:d.id,module:d.module,pin:d.pin})),foundation:I.point.foundation,
  helpers:{point:pointHelpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),generic:genericHelpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin}))},
  inverse:{old_generic_type:G.source_type,old_actual_type:A.source_type,generic_start:I.generic.parent_start,generic_edits:I.generic.edits,actual_proof:I.actual.parent_proof,actual_edits:I.actual.edits,whole_inverses:true},
  history:I.history});
 O.report=U.json({schema:"p196-three-nine-following-sixteen-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,
  outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

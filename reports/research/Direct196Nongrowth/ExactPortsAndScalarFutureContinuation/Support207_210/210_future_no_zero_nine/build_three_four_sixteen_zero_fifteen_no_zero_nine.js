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
 const checks=[],findings=[],generated=[],check=(v,name)=>{if(!v)throw Error(name);checks.push({name,pass:true});},note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(x=>[x.id,x]));
 check(I.setup_parent_alias==="generic_parent","literal setup source alias");
 D.setup_parent=D.generic_parent;
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"complete pin "+d.id);}
 const seen=new Set();
 function block(phase){
  let out="";
  const add=(kind,name,raw)=>{if(seen.has(name))return;seen.add(name);out+=raw;generated.push({phase,kind,name,raw,pin:H.textPin(raw)});};
  for(const row of I.generic.rows){
   const {q,width:w,admissible:a}=row;
   for(const i of row.indices.filter(i=>phase===15?i<=15:i===phase)){
    for(const t of [i,i+1]){
     add("back_bit","hBackBit_"+q+"_"+t,"  have hBackBit_"+q+"_"+t+" : backCarry "+q+" "+w+" "+t+"≤1 :=\n    back_bit "+q+" "+w+" "+t+" "+a+"\n");
     add("low_bit","hLowBit_"+q+"_"+t,"  have hLowBit_"+q+"_"+t+" : carry "+q+" "+t+"≤1 :=\n    low_bit "+q+" "+w+" "+t+" "+a+" (by omega)\n");
    }
    add("coefficient","hCoeff_"+q+"_"+i,"  have hCoeff_"+q+"_"+i+" : "+q+" "+i+"≤18 := "+a+".2.2.1 "+i+" (by omega)\n");
    add("output","hOutput_"+q+"_"+i,"  have hOutput_"+q+"_"+i+" : output "+q+" "+i+"≤9 := output_bounded "+q+" "+i+"\n");
    add("low_bounds","hLow_"+q+"_"+i,"  have hLow_"+q+"_"+i+" :\n      10*carry "+q+" "+(i+1)+"≤"+q+" "+i+"+carry "+q+" "+i+" ∧\n      "+q+" "+i+"+carry "+q+" "+i+"≤10*carry "+q+" "+(i+1)+"+9 := low_bounds "+q+" "+i+"\n");
    add("back_bounds","hBack_"+q+"_"+i,"  have hBack_"+q+"_"+i+" :\n      10*backCarry "+q+" "+w+" "+i+"≤"+q+" "+i+"+backCarry "+q+" "+w+" "+(i+1)+" ∧\n      "+q+" "+i+"+backCarry "+q+" "+w+" "+(i+1)+"≤10*backCarry "+q+" "+w+" "+i+"+9 :=\n    back_bounds "+q+" "+w+" "+i+" "+a+" (by omega)\n");
    add("column","hColumn_"+q+"_"+i,"  have hColumn_"+q+"_"+i+" :\n      output "+q+" "+i+"+10*carry "+q+" "+(i+1)+"="+q+" "+i+"+carry "+q+" "+i+" := column_equation "+q+" "+i+"\n");
   }
  }
  for(const e of I.generic.edges)for(const i of e.indices.filter(i=>phase===15?i<=15:i===phase)){
   const{q,next:n,width:w,admissible:a,clock:c,mode}=e,name="hEdge_"+q+"_"+i;
   const raw=mode==="growth"?
    "  have "+name+" := growth_identity "+q+" "+w+" "+i+" "+a+" "+c+" (by omega) (by omega)\n  change "+n+" "+i+"+10*backCarry "+q+" "+w+" "+(i-1)+"=\n    output "+q+" "+i+"+"+q+" "+(i-1)+"+backCarry "+q+" "+w+" "+i+" at "+name+"\n":
    "  have "+name+" := ng_relation "+q+" "+w+" "+i+" "+a+" (by omega) "+c+"\n  change "+n+" "+i+"+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" "+w+" "+i+")=\n    2*"+q+" "+i+"+carry "+q+" "+i+"+backCarry "+q+" "+w+" "+(i+1)+" at "+name+"\n";
   add(mode,name,raw);
  }
  return out;
 }
 const equations=block(15)+block(16)+block(17)+block(18);
 const G=U.signature(D.generic_parent.raw,I.generic.parent_name),A=U.signature(D.actual_parent.raw,I.actual.parent_name);
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const generic="import "+D.generic_parent.module+"\n\n"+options+"namespace "+I.generic.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+
  "theorem "+I.generic.name+G.binderText+":\n    ("+G.returnType+") ∧\n    ("+I.generic.append_type+") := by\n"+I.generic.start+equations+I.generic.proof+"\nend "+I.generic.module+"\n";
 const actual="import "+D.actual_parent.module+"\nimport "+I.generic.module+"\n\n"+options+"namespace "+I.actual.module+"\n\n"+opens+
  "theorem "+I.actual.name+A.binderText+":\n    ("+A.returnType+") ∧\n    ("+I.actual.append_type+") := by\n"+I.actual.proof+"\nend "+I.actual.module+"\n";
 const O={generic_source:generic,actual_source:actual};
 for(const[id,X,raw,P]of [["generic",I.generic,generic,G],["actual",I.actual,actual,A]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name,audit="import "+X.module+"\n\n"+opens.replace("open Direct196Nongrowth\n","open P196.Direct196Nongrowth\n")+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===7,id+" full7");check(s.binderText===P.binderText,id+" original callers literal");
  check(s.returnType.startsWith("("+P.returnType+") ∧"),id+" complete parent inverse");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" full literal audit");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" all audit arguments applied");
  check(U.balanced(raw)&&U.balanced(audit),id+" delimiter scope");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary source");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:7,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of helpers)check(U.decl(generic,h.name)===h.raw,"literal helper "+h.name);
 for(const g of generated){check(generic.includes(g.raw),"complete specialized block "+g.name);if(g.kind==="back_bit")check(!g.raw.includes("(by omega)"),"four-argument helper "+g.name);}
 check(U.signature(U.decl(D.helpers.raw,"back_bit").replace(" :=\n"," := by\n"),"back_bit").names.length===4,"back_bit arity checked");
 check(U.signature(U.decl(D.helpers.raw,"low_bit").replace(" :=\n"," := by\n"),"low_bit").names.length===5,"low_bit arity checked");
 let gp=I.generic.copied_prefix;for(const[a,b,l]of [...I.generic.edits].reverse())gp=U.one(gp,b,a,"generic prefix inverse "+l);
 check(gp===I.generic.parent_start,"exact inherited setup inverse");check(D.setup_parent.raw.includes(gp),"inherited setup source");
 check(I.generic.start===I.generic.copied_prefix+I.generic.added_setup,"complete added setup boundary");
 let ap=I.actual.proof;for(const[a,b,l]of [...I.actual.edits].reverse())ap=U.one(ap,b,a,"actual inverse "+l);
 check(ap===I.actual.parent_proof&&D.actual_parent.raw.includes(ap),"whole canonical proof inverse");



 check(I.generic.edits.length===1&&I.actual.edits.length===3,"one setup and three canonical inverse edits");
 check(I.generic.proof_prefix_edits.length===0,"fixed physical prefix unchanged");
 check(I.generic.proof_prefix===I.generic.proof_prefix_origin&&I.generic.proof.startsWith(I.generic.proof_prefix)&&D.generic_parent.raw.includes(I.generic.proof_prefix),"complete literal207 prefix");
 check(I.generic.start.includes("have hL19 : 19≤L"),"coefficient18 and carry19 room");
 check(I.generic.start.includes("hGuard16 hGuard17 hF10")&&I.generic.start.includes("hF17Fifteen"),"same guards and conclusion-side branch");
 check(I.generic.append_type.endsWith("d 18≠7 ∧ f 18≠0 ∧ f 18≠9"),"exact physical exclusions");
 check(I.actual.append_type.endsWith("d 18≠7 ∧ columnSum f W 18≠0 ∧ columnSum f W 18≠9"),"exact canonical exclusions");
 for(const token of [
  "have hDSevenImpossible : d 18=7 → False",
  "have hU18Lower : 14≤u 18","have hU18Upper : u 18≤15",
  "have hR17 : r 17=15","have hQ17Form : q 17=11+backCarry r N 18",
  "have hS17Form : s 17=3+backCarry r N 18",
  "by_cases hZero : backCarry r N 18=0",
  "have hRB18 : backCarry r N 18=1",
  "have hQ17 : q 17=12","have hS17 : s 17=4",
  "have hR18Lower : 9≤r 18","have hR18Upper : r 18≤11",
  "have hQ18Upper : q 18≤4","have hQB18 : backCarry q N 18=0",
  "have hS18Upper : s 18≤7","have hSB18 : backCarry s (N+1) 18=0",
  "have hS16 : s 16=2","have hSL17 : carry s 17=0",
  "have hGuardIndex : N+1-1-17=(N+1)-18",
  "have hReflectedZero : carry s (N+1-1-17)=0",
  "rw [hGuardIndex]\n      exact hSB18",
  "have hASixImpossible : a 18=6 → False",
  "have hE18 : e 18=12","have hD18 : d 18=7",
  "intro hF18Zero","have hFOutput18 : output f 18=1",
  "intro hF18Nine","hPrior.2.2.2 hF18Nine","have hFOutput18 : output f 18=0"
 ])check(I.generic.proof.includes(token),"exact actual chain "+token);
 check(U.count(I.generic.proof,"dsimp only [_root_.Direct196Nongrowth.DoubleLowGuard] at hBad")===2,"both exact guard contradictions");
 check(U.count(I.generic.proof,"have hA18 : a 18=6")===2,"both F values reach same A6");
 for(const q of ["r","q"])check(I.generic.edges.find(e=>e.q===q).indices.includes(18),"actual next18 edge "+q);
 check(I.generic.edges.find(e=>e.q==="q").mode==="growth","Q-to-S grows");
 for(const q of ["q","s"])check(I.generic.rows.find(e=>e.q===q).indices.includes(18),"actual18 bounds "+q);
 for(const g of generated)if(["low_bounds","back_bounds","column"].includes(g.kind))check(g.raw.includes(" :\n"),"typed numeric specialization "+g.name);
 check(!I.generic.proof.includes("backCarry d N 19=0")&&!I.generic.proof.includes("backCarry u N 19=0"),"afterbits remain unassigned");
 check(I.actual.proof.includes("have hWidthFourteen : 14≤W")&&I.actual.proof.includes("hGuards 17"),"actual guard17 room internal");
 check(I.history.parent207.git_blob==="32b8b7f49809a44854664e8d2e105fddd1d3fe73","exact207 authority");
 check(I.history.older209.git_blob==="4ced2e9eaeef9fdedc25ac5a73be26418da0be67"&&!generic.includes("GrowingZeroZeroSixteenZeroFifteenNextGap"),"older209 remains separate");
 check(I.history.rejected198_blocker.git_blob==="7232e0b49b0e2dd4df314b7f712254c98a94ef72","198 remains rejected");
 check(14===2*7&&15===2*7+1,"D7 yields U14/15");
 check(11===2*15+1-20,"R18 upper11");
 check(12===2*15+1+1-20&&4===3+1,"guard selects Q12 S4");
 check(4===2*11+1+1-20&&7===5+12-10,"Q18 upper4 S18 upper7");
 check(2===1+10+1-10&&4%5===4,"S16two and forbidden zero-carry S17four");
 check(6===1+15-10&&6===0+15+1-10,"Fzero/nine actual A6");
 check(12===6+6&&7===3+13+1-10,"A6 E12 D7");
 for(const[n,s]of [
 ["whole-parent","The whole207 physical and canonical7 results remain literal, with all original callers and both M8 phases."],
 ["prefix","The complete207 A17six/E17thirteen/D17three prefix proof is copied literally; no scalar classification or census is repeated."],
 ["D-seven","D18seven fixes current reflectedD18zero and gives U18fourteen orfifteen with actual reflectedU18one."],
 ["first-guard","The SAME equations give S17=3+reflectedR18. Guard17 excludes residue3, so reflectedR18one and S17four are forced."],
 ["next-RQ","ReflectedR18one gives R18≥9; the U18 range gives R18≤11. The actual R-to-Q equation yields Q18≤4."],
 ["next-S","The actual growing Q-to-S map gives S18≤7 from Q17twelve and lowerQ18one. Therefore current reflectedS18 iszero."],
 ["second-guard","The same fixed Q15/Q16ten gives S16two and lowerS17zero. S17four with actual source carry sumzero violates DoubleLowGuard17."],
 ["index","The reflected guard index is explicitly normalized to (N+1)-18 and linked to the SAME S carry."],
 ["zero","F18zero has outputone/current reflectedzero and yields A18six."],
 ["nine","Prior207 forces actual reflectedF18one for F18nine. Its outputzero yields the SAME A18six."],
 ["three-growth","A18six yields E18twelve and D18seven through the unchanged actual growing maps."],
 ["free-bits","D/U/R next reflected bits remain free; only current bits and the exact guarded relation are derived. Rejected198 is unused."],
 ["room","Existing fixed-prefix symmetry derives L≥19; all new coefficient18 and carry19 rooms are internal."],
 ["canonical","Only whole-parent depth and the new theorem reference change in canonical7. All actual palindrome guards are retained."],
 ["joint","Separate208/209 and this pair leave F18one,two,ten,eleven under F17fifteen. No occurrence or F16zero impossibility is asserted."],
 ["status","Ordinary source candidate, author data only. One preexecution author-template match error is preserved; no Lean/native/host/ref/old-suite/graph execution."]
 ])note(n,s);
 O.provenance=U.json({schema:"p196-cut8-210-provenance-v1",dependencies:I.dependencies.map(({id,module,pin})=>({id,module,pin})),setup_parent_alias:I.setup_parent_alias,helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),specializations:generated,inverse:{old_generic_type:G.source_type,old_actual_type:A.source_type,old_generic_prefix:I.generic.parent_start,generic_edits:I.generic.edits,old_actual_proof:I.actual.parent_proof,actual_edits:I.actual.edits,old_physical_prefix:I.generic.proof_prefix_origin,physical_prefix_edits:I.generic.proof_prefix_edits,whole_inverses:true},history:I.history});
 O.report=U.json({schema:"p196-cut8-210-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,findings_detail:findings,generated_blocks:generated.length,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{host:0,native:0,refs:0,census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

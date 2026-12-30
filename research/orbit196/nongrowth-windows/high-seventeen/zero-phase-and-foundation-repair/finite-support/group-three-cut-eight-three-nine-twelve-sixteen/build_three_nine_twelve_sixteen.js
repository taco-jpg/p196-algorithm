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
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const G=U.signature(D.generic_parent.raw,I.generic.parent_name),A=U.signature(D.actual_parent.raw,I.actual.parent_name);
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const generic="import "+D.generic_parent.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.generic.module+"\n\n"+opens+helpers.map(h=>h.raw).join("\n")+"\n"+
  "theorem "+I.generic.name+G.binderText+":\n    ("+G.returnType+") ∧\n    ("+I.generic.append_type+") := by\n"+I.generic.start+I.generic.new_bounds+I.generic.finish+"\nend "+I.generic.module+"\n";
 const actual="import "+D.actual_parent.module+"\nimport "+I.generic.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.actual.module+"\n\n"+opens+
  "theorem "+I.actual.name+A.binderText+":\n    ("+A.returnType+") ∧\n    ("+I.actual.append_type+") := by\n"+I.actual.proof+"\nend "+I.actual.module+"\n";
 const O={generic_source:generic,actual_source:actual};
 for(const[id,X,raw,P]of [["generic",I.generic,generic,G],["actual",I.actual,actual,A]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===7,id+" full7");
  check(s.binderText===P.binderText,id+" original caller exact");
  check(s.returnType.startsWith("("+P.returnType+") ∧"),id+" entire parent retained");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" literal complete audit");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" full audit application");
  check(U.balanced(raw)&&U.balanced(audit),id+" delimiter scope");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary source");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:7,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of helpers)check(U.decl(generic,h.name)===h.raw,"literal primitive "+h.name);
 let g=I.generic.start;
 g=U.one(g,"GroupThreeCutEightThreeFifteenZeroFollowing.eighth_ten_ninth_seven_three_fifteen_zero_following","GroupThreeCutEightThreeLaterNineSplit.eighth_ten_ninth_seven_three_later_nine_split","old generic call");
 g=U.one(g,"intro hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13 hGuard14 hGuard15 hF10 hF11 hF12Two hF13Fifteen hRBack13 hS13Zero hF14Nine","intro hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13 hF10 hF11 hF12Two hF13Fifteen hRBack13 hS13Zero","old guards");
 g=U.one(g,"hOld.1.1.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hF10 hF11 hF12","hOld.1.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hF10 hF11 hF12","old projection");
 g=U.one(g,I.generic.new_room,"","new room inverse");
 check(g===I.generic.old_prefix,"complete generic-prefix inverse");
 check(U.decl(D.generic_parent.raw,I.generic.parent_name).includes(I.generic.old_prefix),"old prefix literal provenance");
 let a=I.actual.proof.slice(0,I.actual.proof.indexOf("  change backCarry r N 13=1"));
 a=U.one(a,"GroupThreeCutEightActualThreeFifteenZeroFollowing.actual_eighth_ten_ninth_seven_three_fifteen_zero_following","GroupThreeCutEightActualThreeNineExit.actual_eighth_ten_ninth_seven_three_nine_exit","actual call inverse");
 const line=a.match(/  have hBase := hParent(?:\.1)+/)[0];a=U.one(a,line,line.slice(0,-2),"actual base inverse");
 check(a===I.actual.old_prefix,"complete actual-prefix inverse");
 for(const token of [
 "have hL16 : 16≤L","have hIndex : L-1-0=14",
 ])check(I.generic.start.includes(token),"source room "+token);
 for(const token of [
 "hOld.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13",
 "have hFB14 : backCarry f L 14=1","have hFB15 : backCarry f L 15=1",
 "have hA14 : a 14=6","have hE14 : e 14=14","have hD14 : d 14=9",
 "have hU14 : u 14=9","have hR14 : r 14=18","have hQ14Form : q 14=17+backCarry r N 15",
 "have hS14Form : s 14=8+backCarry r N 15","have hS14 : s 14=9",
 "have hRB15 : backCarry r N 15=1","have hSL14 : carry s 14=0","have hSB15 : backCarry s (N+1) 15=1",
 "have hD15Cases : d 15≤4 ∨ d 15=9","have hF15NotNine : f 15≠9",
 "have hA15Form : a 15+9=f 15","have hE15Form : e 15+3=f 15+backCarry a (L+1) 15",
 "have hF15TwelveLower : 12≤f 15","have hF15Cases : f 15=12 ∨ f 15=16",
 "have hTwelve : f 15=12","have hSixteen : f 15=16","have hU15 : u 15=9",
 "have hDB16 : backCarry d N 16=0","have hUB16 : backCarry u N 16=0",
 "have hR15 : r 15=18","have hQ15Form : q 15=17+backCarry r N 16",
 "have hS15Form : s 15=17+backCarry r N 16","have hS15 : s 15=17",
 "have hRB16 : backCarry r N 16=0","have hSB16 : backCarry s (N+1) 16=0",
 "have hNextSmall","change carry v 15+backCarry v (N+1) 16≤1"
 ])check(I.generic.finish.includes(token),"new actual-carry step "+token);
 for(const q of ["f","a","e","d","u","r","q","s"]){
  check(I.generic.new_bounds.includes("have hLow_"+q+"_15 : 10*carry "+q+" 16"),"typed outgoing low16 "+q);
  check(I.generic.new_bounds.includes("have hBack_"+q+"_15 :"),"typed reflected16 "+q);
  check(I.generic.new_bounds.includes("have hColumn_"+q+"_15 :"),"typed ordinary column15 "+q);
 }
 for(const n of [14,15]){
  check(I.generic.finish.includes("have hReflect"+n+" : N+1-1-"+n+"=N+1-"+(n+1)),"exact guard reflection "+n);
  check(I.generic.finish.includes("hGuard"+n+"Back"),"actual Double guard "+n);
  check(I.actual.proof.includes("have hGuard"+n+" := hGuards "+n),"canonical all-index guard "+n);
 }
 for(const token of ["have hF1 : columnSum f W 1=16","have hWidthTwelve : 12≤W","have hIndex : W-1-1=9"])
  check(I.actual.new_width_block.includes(token),"internal actual guard room "+token);
 check(I.actual.proof.includes("hF10 hF11 hF12 hF13 hRBack hSZero hF14"),"exact SAME actual application");
 check(2*9+1-10===9,"D14nine emits U14nine");
 check(2*9===18,"U14nine emits R14eighteen");
 check(2*18+1+1-20===18,"guard14 selects Q14eighteen");
 check(8%5===3&&9%5===4,"first guard rejects S14eight only");
 check(18%5===3&&17%5===2,"next guard rejects S15eighteen only");
 check(9+1-10===0&&0+9+1-10===0,"F15nine would give A15zero");
 check(0+6===6&&6+1+14-10===11,"F15nine would give D15eleven");
 check(3+6===9&&0+14-10===4,"F15twelve exact D15four base");
 check(7+6===13&&13+1-10+14+1-10===9,"F15sixteen exact D15nine base");
 check(2*4+1===9&&2*9+1-10===9,"both D15 rows emit U15nine");
 check(2*9===18&&2*18+1-20===17,"shared U15/R15/Q15 endpoint");
 check(17+1-10+18+1-10===17,"shared growing Q15 emits S15seventeen");
 note("parent","Both entire177 results remain, including their175 finite opposed-nine frontier.");
 note("scope","Only F11three/F12two/F13fifteen/Rback13one/S13zero/F14nine is advanced; F14four remains untouched.");
 note("source-room","F0eighteen versus F14nine excludes width15 by symmetry, so coefficient15 has actual source room.");
 note("current-nine","The retained reflected-F14one and F14nine force backF15one.");
 note("column14","SAME actual F/A/E/D/U/R/Q/S equations give A/E/D/U/R14=6/14/9/9/18.");
 note("guard14","S14 is8 or9; residue3 excludes8 and forces Q14eighteen, Rback15one and Sback15one.");
 note("future-bounds","D/U back15zero force D/U15≤9; D low15one restricts D15 to≤4 or9.");
 note("source15","The reflected-F15one boundary gives F15≥9; analytic growing balances exclude9,10,11 and every≥13 value except16.");
 note("two-rows","F15twelve gives A/E/D15=3/9/4 with Eback15zero; F15sixteen gives7/13/9.");
 note("shared-future","Both rows force U15nine,R15eighteen, D/Uback16zero.");
 note("guard15","S15 is17 or18; residue3 excludes18, leaving Q15seventeen/S15seventeen, Rback16zero and Sback16zero.");
 note("next-guard","The residue2 guard retains the exact next carry-sum upper boundone.");
 note("actual-room","The canonical proof derives W≥12 from F1sixteen/F9seven if necessary before requesting guards14/15; no new caller room.");
 note("free-ancestry","No original M8 phase or later unprovided older carry is assigned; the two F15 alternatives are necessary, not asserted realizations.");
 note("normalization","All new literal15/16 equation outputs and guard-reflection indices are explicit.");
 note("status","Source-only author checking; independent and native review remain pending.");
 note("activity","No old graph/census/producer/source suite, host/native/ref or original actual24 edit.");
 O.provenance=U.json({schema:"p196-three-nine-twelve-sixteen-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),inverses:{generic_prefix_exact:g===I.generic.old_prefix,actual_prefix_exact:a===I.actual.old_prefix,old_generic_prefix:I.generic.old_prefix,old_actual_prefix:I.actual.old_prefix,old_generic_type:G.source_type,old_actual_type:A.source_type},history:I.history});
 O.report=U.json({schema:"p196-three-nine-twelve-sixteen-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

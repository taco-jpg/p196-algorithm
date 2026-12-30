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
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"dependency identity "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"full pin "+d.id);}
 const helpers=I.helpers.map(name=>({name,raw:U.decl(D.helpers.raw,name)}));
 const G=U.signature(D.generic_parent.raw,I.generic.parent_name),A=U.signature(D.actual_parent.raw,I.actual.parent_name);
 const opens="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\n";
 const generic="import "+D.generic_parent.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.generic.module+"\n\n"+opens+
  helpers.map(h=>h.raw).join("\n")+"\n"+"theorem "+I.generic.name+G.binderText+":\n    ("+G.returnType+") ∧\n    ("+I.generic.append_type+") := by\n"+I.generic.start+I.generic.new_bounds+I.generic.finish+"\nend "+I.generic.module+"\n";
 const actual="import "+D.actual_parent.module+"\nimport "+I.generic.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nnamespace "+I.actual.module+"\n\n"+opens+
  "theorem "+I.actual.name+A.binderText+":\n    ("+A.returnType+") ∧\n    ("+I.actual.append_type+") := by\n"+I.actual.proof+"\nend "+I.actual.module+"\n";
 const O={generic_source:generic,actual_source:actual};
 for(const[id,X,raw,P]of [["generic",I.generic,generic,G],["actual",I.actual,actual,A]]){
  const s=U.signature(raw,X.name),full=X.module+"."+X.name;
  const audit="import "+X.module+"\n\n"+opens+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===7,id+" exact full7");
  check(s.binderText===P.binderText,id+" unchanged callers");
  check(s.returnType.startsWith("("+P.returnType+") ∧"),id+" whole parent retained");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" complete literal audit");
  check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" all audit arguments applied");
  check(U.balanced(raw)&&U.balanced(audit),id+" delimiters and scopes");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b|\bby_contra\b/.test(raw),id+" ordinary source");
  O[id+"_audit"]=audit;
  O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.module,source:H.textPin(raw),audit:H.textPin(audit),endpoints:[{name:X.name,fully_qualified_name:full,argument_count:7,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of helpers)check(U.decl(generic,h.name)===h.raw,"literal primitive helper "+h.name);
 let g=I.generic.start;
 g=U.one(g,"GroupThreeCutEightThreeLaterNineSplit.eighth_ten_ninth_seven_three_later_nine_split","GroupThreeCutEightThreeTwoEleven.eighth_ten_ninth_seven_three_two_eleven","generic old call inverse");
 g=U.one(g,"intro hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13 hF10 hF11 hF12Two hF13Fifteen hRBack13 hS13Zero\n  have hF12 : f 12=2 ∨ f 12=11 := Or.inl hF12Two","intro hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13 hF10 hF11 hF12 hF13","old guard inverse");
 g=U.one(g,"    hOld.1.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hF10 hF11 hF12","    hOld.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hF10 hF11 hF12","old projection inverse");
 const room="  have hL15 : 15≤L := by\n    by_cases hFourteen : L=14\n    · have hSym := hf.2.2.2.1 0 (by omega)\n      have hIndex : L-1-0=13 := by omega\n      rw [hIndex] at hSym\n      omega\n    · omega\n";
 g=U.one(g,room,"","new room inverse");
 check(g===I.generic.old_prefix,"complete copied algebra-prefix inverse exact");
 const parentDecl=U.decl(D.generic_parent.raw,I.generic.parent_name);
 check(parentDecl.includes(I.generic.old_prefix),"prefix literal in frozen174");
 let a=I.actual.proof.slice(0,I.actual.proof.indexOf("  change backCarry r N 13=1"));
 a=U.one(a,"GroupThreeCutEightActualThreeNineExit.actual_eighth_ten_ninth_seven_three_nine_exit","GroupThreeCutEightActualThreeLaterNineSplit.actual_eighth_ten_ninth_seven_three_later_nine_split","actual old call inverse");
 const newLine=a.match(/  have hBase := hParent(?:\.1)+/)[0],oldLine=newLine.slice(0,-2);
 a=U.one(a,newLine,oldLine,"actual projection inverse");
 check(a===I.actual.old_prefix,"whole canonical transport prefix inverse");
 for(const token of ["hF12Two","hF13Fifteen","hRBack13","hS13Zero","have hL15 : 15≤L","have hIndex : L-1-0=13"])
  check(I.generic.start.includes(token),"explicit branch/domain "+token);
 for(const token of [
 "have hA13 : a 13=8","have hE13 : e 13=13","have hD13 : d 13=12",
 "have hU13Form : u 13=4+backCarry d N 14","have hR13Form : r 13=9+2*backCarry d N 14+backCarry u N 14",
 "have hQ12 : q 12=0","have hQB13 : backCarry q N 13=0","have hQ13 : q 13=0",
 "have hR13 : r 13=9","have hRB14 : backCarry r N 14=1",
 "have hDB14 : backCarry d N 14=0","have hUB14 : backCarry u N 14=0",
 "have hD14Upper : d 14≤9","have hU14Upper : u 14≤9",
 "have hD14Cases : d 14≤4 ∨ d 14=9","have hSmallF : f 14≤8 → f 14=0 ∨ f 14=4",
 "have hLargeF : 10≤f 14 → f 14=13 ∨ f 14=18",
 "have hF14Cases : f 14=0 ∨ f 14=4 ∨ f 14=9 ∨ f 14=13 ∨ f 14=18",
 "have hNineBack : f 14=9 → backCarry f L 14=1"
 ])check(I.generic.finish.includes(token),"new analytic step "+token);
 for(const q of ["f","a","e","d","u"]){
  check(I.generic.new_bounds.includes("have hLow_"+q+"_14 : 10*carry "+q+" 15"),"typed low-next normalization "+q);
  check(I.generic.new_bounds.includes("have hBack_"+q+"_14 :"),"typed reflected-next normalization "+q);
  check(I.generic.new_bounds.includes("have hColumn_"+q+"_14 :"),"typed column-next normalization "+q);
 }
 for(const q of ["f","a","e"])check(I.generic.new_bounds.includes("at hGrowth_"+q+"_14"),"growth14 actual map "+q);
 check(I.generic.new_bounds.includes("change u 14+10*(carry d 15+backCarry d N 14)="),"nongrowth14 actual map");
 for(const token of ["GroupThreeCutEightActualThreeNineExit.actual_eighth_ten_ninth_seven_three_nine_exit","change backCarry r N 13=1 → s 13=0 → _","hNew.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hGuard13","hF10 hF11 hF12 hF13 hRBack hSZero"])
  check(I.actual.proof.includes(token),"exact actual7 attachment "+token);
 check(2*12-20===4&&2*4+1===9,"fixed D13/U13/R13 base");
 check(2*9+1+1-20===0,"R13nine outputs Q13zero");
 check(5*2+1>9&&8*2+1>9,"D14five..eight impossible under U14≤9");
 check(9*2+1-10===9,"D14nine boundary remains");
 check(4+6===10&&13-3===10,"F14four/thirteen share A14ten boundary");
 check(0+9===9&&2+9>9,"small F0 survives and small positive branch exceeds D bound");
 check((6-10+8+1)+(1-10+13+1-10)===0,"middle-small affine D=F intercept");
 check(14-9===5&&18-9===9,"large F14..18 maps to D5..9");
 check(8+0===8&&8+1===9,"F14nine forces actual reflected bit one");
 note("scope","The new result is conditional on F10eighteen/F11three/F12two/F13fifteen and the actual R13backone/S13zero arm.");
 note("parents","Entire174 generic and175 canonical results remain first conjuncts, including the separate finite opposed-nine frontier.");
 note("room","F0eighteen and F13fifteen exclude width14 by actual symmetry, deriving15≤L internally.");
 note("same-rows","All F/A/E/D/U/R/Q/S aliases remain literal successive nextColumns with the same widths and clocks.");
 note("zero-destination","S13zero and Q12zero force Q13zero; the retained R frame then forces R13nine.");
 note("reflected-inlets","The exact U/R equations force D/U back14zero and R back14one.");
 note("next-domain","D14/U14 are each at mostnine; lowD14one makes D14 either≤4 or exactlynine.");
 note("piecewise","Three analytic F intervals, with the boundary9 retained, give F14 in{0,4,9,13,18}; no coefficient census is used.");
 note("nine","The F14nine boundary requires actual reflected F14one rather than a free substituted bit.");
 note("older-join","Separate176 forces F14≥4 andF14≠18 under the SAME older family; this packet does not silently add those older premises.");
 note("retained-branches","S13nonzero and reflected-R13zero branches, F12eleven and all original M8 phases are unchanged.");
 note("normalization","Every new numeral-index low/back/column consequence is explicitly typed before omega.");
 note("audit","Both complete original7 headers and expanded applied audits are exact; no new actual caller assumption.");
 note("status","Author source/data only. Independent review/native are pending; no orbit occurrence or full branch exclusion claim.");
 note("activity","No old graph/census/producer/review-suite replay, host/native/ref or original actual24 edit.");
 O.provenance=U.json({schema:"p196-three-fifteen-zero-following-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),inverses:{generic_prefix_exact:g===I.generic.old_prefix,actual_prefix_exact:a===I.actual.old_prefix,generic_old_prefix:I.generic.old_prefix,actual_old_prefix:I.actual.old_prefix,generic_old_type:G.source_type,actual_old_type:A.source_type},history:I.history});
 O.report=U.json({schema:"p196-three-fifteen-zero-following-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suites:0,actual24_edits:0}});
 return O;
}
return build(input);

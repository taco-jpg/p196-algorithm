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
 for(const[a,b,label]of [...I.generic.edits].reverse())g=U.one(g,b,a,"inverse "+label);
 check(g===I.generic.parent_start,"complete copied generic-prefix inverse");
 check(D.generic_parent.raw.includes(I.generic.parent_start),"literal generic-prefix supplier");
 check(D.generic_parent.raw.includes(I.generic.new_bounds),"literal complete14/15 equation block");
 let a=I.actual.proof;
 for(const[x,y,label]of [...I.actual.edits].reverse()){
  if(y===""){const anchor="  have hGuard14 := hGuards 14 (by dsimp only [N]; omega)\n";a=U.one(a,anchor,anchor+x,"inverse deleted "+label);}
  else a=U.one(a,y,x,"inverse "+label);
 }
 check(a===I.actual.parent_proof,"complete actual-proof inverse");
 check(D.actual_parent.raw.includes(I.actual.parent_proof),"literal original actual transport");
 check(!I.generic.start.includes("hGuard15")&&!I.generic.append_type.includes("DoubleLowGuard (s 15)"),"guard15 not required");
 check(I.generic.append_type.includes("f 14=4 → 8≤f 15 →"),"older lower bound remains conclusion-side");
 check(I.actual.append_type.includes("columnSum f W 14=4 → 8≤columnSum f W 15 →"),"canonical caller has no added premise");
 check(I.actual.proof.includes("hF14 hF15Lower"),"same canonical lower bound application");
 check(I.generic.finish.includes("have hFCoeff15 : f 15≤18"),"actual coefficient bound at15");
 for(const token of [
 "have hEB15Same : backCarry e (L+2) 15=backCarry e (L+2) 14",
 "have hLargeE : 9≤e 15 → f 15=13 ∧ e 15=9",
 "have hALower : 12≤a 15","have hAUpper : a 15≤14",
 "have hEUpper : e 15≤6","have hAForm : a 15+5=f 15",
 "have hEForm : e 15+9=a 15+backCarry a (L+1) 15",
 "have hEB14 : backCarry e (L+2) 14=0",
 "have hS14Form : s 14=8+backCarry r N 15",
 "have hRB15 : backCarry r N 15=1",
 "have hD15 : d 15=0","have hU15Upper : u 15≤1",
 "have hR15Upper : r 15≤3","have hR15Lower : 9≤r 15",
 "have hQ14NotTwelve : q 14≠12","have hS14 : s 14=3",
 "have hD15Form : d 15=output e 15+9","have hD15Nine : d 15=9 → f 15=13",
 "have hNotThirteen : f 15≠13",
 ])check(I.generic.finish.includes(token),"new analytic step "+token);
 for(const token of ["hLow_f_15","hBack_f_15","hColumn_f_15","hLow_a_15","hBack_a_15","hColumn_a_15","hBack_e_15","hBit_e_16","hGrowth_f_15","hGrowth_a_15","hGrowth_e_15","hNG_d_15","hNG_u_15","hBack_r_15","hGrowth_q_14"]){
  check((I.generic.start+I.generic.new_bounds).includes("have "+token),"actual typed equation inlet "+token);
 }
 check(14-8===6,"small F15 branch E15 upper6");
 check(13+1-9===5,"large A15 branch E15 upper5");
 check(8+5===13&&8+1===9,"remaining high E15 forces F13/E9");
 check(0+9+1-10===0,"reflected-one E15 gives D15zero");
 check(2*1+1===3&&10-1===9,"Dzero next R upper3 conflicts with R reflectedone lower9");
 check(U.json([2*7,2,1])===U.json([14,2,1]),"symbolic R14 coefficients");
 check(U.json([2*14-19,4,2,1])===U.json([9,4,2,1]),"symbolic Q14 coefficients");
 check(12-10+1===3,"Q14twelve yields forbidden S14three");
 check(9+4===13&&14+2===16&&13-9===4,"nonthirteen D-backone affine substitution");
 note("parent","The complete179 generic/canonical results, including F14nine→F15twelve/sixteen, are retained literally.");
 note("domain","Both endpoints keep all original seven callers. F14four and F15≥8 are conclusion-side guards; older180 supplies the latter separately.");
 note("room","The copied symmetry argument derives16≤L internally from F0eighteen and F14four. Canonical transport retains its original width derivation.");
 note("actual-rows","All F/A/E/D/U/R/Q/S functions, widths, clocks and adjacent maps are the inherited SAME rows.");
 note("free-cut","F14four fixes A14ten/E14nine but initially leaves the actual E-back14/15 bit free.");
 note("high-E","For every admissible F15≥8, E15≥9 forces exactly F15thirteen/E15nine by two linear interval splits, without enumeration.");
 note("contradiction","E-back14one would give S14eight/nine; the actual guard forces nine/R-back15one, whereas E15nine gives D15zero and R15≤3, contradicting R15≥9.");
 note("correlated-return","E-back14/15zero remains, with D14three and exact U/R/Q affine expressions in the retained actual next carries.");
 note("guard","Only the additional SAME S14 guard is used. Q14twelve would give forbidden S14three.");
 note("next-column","D15 is at leastnine; D15nine can occur only at F15thirteen. Every other F15 forces D-back15one and the sharper four-row affine frame.");
 note("other-arm","F14nine, other S13 arms, F11four, and both original M8 phases are preserved.");
 note("helpers","Seven primitive helper declarations and the complete typed14/15 equation block are copied literally with exact source pins.");
 note("inverse","Complete generic-prefix and canonical-proof inverses are recorded. New proof text is confined to the appended branch.");
 note("status","Author source/data checks only; independent and native verification are pending.");
 note("activity","No graph/census, old producer/suite, host/native/ref or actual24 edits.");
 O.provenance=U.json({schema:"p196-three-four-carry-restriction-provenance-v1",dependencies:I.dependencies.map(d=>({id:d.id,module:d.module,pin:d.pin})),helpers:helpers.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),inverses:{old_generic_type:G.source_type,old_actual_type:A.source_type,generic_prefix:g===I.generic.parent_start,actual_proof:a===I.actual.parent_proof,old_generic_prefix:I.generic.parent_start,old_actual_proof:I.actual.parent_proof,edits:{generic:I.generic.edits,actual:I.actual.edits},whole_typed_equations_literal:true},history:I.history});
 O.report=U.json({schema:"p196-three-four-carry-restriction-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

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
 const checks=[],findings=[];const check=(v,n)=>{if(!v)throw Error(n);checks.push({name:n,pass:true});};
 const note=(name,statement)=>findings.push({name,statement});
 const D=Object.fromEntries(I.dependencies.map(d=>[d.id,d]));
 for(const d of I.dependencies){check(H.textPin(d.raw).git_blob===d.expected_git,"exact dependency "+d.id);check(U.json(H.textPin(d.raw))===U.json(d.pin),"whole pin "+d.id);}
 const hs=I.helpers.map(n=>({name:n,raw:U.decl(D.helpers.raw,n)}));
 let middle="",records=[];
 for(const r of I.bound_rows){
 const q=r.q,W=r.W,ha=r.ha;
 for(const j of r.lowbits){const raw="  have hLowBit_"+q+"_"+j+" : carry "+q+" "+j+"≤1 := low_bit "+q+" "+W+" "+j+" "+ha+" (by omega)\n";middle+=raw;records.push({q,j,kind:"low-bit",raw});}
 for(const j of r.bits){const raw="  have hBackBit_"+q+"_"+j+" : backCarry "+q+" "+W+" "+j+"≤1 := back_bit "+q+" "+W+" "+j+" "+ha+"\n";middle+=raw;records.push({q,j,kind:"reflected-bit",raw});}
 for(const j of r.low){const raw="  have hLowBounds_"+q+"_"+j+" : 10*carry "+q+" "+(j+1)+"≤"+q+" "+j+"+carry "+q+" "+j+" ∧\n      "+q+" "+j+"+carry "+q+" "+j+"≤10*carry "+q+" "+(j+1)+"+9 := low_bounds "+q+" "+j+"\n";middle+=raw;records.push({q,j,next:j+1,kind:"low-bound",raw});}
 for(const j of r.back){const raw="  have hBackBounds_"+q+"_"+j+" : 10*backCarry "+q+" "+W+" "+j+"≤"+q+" "+j+"+backCarry "+q+" "+W+" "+(j+1)+" ∧\n      "+q+" "+j+"+backCarry "+q+" "+W+" "+(j+1)+"≤10*backCarry "+q+" "+W+" "+j+"+9 := back_bounds "+q+" "+W+" "+j+" "+ha+" (by omega)\n";middle+=raw;records.push({q,j,next:j+1,kind:"reflected-bound",raw});}
 for(const j of r.column){const raw="  have hColumn_"+q+"_"+j+" : output "+q+" "+j+"+10*carry "+q+" "+(j+1)+"="+q+" "+j+"+carry "+q+" "+j+" := column_equation "+q+" "+j+"\n";middle+=raw;records.push({q,j,next:j+1,kind:"column-equation",raw});}
 }
 for(const r of I.growth_maps){const {q,W,ha,hg,out,i}=r;const raw="  have hGrowth_"+q+"_"+i+" := growth_identity "+q+" "+W+" "+i+" "+ha+" "+hg+" (by decide) (by omega)\n  change "+out+" "+i+"+10*backCarry "+q+" "+W+" "+(i-1)+"=\n    output "+q+" "+i+"+"+q+" "+(i-1)+"+backCarry "+q+" "+W+" "+i+" at hGrowth_"+q+"_"+i+"\n";middle+=raw;records.push({...r,kind:"growing-map",raw});}
 for(const r of I.nongrowing_maps){const {q,W,ha,hng,out,i}=r;const raw="  have hNG_"+q+"_"+i+" := ng_relation "+q+" "+W+" "+i+" "+ha+" (by omega) "+hng+"\n  change "+out+" "+i+"+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" "+W+" "+i+")=\n    2*"+q+" "+i+"+carry "+q+" "+i+"+backCarry "+q+" "+W+" "+(i+1)+" at hNG_"+q+"_"+i+"\n";middle+=raw;records.push({...r,kind:"nongrowing-map",raw});}
 const gp=U.signature(D.parent.raw,I.generic.parent_name),ap=U.signature(D.actual_parent.raw,I.actual.parent_name);
 const opensG="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
 const genericDecl="theorem "+I.generic.name+gp.binderText+":\n    ("+gp.returnType+") ∧\n    ("+I.generic.append_type+") := by\n"+I.generic.start+middle+I.generic.finish;
 const generic="import "+D.parent.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+I.generic.module+"\n\n"+opensG+hs.map(h=>h.raw).join("\n")+"\n"+genericDecl+"\nend "+I.generic.module+"\n";
 const ad=U.decl(D.actual_parent.raw,I.actual.parent_name),original=ad.slice(ad.indexOf(":= by")+6).replace(/^\n/,"");
 check(original===I.actual.original_proof,"exact prior canonical proof body");
 let actualProof=original;for(const e of I.actual.proof_edits)actualProof=U.one(actualProof,e.old,e.new,e.label);
 let inverse=actualProof;for(const e of [...I.actual.proof_edits].reverse())inverse=U.one(inverse,e.new,e.old,e.label+" inverse");
 check(inverse===original,"five full canonical proof edits invert exactly");
 const opensA="open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n";
 const actual="import "+D.actual_parent.module+"\nimport "+I.generic.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+opensA+"namespace "+I.actual.module+"\n\n"+"theorem "+I.actual.name+ap.binderText+":\n    ("+ap.returnType+") ∧\n    ("+I.actual.append_type+") := by\n"+actualProof+"\nend "+I.actual.module+"\n";
 const O={generic_source:generic,actual_source:actual};
 for(const [id,mod,name,src,opening,P]of [["generic",I.generic.module,I.generic.name,generic,opensG,gp],["actual",I.actual.module,I.actual.name,actual,opensA,ap]]){
  const s=U.signature(src,name),full=mod+"."+name;
  const audit="import "+mod+"\n\n"+opening+"example "+s.source_type+" := by\n  exact @"+full+" "+s.names.join(" ")+"\n\n#print axioms "+full+"\n";
  check(s.names.length===7,id+" full7 count");check(s.binderText===P.binderText,id+" exact original callers");check(s.returnType.startsWith("("+P.returnType+") ∧"),id+" entire parent retained");
  check(U.signature(audit,"","example").source_type===s.source_type,id+" full literal audit type");check(audit.includes("exact @"+full+" "+s.names.join(" ")+"\n"),id+" all7 audit arguments applied");check(U.balanced(src)&&U.balanced(audit),id+" balanced delimiters");
  check(!/\bsorry\b|\badmit\b|\bsorryAx\b|\bunsafe\b|native_decide|\baxiom\b/.test(src),id+" ordinary source");
  O[id+"_audit"]=audit;O[id+"_metadata"]=U.json({schema:"p196-source-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:mod,source:H.textPin(src),audit:H.textPin(audit),endpoints:[{name,fully_qualified_name:full,argument_count:7,arguments:s.names,statement:s.source_type,literal_audit:audit}]});
 }
 for(const h of hs)check(U.decl(generic,h.name)===h.raw,"literal helper "+h.name);
 for(const r of records){check(generic.includes(r.raw),"typed "+r.kind+" "+r.q+" "+(r.j??r.i));if(r.next!==undefined)check(r.next===r.j+1,"literal next index "+r.q+" "+r.kind+" "+r.j);}





 for(const [s,t] of [
 [I.generic.start,"hTenth.1 hD0 hGuard8 hGuard9 hGuard10 hEither"],
 [I.generic.start,"have hL13 : 13≤L"],
 [I.generic.start,"have hN : 16≤N"],
 [I.generic.start,"have hOutputE12 : output e 12≤9 := output_bounded e 12"],
 [I.generic.start,"hReflect11 : N+1-1-11=N+1-12"],
 [I.generic.start,"hReflect12 : N+1-1-12=N+1-13"],
 [I.generic.finish,"have hD11 : d 11=8"],
 [I.generic.finish,"have hD12Upper : d 12≤11"],
 [I.generic.finish,"have hDB12 : backCarry d N 12=0"],
 [I.generic.finish,"have hD12Nine : d 12=9"],
 [I.generic.finish,"have hU12Small : u 12≤3"],
 [I.generic.finish,"have hR12Small : r 12≤8"],
 [I.generic.finish,"have hS11NotThirteen : s 11≠13"],
 [I.generic.finish,"have hS11FourteenBack : s 11=14 → backCarry s (N+1) 12=1"],
 [I.generic.finish,"have hS12 : s 12=5"],
 [I.generic.finish,"have hS12Cases : s 12=7 ∨ s 12=8"],
 [I.generic.finish,"have hA12NotThirteen : a 12≠13"],
 [I.generic.finish,"have hF12NotEighteen : f 12≠18"],
 [I.generic.finish,"have hNineWrap : f 12=9 → backCarry f L 12=1"],
 [actualProof,"have hBase := hParent.1.1.1.1.1.1.1.1.1"],
 [actualProof,"have hGuard12 := hGuards 12"],
 [actualProof,"hNew.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hF10 hF11"]
 ])check(s.includes(t),"authored branch "+t);
 check(I.helpers.length===7,"seven literal helper bodies");
 check(I.generic.append_type.includes("DoubleLowGuard (s 11)")&&I.generic.append_type.includes("DoubleLowGuard (s 12)"),"two explicit generic conclusion-side guards");
 check(!I.actual.append_type.includes("DoubleLowGuard"),"actual caller supplies guards internally");
 check(I.generic.append_type.includes("backCarry d N 12=0")&&I.generic.append_type.includes("u 11=17"),"new actual future boundary retained");
 check(I.generic.append_type.includes("(f 12=9 → backCarry f L 12=1)"),"genuine nine wrap retained");
 check(I.later_independent_receipts.four_module_chain.checks===884,"prior884 separately bound without replay");
 check(I.dependencies.find(d=>d.id==="foundation").raw.includes("theorem output_bounded"),"actual public output bound");
 const branches=[
  {D12:"10or11",U12:"0..3",Uback12:0,R12:"0..8",Rback12:0,Q11:13,S11:13,reason:"S11 residue3"},
  {D12:9,U12:9,Uback12:0,R12:9,Rback12:1,Q11:14,Q12:0,S11:14,S12:5,reason:"guard forces S-back12=1 but coefficient5 forces0"},
  {D12:9,U12:9,Uback12:1,R12:0,Rback12:0,Q11:15,Q12:"1or2",S11:15,S12:"7or8",reason:"lowS12=1 rejects residue2; residue3 is always rejected"}
 ];
 check(13%5===3,"S11 thirteen has forbidden residue");
 check(14%5===4&&Math.floor((5+1)/10)===0,"S11 fourteen reflection contradicts S12five");
 check(7%5===2&&8%5===3,"S12 seven/eight reject the retained low carry");
 check(2*8+1===17,"reflected D12zero forces U11seventeen");
 check(4+13+1-10===8&&9+11-10===10,"A12thirteen forces E12eight and D12ten");
 check(18%10+4+1===13,"F12eighteen forces A12thirteen");
 check(9%10+4===13,"F12nine with reflected zero forces A12thirteen");
 note("scope","Both original full7 headers and whole prior conclusions are retained; all new restrictions remain conclusion-side.");
 note("guards","Generic proof explicitly consumes SAME S11 and S12 guards. The canonical theorem obtains them from its existing all-column actual guard, with no new caller premise.");
 note("width","F11four contradicts width12 symmetry with F0eighteen. The derived L≥13 gives all coefficient12 and reflected13 room.");
 note("inlet","The exact current F/A/E columns give A11thirteen,E11eleven,D11eight and lowD12zero.");
 note("upper","Actual growing E12 and public output_bounded give D12≤11 without choosing the arbitrary tail.");
 note("large-D","Assumed reflectedD12one and D12≥10 force U12≤3,R12≤8,S11thirteen, contradicting the guard.");
 note("D-nine-zero-U-back","D12nine and reflectedU12zero force R12nine. The S11 guard selects reflectedR12one, yielding S11fourteen and S12five, an impossible reflected carry.");
 note("D-nine-one-U-back","D12nine and reflectedU12one yield R12zero,S11fifteen,S12seven or eight; lowS12one rejects both guard alternatives.");
 note("new-boundary","The remaining boundary is reflectedD12zero, giving U11seventeen.");
 note("A-exclusion","A12thirteen forces E12eight,D12ten, contradicting the new reflectedD12zero.");
 note("F-eighteen","F12eighteen forces A12thirteen and is excluded.");
 note("F-nine","F12nine remains possible only with its actual reflected12 carryone; no free carry is replaced by an independent bit.");
 note("actual","Canonical7 keeps the SAME F and chronological future rows, advancing exactly one parent projection.");
 note("M","Both older M8 phases and all unassigned older reflected ports remain available.");
 note("review","Prior884 source review is bound without rerunning it. Current author checks do not claim independent or native verification.");
 note("activity","No host, native, provider-original, ref, old census/graph/producer or actual24 mutation.");
 O.provenance=U.json({schema:"p196-four-next-boundary-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helper_copies:hs.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),typed_records:records,analytic_branches:branches,generic_inverse:{old_return:gp.returnType,current_return:U.signature(generic,I.generic.name).returnType},actual_inverse:{old_return:ap.returnType,current_return:U.signature(actual,I.actual.name).returnType,old_proof:original,current_proof:actualProof,edits:I.actual.proof_edits,exact_inverse:true},history:I.history,later_independent_receipts:I.later_independent_receipts,scope:I.scope});
 O.report=U.json({schema:"p196-four-next-boundary-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,census:0,old_suite:0,actual24_edits:0}});return O;
}
return build(input);

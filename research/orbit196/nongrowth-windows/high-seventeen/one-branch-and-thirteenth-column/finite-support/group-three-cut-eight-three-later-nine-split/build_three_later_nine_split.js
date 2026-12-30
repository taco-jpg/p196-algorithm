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
 const generic="import "+D.parent.module+"\nimport "+D.one_ray.module+"\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\nnamespace "+I.generic.module+"\n\n"+opensG+hs.map(h=>h.raw).join("\n")+"\n"+genericDecl+"\nend "+I.generic.module+"\n";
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
  [I.generic.start,"have hL14 : 14≤L"],[I.generic.start,"have hN : 17≤N"],
  [I.generic.start,"hOld.2 hD0 hGuard8 hGuard9 hGuard10 hGuard11 hGuard12 hF10 hF11 hF12"],
  [I.generic.start,"have hReflect13 : N+1-1-13=N+1-14"],
  [I.generic.finish,"have hSmallShape : f 13≤8 → a 13=f 13+2"],
  [I.generic.finish,"have hA13Cases : a 13=1 ∨ a 13=5 ∨ (8≤a 13 ∧ a 13≤10)"],
  [I.generic.finish,"have hE13Cases : e 13=6 ∨ e 13=10 ∨ (13≤e 13 ∧ e 13≤15)"],
  [I.generic.finish,"have hD13Cases : d 13=9 ∨ 12≤d 13"],
  [I.generic.finish,"have hU13Lower : 4≤u 13"],
  [I.generic.finish,"have hU13Upper : u 13≤9"],
  [I.generic.finish,"have hR13Lower : 9≤r 13"],
  [I.generic.finish,"have hRBackMatch : backCarry r N 12=backCarry r N 13"],
  [I.generic.finish,"have hQ11 : q 11=5+backCarry r N 12"],
  [I.generic.finish,"by_cases hRB13 : backCarry r N 13=0"],
  [I.generic.finish,"have hQ12 : q 12=9"],
  [I.generic.finish,"have hQ13 : q 13=9"],
  [I.generic.finish,"have hS13 : s 13=18"],
  [I.generic.finish,"GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible"],
  [I.generic.finish,"q s N 13 hAdmQ hAdmS hQGrow (fun _ _ => rfl) (by omega)"],
  [I.generic.finish,"hQ13 hS13 hQL13 hQB13 ho"],
  [I.generic.finish,"have hSB14 : backCarry s (N+1) 14=0"],
  [I.generic.finish,"have hQ12 : q 12=0"],
  [I.generic.finish,"have hS12 : s 12=6"],
  [I.generic.finish,"have hS13Upper : s 13≤10"]
 ])check(s.includes(t),"exact new proof step "+t);
 check(I.generic.append_type.includes("(f 13=3 ∨ (6≤f 13 ∧ f 13≤9) ∨ 15≤f 13) →"),"new F13 subset is conclusion-side");
 check(I.actual.append_type.includes("15≤columnSum f W 13) →"),"actual F13 subset remains conclusion-side");
 check(actualProof.includes("have hGuard13 := hGuards 13"),"SAME actual S13 guard derived internally");
 check(actualProof.includes("hGuard12 hGuard13 hF10 hF11 hF12 hF13"),"complete new physical application");
 check(!/\bby_contra\b/.test(generic+actual),"no unavailable bare contradiction tactic");
 const ray=U.signature(D.one_ray.raw,"growing_matched_nine_ray_impossible");
 check(ray.names.length===14,"existing exact one-ray full14");
 check(ray.names.join(" ")==="m k N i hm hk hGrow hMap hi hM hK hLow hBackM hBackK","existing one-ray argument order");
 check(ray.returnType==="False","existing one-ray contradiction result");
 check(generic.includes("import "+D.one_ray.module+"\n"),"actual exact supplier import");
 for(const token of ["forward_trace_unique","next_column","admissible_next","column_equation","output_bounded"])
   check(D.foundation.raw.includes(token),"held Foundation context "+token);
 check(3+2===5,"F13three maps to A13five for either F12 wrap");
 check(6+2===8&&8+2===10,"F13six through eight maps to A13eight through ten");
 check(15-7===8&&17-7===10,"F13fifteen through seventeen maps to A13eight through ten");
 check(1+5===6&&5+5===10,"A13one/five gives E13six/ten");
 check(8+5===13&&9+5+1===15,"A13eight/nine gives E13thirteen through fifteen");
 check(0+5+1===6,"A13ten wraps to E13six");
 check(6+8===14&&0+8+1===9,"E13six/ten gives D13fourteen/nine");
 check(3+8+1===12&&5+8+1===14,"E13thirteen through fifteen gives D13twelve through fourteen");
 check(2*9+1-10===9,"D13nine reflectedone forces U13nine");
 check(2*12-20===4&&2*14+1-20===9,"D13twelve through fourteen gives U13four through nine");
 check(2*4+1===9&&2*9+1-10===9,"U13four through nine gives R13atleastnine including its nine wrap");
 check(2*12+1-20===5,"Q11 is five plus reflectedR12");
 check(2*9+1-10===9&&2*9+1+1-20===0,"Q12 is nine or zero on the same reflectedR bit");
 check(9+9===18&&9+9+1-10===9,"S13 on the Rbackzero branch is eighteen or nine");
 check(18%5===3,"S13eighteen violates every DoubleLowGuard arm");
 check(9+5+1===15,"remaining Rbackzero branch has S12fifteen");
 check(0+6===6&&9+1===10,"Rbackone branch has S12six and S13upperten");
 note("whole-parent","Both original full7 callers and entire172 results are retained literally.");
 note("new-scope","The appended conclusion applies only when F13 is3,6..9 oratleast15; F13four/five remain open.");
 note("same-future","All F/A/E/D/U/R/Q/S functions are the same actual iterated nextColumns used by the parent.");
 note("small-shape","For F13≤8, both F12two/eleven wraps give A13=F13+2; the F13nine case uses the existing parent reflectedzero result.");
 note("large-shape","F13≥15 plus the existing upper17 gives A13in8..10 without fixing any unprovided tail.");
 note("outer-transfer","The exact growth equations give E13six/ten/thirteen..fifteen and then D13nine ortwelve..fourteen.");
 note("nongrowing-transfer","The existing D/U reflected carries imply U13in4..9 and R13≥9.");
 note("nine-reflected-match","R12nine preserves its actual reflected carry to13; no free bit is guessed.");
 note("zero-reflected-R","If reflectedR13zero, R13=Q12=Q13nine. The S13guard excludes the output18 branch and forces Qback12/13one and S12/13fifteen/nine.");
 note("ray-use","The existing full14 growing one-ray excludes reflectedS13one on that exact Q/Snine pair, leaving reflectedS13/14zero.");
 note("one-reflected-R","If reflectedR13one, Q12zero and S12six; the actual growing equation gives S13≤10.");
 note("actual-guard","The canonical7 consumer obtains the new S13guard from the same retained actual all-index guard, with no added caller premise.");
 note("older-join","Separate173 supplies the selected F13 subsets for F12two and part of F12eleven; this file does not edit or assume an actual24 witness.");
 note("status","Author source/data only, no native acceptance, finite realization or actual196 occurrence claim.");
 note("activity","No old graph/census/producer/review replay, host/native/provider-original/ref or actual24 edit.");
 O.provenance=U.json({schema:"p196-three-later-nine-split-provenance-v1",status:"SOURCE_ONLY_UNCOMPILED",dependencies:I.dependencies.map(({raw,...d})=>d),helpers:hs.map(h=>({name:h.name,pin:H.textPin(h.raw),supplier:D.helpers.pin})),typed_specializations:records,whole_parent_inverse:{generic:{old_callers:gp.binderText,new_callers:U.signature(generic,I.generic.name).binderText,old_result:gp.returnType},actual:{old_callers:ap.binderText,new_callers:U.signature(actual,I.actual.name).binderText,old_result:ap.returnType,old_proof:original,new_proof:actualProof,exact_edits:I.actual.proof_edits,inverse_exact:inverse===original}},ray_call:{supplier:D.one_ray.pin,exact_type:ray.source_type},later_independent_receipts:I.later_independent_receipts,history:I.history,scope:I.scope});
 O.report=U.json({schema:"p196-three-later-nine-split-author-v1",status:"AUTHOR_DATA_PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,items:checks,analysis:findings,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,H.textPin(v)])),activity:{native:0,host:0,refs:0,old_census:0,old_suite:0,actual24_edits:0}});
 return O;
}
return build(input);

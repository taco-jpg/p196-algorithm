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




const X=INPUT,D=X.dependencies,checks=[];
function ck(n,p){if(!p)throw Error(n);checks.push({name:n,pass:true});}
for(const[n,d]of Object.entries(D))for(const k of["bytes","sha256","git_blob"])ck(n+" source "+k,H.textPin(d.raw)[k]===d.source_pin[k]);
for(const h of X.fragments.ray_helpers){
 ck(h.name+" literal parent helper",h.raw===U.decl(D.generic.raw,h.name));
 ck(h.name+" helper pin",U.json(H.textPin(h.raw))===U.json(h.pin));
}
const rayStart="import P196.Foundations.LychrelDigitSums\n\n/-! SOURCE_ONLY_UNCOMPILED. A growing M-to-K edge cannot contain the reflected-zero nine ray. The complete same-row edge is required, including its outer column. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+X.ray_module+"\n\n";
const rayDecl="theorem "+X.ray_endpoint+X.fragments.ray_binder+": False := by\n"+X.fragments.ray_proof+"\n";
const rs=rayStart+X.fragments.ray_helpers.map(h=>h.raw.trimEnd()+"\n\n").join("")+rayDecl+"\n#print axioms "+X.ray_endpoint+"\nend "+X.ray_module+"\n";
const rSig=U.signature(rs,X.ray_endpoint),rArgs=rSig.names.join(" ");
ck("ray exact14",rSig.names.length===14);
ck("ray Foundation only",rs.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
ck("ray SAME complete map",rSig.binderText.includes("(hMK : ∀ r, r<N+1 → nextColumns m N r=k r)"));
ck("ray has no K nongrowth caller",!rSig.binderText.includes("carry k (N+1)"));
ck("ray reflected-zero initial frame",rSig.binderText.includes("(hLow : carry m i=1)")&&rSig.binderText.includes("(hMBack : backCarry m N i=0)")&&rSig.binderText.includes("(hKBack : backCarry k (N+1) i=0)"));
const ra="import "+X.ray_module+"\nset_option autoImplicit false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nexample"+X.fragments.ray_binder+": False := by\n  exact "+X.ray_module+"."+X.ray_endpoint+" "+rArgs+"\n\n#print axioms "+X.ray_module+"."+X.ray_endpoint+"\n";
ck("full14 audit exact arguments",ra.includes("exact "+X.ray_module+"."+X.ray_endpoint+" "+rArgs));
const rm={schema:"p196-reflected-zero-nine-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:X.ray_module,source_path:"GrowingMatchedNineZeroRay.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums"],source:H.textPin(rs),audit:H.textPin(ra),endpoints:[{name:X.ray_endpoint,fully_qualified_name:X.ray_module+"."+X.ray_endpoint,argument_count:14,arguments:rSig.names,complete_type:rSig.source_type,expanded_audit_type:rSig.source_type}]};
const old=U.signature(D.generic.raw,X.generic_parent_endpoint);
const binder=old.binderText+"\n    (hLaterRoom : i+2<N)\n    (hMKAll : ∀ r, r<N+1 → nextColumns m N r=k r) ";
const ret="("+old.returnType+") ∧ "+X.fragments.generic_return;
const addition="\n/-! Complete same-row growth excludes the complementary nine ray. The whole prior result remains, with exact seven/eight following ports. -/\ntheorem "+X.generic_endpoint+binder+":\n    "+ret+" := by\n"+X.fragments.generic_proof+"\n#print axioms "+X.generic_endpoint+"\n";
const end="end "+X.generic_module+"\n",newImport="import "+X.ray_module+"\n";
const gs0=U.one(D.generic.raw,end,addition+end,"generic addition");
const gs=U.one(gs0,"import P196.Foundations.LychrelDigitSums\n","import P196.Foundations.LychrelDigitSums\n"+newImport,"ray import");
const inverse=U.one(U.one(gs,newImport,"","remove ray import"),addition+end,end,"remove addition");
ck("whole previous generic inverse",inverse===D.generic.raw);
const oldMeta=JSON.parse(D.generic.metadata);
for(const e of oldMeta.endpoints){ck(e.name+" literal body",U.decl(gs,e.name)===U.decl(D.generic.raw,e.name));ck(e.name+" literal type",U.signature(gs,e.name).source_type===U.signature(D.generic.raw,e.name).source_type);}
const sig=U.signature(gs,X.generic_endpoint),gn=old.names.concat(["hLaterRoom","hMKAll"]);
ck("generic31 complete callers",sig.names.length===31&&sig.names.join(" ")===gn.join(" "));
ck("old29 caller prefix",sig.names.slice(0,29).join(" ")===old.names.join(" "));
ck("whole old29 result",sig.returnType==="("+old.returnType+") ∧ "+X.fragments.generic_return);
const auditAdd="\nexample"+binder+":\n    "+ret+" := by\n  exact "+X.generic_module+"."+X.generic_endpoint+" "+gn.join(" ")+"\n\n#print axioms "+X.generic_module+"."+X.generic_endpoint+"\n";
const ga=D.generic.audit+auditAdd;
ck("all previous audits literal",ga.startsWith(D.generic.audit));
ck("full31 audit exact application",ga.includes("exact "+X.generic_module+"."+X.generic_endpoint+" "+gn.join(" ")));
const gm={...oldMeta,source:H.textPin(gs),audit:H.textPin(ga),imports:[...oldMeta.imports,X.ray_module],endpoints:[...oldMeta.endpoints,{name:X.generic_endpoint,fully_qualified_name:X.generic_module+"."+X.generic_endpoint,argument_count:31,arguments:gn,complete_type:sig.source_type,expanded_audit_type:sig.source_type}]};
ck("four previous metadata entries exact",U.json(gm.endpoints.slice(0,4))===U.json(oldMeta.endpoints));
for(const[n,t]of[
 ["step lower one","have hlNext : carry m (j+1)=1"],
 ["step M reflected zero","have hmBackNext : backCarry m N (j+1)=0"],
 ["step K reflected zero","have hkBackNext : backCarry k (N+1) (j+1)=0"],
 ["step growing actual map","rw [hMK (j+1) (by omega)] at gm"],
 ["next K nine","have hkNext : k (j+1)=9"],
 ["next M nine","have hmNext : m (j+1)=9"],
 ["finite ordinary induction","induction d with"],
 ["strict transition domain","(hj : j+1<N)"],
 ["last valid M column","have hEndIndex : i+(N-1-i)=N-1"],
 ["actual M symmetry","have hMZero : m 0=9 := hSymM.trans hEnd.1"],
 ["terminal reflected K","have hKBackN : backCarry k (N+1) N=0"],
 ["actual carry1 reflection","have hReflect : (N+1)-N=1"],
 ["Foundation growth outer","next_column_overflow_outer m N hm.1 hGrow"],
 ["same outer map","rw [hMK 0 (by omega)] at hOuter"],
 ["outer K ten","have hKZero : k 0=10"]])ck(n,X.fragments.ray_proof.includes(t));
for(const[n,t]of[
 ["retains complete small29","have hOld := matched_fifth_small_following_boundary"],
 ["common J next9","have hNextJ : f i≤8"],
 ["same second M map","rw [hMKAll (i+2) (by omega)] at gm"],
 ["ray actual i+2","m k N (i+2) hm hk hLaterRoom hMGrow hMKAll"],
 ["small phase lower retained","hMNine2 hKNine2 hMLow2 hMBack2 hz"],
 ["seven guard","intro hFSeven"],
 ["seven two branches","by_cases hCNine : c (i+1)=9"],
 ["seven exact eighteen","have hFEighteen : f (i+1)=18"],
 ["seven small exact equation","have hFNext : f (i+1)=2*backCarry c (N+1) (i+2)+backCarry b (N+1) (i+2)"],
 ["seven small upper3","have hFBound : f (i+1)≤3"],
 ["eight guard","intro hFEight"],
 ["eight C10 elimination","have hBNext : b (i+1)=backCarry c (N+1) (i+2)"],
 ["eight same next F9","have hFNine : f (i+1)=9"]])ck(n,X.fragments.generic_proof.includes(t));
for(const n of["kbounds2","cm2","cbounds1","bbounds1","lc1","lb1","ec1","eb1"])ck("normalized successor "+n,new RegExp("have "+n+"\\s*:").test(X.fragments.generic_proof));
for(const n of["cmNext","kbEnd","lmZero","lkZero"])ck("normalized ray "+n,new RegExp("have "+n+"\\s*:").test(X.fragments.ray_proof));
for(const n of["next_column_overflow_outer","column_equation","next_column_overflow_interior","back_column_equation"])ck("Foundation public "+n,D.foundation.raw.includes("theorem "+n));
for(const[n,raw]of[["ray source",rs],["ray audit",ra],["generic source",gs],["generic audit",ga]])ck(n+" delimiters",U.balanced(raw));
ck("no proof holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test((rs+gs).replace(/\/-![\s\S]*?-\//g,"")));
ck("no actual module mutation",X.scope.actual_module_changes===0);
const findings=[
"The new Foundation-only full14 proves a finite reflected-zero nine-ray contradiction with no K-nongrowth premise.",
"Every step uses the SAME complete M-to-K map, including the outer map required by the terminal contradiction.",
"Current M9/K9, lowerM1 and both reflected carries0 propagate to the next valid M column.",
"The proof reaches N-1 by ordinary finite induction; it does not assume an infinite word or a repeating realization.",
"M symmetry fixes M0=9; Foundation overflow outer emission gives K0=10, contradicting reflected K_N=carryK1=0.",
"The three private helpers are literal copies from the held generic source; no fresh scalar classification is introduced.",
"All four old generic declarations and imported audit examples remain literal, with an exact whole-source inverse.",
"New full31 retains the complete previous29 result and adds only later room plus the complete SAME M-to-K map.",
"Under F_i<=8, the only alternative to next J9 creates the forbidden reflected-zero nine ray at i+2.",
"F_i7 retains two complete correlated alternatives: next C/B/F=9/9/18, or next C10 and next F=2*backC_inner+backB_inner<=3.",
"F_i8 forces next J/C/B/F=9/9/9/9, low inner K/J/C/B=0100 and reflected inner=1011.",
"The next M9/K4 state from the previous result is not falsely treated as matched; the new ray begins one column later on actual equal nines.",
"No M8 phase, free inner carry or surviving seven-valued branch is discarded without its stated consequence.",
"The new generic later room and complete map are explicit; the original actual24 module is not edited while Direct owns its successor.",
"Code and complete input are saved before author construction; this is source/API DATA, not Lean compilation or an independent verdict.",
"No old graph/census/producer, host/native/provider-original/ref action is performed."];
const provenance={schema:"p196-zero-ray-and-seven-eight-provenance-v1",parent:D.generic.source_pin,parent_packet:D.generic.packet,parent_reproduction:D.generic.reproduction,foundation:D.foundation.source_pin,ray_helpers:X.fragments.ray_helpers.map(h=>({name:h.name,source:h.source,fragment:h.pin})),ray_source:H.textPin(rs),generic_source:H.textPin(gs),generic_import_addition:newImport,generic_addition:addition,generic_audit_addition:auditAdd,scope:X.scope,qualification:X.qualification};
const report={schema:"p196-zero-ray-seven-eight-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,ray_source:H.textPin(rs),ray_audit:H.textPin(ra),generic_source:H.textPin(gs),generic_audit:H.textPin(ga),actions:{native:0,host:0,provider_original:0,refs:0,old_census:0,actual_source_mutations:0}};
return{ray_source:rs,ray_audit:ra,ray_metadata:U.json(rm),generic_source:gs,generic_audit:ga,generic_metadata:U.json(gm),provenance:U.json(provenance),report:U.json(report)};

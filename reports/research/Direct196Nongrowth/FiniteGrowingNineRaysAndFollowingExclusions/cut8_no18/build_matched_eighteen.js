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
function ck(name,p){if(!p)throw Error(name);checks.push({name,pass:true});}
for(const[k,d]of Object.entries(D))for(const field of["bytes","sha256","git_blob"])ck(k+" whole source "+field,H.textPin(d.raw)[field]===d.source_pin[field]);
const old=U.signature(D.generic.raw,X.generic_parent_endpoint);
ck("old generic28",old.names.length===28);
const binder=old.binderText+"\n    (hLaterRoom : i+2<N)\n    (hMKLater : nextColumns m N (i+2)=k (i+2)) ";
const ret="("+old.returnType+") ∧ f i≠18";
const decl="\ntheorem "+X.generic_endpoint+binder+":\n    "+ret+" := by\n"+X.fragments.generic_proof+"\n";
const end="end "+X.generic_module+"\n";
const extra=decl+"#print axioms "+X.generic_endpoint+"\n";
const genericSource=U.one(D.generic.raw,end,extra+end,"generic additive endpoint");
ck("whole original generic source inverse",U.one(genericSource,extra+end,end,"inverse generic")===D.generic.raw);
const gn=old.names.concat(["hLaterRoom","hMKLater"]);
const extraAudit="\nexample"+binder+":\n    "+ret+" := by\n  exact "+X.generic_module+"."+X.generic_endpoint+" "+gn.join(" ")+"\n\n#print axioms "+X.generic_module+"."+X.generic_endpoint+"\n";
const genericAudit=D.generic.audit+extraAudit;
ck("whole original generic audit prefix literal",genericAudit.slice(0,D.generic.audit.length)===D.generic.audit);
for(const name of["matched_fourth_following_impossible","matched_fifth_following_tightens_bounds"]){
 ck(name+" complete declaration literal",U.decl(genericSource,name)===U.decl(D.generic.raw,name));
 ck(name+" full type literal",U.signature(genericSource,name).source_type===U.signature(D.generic.raw,name).source_type);
}
const gs=U.signature(genericSource,X.generic_endpoint);
ck("new generic30",gs.names.length===30&&gs.names.join(" ")===gn.join(" "));
ck("whole old28 first result",gs.returnType==="("+old.returnType+") ∧ f i≠18");
const oldGM=JSON.parse(D.generic.metadata);
const genericMetadata={...oldGM,source:H.textPin(genericSource),audit:H.textPin(genericAudit),endpoints:[...oldGM.endpoints,{name:X.generic_endpoint,fully_qualified_name:X.generic_module+"."+X.generic_endpoint,argument_count:30,arguments:gn,complete_type:gs.source_type,expanded_audit_type:gs.source_type}]};
ck("generic metadata inverse",U.json({...genericMetadata,source:oldGM.source,audit:oldGM.audit,endpoints:genericMetadata.endpoints.slice(0,2)})===U.json(oldGM));
const actualParent=U.signature(D.actual.raw,X.actual_parent_endpoint);
ck("same actual24",actualParent.names.length===24);
const additional="(matchedStop=8 → columnSum f U 8=10 →\n      columnSum f U 9≠18 ∧ columnSum f U 9≤17 ∧\n      (columnSum f U 9=6 ∨ columnSum f U 9=7 ∨ columnSum f U 9=8 ∨\n       columnSum f U 9=9 ∨ columnSum f U 9=11 ∨ columnSum f U 9=14 ∨\n       columnSum f U 9=15 ∨ columnSum f U 9=16 ∨ columnSum f U 9=17))";
function appendPal(s){
 const start=s.lastIndexOf("(Palindrome (orbit 196 (t+7)) →");
 if(start<0)throw Error("SAME final palindrome implication");
 let depth=0,end=-1;
 for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0){end=i+1;break;}}
 if(end<0)throw Error("unclosed palindrome span");
 const oldSpan=s.slice(start,end),pos=oldSpan.indexOf("→");
 const next=oldSpan.slice(0,pos+1)+" ("+oldSpan.slice(pos+1,-1)+") ∧\n    "+additional+")";
 return {old:oldSpan,new:next,text:s.slice(0,start)+next+s.slice(end)};
}
const actualType=appendPal(actualParent.returnType);
ck("whole actual parent type inverse",U.one(actualType.text,actualType.new,actualType.old,"actual type inverse")===actualParent.returnType);
let helperText="";
for(const[name,raw]of Object.entries(X.fragments.actual_helpers)){
 ck("literal actual helper "+name,raw===U.decl(D.actual.raw,name));
 helperText+=raw+"\n";
}
const a=D.actual.raw.indexOf("  have hKStep :"),b=D.actual.raw.indexOf("  have h0 := List.cons.inj hPrefixSix",a);
ck("all five actual maps and clocks copied literally",X.fragments.actual_edges===D.actual.raw.slice(a,b));
const opts=D.actual.raw.slice(D.actual.raw.indexOf("set_option"),D.actual.raw.indexOf("\nnamespace "));
const actualSource="import "+X.actual_parent_module+"\nimport "+X.generic_module+
 "\n\n/-!\nSOURCE_ONLY_UNCOMPILED. The complete original24 parent and its SAME witnesses and matchedStop are preserved. Under the existing future-palindrome guard and SAME stop8/F8=10 branch, the SAME next M/K/J/C maps at10/11 exclude F9=18. No new actual premise or tail assignment is introduced; both M8 phases remain in the parent.\n-/\n"+
 opts+"\nnamespace "+X.actual_module+"\n\n"+helperText+
 "\ntheorem "+X.actual_endpoint+actualParent.binderText+":\n    "+actualType.text+" := by\n"+
 X.fragments.actual_open+X.fragments.actual_edges+X.fragments.actual_tail+
 "\n#print axioms "+X.actual_endpoint+"\nend "+X.actual_module+"\n";
const oldAName=X.actual_parent_module+"."+X.actual_parent_endpoint,newAName=X.actual_module+"."+X.actual_endpoint;
const oldAudit=appendPal(D.actual.audit);
let actualAudit=U.one(oldAudit.text,"import "+X.actual_parent_module,"import "+X.actual_module,"actual audit import");
actualAudit=actualAudit.split(oldAName).join(newAName);
let inverse=actualAudit.split(newAName).join(oldAName);
inverse=U.one(inverse,"import "+X.actual_module,"import "+X.actual_parent_module,"audit inverse import");
inverse=U.one(inverse,oldAudit.new,oldAudit.old,"audit inverse addition");
ck("whole actual expanded audit inverse",inverse===D.actual.audit);
const as=U.signature(actualSource,X.actual_endpoint);
ck("all24 caller names and types unchanged",as.binderText===actualParent.binderText&&as.names.length===24);
ck("new actual audit fully applies24",actualAudit.includes("exact "+newAName+" "+as.names.join(" ")));
ck("no new selected or high exit premise",as.binderText===actualParent.binderText);
const actualMetadata={schema:"p196-actual24-no-eighteen-endpoint-v1",status:X.status,module:X.actual_module,source_path:"actual/ActualElevenOlderThirdNoEighteenFollowing.lean.txt",audit_path:"actual/ImportedAudit.lean.txt",imports:[X.actual_parent_module,X.generic_module],source:H.textPin(actualSource),audit:H.textPin(actualAudit),endpoints:[{name:X.actual_endpoint,fully_qualified_name:newAName,argument_count:24,arguments:as.names,complete_type:as.source_type}],parent:{source:D.actual.source_pin,audit:D.actual.audit_pin,packet:D.actual.packet,reproduction:D.actual.reproduction,status:D.actual.status},generic_current:{source:H.textPin(genericSource),audit:H.textPin(genericAudit),old_peer_report:D.generic.peer_report},following_current:{source:D.following_current.source_pin,packet:D.following_current.packet,reproduction:D.following_current.reproduction,qualification:D.following_current.qualification}};
const p=X.fragments.generic_proof;
for(const[name,token]of[
 ["old28 retained first","refine ⟨hOld,?_⟩"],
 ["eighteen only negation introduction","intro hFEighteen"],
 ["first next-index equality","have hSucc : (i+1)+1=i+2"],
 ["second next-index equality","have hSucc2 : (i+2)+1=i+3"],
 ["old matched eighteen projection","hOld.2.2.2.2.2.2.2.2.2.2.1 hFEighteen"],
 ["current B8","have hBEight : b i=8"],
 ["next lowM0","have hMLow1 : carry m (i+1)=0"],
 ["next high-frame J11","have hJEleven : j (i+1)=11"],
 ["following K back1","have hKBack2 : backCarry k (N+1) (i+2)=1"],
 ["following J back1","have hJBack2 : backCarry j (N+1) (i+2)=1"],
 ["first actual M growth step","rw [hMKNext] at gm1"],
 ["second actual M growth step","rw [hMKLater] at gm2"],
 ["first M nine","have hMNine : m (i+1)=9"],
 ["following M back1","have hMBack2 : backCarry m N (i+2)=1"],
 ["second K upper9","have hKUpper2 : k (i+2)≤9"],
 ["second K nine","have hKNine2 : k (i+2)=9"],
 ["second K lower1","have hKLow2 : carry k (i+2)=1"],
 ["following K lower1","have hKLow3 : carry k (i+3)=1"],
 ["second J zero","have hJZero2 : j (i+2)=0"],
 ["final J reflected equation","have jbounds2"],
 ["final J inner bound","have bj3 := back_bit j (N+1) (i+3) hj"]
])ck(name,p.includes(token));
const explicit=["lk1","lj1","lc1","bbounds1","ek1","ej1","ec1","hMColumn1","mbounds1","kbounds2","lk2","ek2","jbounds2"];
for(const name of explicit)ck("typed normalized result "+name,new RegExp("have "+name+"\\s*:[\\s\\S]*?simpa only \\[hSucc2?\\]").test(p));
ck("strong later room explicit",gs.binderText.includes("(hLaterRoom : i+2<N)"));
ck("second later M map explicit",gs.binderText.includes("(hMKLater : nextColumns m N (i+2)=k (i+2))"));
ck("original28 argument prefix unchanged",gs.names.slice(0,28).join(" ")===old.names.join(" "));
ck("same original eight witness return",X.fragments.actual_open.includes("⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ck("same matchedStop return",X.fragments.actual_open.includes("⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ck("internal room16 from midpoint",X.fragments.actual_open.includes("have hN : 16≤N := by omega"));
ck("no new actual time caller",X.fragments.actual_open.includes("numeric196_width_bounds t")&&X.fragments.actual_open.includes("have ht : 8≤t := by omega"));
ck("actual SAME map10",X.fragments.actual_tail.includes("(hMK 10 (by omega))"));
ck("actual SAME map11",X.fragments.actual_tail.includes("(hMK 11 (by omega))"));
ck("current parent exact F10 record used",X.fragments.actual_tail.includes("hExisting.2.2.2.2 hAtEight")&&X.fragments.actual_tail.includes("hEight.2.2.2 hF8Ten"));
ck("actual both M8 phases retained",actualType.text.includes("columnSum m N) 8=0")&&actualType.text.includes("columnSum m N) 8=9"));
ck("new conclusion excludes only eighteen",additional.includes("columnSum f U 9≠18")&&additional.includes("columnSum f U 9≤17"));
for(const[name,raw]of[["generic source",genericSource],["generic audit",genericAudit],["actual source",actualSource],["actual audit",actualAudit]])ck(name+" balanced",U.balanced(raw));
ck("no holes or native tactic",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test((genericSource+actualSource).replace(/\/-![\s\S]*?-\//g,"")));
ck("generic audit applies all30",genericAudit.includes("exact "+X.generic_module+"."+X.generic_endpoint+" "+gn.join(" ")));
const findings=[
 "The full29/28 generic sources, proofs, types and literal audits are unchanged; new full30 retains the entire full28 result.",
 "The only extra generic fields are room through i+2 and the SAME M→K map at i+2; these are derived internally at actual9.",
 "The old full28 F18 consequence supplies M_i5/backM_i0/K_(i+1)15.",
 "Current K/J/C/B balances give the exact following low0100/back1101 frame.",
 "At i+1 the nongrowing balances and B reflected1 force J11,C4,B9 and the next K/J reflected bits1.",
 "The first growing M transition forces coefficient9, lower0 and reflected1; reflection then forces its next reflected bit1.",
 "The second growing M transition forces K_(i+2)≤9; its reflected carry1 forces K9 and inner carry1.",
 "K lower1 at that position makes its nongrowing successor J0, contradicting J reflected1 and the binary inner bound.",
 "Every new i+1/i+2/i+3 helper result is explicitly typed and normalized with proved index equalities.",
 "The original24 public callers, all eight witnesses and SAME matchedStop are preserved by exact type and audit inverses.",
 "All five canonical maps and growth clocks are copied literally from the frozen actual parent, with the same internal time derivation.",
 "The actual stop8 midpoint supplies N≥16 and therefore 11<N without an added caller.",
 "Only the existing Pal/stop8/F8=10 conclusion is strengthened; F9=18 is removed and F9≤17 follows.",
 "The remaining displayed F9 alternatives are6,7,8,9,11,14,15,16,17; neither original M8 phase is deleted.",
 "The following-frame typed9/10 dependency successor is separately bound; historical parent input labels remain untouched.",
 "Current work is source construction and author DATA, not independent or Lean/native acceptance.",
 "No old graph/census/producer/native/host/provider-original/ref action or actual occurrence claim."
];
const provenance={schema:"p196-matched-eighteen-additive-inverses-v1",generic_old_source:D.generic.source_pin,generic_old_audit:D.generic.audit_pin,generic_source:H.textPin(genericSource),generic_audit:H.textPin(genericAudit),generic_addition:extra,generic_audit_addition:extraAudit,actual_old_source:D.actual.source_pin,actual_old_audit:D.actual.audit_pin,actual_source:H.textPin(actualSource),actual_audit:H.textPin(actualAudit),actual_type_delta:{old:actualType.old,new:actualType.new},actual_audit_delta:{old:oldAudit.old,new:oldAudit.new},helper_pins:Object.fromEntries(Object.entries(X.fragments.actual_helpers).map(([k,v])=>[k,H.textPin(v)])),actual_edges_pin:H.textPin(X.fragments.actual_edges),scope:X.scope,math_chain:X.mathematical_chain};
const report={schema:"p196-matched-eighteen-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,generic_source:H.textPin(genericSource),generic_audit:H.textPin(genericAudit),actual_source:H.textPin(actualSource),actual_audit:H.textPin(actualAudit),action_counts:X.action_counts};
return {generic_source:genericSource,generic_audit:genericAudit,generic_metadata:U.json(genericMetadata),actual_source:actualSource,actual_audit:actualAudit,actual_metadata:U.json(actualMetadata),provenance:U.json(provenance),report:U.json(report)};

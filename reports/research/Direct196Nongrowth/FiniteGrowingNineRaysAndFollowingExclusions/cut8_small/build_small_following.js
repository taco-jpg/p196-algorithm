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
const old=U.signature(D.generic.raw,X.generic_parent_endpoint);
const binder=old.binderText+"\n    (hBFNext : nextColumns b (N+1) (i+1)=f (i+1)) ";
const ret="("+old.returnType+") ∧ "+X.fragments.return_new;
const addition="\n/-! Conditional small following boundary on the SAME rows. The next M9/K4 state is explicitly not matched; no renewed matched-phase assumption is made. -/\ntheorem "+X.generic_endpoint+binder+":\n    "+ret+" := by\n"+X.fragments.generic_proof+"\n#print axioms "+X.generic_endpoint+"\n";
const end="end "+X.generic_module+"\n";
const gs=U.one(D.generic.raw,end,addition+end,"add small boundary");
ck("whole previous generic source inverse",U.one(gs,addition+end,end,"generic inverse")===D.generic.raw);
for(const n of["matched_fourth_following_impossible","matched_fifth_following_tightens_bounds","matched_fifth_following_excludes_eighteen"]){
 ck(n+" literal declaration",U.decl(gs,n)===U.decl(D.generic.raw,n));
 ck(n+" literal type",U.signature(gs,n).source_type===U.signature(D.generic.raw,n).source_type);
}
const sig=U.signature(gs,X.generic_endpoint),gn=old.names.concat(["hBFNext"]);
ck("new generic29",sig.names.length===29&&sig.names.join(" ")===gn.join(" "));
ck("original28 caller prefix",sig.names.slice(0,28).join(" ")===old.names.join(" "));
ck("old28 result retained",sig.returnType==="("+old.returnType+") ∧ "+X.fragments.return_new);
const auditAdd="\nexample"+binder+":\n    "+ret+" := by\n  exact "+X.generic_module+"."+X.generic_endpoint+" "+gn.join(" ")+"\n\n#print axioms "+X.generic_module+"."+X.generic_endpoint+"\n";
const ga=D.generic.audit+auditAdd;
ck("all previous generic audits literal",ga.slice(0,D.generic.audit.length)===D.generic.audit);
ck("full29 audit application",ga.includes("exact "+X.generic_module+"."+X.generic_endpoint+" "+gn.join(" ")));
const oldGM=JSON.parse(D.generic.metadata);
const gm={...oldGM,source:H.textPin(gs),audit:H.textPin(ga),endpoints:[...oldGM.endpoints,{name:X.generic_endpoint,fully_qualified_name:X.generic_module+"."+X.generic_endpoint,argument_count:29,arguments:gn,complete_type:sig.source_type,expanded_audit_type:sig.source_type}]};
ck("prior metadata entries unchanged",U.json(gm.endpoints.slice(0,3))===U.json(oldGM.endpoints));
const ap=U.signature(D.actual.raw,X.actual_parent_endpoint);
const vars={m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)",i:"9"};
const actualNew=U.replaceNames(X.fragments.return_new,vars).split("(9+1)").join("10").split("(9+2)").join("11");
const extra="(matchedStop=8 → columnSum f U 8=10 →\n    "+actualNew+")";
function appendPal(s){
 const start=s.lastIndexOf("(Palindrome (orbit 196 (t+7)) →");if(start<0)throw Error("palindrome parent");
 let dep=0,finish=-1;
 for(let i=start;i<s.length;i++){if(s[i]==="(")dep++;if(s[i]===")"&&--dep===0){finish=i+1;break;}}
 if(finish<0)throw Error("palindrome bracket");
 const old=s.slice(start,finish),a=old.indexOf("→"),now=old.slice(0,a+1)+" ("+old.slice(a+1,-1)+") ∧\n    "+extra+")";
 return{old,new:now,text:s.slice(0,start)+now+s.slice(finish)};
}
const at=appendPal(ap.returnType);
ck("whole c875 result inverse",U.one(at.text,at.new,at.old,"actual inverse")===ap.returnType);
let helpers="";
for(const[n,raw]of Object.entries(X.fragments.actual_helpers)){ck("same actual helper "+n,raw===U.decl(D.actual.raw,n));helpers+=raw+"\n";}
const start=D.actual.raw.indexOf("  have hKStep :"),stop=D.actual.raw.indexOf("  have hEight :=",start);
ck("same canonical five-edge block",X.fragments.actual_edges===D.actual.raw.slice(start,stop));
const opts=D.actual.raw.slice(D.actual.raw.indexOf("set_option"),D.actual.raw.indexOf("\nnamespace "));
const as="import "+X.actual_parent_module+"\nimport "+X.generic_module+"\n\n/-!\nSOURCE_ONLY_UNCOMPILED. One additive original24 successor of c875, preserving all prior results and SAME witnesses. Existing Pal/stop8/F8=10 gives a conditional small F9 boundary; F9=6 also fixes the full next J/C/B/F correlation. Neither M8 phase is globally removed.\n-/\n"+opts+"\nnamespace "+X.actual_module+"\n\n"+helpers+"\ntheorem "+X.actual_endpoint+ap.binderText+":\n    "+at.text+" := by\n"+X.fragments.actual_open+X.fragments.actual_edges+X.fragments.actual_tail+"\n#print axioms "+X.actual_endpoint+"\nend "+X.actual_module+"\n";
const oldName=X.actual_parent_module+"."+X.actual_parent_endpoint,newName=X.actual_module+"."+X.actual_endpoint;
const atAudit=appendPal(D.actual.audit);
let aa=U.one(atAudit.text,"import "+X.actual_parent_module,"import "+X.actual_module,"audit import").split(oldName).join(newName);
let ainv=aa.split(newName).join(oldName);
ainv=U.one(ainv,"import "+X.actual_module,"import "+X.actual_parent_module,"audit inverse import");
ainv=U.one(ainv,atAudit.new,atAudit.old,"audit parent inverse");
ck("whole c875 expanded audit inverse",ainv===D.actual.audit);
const asi=U.signature(as,X.actual_endpoint);
ck("full24 unchanged callers",asi.binderText===ap.binderText&&asi.names.length===24);
ck("literal full24 application",aa.includes("exact "+newName+" "+asi.names.join(" ")));
ck("only one actual successor parent",as.includes("ActualElevenOlderThirdNoEighteenFollowing.actual196_older_third_palindrome_following_not_eighteen"));
const am={schema:"p196-actual24-small-following-v1",status:X.status,module:X.actual_module,source_path:"actual/ActualElevenOlderThirdSmallFollowing.lean.txt",audit_path:"actual/ImportedAudit.lean.txt",source:H.textPin(as),audit:H.textPin(aa),endpoints:[{name:X.actual_endpoint,fully_qualified_name:newName,argument_count:24,arguments:asi.names,complete_type:asi.source_type}],imports:[X.actual_parent_module,X.generic_module],parent:{source:D.actual.source_pin,packet:D.actual.packet,reproduction:D.actual.reproduction,status:D.actual.status},generic_current:{source:H.textPin(gs),audit:H.textPin(ga)},qualification:X.qualification};
const p=X.fragments.generic_proof;
for(const[n,t]of[
 ["retain complete28 first","refine ⟨hOld,hSmall,?_⟩"],
 ["small guard conclusion-side","intro hFSmall"],
 ["internal B≤3","have hBSmall : b i≤3"],
 ["next K4","have hKFour : k (i+1)=4"],
 ["actual M14","have hMFourteen : m i=14"],
 ["actual M next9","have hMNine : m (i+1)=9"],
 ["next M low1","have hMLow1 : carry m (i+1)=1"],
 ["next M back0","have hMBack1 : backCarry m N (i+1)=0"],
 ["later M back0","have hMBack2 : backCarry m N (i+2)=0"],
 ["six guard conclusion-side","intro hFSix"],
 ["six J next9","have hJNine : j (i+1)=9"],
 ["six C next9","have hCNine : c (i+1)=9"],
 ["six B next18","have hBEighteen : b (i+1)=18"],
 ["six next F equation","have hFNext : f (i+1)=16+backCarry b (N+1) (i+2)"],
 ["new actual B-to-F map","rw [hBFNext] at he"],
 ["explicit unmatched conclusion","m (i+1)≠k (i+1)+9*backCarry m N (i+1)"]
])ck(n,p.includes(t));
for(const n of["lk1","lj1","kbounds1","jbounds1","ek1","ej1","em1","mbounds1","cbounds1","lc1","ec1","lb1","eb1"])
 ck("typed successor result "+n,new RegExp("have "+n+"\\s*:[\\s\\S]*?simpa only \\[hSucc\\]").test(p));
ck("actual same stop8 inherited frame",X.fragments.actual_tail.includes("hExisting.1.2.2.2.2 hAtEight"));
ck("actual same F8=10 inherited frame",X.fragments.actual_tail.includes("hEight.2.2.2 hF8Ten"));
ck("actual next B map10",X.fragments.actual_tail.includes("(hBF 10 (by omega))"));
ck("conditional current F9≤8",actualNew.includes("(columnSum f U) 9≤8"));
ck("conditional current F9=6",actualNew.includes("(columnSum f U) 9=6"));
ck("same actual M10 nine lower1",actualNew.includes("(columnSum m N) 10=9")&&actualNew.includes("carry (columnSum m N) 10=1"));
ck("same actual M10 reflected0",actualNew.includes("backCarry (columnSum m N) N 10=0"));
ck("actual F10 remains two-valued",actualNew.includes("(columnSum f U) 10=16 ∨ (columnSum f U) 10=17"));
ck("unmatched M10/K10 explicit",actualNew.includes("(columnSum m N) 10≠(columnSum k K) 10+9*backCarry (columnSum m N) N 10"));
for(const[n,raw]of[["generic source",gs],["generic audit",ga],["actual source",as],["actual audit",aa]])ck(n+" balanced",U.balanced(raw));
ck("no proof holes",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test((gs+as).replace(/\/-![\s\S]*?-\//g,"")));
const findings=["Original29/28/30 declarations and audits remain literal; new29 retains whole28 with one SAME next B→F map.","F_i≤8 forces B_i≤3 and the next K/J reflected bits0.","Those reflected bounds and the old K lower4 force K_(i+1)=4.","The growing M equation then forces M_i14 and next M9 with lower1/reflected0, with its following reflected bit0.","The next M9/K4 state is explicitly not matched; the old matched K4 contradiction is not reapplied.","Under F_i6, current B_i2 fixes the next C reflected0 and B reflected1.","The next C reflected bound forces J9/C9, then B18 and exact F_next=16+backB_inner.","The complete next low0101 and reflected100/free frame is retained; F_next=16 or17 remains two-valued.","Every new successor-index result has an explicit normalized type.","The sole actual24 successor follows c875, preserving its F18 exclusion and all older results.","Original24 callers, eight canonical witnesses and SAME matchedStop are unchanged.","All actual map/clock/time derivations are literal copies; the added B→F at10 is the same retained canonical edge.","The new actual guards occur only in the conclusion under existing Pal/stop8/F8=10; no caller is strengthened.","Both original M8 phases remain; no whole remaining-branch exclusion or complete realization is claimed.","Author construction/source DATA only, independently unreviewed and uncompiled; no graph/census/native/host/provider/ref."];
const provenance={schema:"p196-matched-small-additive-inverses-v1",generic_old:D.generic.source_pin,generic_source:H.textPin(gs),generic_audit:H.textPin(ga),generic_addition:addition,generic_audit_addition:auditAdd,actual_old:D.actual.source_pin,actual_source:H.textPin(as),actual_audit:H.textPin(aa),actual_type_delta:{old:at.old,new:at.new},actual_audit_delta:{old:atAudit.old,new:atAudit.new},helper_pins:Object.fromEntries(Object.entries(X.fragments.actual_helpers).map(([k,v])=>[k,H.textPin(v)])),actual_edges_pin:H.textPin(X.fragments.actual_edges),scope:X.scope,qualification:X.qualification};
const report={schema:"p196-matched-small-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,generic_source:H.textPin(gs),generic_audit:H.textPin(ga),actual_source:H.textPin(as),actual_audit:H.textPin(aa),actions:{native:0,host:0,provider_original:0,refs:0,census:0}};
return{generic_source:gs,generic_audit:ga,generic_metadata:U.json(gm),actual_source:as,actual_audit:aa,actual_metadata:U.json(am),provenance:U.json(provenance),report:U.json(report)};

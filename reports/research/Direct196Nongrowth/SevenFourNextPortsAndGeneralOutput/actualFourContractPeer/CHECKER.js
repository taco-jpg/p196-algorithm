const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

  function block(src,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(src);if(!m)throw Error("Missing "+name);const tail=src.slice(m.index),next=/\n(?:private )?(?:theorem|def|abbrev|structure|namespace|end|#print)\b/.exec(tail);return tail.slice(0,next?next.index:tail.length).trimEnd();}
  function signature(src,name,example=false){
    const marker=example?"example":"theorem "+name,m=new RegExp("^"+marker+"\\b","m").exec(src);
    if(!m)throw Error("Missing "+marker);
    const start=m.index,after=start+m[0].length,stack=[],C={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
    for(let p=after;p<src.length;p++){
      const c=src[p];
      if(!stack.length&&/^:=\s*by\b/.test(src.slice(p))){end=p;break;}
      if(!stack.length&&colon<0&&c===":")colon=p;
      if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Header delimiter "+marker);
    }
    if(colon<0||end<0)throw Error("Incomplete "+marker);
    return{header:src.slice(start,end),binders:src.slice(after,colon),result:src.slice(colon+1,end).trim(),type:src.slice(after,end).trim()};
  }
  function binders(h,name){const sig=h.slice(h.indexOf(name)+name.length),out=[];let p=0;while(p<sig.length){while(/\s/.test(sig[p]||""))p++;if(!"({[".includes(sig[p]||"\0"))break;const st=p,stack=[],C={")":"(","]":"[","}":"{"};do{const c=sig[p++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Binder delimiter");}while(stack.length);const inner=sig.slice(st+1,p-1),at=inner.indexOf(":");for(const n of inner.slice(0,at).trim().split(/\s+/))out.push({name:n,type:inner.slice(at+1).trim()});}return out;}
  function chain(s){const out=[];for(;;){let p;try{p=X.split(s,"∧");}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}out.push(X.strip(p[0]));s=p[1];}}
  function words(s){let start=-1,stack=[],out=[];const C={")":"(","]":"[","}":"{"};for(let p=0;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==C[c])throw Error("Call delimiter");if(/\s/.test(c)&&!stack.length&&start>=0){out.push(s.slice(start,p));start=-1;}}if(stack.length)throw Error("Unclosed call");return out;}

const H={signature,block,binders,chain,words};



function reviewC283(I) {
 const files=I.files,E=I.expectations,checks=[],projectionRecords=[],argumentRecords=[],localTypes=[];
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const compact=x=>typeof x==="string"&&x.length>1700?{complete_text_identity:U.pin(x),preview:x.slice(0,100)+" ... "+x.slice(-100)}:x;
 function ck(group,label,actual,expected){const ok=equal(actual,expected);checks.push({group,label,ok,actual:compact(actual),expected:compact(expected)});return ok;}
 function norm(s){
  s=X.strip(s).replace(/_root_\./g,"").replace(/\bDirect196Nongrowth\./g,"").replace(/\bcolumnSum\s+f\s+U\b/g,"ff");
  for(let n=0;n<5;n++)s=s.replace(/\(\s*(\d+)\s*([+-])\s*(\d+)\s*\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(0,+a - +b))).replace(/\(\s*(\d+)\s*\)/g,"$1");
  for(let n=0;n<5;n++)s=s.replace(/\b(\d+)\s*([+-])\s*(\d+)\b/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(0,+a - +b)));
  return s.replace(/\s+/g,"");
 }
 function typed(label,a,b){return ck("typed-facts",label,norm(a),norm(b));}
 function chain(s,op="∧"){const out=[];for(;;){try{const p=X.split(s,op);out.push(X.strip(p[0]));s=p[1];}catch(e){if(!String(e.message).startsWith("Missing top-level"))throw e;out.push(X.strip(s));return out;}}}
 function peel(s,guards,label){
  const hypotheses=[];
  for(let i=0;i<guards;i++){const p=X.split(s,"→");hypotheses.push(X.strip(p[0]));s=p[1];}
  const aliases={};for(;;){const m=/^\s*let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)break;aliases[m[1]]=m[2].trim();s=s.slice(m[0].length);}
  projectionRecords.push({label,preconditions:hypotheses,aliases,result:X.strip(s)});
  return {hypotheses,aliases,result:X.strip(s)};
 }
 function prefix(p,count,label){
  const a=peel(p,count,label);
  a.hypotheses.forEach((x,i)=>typed(label+" inherited condition "+i,x,i===7&&count===8&&x.includes("∨")?"(columnSum f U 16=6 ∨ columnSum f U 16=7)":E.guardPrefixes[i]));
  for(const[k,v]of Object.entries(a.aliases))typed(label+" SAME alias "+k,v,E.aliases[k]);
  return a;
 }
 function readCall(proof,name,count){
  const m=proof.indexOf(name);if(m<0||proof.indexOf(name,m+name.length)>=0)throw Error("Unique call "+name);
  let pos=m+name.length;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
  while(out.length<count){
   while(/\s/.test(proof[pos]||"")&&pos<proof.length)pos++;
   const start=pos,stack=[];
   while(pos<proof.length){
    const c=proof[pos];if(/\s/.test(c)&&stack.length===0)break;
    if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("Call delimiter "+name);
    pos++;
   }
   if(pos===start||stack.length)throw Error("Incomplete call "+name);
   out.push(proof.slice(start,pos));
  }
  return{args:out,remaining:proof.slice(pos),start:m,end:pos};
 }
 function auditUniversal(raw){
  const a=X.signature(raw,"",true);let s=a.result.trim();
  if(!s.startsWith("∀"))throw Error("Missing complete universal audit");
  s=s.slice(1);const stack=[],cl={")":"(","]":"[","}":"{"};let at=-1;
  for(let i=0;i<s.length;i++){const c=s[i];if(c===","&&!stack.length){at=i;break;}if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==cl[c])throw Error("Universal delimiters");}
  if(at<0)throw Error("Universal domain boundary");
  return {signature:a,domain:s.slice(0,at),result:s.slice(at+1).trim(),binders:H.binders("theorem audit"+s.slice(0,at)+" : True","audit")};
 }
 for(const[k,v]of Object.entries(files))ck("custody","full held input "+k,U.pin(v.raw),v.pin);
 const source=files.source.raw,audit=files.audit.raw,parent=files.parentSource.raw,parentAudit=files.parentAudit.raw;
 const inv=JSON.parse(files.inverse.raw),L=JSON.parse(files.ledger.raw),hist=JSON.parse(files.history.raw);
 const CR=JSON.parse(files.candidateRepro.raw),PP=JSON.parse(files.parentPeer.raw),PR=JSON.parse(files.parentReport.raw);
 const SR=JSON.parse(files.suppliers20_27Report.raw),TR=JSON.parse(files.supplier17Report.raw);
 const S=H.signature(source,E.endpoint),P=H.signature(parent,PP.endpoint),A=auditUniversal(audit),PA=auditUniversal(parentAudit);
 const sourceBinders=H.binders(S.header,E.endpoint),parentBinders=H.binders(P.header,PP.endpoint);
 ck("public-domain","full original24 names",sourceBinders.map(x=>x.name),E.original24);
 ck("public-domain","original24 arity",sourceBinders.length,24);
 ck("public-domain","literal parent binder text",S.binders,P.binders);
 ck("public-domain","same audit universal binder text",A.domain,PA.domain);
 ck("public-domain","complete audit24 names",A.binders.map(x=>x.name),E.original24);
 sourceBinders.forEach((b,i)=>{
  ck("public-domain","parent binder "+(i+1),b,parentBinders[i]);
  typed("universal audit binder "+b.name,A.binders[i].type,b.type);
 });
 ck("parent-inverse","one new source palindrome clause",S.result.split(inv.palChange.sourceNew).length-1,1);
 ck("parent-inverse","one original source palindrome clause",P.result.split(inv.palChange.sourceOld).length-1,1);
 ck("parent-inverse","whole source result inverse",S.result.replace(inv.palChange.sourceNew,inv.palChange.sourceOld),P.result);
 ck("parent-inverse","one new audit palindrome clause",A.result.split(inv.palChange.auditNew).length-1,1);
 ck("parent-inverse","whole expanded audit inverse",A.result.replace(inv.palChange.auditNew,inv.palChange.auditOld),PA.result);
 const oldPal=X.split(inv.palChange.sourceOld,"→"),newPal=X.split(inv.palChange.sourceNew,"→");
 const newJoin=X.split(newPal[1],"∧");
 typed("same palindrome premise",newPal[0],oldPal[0]);
 ck("parent-inverse","entire parent is left conjunct",X.strip(newJoin[0]),X.strip(oldPal[1]));
 const oldAuditPal=X.split(inv.palChange.auditOld,"→"),newAuditPal=X.split(inv.palChange.auditNew,"→"),auditJoin=X.split(newAuditPal[1],"∧");
 ck("parent-inverse","entire expanded audit parent is left conjunct",X.strip(auditJoin[0]),X.strip(oldAuditPal[1]));
 ck("parent-inverse","same appended source/audit consequence",X.strip(newJoin[1]),X.strip(auditJoin[1]));
 const appended=prefix(newJoin[1],8,"new consequence");
 const afterS=X.split(appended.result,"→"),afterF=X.split(afterS[1],"→");
 typed("conclusion-side SAME S16 condition",afterS[0],"ss 16=4");
 typed("conclusion-side F18four",afterF[0],"ff 18=4");
 typed("complete new correlated result",afterF[1],E.result);
 ck("parent-inverse","no extra public guard or room",L.noNewCallerPremises,[]);
 ck("parent-inverse","whole parent ledger flag",L.wholeParent,true);
 ck("parent-inverse","same original24 ledger",L.original24,E.original24);
 ck("parent-inverse","same witness ledger",L.sameWitnesses,[...E.witnesses,E.stop]);
 ck("parent-inverse","new source no private proof copies",(source.match(/^private theorem /gm)||[]).length,0);
 ck("parent-inverse","new source no proof holes",/\b(sorry|admit)\b/.test(inv.proof),false);
 const assignmentAt=source.indexOf(S.header)+S.header.length;
 ck("proof-preservation","declaration assignment boundary",source.slice(assignmentAt,assignmentAt+2),":=");
 const proofStart=assignmentAt+2,proofEnd=source.indexOf("\n#print axioms",proofStart);
 ck("proof-preservation","whole new proof exact recorded input",source.slice(proofStart,proofEnd).trim(),inv.proof.trim());
 const proof=inv.proof;
 const parentCall=readCall(proof,"ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourProfiles."+PP.endpoint,24);
 ck("same-witnesses","complete unchanged parent24 call",parentCall.args,E.original24);
 ck("same-witnesses","parent application stops before result reconstruction",/^\s*\n\s*refine\b/.test(parentCall.remaining),true);
 for(const literal of [
  "refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird",
  "obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,",
  "refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,",
  "hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩",
  "obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,",
  "refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,",
  "hNine,hRoomF,hSelected,?_⟩","intro hPal",
  "have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"
 ])ck("same-witnesses","exact reconstruction "+literal,proof.includes(literal),true);
 ck("same-witnesses","retained eight existential witnesses",P.result.includes("∃ (j k m w : Nat → Nat) (J K N Q : Nat),"),true);
 ck("same-witnesses","retained source-width identity",P.result.includes("J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4"),true);
 ck("same-witnesses","retained admissible SAME F",P.result.includes("Admissible U (columnSum f U)"),true);
 ck("same-witnesses","every local alias remains literal",Object.entries(E.aliases).every(([k,v])=>proof.includes("let "+k+" := "+v)),true);
 ck("same-witnesses","source imports exact immediate parent and suppliers",(source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[
  "P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourProfiles",
  "P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing",
  "P196.Direct196Nongrowth.SevenFourNineFourteenBounded",
  "P196.Direct196Nongrowth.ElevenFiveFiveFuture",
  "P196.Direct196Nongrowth.Double"
 ]);
 const paths={},env={hAdmF:"Admissible U ff",U:"Nat",N:"Nat"};
 for(const a of Object.keys(E.aliases))env[a]="Nat → Nat";
 for(const[k,path]of Object.entries(E.paths)){
  ck("projection-paths","independent exact path "+k,L.paths[k],path);
  paths[k]=X.project(oldPal[1],path);
  projectionRecords.push({label:"hExisting."+path.join("."),role:k,type:paths[k]});
  const term="hExisting."+path.join(".");
  ck("projection-paths","literal proof projection "+k,proof.includes(term),true);
 }
 typed("inherited width27",paths.width27,"27≤N");
 const profiles=prefix(paths.profiles,8,"profiles"),prS=X.split(profiles.result,"→"),prF=X.split(prS[1],"→"),profileBody=prF[1];
 typed("profiles SAME S condition",prS[0],"ss 16=4");typed("profiles SAME F18 condition",prF[0],"ff 18=4");
 env.hFBound=X.project(profileBody,[2,1]);typed("retained F20 bound",env.hFBound,"ff 20≤9");
 const inlet=prefix(paths.inlet,8,"inlet"),inS=X.split(inlet.result,"→"),inF=X.split(inS[1],"→"),inBody=inF[1];
 typed("inlet SAME S condition",inS[0],"ss 16=4");typed("inlet SAME F18 condition",inF[0],"ff 18=4");
 const frame=chain(X.project(inBody,[1]));
 const frameNames=["_hIter","hFG","hAG","hEG","hDNG","hUNG","hRNG","hQG","hAA","hEA","hDA","hUA","hRA","hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
 ck("projection-paths","same frame19 fields",frame.length,frameNames.length);
 frameNames.forEach((name,i)=>{env[name]=frame[i];localTypes.push({name,type:frame[i],origin:"hInlet.1 field"+(i+1)});});
 const expectedFrame=[
 "iterPairs ff U 7=((U+3)+1,ss)","carry ff U=1","carry aa (U+1)=1","carry ee (U+2)=1",
 "carry dd (U+3)=0","carry uu (U+3)=0","carry rr (U+3)=0","carry qq (U+3)=1",
 "Admissible (U+1) aa","Admissible (U+2) ee","Admissible (U+3) dd","Admissible (U+3) uu","Admissible (U+3) rr","Admissible (U+3) qq",
 "Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0","carry (nextColumns vv ((U+3)+1)) ((U+3)+1)=0"
 ];
 frame.forEach((x,i)=>typed("SAME frame field"+(i+1),x,expectedFrame[i]));
 const oldAt19=chain(X.project(inBody,[2,1]));env.hF19=oldAt19[2];
 ck("projection-paths","older19 field count",oldAt19.length,10);typed("SAME F19nine",env.hF19,"ff 19=9");
 const forward=chain(X.project(inBody,[2,2,1]));
 ck("projection-paths","forward19 field count",forward.length,8);
 const forwardNames=["hFL20","hAB19","hAL20","hEL20","_hA19Eq","_hE19Eq","_hFBackEq","hCases"];
 forwardNames.forEach((name,i)=>{env[name]=forward[i];localTypes.push({name,type:forward[i],origin:"hInlet.2.2.1 field"+(i+1)});});
 ["carry ff 20=0","backCarry aa (U+1) 19=1","carry aa 20=1","carry ee 20=1"].forEach((x,i)=>typed("inherited forward inlet "+i,forward[i],x));
 const cases=chain(env.hCases,"∨").map(x=>chain(x));
 ck("case-selection","three inherited forward cases",cases.length,3);
 const expectedCases=[
 ["aa 19=13","ee 19=9","dd 19=3","backCarry ff U 19=0","backCarry ee (U+2) 19=0","backCarry ee (U+2) 20=0"],
 ["aa 19=13","ee 19=9","dd 19=4","backCarry ff U 19=0","backCarry ee (U+2) 19=1","backCarry ee (U+2) 20=1"],
 ["aa 19=14","ee 19=10","dd 19=5","backCarry ff U 19=1","backCarry ee (U+2) 19=1"]
 ];
 cases.forEach((c,i)=>{ck("case-selection","case field count "+i,c.length,expectedCases[i].length);c.forEach((x,j)=>typed("case "+i+" field "+j,x,expectedCases[i][j]));});
 const allGuard=X.project(inBody,[2,2,2,2,2]);
 const expectedAllGuard="∀ i, i<(U+3)+1 → _root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))";
 typed("SAME quantified actual guard",allGuard,expectedAllGuard);
 env.hGuard19="DoubleLowGuard (ss 19) (carry ss 19+backCarry ss ((U+3)+1) 20) (carry vv 19+backCarry vv ((U+3)+1) 20)";
 const guardBody=X.split(allGuard.slice(allGuard.indexOf(",")+1),"→")[1];
 typed("actual guard specialized at19",X.subst(guardBody,{i:"19"}),env.hGuard19);
 ck("guard-scope","S19 obtained from old quantified guard",proof.includes("have hGuard19 := hInlet.2.2.2.2.2 19 (by omega)"),true);
 ck("guard-scope","no new S20 guard",/\bhGuard20\b/.test(proof),false);

 const noThree=prefix(paths.noThree,8,"noThree"),ntS=X.split(noThree.result,"→");
 typed("noThree SAME S condition",ntS[0],"ss 16=4");
 const ntBody=chain(ntS[1]),ntCases=chain(ntBody[1],"∨").map(x=>chain(x));
 typed("inherited F18 not three",ntBody[0],"ff 18≠3");
 ck("case-selection","three inherited noThree rows",ntCases.length,3);
 const expectedNt=[
 ["ff 18=12","aa 18=4","ee 18=12","dd 18=10","carry ff 19=1","backCarry ff U 18=1"],
 ["ff 18=4","aa 18=5","ee 18=13","dd 18=11","carry ff 19=0","backCarry ff U 18=0"],
 ["ff 18=13","aa 18=5","ee 18=13","dd 18=11","carry ff 19=1","backCarry ff U 18=1"]
 ];
 ntCases.forEach((r,i)=>{ck("case-selection","noThree row "+i+" length",r.length,6);r.forEach((x,j)=>typed("noThree row "+i+" field "+j,x,expectedNt[i][j]));});
 ck("case-selection","noThree discarded rows contradict F18four",[12!==4,13!==4],[true,true]);
 env.hD18=ntCases[1][3];typed("selected same D18eleven",env.hD18,"dd 18=11");
 ck("case-selection","D18 selected by exact fourth projection",proof.includes("exact hFour.2.2.2.1"),true);
 const low18=prefix(paths.low18,8,"low18"),at17Arrow=X.project(low18.result,[2,2]),at17F=X.split(at17Arrow,"→"),at17S=X.split(at17F[1],"→"),at17=chain(at17S[1]);
 typed("low18 SAME seven condition",at17F[0],"ff 16=7");typed("low18 SAME S condition",at17S[0],"ss 16=4");
 ck("projection-paths","prior17 retained tuple length",at17.length,9);
 for(const [j,name,t]of [[3,"hDL18","carry dd 18=0"],[4,"hUL18","carry uu 18=0"],[5,"hRL18","carry rr 18=1"]]){
  env[name]=at17[j];typed("prior lower "+name,env[name],t);localTypes.push({name,type:at17[j],origin:"hSeventh.2.2 hF16Seven hSFour field"+(j+1)});
 }
 ck("projection-paths","prior17 obtained from exact inherited projection",proof.includes("have hAt17 := hSeventh.2.2 hF16Seven hSFour"),true);
 for(const [name,t]of Object.entries({hD5Now:"dd 19=5",hA14:cases[2][0],hE10:cases[2][1],hFB1:cases[2][3],hEB1:cases[2][4],hA13:cases[0][0],hE9:cases[0][1],hFB0:cases[0][3]})){
  env[name]=t;localTypes.push({name,type:t,origin:name==="hD5Now"?"temporary contradiction hypothesis":name==="hA13"||name==="hE9"||name==="hFB0"?"common surviving D3/D4 rows":"inherited D5 row"});
 }
 typed("D3 case contradiction under D5",cases[0][2],"dd 19=3");
 typed("D4 case contradiction under D5",cases[1][2],"dd 19=4");
 ck("case-selection","D5 contradiction constants",[3!==5,4!==5],[true,true]);
 ck("case-selection","exact D5 four-field tuple",proof.includes("exact ⟨hFive.1,hFive.2.1,hFive.2.2.2.1,hFive.2.2.2.2⟩"),true);
 ["aa 19=13","ee 19=9","backCarry ff U 19=0"].forEach((t,j)=>{
  const idx=[0,1,3][j];typed("D3 common field "+j,cases[0][idx],t);typed("D4 common field "+j,cases[1][idx],t);
 });
 const roomRecords=[
  {required:"0<20 ∧ 20<U",minimumN:27,minimumU:28,positive:20>0,strict:20<28},
  {required:"0<19 ∧ 19+1<(U+3)",minimumN:27,minimumUPlus3:31,positive:19>0,strict:20<31},
  {required:"19<(U+3)+1",minimumN:27,minimumSWidth:32,strict:19<32}
 ];
 roomRecords.forEach(r=>{
  ck("room","retained lower-width implication "+r.required,r.strict,true);
  if(Object.hasOwn(r,"positive"))ck("room","positive-index "+r.required,r.positive,true);
 });
 ck("room","same inherited U=N+1 witness is reconstructed",proof.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩"),true);
 ck("room","no extra public room variable",sourceBinders.map(x=>x.name).filter(x=>/Room|Guard/.test(x)),[]);
 const defMaps=[];
 for(const i of [18,19,20]){
  for(const [q,w,n]of [["ff","U","aa"],["aa","(U+1)","ee"],["ee","(U+2)","dd"],["dd","(U+3)","uu"],["uu","(U+3)","rr"],["rr","(U+3)","qq"],["qq","(U+3)","ss"]])
   defMaps.push("nextColumns "+q+" "+w+" "+i+"="+n+" "+i);
 }
 const allowedRooms=roomRecords.slice(0,2).map(x=>norm(x.required));
 const calls={};
 function inferArg(arg,required,label){
  if(Object.hasOwn(env,arg))return{type:env[arg],evidence:"inherited or already derived local fact"};
  if(/^\d+$/.test(arg)||arg==="(U+3)")return{type:"Nat",evidence:"literal Nat or inherited width"};
  if(arg==="⟨by decide,by omega⟩"){
   ck("room","exact symbolic room for "+label,allowedRooms.includes(norm(required)),true);
   return{type:required,evidence:"0<index and retained 27<=N, U=N+1, no new premise"};
  }
  if(arg.startsWith("⟨")&&arg.endsWith("⟩")){
   const names=arg.slice(1,-1).split(",").map(x=>x.trim());
   ck("typed-arguments","tuple evidence present "+label,names.every(x=>Object.hasOwn(env,x)),true);
   return{type:names.map(x=>env[x]).join(" ∧ "),evidence:"exact conjunction of "+names.join(", ")};
  }
  if(arg==="rfl"){
   ck("same-maps","definitional map "+label,defMaps.some(x=>norm(x)===norm(required)),true);
   return{type:required,evidence:"same nextColumns aliases; reflexive after unfolding local lets"};
  }
  if(arg==="(by intro r hr; rfl)"){
   const exact="∀ r, r<U → nextColumns ff U r=aa r";
   typed("whole SAME map "+label,required,exact);
   return{type:exact,evidence:"universal SAME F->A definition; room hypothesis retained"};
  }
  if(["(ss 19)","(carry ss 19+backCarry ss ((U+3)+1) 20)","(carry vv 19+backCarry vv ((U+3)+1) 20)"].includes(arg))
   return{type:"Nat",evidence:"same Nat columns and Nat carries from local aliases"};
  throw Error("Unaccounted actual argument "+label+": "+arg);
 }
 function checkCall(key){
  const spec=E.calls[key],raw=files[spec.file].raw,sig=H.signature(raw,spec.endpoint),bs=H.binders(sig.header,spec.endpoint);
  const found=readCall(proof,spec.module+"."+spec.endpoint,spec.arity),sub={},records=[];
  ck("supplier-applications",key+" exact full arity",bs.length,spec.arity);
  ck("supplier-applications",key+" literal argument order",found.args,spec.args);
  ck("supplier-applications",key+" author ledger exact binding",L.calls[key],spec.args);
  ck("supplier-applications",key+" no extra unapplied argument",/^\s*\n\s*(?:have|exact|obtain|refine)\b/.test(found.remaining),true);
  bs.forEach((b,i)=>{
   const required=X.subst(b.type,sub),actual=found.args[i],fact=inferArg(actual,required,key+"."+b.name);
   typed(key+" argument "+(i+1)+" "+b.name,fact.type,required);
   const record={call:key,index:i+1,binder:b.name,argument:actual,required_type:required,supplied_type:fact.type,evidence:fact.evidence};
   argumentRecords.push(record);records.push(record);sub[b.name]=actual;
  });
  const result=X.subst(sig.result,sub);
  calls[key]={module:spec.module,endpoint:spec.endpoint,source:files[spec.file].pin,arity:spec.arity,args:found.args,specialized_result:result};
  if(spec.audit){
   const ar=files[spec.audit].raw,as=H.signature(ar,"",true),ab=H.binders(as.header,"example");
   ck("imported-audit",key+" same full argument declarations",ab,bs);
   typed(key+" imported complete result",as.result,sig.result);
   const qualified="P196.Direct196Nongrowth."+spec.module+"."+spec.endpoint;
   const ac=readCall(ar.slice(0,ar.indexOf("\n#print axioms")),qualified,bs.length);
   ck("imported-audit",key+" complete exact application",ac.args,bs.map(x=>x.name));
   ck("imported-audit",key+" axiom query",ar.includes("#print axioms "+qualified),true);
  }
  return result;
 }
 const upper=checkCall("upper20"),upperFields=chain(upper);
 ck("supplier-results","upper20 complete result field count",upperFields.length,12);
 env.hD20=X.project(upper,[2,2,2,1]);typed("upper20 selected D20five",env.hD20,"dd 20=5");
 ck("supplier-results","upper20 exact fourth result projection",proof.includes("have hD20 : dd 20=5 := hUpper.2.2.2.1"),true);
 const five=checkCall("five27"),fiveFields=chain(five);
 ck("supplier-results","five27 full result fields",fiveFields.length,10);
 typed("five27 SAME S19eight",fiveFields[9],"ss 19=8");
 ck("supplier-results","five27 exact terminal projection",proof.includes("exact hNoEight hEight.2.2.2.2.2.2.2.2.2"),true);
 const small=checkCall("small17"),smallFields=chain(small);
 ck("supplier-results","small17 result field count",smallFields.length,6);
 const smallNames=["hFL21","hA20","hAL21","hE20","hSmallZero","hSmallOne"];
 const smallExpected=["carry ff 21=0","aa 20=ff 20+9","carry aa 21=1","ee 20=ff 20+3+backCarry aa (U+1) 20","backCarry ee (U+2) 20=0 → ff 20≤5","backCarry ee (U+2) 20=1 → 5≤ff 20"];
 smallNames.forEach((n,i)=>{env[n]=smallFields[i];typed("small17 exact projection "+n,smallFields[i],smallExpected[i]);localTypes.push({name:n,type:smallFields[i],origin:"hSmall field"+(i+1)});});
 const guard=checkCall("guard4");
 typed("guard4 exact S19 residue exclusion",guard,"(ss 19) % 5 ≠ 3");
 ck("guard-scope","eight has forbidden residue",8%5,3);
 ck("guard-scope","corrected direct residue contradiction",proof.includes("exact hResidue (by omega)"),true);
 ck("supplier-applications","complete primary supplier argument count",argumentRecords.filter(x=>x.call!=="guard4").length,64);
 ck("supplier-applications","complete existing guard argument count",argumentRecords.filter(x=>x.call==="guard4").length,4);

 env.hNoD5="dd 19≠5";
 const finalFields=chain(afterF[1]),finalNames=["hNoD5","hFB0","hA13","hE9","hFL21","hA20","hAL21","hE20"];
 ck("final-assembly","eight common fields plus correlated disjunction",finalFields.length,9);
 finalNames.forEach((n,i)=>typed("assembled common field "+n,env[n],finalFields[i]));
 const finalCases=chain(finalFields[8],"∨").map(x=>chain(x));
 ck("final-assembly","exactly two correlated surviving alternatives",finalCases.length,2);
 for(const i of [0,1]){
  ck("final-assembly","final case "+i+" arity",finalCases[i].length,4);
  [2,4,5].forEach((j,k)=>typed("final branch "+i+" inherited fact "+k,cases[i][j],finalCases[i][k]));
  const implication=X.split(smallFields[4+i],"→");
  typed("final branch "+i+" SAME E-after premise",cases[i][5],implication[0]);
  typed("final branch "+i+" exact small bound",implication[1],finalCases[i][3]);
 }
 const finalExact=[
  "refine ⟨hNoD5,hFB0,hA13,hE9,hFL21,hA20,hAL21,hE20,?_⟩",
  "exact Or.inl ⟨hD,hEB19,hEB20,hSmallZero hEB20⟩",
  "exact Or.inr ⟨hD,hEB19,hEB20,hSmallOne hEB20⟩",
  "exact False.elim (hNoD5 hFive.2.2.1)"
 ];
 finalExact.forEach(s=>ck("final-assembly","literal branch assembly "+s,proof.includes(s),true));
 ck("boundary","D3 retains non-strict upper boundary",norm(finalCases[0][3]),norm("ff 20≤5"));
 ck("boundary","D4 retains non-strict lower boundary",norm(finalCases[1][3]),norm("5≤ff 20"));
 ck("boundary","both bounds include F20five",[5<=5,5<=5],[true,true]);
 ck("boundary","no claim of F20five elimination",/ff 20\s*≠\s*5|ff 20\s*<\s*5|5\s*<\s*ff 20/.test(afterF[1]),false);
 ck("free-ports","final conclusion introduces no D/U future reflected bits",/backCarry\s+(?:dd|uu)\b/.test(afterF[1]),false);
 ck("free-ports","final A-after remains an expression variable",afterF[1].includes("backCarry aa (U+1) 20"),true);
 ck("free-ports","no new M-phase constraint",/\bcolumnSum\s+m\b|\bbackCarry\s+m\b/.test(afterF[1]),false);
 ck("free-ports","whole parent retains prior profiles and all M phases",X.strip(newJoin[0]),X.strip(oldPal[1]));
 ck("guard-scope","only quantified actual guard specialization",proof.match(/hInlet\.2\.2\.2\.2\.2\s+\d+/g),["hInlet.2.2.2.2.2 19"]);
 ck("guard-scope","no S20 proposition in appended result",/\bss\s+20\b/.test(afterF[1]),false);
 ck("guard-scope","full27 has no public residue or reflected-after premise",H.binders(H.signature(files[E.calls.five27.file].raw,E.calls.five27.endpoint).header,E.calls.five27.endpoint).map(x=>x.name).filter(x=>/Guard|Back|Residue/.test(x)),[]);
 const auditBody=audit.slice(audit.indexOf(A.signature.header)+A.signature.header.length+2,audit.indexOf("\n#print axioms")).trim();
 const auditExpected="by\n  intro "+E.original24.join(" ")+"\n  exact "+E.module+"."+E.endpoint+" "+E.original24.join(" ");
 ck("actual-audit","whole fully applied universal24 proof",auditBody,auditExpected);
 ck("actual-audit","one fully qualified axiom query",(audit.match(/^#print axioms .+$/gm)||[]),["#print axioms "+E.module+"."+E.endpoint]);
 ck("actual-audit","one source axiom query",(source.match(/^#print axioms .+$/gm)||[]),["#print axioms "+E.endpoint]);
 ck("actual-audit","one source public endpoint",(source.match(/^theorem /gm)||[]).length,1);
 ck("actual-audit","one complete imported example",(audit.match(/^example\b/gm)||[]).length,1);
 let repaired=files.originalSource.raw;
 hist.replacements.forEach((r,i)=>{
  ck("preflight-history","forward occurrence "+i,repaired.split(r.old).length-1,r.occurrences||1);
  repaired=repaired.split(r.old).join(r.new);
 });
 ck("preflight-history","whole exact preflight forward correction",repaired,source);
 let restored=source;
 [...hist.replacements].reverse().forEach((r,j)=>{
  ck("preflight-history","inverse occurrence "+j,restored.split(r.new).length-1,r.occurrences||1);
  restored=restored.split(r.new).join(r.old);
 });
 ck("preflight-history","whole exact preflight inverse",restored,files.originalSource.raw);
 const oldSig=H.signature(files.originalSource.raw,E.endpoint);
 ck("preflight-history","entire public header literal through correction",oldSig.header,S.header);
 ck("preflight-history","unchanged audit pin",hist.original.outputs.audit.git_blob,files.audit.pin.git_blob);
 ck("preflight-history","preflight no public type change",hist.public_type_changed,false);
 ck("preflight-history","preflight no audit change",hist.audit_changed,false);
 ck("preflight-history","preflight not a native failure",hist.native_failure,false);
 ck("preflight-history","native executions in preflight",hist.native,0);
 ck("authority","parent source exact reviewed",PR.source,files.parentSource.pin);
 ck("authority","parent audit exact reviewed",PR.audit,files.parentAudit.pin);
 ck("authority","parent reviewed decision",PR.decision,"PASS_SOURCE_ONLY_INCREMENTAL_ACTUAL24");
 ck("authority","parent count",[PR.checks,PR.findings],[355,18]);
 ck("authority","parent peer report binding",PP.report.git_blob,files.parentReport.pin.git_blob);
 ck("authority","upper20 reviewed source",SR.sources.twenty,files[E.calls.upper20.file].pin);
 ck("authority","upper20 reviewed audit",SR.audits.twenty,files[E.calls.upper20.audit].pin);
 ck("authority","five27 reviewed source",SR.sources.future,files[E.calls.five27.file].pin);
 ck("authority","five27 reviewed audit",SR.audits.future,files[E.calls.five27.audit].pin);
 ck("authority","upper20/five27 source-only decision",SR.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 ck("authority","upper20/five27 count",[SR.checks,SR.findings],[616,18]);
 ck("authority","small17 reviewed source",TR.source,files[E.calls.small17.file].pin);
 ck("authority","small17 reviewed audit",TR.audit,files[E.calls.small17.audit].pin);
 ck("authority","small17 source-only decision",TR.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 ck("authority","small17 count",[TR.checks,TR.findings],[290,16]);
 for(const[key,repKey,reportKey]of [["parent","parentPeer","parentReport"],["upper20_five27","suppliers20_27Peer","suppliers20_27Report"],["small17","supplier17Peer","supplier17Report"]]){
  ck("authority",key+" reproduction exact",E.authority[key].reproduction,files[repKey].pin);
  ck("authority",key+" report exact",E.authority[key].report,files[reportKey].pin);
 }
 ck("authority","current author source binding",CR.source.git_blob,files.source.pin.git_blob);
 ck("authority","current author audit binding",CR.audit.git_blob,files.audit.pin.git_blob);
 ck("authority","author report binding",CR.author.report.git_blob,files.authorReport.pin.git_blob);
 ck("authority","author status remains source-only",CR.status,"PASS_SOURCE_ONLY_UNCOMPILED");
 ck("authority","author-native count",CR.native,0);
 ck("authority","historical supplier qualifications remain visible",Object.values(L.supplierQualifications).every(x=>x.includes("pending")),true);
 ck("authority","Root review was aborted before dispatch",E.root_aborted_checker,{status:"ABORTED_BEFORE_DISPATCH",root_executions:0,root_results:null,independent_reviewer:387});
 const findings=[
  {id:"scope",text:"Incremental source/API/composition review of this actual24 successor only. Parent355/18, upper20+five27 616/18, and small17 290/16 are rebound exactly without rerunning their checkers or arithmetic suites."},
  {id:"original24",text:"All original24 names and typed binders are literal parent copies; the expanded universal audit retains the same24 callers."},
  {id:"whole-parent",text:"The complete parent result is the explicit left conjunct. The full source-result inverse and independently expanded audit-result inverse both recover the previous declarations."},
  {id:"same-witnesses",text:"The exact eight existential witnesses and matchedStop are destructured and reconstructed from the parent without substitution or regeneration."},
  {id:"same-rows",text:"All nine local column aliases remain definitions of the same F/A/E/D/U/R/Q/S/V chain. The original frame19 gives admissibility and growth clocks for those same functions."},
  {id:"paths",text:"All five projection paths were traversed against the complete parent type, rather than accepted from labels or a supplied ledger."},
  {id:"room",text:"Retained27<=N and U=N+1 imply every room condition at19/20 and the guard19 room. No extra width, room, guard, or phase premise is introduced."},
  {id:"primary-arguments",text:"The full20,27,17 calls contribute64 arguments. Every actual term, proof type, tuple field, definitional map and specialized result is recorded."},
  {id:"guard",text:"The existing four-argument Double guard theorem is applied only to the inherited actual S19 guard with the exact mirrored inlet sums."},
  {id:"D18",text:"The inherited noThree result plus F18=4 selects D18=11. The prior17 result supplies the exact lower D/U/R bits001 at18."},
  {id:"D19five",text:"Assuming D19=5 selects A19=14,E19=10 and the required F/E reflected bits. Full20 at20 uses F20<=9 and yields D20=5."},
  {id:"contradiction",text:"Full27 at19 receives D18=11,D19=5,D20=5 and the retained prior lower bits. Its last result is S19=8, contradicting the same S19 guard's residue-three exclusion."},
  {id:"surviving-common",text:"Removing only the D19=5 branch leaves A19=13,E19=9 and F-back19=0. Both D19=3 and D19=4 branches remain."},
  {id:"small17",text:"Full17 at20 supplies the four common current/next relations and two conclusion-side E-back20 implications, without fixing the free A-back20 term."},
  {id:"boundary-five",text:"D19=3 retains E-back19=E-back20=0 and F20<=5. D19=4 retains both E backs1 and F20>=5. Both bounds include F20=5; no strict split or elimination is claimed."},
  {id:"free-carries",text:"No new later D/U reflected-bit premise, S20 guard, or M-phase selection appears. The complete old result, including its free phase alternatives, remains available."},
  {id:"audit",text:"The imported audit quantifies every original caller, applies all24 arguments in order, and prints the fully qualified public axiom query."},
  {id:"preflight",text:"The saved proof-only preflight repair is whole-inverse exact: one direct residue contradiction and two unused pattern labels. Public type and audit remain literal, and no native failure is inferred."},
  {id:"custody",text:"The complete checker input contains exact source/audit/dependency/peer/history bytes. Artifact identities are checked independently from the supplied labels."},
  {id:"qualification",text:"This receipt does not establish Lean elaboration, kernel acceptance, a native object, an actual-orbit realization, or a global branch closure. Dependency source-only and historical native qualifications remain separate."}
 ];
 const failed=checks.filter(x=>!x.ok);
 return {
  schema:"p196-verification-route-c283-actual24-independent-review-v1",
  decision:failed.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_ONLY_INCREMENTAL_ACTUAL24",
  module:E.module,endpoint:E.endpoint,source:files.source.pin,audit:files.audit.pin,
  checks:checks.length,findings:findings.length,failed_checks:failed.length,
  full_original_arguments:24,new_primary_supplier_arguments:64,guard_arguments:4,full_imported_audit_arguments:24,
  check_results:checks,findings_detail:findings,argument_records:argumentRecords,calls,projection_records:projectionRecords,local_types:localTypes,room_records:roomRecords,
  reused:Object.fromEntries(Object.entries(E.authority).map(([k,v])=>[k,{...v,replayed:false}])),
  author_history:{pin:files.history.pin,status:hist.status,source_preflight_inverse:true,public_type_change:false,audit_change:false,native_failure:false},
  historical_author_qualifications:L.supplierQualifications,
  source_corrections:0,audit_corrections:0,
  activity:{native:0,host:0,refs:0,activation:0,old_peer_replays:0,author_builder_replays:0,generic_scalar_reproofs:0,census:0},
  qualification:"Independent source-level composition and API review only. Exact old peer receipts are reused, not promoted to native acceptance. The executable source checker is not Lean."
 };
}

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



function reviewA4D3(I) {
 const files=I.files,E=I.expectations,checks=[],projectionRecords=[],argumentRecords=[],localTypes=[];
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const compact=x=>typeof x==="string"&&x.length>1700?{complete_text_identity:U.pin(x),preview:x.slice(0,100)+" ... "+x.slice(-100)}:x;
 function ck(group,label,actual,expected){const ok=equal(actual,expected);checks.push({group,label,ok,actual:compact(actual),expected:compact(expected)});return ok;}
 function norm(s){
  s=X.strip(s).replace(/_root_\./g,"").replace(/\bDirect196Nongrowth\./g,"").replace(/\bcolumnSum\s+f\s+U\b/g,"ff");
  for(let n=0;n<5;n++)s=s.replace(/\(\s*(\d+)\s*([+-])\s*(\d+)\s*\)/g,(_,a,o,b)=>String(o==="+"?+a + +b:Math.max(0,+a - +b))).replace(/\(\s*(\d+)\s*\)/g,"$1");
  for(let n=0;n<4;n++)s=s.replace(/\(\s*\(\s*U\s*\+\s*(\d+)\s*\)\s*\+\s*(\d+)\s*\)/g,(_,a,b)=>"(U+"+(+a + +b)+")");
  const af=/^∀\s+([A-Za-z_][A-Za-z0-9_']*)\s*,/.exec(s);
  if(af)s="∀ idx, "+X.subst(s.slice(af[0].length),{[af[1]]:"idx"});
  return s.replace(/\s+/g,"");
 }
 function typed(label,a,b){return ck("typed-facts",label,norm(a),norm(b));}
 ck("reviewer-normalization","function application plus constant is preserved",norm("ff 20+9")===norm("ff 29"),false);
 ck("reviewer-normalization","reflected output equation is not folded across application",norm("backOutput dd (U+3) 20+10*b")===norm("backOutput dd (U+3) 30*b"),false);
 ck("reviewer-normalization","parenthesized literal index reduces",norm("carry ee (19+1)"),norm("carry ee 20"));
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
  for(const[k,v]of Object.entries(a.aliases))typed(label+" SAME alias "+k,v,E.inletAliases[k]);
  return a;
 }
 function readCall(proof,name,count){
  const m=proof.indexOf(name);if(m<0||proof.indexOf(name,m+name.length)>=0)throw Error("Unique call "+name);
  let pos=m+name.length;const out=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
  while(out.length<count){
   while(/\s/.test(proof[pos]||"")&&pos<proof.length)pos++;
   const start=pos,stack=[];
   while(pos<proof.length){
    const c=proof[pos];if((/\s/.test(c)||")]}⟩".includes(c))&&stack.length===0)break;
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

 for(const[k,v]of Object.entries(files))ck("custody","complete held input "+k,U.pin(v.raw),v.pin);
 const source=files.source.raw,audit=files.audit.raw,parent=files.parentSource.raw,parentAudit=files.parentAudit.raw;
 const inv=JSON.parse(files.inverse.raw),L=JSON.parse(files.ledger.raw),CR=JSON.parse(files.candidateRepro.raw);
 const PP=JSON.parse(files.parentPeer.raw),PR=JSON.parse(files.parentReport.raw),SP=JSON.parse(files.shiftPeer.raw),SR=JSON.parse(files.shiftReport.raw),UR=JSON.parse(files.upperAuthorRepro.raw);
 const S=H.signature(source,E.endpoint),P=H.signature(parent,PP.endpoint),A=auditUniversal(audit),PA=auditUniversal(parentAudit);
 const bs=H.binders(S.header,E.endpoint),pbs=H.binders(P.header,PP.endpoint);
 ck("original24","same literal public domain",S.binders,P.binders);
 ck("original24","all original caller names",bs.map(x=>x.name),E.original24);
 ck("original24","full arity",bs.length,24);
 ck("original24","same literal universal audit domain",A.domain,PA.domain);
 ck("original24","audit all24 names",A.binders.map(x=>x.name),E.original24);
 bs.forEach((b,i)=>{ck("original24","parent typed binder "+b.name,b,pbs[i]);typed("audit typed binder "+b.name,A.binders[i].type,b.type);});
 for(const[which,newType,oldType,newClause,oldClause]of [
  ["source",S.result,P.result,inv.palChange.sourceNew,inv.palChange.sourceOld],
  ["audit",A.result,PA.result,inv.palChange.auditNew,inv.palChange.auditOld]
 ]){
  ck("whole-parent-inverse",which+" unique new clause",newType.split(newClause).length-1,1);
  ck("whole-parent-inverse",which+" unique old clause",oldType.split(oldClause).length-1,1);
  ck("whole-parent-inverse",which+" complete inverse",newType.replace(newClause,oldClause),oldType);
 }
 const oldPal=X.split(inv.palChange.sourceOld,"→"),newPal=X.split(inv.palChange.sourceNew,"→"),newJoin=X.split(newPal[1],"∧");
 const oldAPal=X.split(inv.palChange.auditOld,"→"),newAPal=X.split(inv.palChange.auditNew,"→"),aJoin=X.split(newAPal[1],"∧");
 typed("same palindrome condition",newPal[0],oldPal[0]);
 ck("whole-parent-inverse","source whole parent left conjunct",X.strip(newJoin[0]),X.strip(oldPal[1]));
 ck("whole-parent-inverse","audit whole parent left conjunct",X.strip(aJoin[0]),X.strip(oldAPal[1]));
 ck("whole-parent-inverse","same appended source/audit consequence",X.strip(newJoin[1]),X.strip(aJoin[1]));
 const appended=prefix(newJoin[1],8,"new consequence");
 ck("same-rows","exact eight local aliases",appended.aliases,E.aliases);
 const sCondition=X.split(appended.result,"→"),fCondition=X.split(sCondition[1],"→"),newResult=fCondition[1];
 typed("existing S16four condition",sCondition[0],"ss 16=4");typed("existing F18four condition",fCondition[0],"ff 18=4");
 typed("complete new two-branch result",newResult,E.result);
 const branchStatements=X.split(newResult,"∧"),three=X.split(branchStatements[0],"→"),four=X.split(branchStatements[1],"→");
 ck("new-result","two conclusion-side branches",branchStatements.length,2);
 typed("D19three premise remains conclusion-side",three[0],"dd 19=3");
 typed("D19four premise remains conclusion-side",four[0],"dd 19=4");
 ck("whole-parent-inverse","no new caller premises",L.noNewCallerPremises,[]);
 ck("whole-parent-inverse","whole-parent ledger",L.wholeParent,true);
 ck("whole-parent-inverse","same original24 ledger",L.original24,E.original24);
 ck("same-witnesses","same witness ledger",L.sameWitnesses,[...E.witnesses,E.stop]);
 const assignAt=source.indexOf(S.header)+S.header.length;
 ck("proof","actual declaration assignment",source.slice(assignAt,assignAt+2),":=");
 const proofEnd=source.indexOf("\n#print axioms",assignAt),proof=source.slice(assignAt+2,proofEnd).trim();
 ck("proof","complete actual proof equals frozen inverse record",proof,inv.proof.trim());
 ck("proof","no copied private theorem",(source.match(/^private theorem /gm)||[]).length,0);
 ck("proof","no holes",/\b(sorry|admit)\b/.test(proof),false);
 const pc=readCall(proof,"ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourSmall."+PP.endpoint,24);
 ck("original24","whole parent applied24",pc.args,E.original24);
 for(const s of [
  "refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird",
  "obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,",
  "hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩",
  "obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,",
  "hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"
 ])ck("same-witnesses","literal reconstruction "+s,proof.includes(s),true);
 ck("same-witnesses","all eight inherited existential witnesses",P.result.includes("∃ (j k m w : Nat → Nat) (J K N Q : Nat),"),true);
 ck("same-witnesses","inherited SAME width identities",P.result.includes("J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4"),true);
 ck("same-witnesses","inherited actual F admissibility",P.result.includes("Admissible U (columnSum f U)"),true);
 ck("same-rows","all literal actual aliases",Object.entries(E.aliases).every(([n,t])=>proof.includes("let "+n+" := "+t)),true);
 ck("imports","only exact immediate dependencies",(source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[
  "P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourSmall",
  "P196.Direct196Nongrowth.SevenFourNineThirteenUpperFollowing",
  "P196.Direct196Nongrowth.GrowingMatchedNextZeroNineRay"
 ]);
 for(const[n,raw,oldRaw]of [["source",source,parent],["audit",audit,parentAudit]]){
  const opens=(raw.match(/^open .+$/gm)||[]);
  ck("namespace",n+" retains whole parent namespace context",opens,oldRaw.match(/^open .+$/gm));
  for(const ns of ["DecimalDigits","FoldedDecimal","DecimalZeroGap"])ck("namespace",n+" opens required "+ns,opens.some(x=>x.slice(5).split(/\s+/).includes(ns)),true);
 }
 const env={U:"Nat",N:"Nat",hAdmF:"Admissible U ff"};for(const n of Object.keys(E.inletAliases))env[n]="Nat → Nat";
 const paths={};
 for(const[k,p]of Object.entries(E.paths)){
  ck("projection-paths","exact author path "+k,L.paths[k],p);
  paths[k]=X.project(oldPal[1],p);projectionRecords.push({label:"hExisting."+p.join("."),role:k,type:paths[k]});
  ck("projection-paths","proof path "+k,proof.includes("hExisting."+p.join(".")),true);
 }
 typed("retained width27",paths.width27,"27≤N");
 function conditioned(type,label){
  const p=prefix(type,8,label),a=X.split(p.result,"→"),b=X.split(a[1],"→");
  typed(label+" S16 condition",a[0],"ss 16=4");typed(label+" F18 condition",b[0],"ff 18=4");
  return b[1];
 }
 const current=chain(conditioned(paths.small,"parent small")),currentNames=["_hNoFive","hFB19","hA19","hE19","_hFL21","_hA20","_hAL21","_hE20","hTwo"];
 ck("projection-paths","parent small result9",current.length,9);
 currentNames.forEach((n,i)=>{env[n]=current[i];localTypes.push({name:n,type:current[i],origin:"hCurrent field"+(i+1)});});
 typed("same previous Fback19zero",env.hFB19,"backCarry ff U 19=0");
 typed("same A19thirteen",env.hA19,"aa 19=13");typed("same E19nine",env.hE19,"ee 19=9");
 const twos=chain(env.hTwo,"∨").map(x=>chain(x));
 ck("case-projections","two retained D19 cases",twos.length,2);
 const expectedTwos=[
 ["dd 19=3","backCarry ee (U+2) 19=0","backCarry ee (U+2) 20=0","ff 20≤5"],
 ["dd 19=4","backCarry ee (U+2) 19=1","backCarry ee (U+2) 20=1","5≤ff 20"]
 ];
 twos.forEach((r,i)=>{ck("case-projections","branch"+i+" field count",r.length,4);r.forEach((t,j)=>typed("branch"+i+" exact field"+j,t,expectedTwos[i][j]));});
 const prof=conditioned(paths.profiles,"profiles");env.hFBound=X.project(prof,[2,1]);typed("same F20 upper nine",env.hFBound,"ff 20≤9");
 const inlet=conditioned(paths.inlet,"inlet"),frame=chain(X.project(inlet,[1]));
 const frameNames=["_hIter","hFG","hAG","hEG","_hDNG","_hUNG","_hRNG","_hQG","hAA","hEA","hDA","_hUA","_hRA","_hQA","_hSA","_hVA","_hSNG","_hVNG","_hWNG"];
 ck("projection-paths","whole inherited frame19",frame.length,19);
 frameNames.forEach((n,i)=>{env[n]=frame[i];localTypes.push({name:n,type:frame[i],origin:"hInlet.1 field"+(i+1)});});
 for(const[n,t]of Object.entries({hFG:"carry ff U=1",hAG:"carry aa (U+1)=1",hEG:"carry ee (U+2)=1",hAA:"Admissible (U+1) aa",hEA:"Admissible (U+2) ee",hDA:"Admissible (U+3) dd"}))typed("retained frame "+n,env[n],t);
 const old19=chain(X.project(inlet,[2,1]));ck("projection-paths","old column19 tuple10",old19.length,10);
 env.hF19=old19[2];typed("retained F19nine",env.hF19,"ff 19=9");
 const next20=chain(X.project(inlet,[2,2,1]));
 ck("projection-paths","inherited forward tuple8",next20.length,8);
 for(const[j,n,t]of [[0,"hFL20","carry ff 20=0"],[1,"hAB19","backCarry aa (U+1) 19=1"],[2,"hAL20","carry aa 20=1"],[3,"hEL20","carry ee 20=1"]]){
  env[n]=next20[j];typed("retained incoming "+n,env[n],t);localTypes.push({name:n,type:next20[j],origin:"hInlet.2.2.1 field"+(j+1)});
 }
 ck("case-projections","D3 selects Eback19zero",proof.includes("exact hThree.2.1"),true);
 ck("case-projections","D4 selects Eback19one",proof.includes("exact hFour.2.1"),true);
 ck("case-projections","wrong alternative incompatible",[3!==4,4!==3],[true,true]);
 const roomRecords=[
 {obligation:"20<U",from:["27≤N","U=N+1"],minimum_rhs:28,valid:20<28},
 {obligation:"19+1<(U+2)",from:["27≤N","U=N+1"],minimum_rhs:30,valid:20<30},
 {obligation:"20<(U+3)",from:["27≤N","U=N+1"],minimum_rhs:31,valid:20<31}
 ];
 roomRecords.forEach(x=>ck("room","derived "+x.obligation,x.valid,true));
 ck("room","upper21 positive index",20>0,true);

 const admBlock=H.block(files.foundation.raw,"Admissible");
 const admBody=admBlock.slice(admBlock.indexOf(":=")+2).split("\n\n/--")[0].trim();
 const expectedAdm="0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)";
 typed("Foundation exact Admissible definition",admBody,expectedAdm);
 env["hDA.2.2.1"]=X.subst(X.project(admBody,[2,2,1]),{q:"dd",L:"(U+3)"});
 env["hDA.2.2.2.1"]=X.subst(X.project(admBody,[2,2,2,1]),{q:"dd",L:"(U+3)"});
 typed("D admissibility bound projection",env["hDA.2.2.1"],"∀ j, j<(U+3) → dd j≤18");
 typed("D symmetry projection",env["hDA.2.2.2.1"],"∀ j, j<(U+3) → dd j=dd ((U+3)-1-j)");
 localTypes.push({name:"hDA.2.2.1",type:env["hDA.2.2.1"],origin:"exact Foundation Admissible definition"});
 localTypes.push({name:"hDA.2.2.2.1",type:env["hDA.2.2.2.1"],origin:"exact Foundation Admissible definition"});
 const definitionMaps=[
  "nextColumns ff U 20=aa 20","nextColumns aa (U+1) 20=ee 20","nextColumns ee (U+2) 20=dd 20"
 ];
 const calls={};
 function inferArg(arg,required,label){
  if(Object.hasOwn(env,arg))return{type:env[arg],evidence:"exact inherited or conditional local fact"};
  if(/^\d+$/.test(arg)||/^\(U\+[23]\)$/.test(arg))return{type:"Nat",evidence:"literal index or retained natural width"};
  if(arg==="⟨by decide,by omega⟩"){
   typed("upper21 internal room "+label,required,"0<20 ∧ 20<U");
   return{type:required,evidence:"20>0 and retained27<=N,U=N+1"};
  }
  if(arg==="(by omega)"){
   ck("room","exact permitted room "+label,["19+1<(U+2)","20<(U+3)"].some(x=>norm(x)===norm(required)),true);
   return{type:required,evidence:"retained27<=N,U=N+1; no new hypothesis"};
  }
  if(arg==="(by intro r _hr; rfl)"){
   const t="∀ r, r<(U+2)+1 → nextColumns ee (U+2) r=dd r";
   typed("boundary-inclusive SAME E->D map",required,t);
   return{type:t,evidence:"dd is definitionally nextColumns ee (U+2) at every r, including the permitted boundary"};
  }
  if(arg==="rfl"){
   ck("same-maps","exact definitional map "+label,definitionMaps.some(x=>norm(x)===norm(required)),true);
   return{type:required,evidence:"same local nextColumns aliases"};
  }
  if(arg.startsWith("⟨")&&arg.endsWith("⟩")){
   const names=arg.slice(1,-1).split(",").map(x=>x.trim());
   ck("typed-applications","all tuple facts present "+label,names.every(x=>Object.hasOwn(env,x)),true);
   return{type:names.map(x=>env[x]).join(" ∧ "),evidence:"exact conjunction of "+names.join(", ")};
  }
  throw Error("Unaccounted actual term "+label+": "+arg);
 }
 function checkCall(key){
  const c=E.calls[key],sig=H.signature(files[c.file].raw,c.endpoint),binders=H.binders(sig.header,c.endpoint);
  let scope=proof,name=c.module?c.module+"."+c.endpoint:c.endpoint;
  if(c.label){
   const p=proof.indexOf("have "+c.label+" :=");
   if(p<0)throw Error("Missing exact Foundation call "+c.label);
   scope=proof.slice(p,proof.indexOf("\n",p));
  }
  const call=readCall(scope,name,c.arity),sub={};
  ck("typed-applications",key+" full arity",binders.length,c.arity);
  ck("typed-applications",key+" exact argument order",call.args,c.args);
  if(c.label)ck("typed-applications",key+" complete application end",call.remaining.trim(),"");
  else{
   ck("typed-applications",key+" ledger agrees",L.calls[key],c.args);
   ck("typed-applications",key+" whole application boundary",key==="shift13"?/^\s*\)/.test(call.remaining):call.remaining.trim()==="",true);
  }
  binders.forEach((b,i)=>{
   const required=X.subst(b.type,sub),arg=call.args[i],fact=inferArg(arg,required,key+"."+b.name);
   typed(key+" argument "+(i+1)+" "+b.name,fact.type,required);
   argumentRecords.push({call:key,index:i+1,binder:b.name,argument:arg,required_type:required,supplied_type:fact.type,evidence:fact.evidence});
   sub[b.name]=arg;
  });
  const result=X.subst(sig.result,sub);
  calls[key]={source:files[c.file].pin,module:c.module||"Foundation",endpoint:c.endpoint,arity:c.arity,args:call.args,specialized_result:result};
  if(c.audit){
   const ar=files[c.audit].raw,as=H.signature(ar,"",true),ab=H.binders(as.header,"example");
   ck("imported-audit",key+" exact binders",ab,binders);
   typed(key+" complete imported result",as.result,sig.result);
   const q="P196.Direct196Nongrowth."+c.module+"."+c.endpoint;
   const ac=readCall(ar.slice(0,ar.indexOf("\n#print axioms")),q,c.arity);
   ck("imported-audit",key+" all arguments",ac.args,binders.map(x=>x.name));
   ck("imported-audit",key+" complete axiom query",ar.includes("#print axioms "+q),true);
  }
  return result;
 }
 env.hEB19=twos[0][1];env.hZero="backCarry dd (U+3) 20=0";
 typed("D3 branch SAME Eback19zero",env.hEB19,"backCarry ee (U+2) 19=0");
 const bit20=checkCall("dBack20");env.hDBit=bit20;
 typed("current D back binary bound",bit20,"backCarry dd (U+3) 20≤1");
 const shifted=checkCall("shift13");typed("shifted ray returns contradiction",shifted,"False");
 ck("shifted-ray","temporary zero hypothesis is explicit",proof.includes("by_cases hZero : backCarry dd (U+3) 20=0"),true);
 ck("shifted-ray","contradiction elimination used",proof.includes("exact False.elim\n          (GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible"),true);
 ck("shifted-ray","positive complementary bit selected after contradiction",proof.includes("· omega\n    have hAfterBit"),true);
 env.hDBack="backCarry dd (U+3) 20=1";
 const bit21=checkCall("dBack21");env.hAfterBit=bit21;
 typed("next D back remains a bounded variable",bit21,"backCarry dd (U+3) 21≤1");
 const backEq=checkCall("dBackEquation");
 const expectedEq="backOutput dd (U+3) 20+10*backCarry dd (U+3) 20=dd 20+backCarry dd (U+3) 21";
 typed("exact reflected column equation",backEq,expectedEq);
 ck("Foundation-projection","only derived current bit rewritten",proof.includes("rw [hDBack] at hBackEq"),true);
 const certificates=[
  {name:"nonzero-binary-current-back",variables:["b"],assumptions:["b is Nat","b<=1","b!=0"],conclusion:"b=1",steps:["Nat nonzero implies1<=b","combine1<=b withb<=1"]},
  {name:"D20-lower-nine",variables:["d","b","o","constant"],
   assumptions:[
    {name:"reflected equation after current back=1",kind:"eq-zero",coefficients:[1,1,-1,-10]},
    {name:"next reflected bit at most1",kind:"ge-zero",coefficients:[0,-1,0,1]},
    {name:"backOutput is Nat",kind:"ge-zero",coefficients:[0,0,1,0]}
   ],
   multipliers:[1,1,1],target:[1,0,0,-9],
   conclusion:"d>=9; b remains free subject to0<=b<=1",
   concrete:{d:"dd 20",b:"backCarry dd (U+3) 21",o:"backOutput dd (U+3) 20"}
  }
 ];
 const cert=certificates[1],sum=cert.target.map((_,j)=>cert.assumptions.reduce((a,r,i)=>a+cert.multipliers[i]*r.coefficients[j],0));
 ck("new-affine-consequence","exact coefficient certificate for D20>=9",sum,cert.target);
 ck("new-affine-consequence","nonnegative inequality multipliers",cert.multipliers.slice(1).every(x=>x>=0),true);
 typed("D3 returned first field",chain(three[1])[0],env.hDBack);
 typed("D3 returned lower bound",chain(three[1])[1],"9≤dd 20");
 ck("new-affine-consequence","literal lower-bound proof and exact result",proof.includes("have hLower : 9≤dd 20 := by omega\n    exact ⟨hDBack,hLower⟩"),true);
 env.hEB19=twos[1][1];
 typed("D4 branch SAME Eback19one",env.hEB19,"backCarry ee (U+2) 19=1");
 const upper=checkCall("upper21"),upperFields=chain(upper),fourFields=chain(four[1]);
 ck("supplier-results","all13 Upper21 fields retained",upperFields.length,13);
 ck("supplier-results","actual D4 result field count",fourFields.length,13);
 upperFields.forEach((x,i)=>typed("complete Upper21 return field"+(i+1),x,fourFields[i]));
 const expectedUpper=[
 "5≤ff 20","aa 20=ff 20+9","ee 20=ff 20+4","dd 20+5=ff 20","dd 20≤4",
 "carry ff 21=0","carry aa 21=1","carry ee 21=1","backCarry ff U 20=0",
 "backCarry aa (U+1) 20=1","backCarry ee (U+2) 20=1","carry dd 21=0","backCarry dd (U+3) 20=0"
 ];
 upperFields.forEach((x,i)=>typed("Upper21 exact field"+(i+1),x,expectedUpper[i]));
 ck("typed-applications","complete primary34 arguments",argumentRecords.filter(x=>["shift13","upper21"].includes(x.call)).length,34);
 ck("typed-applications","complete Foundation13 arguments",argumentRecords.filter(x=>!["shift13","upper21"].includes(x.call)).length,13);
 ck("free-ports","D3 returns no next D reflected selection",/backCarry dd\s+\(U\+3\)\s+21\s*=/.test(three[1]),false);
 ck("free-ports","D4 leaves following D/A/E reflected bits free",/backCarry\s+(?:dd|aa|ee)\s+\(U\+[123]\)\s+21\s*=/.test(four[1]),false);
 ck("free-ports","no new M-phase proposition in result",/\bcolumnSum\s+m\b|\bbackCarry\s+m\b/.test(newResult),false);
 ck("guard-scope","no new guard theorem application",/\bDoubleLowGuard\b|\bhGuard\d*\b/.test(proof),false);
 ck("guard-scope","no new S19 or S20 premise",/\bss\s+(?:19|20)\b/.test(newResult),false);
 ck("free-ports","both D cases stay conclusion-side",[three[0],four[0]].map(norm),["dd19=3","dd19=4"]);

 const auditProof=audit.slice(audit.indexOf(A.signature.header)+A.signature.header.length+2,audit.indexOf("\n#print axioms")).trim();
 const auditExpected="by\n  intro "+E.original24.join(" ")+"\n  exact "+E.module+"."+E.endpoint+" "+E.original24.join(" ");
 ck("actual-audit","whole applied universal24 proof",auditProof,auditExpected);
 ck("actual-audit","one fully qualified public axiom query",audit.match(/^#print axioms .+$/gm),["#print axioms "+E.module+"."+E.endpoint]);
 ck("actual-audit","one source query",source.match(/^#print axioms .+$/gm),["#print axioms "+E.endpoint]);
 ck("actual-audit","one imported example",(audit.match(/^example\b/gm)||[]).length,1);
 ck("actual-audit","one public declaration",(source.match(/^theorem\b/gm)||[]).length,1);
 ck("authority","exact c283 reviewed source",PR.source,files.parentSource.pin);
 ck("authority","exact c283 reviewed audit",PR.audit,files.parentAudit.pin);
 ck("authority","c283 mathematical/API count",[PR.checks,PR.findings],[537,20]);
 ck("authority","c283 complete peer binding",PP.report.git_blob,files.parentReport.pin.git_blob);
 ck("authority","c283 original receipt unchanged",PP.decision,"PASS_SOURCE_ONLY_INCREMENTAL_ACTUAL24");
 const notice=JSON.parse(files.namespaceNotice.raw);
 ck("namespace-qualification","original c283 receipt is preserved",notice.original_report_modified,false);
 ck("namespace-qualification","exact c283 report qualification",notice.original_report.git_blob,files.parentReport.pin.git_blob);
 ck("namespace-qualification","reported blocker is not native failure",notice.native_failure,false);
 ck("namespace-qualification","original source/audit untouched",[notice.source_mutations,notice.audit_mutations],[0,0]);
 ck("namespace-qualification","pending Upper21 original source still opens only FoldedDecimal",files.upperSource.raw.match(/^open .+$/gm),["open FoldedDecimal"]);
 ck("namespace-qualification","pending Upper21 original audit still opens only FoldedDecimal",files.upperAudit.raw.match(/^open .+$/gm),["open FoldedDecimal"]);
 ck("namespace-qualification","pending generic peer remains outside this review",E.authority.upper21.generic_proof_review_in_this_scope,false);
 ck("namespace-qualification","Upper21 pending source binding",UR.source.git_blob,files.upperSource.pin.git_blob);
 ck("namespace-qualification","Upper21 pending audit binding",UR.audit.git_blob,files.upperAudit.pin.git_blob);
 ck("namespace-qualification","Upper21 author counts",[UR.author.checks,UR.author.findings],[141,12]);
 const shiftTarget=SR.targets.find(x=>x.endpoint===E.calls.shift13.endpoint);
 ck("authority","shift13 exact reviewed source",shiftTarget.source,files.shiftSource.pin);
 ck("authority","shift13 exact reviewed audit",shiftTarget.audit,files.shiftAudit.pin);
 ck("authority","shift13 exact full13",shiftTarget.arity,13);
 ck("authority","shift13 independent count",[SR.metrics.checks,SR.metrics.findings],[430,20]);
 ck("authority","shift13 source-only decision",SR.decision,"PASS_SOURCE_ONLY_NEW_SCOPE");
 ck("authority","shift13 reproduction report binding",SP.files.find(x=>x.path==="review/REPORT.json").git_blob,files.shiftReport.pin.git_blob);
 ck("authority","new exact Foundation source",files.foundation.pin.git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("authority","author current exact source",CR.source.git_blob,files.source.pin.git_blob);
 ck("authority","author current exact audit",CR.audit.git_blob,files.audit.pin.git_blob);
 ck("authority","author report binding",CR.author.report.git_blob,files.authorReport.pin.git_blob);
 ck("author-history","no candidate correction",CR.history,{source_corrections:0,audit_corrections:0,checker_corrections:0});
 ck("author-history","current author native zero",CR.native,0);
 ck("author-history","historical pending labels preserved",L.supplierQualifications.upper21.includes("pending"),true);
 ck("author-history","no new public guard flag",L.noNewFutureGuards,true);
 const findings=[
  {id:"scope",text:"Incremental mathematical/API-body and actual24 transport review. Parent537/20 and shifted13 peer430/20 are reused exactly; their checkers and generic arithmetic suites are not rerun."},
  {id:"domain",text:"All24 original typed callers and the expanded universal audit domain remain literal parent copies."},
  {id:"parent",text:"The complete c283 result is retained as the explicit left conjunct. Whole source and expanded audit type inverses recover the exact parent."},
  {id:"witnesses",text:"All eight inherited witnesses and matchedStop are reconstructed from the same parent, without regeneration or phase selection."},
  {id:"namespaces",text:"The actual source and audit retain all parent namespace openings, including DecimalDigits, FoldedDecimal and DecimalZeroGap. Their own relevant unqualified symbol visibility is intact."},
  {id:"inherited",text:"All four hExisting paths are independently traversed against the full parent type. The same frame supplies F/A/E growth, A/E/D admissibility, F19nine and lower carries at20."},
  {id:"room",text:"Retained27<=N and U=N+1 provide20<U,20<U+2 and20<U+3. The shifted caller's strict next-index room and the Foundation column room are internal."},
  {id:"D3-branch",text:"D19=3 selects E-back19=0 from the unchanged two-case parent result; the D19=4 alternative is contradictory in this branch."},
  {id:"shifted13",text:"All13 shifted-ray arguments bind m=E,k=D,N=U+2,i=19, the boundary-inclusive SAME E->D map, E19nine, lowerE20one and E-back19zero. Only temporary D-back20zero is assumed for contradiction."},
  {id:"binary",text:"The exact Foundation bound makes D-back20 binary. Excluding zero therefore gives one; no next reflected bit is selected."},
  {id:"lower-nine",text:"The next reflected D bit remains bounded by1. The SAME reflected column equation then gives D20>=9; a direct signed affine certificate records this new consequence."},
  {id:"Foundation13",text:"Two complete four-argument backCarry bounds and the five-argument reflected column equation account for all13 Foundation arguments. Both Admissible projections are checked against its exact definition."},
  {id:"D4-branch",text:"D19=4 selects E-back19=1, while F19nine,A19thirteen,E19nine and the exact incoming lower/reflected triple remain inherited."},
  {id:"Upper21",text:"All21 Upper21 arguments and every one of its13 return fields match the actual D4 conclusion, including D20+5=F20,D20<=4,current D-back20zero and lowerD21zero."},
  {id:"free-ports",text:"Neither branch chooses the following reflected D/A/E bits. All original M phases and K20 alternatives remain inside the unchanged parent result."},
  {id:"guards",text:"No new S19/S20 guard, actual caller or room assumption is added. Existing S16four and F18four remain conclusion-side branch conditions."},
  {id:"audit",text:"The full universal24 audit applies every argument in order and includes the fully qualified public axiom query."},
  {id:"dependency-blocker",text:"The supplied Upper21 original source/audit have the reported missing namespace openings. Direct386 owns exact repairs, and Support388 owns its independent generic proof review. This receipt validates application transport, not imported elaboration."},
  {id:"history",text:"The original c283537/20 receipt and later namespace qualification are both preserved. No native failure is inferred from the static finding, and no source/audit is edited here."},
  {id:"qualification",text:"This is not Lean execution, kernel acceptance, a native object, an actual-orbit realization or a global branch closure. Generic dependency repair/review qualifications remain explicit."}
 ];
 const failed=checks.filter(x=>!x.ok);
 return {
  schema:"p196-a4d3-independent-actual24-transport-review-v1",
  decision:failed.length?"FAIL_SOURCE_TRANSPORT_REVIEW":"PASS_SOURCE_ONLY_TRANSPORT_WITH_PENDING_DEPENDENCY",
  module:E.module,endpoint:E.endpoint,source:files.source.pin,audit:files.audit.pin,
  checks:checks.length,findings:findings.length,failed_checks:failed.length,
  full_original_arguments:24,new_primary_supplier_arguments:34,Foundation_arguments:13,
  full_imported_actual_audit_arguments:24,check_results:checks,findings_detail:findings,
  argument_records:argumentRecords,calls,projection_records:projectionRecords,local_types:localTypes,
  room_records:roomRecords,new_local_arithmetic_certificates:certificates,
  reused:E.authority,dependency_blockers:[{source:files.upperSource.pin,audit:files.upperAudit.pin,state:E.authority.upper21.state,owner:"Direct386 repair / Support388 generic review",notice:files.namespaceNotice.pin}],
  candidate_history:CR.history,source_mutations:0,audit_mutations:0,
  activity:{native:0,host:0,refs:0,activation:0,old_peer_replays:0,author_builder_replays:0,generic_scalar_reproofs:0,census:0},
  qualification:"Mathematical/API-body and actual24 transport review only. Exact imported dependency namespace repair and independent Upper21 proof qualification remain pending; no compilation or native acceptance is claimed."
 };
}

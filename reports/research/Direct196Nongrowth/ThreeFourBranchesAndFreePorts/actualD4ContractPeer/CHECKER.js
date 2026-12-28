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

function reviewD72C(I) {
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


 for(const[k,v]of Object.entries(files))ck("custody","whole supplied file "+k,U.pin(v.raw),v.pin);
 const source=files.source.raw,audit=files.audit.raw,parent=files.parentSource.raw,parentAudit=files.parentAudit.raw;
 const L=JSON.parse(files.ledger.raw),inv=JSON.parse(files.inverse.raw),CR=JSON.parse(files.repro.raw);
 const PR=JSON.parse(files.parentReport.raw),PP=JSON.parse(files.parentPeer.raw);
 const S=H.signature(source,E.endpoint),P=H.signature(parent,E.parentEndpoint),A=auditUniversal(audit),PA=auditUniversal(parentAudit);
 const bs=H.binders(S.header,E.endpoint),pbs=H.binders(P.header,E.parentEndpoint);
 ck("original24","literal parent domain",S.binders,P.binders);
 ck("original24","all caller names",bs.map(x=>x.name),E.original24);
 ck("original24","exact public arity",bs.length,24);
 ck("original24","literal parent universal audit domain",A.domain,PA.domain);
 ck("original24","all audit caller names",A.binders.map(x=>x.name),E.original24);
 bs.forEach((b,i)=>{ck("original24","parent binder "+b.name,b,pbs[i]);typed("actual audit binder "+b.name,A.binders[i].type,b.type);});
 for(const[which,newType,oldType,newClause,oldClause]of [
 ["source",S.result,P.result,inv.palChange.sourceNew,inv.palChange.sourceOld],
 ["audit",A.result,PA.result,inv.palChange.auditNew,inv.palChange.auditOld]
 ]){
  ck("whole-parent",which+" new replacement occurs once",newType.split(newClause).length-1,1);
  ck("whole-parent",which+" old replacement occurs once",oldType.split(oldClause).length-1,1);
  ck("whole-parent",which+" complete type inverse",newType.replace(newClause,oldClause),oldType);
 }
 const oldPal=X.split(inv.palChange.sourceOld,"→"),newPal=X.split(inv.palChange.sourceNew,"→"),newJoin=X.split(newPal[1],"∧");
 const oldAPal=X.split(inv.palChange.auditOld,"→"),newAPal=X.split(inv.palChange.auditNew,"→"),aJoin=X.split(newAPal[1],"∧");
 typed("unchanged palindrome condition",newPal[0],oldPal[0]);
 ck("whole-parent","whole retained parent left",X.strip(newJoin[0]),X.strip(oldPal[1]));
 ck("whole-parent","whole retained audit parent left",X.strip(aJoin[0]),X.strip(oldAPal[1]));
 ck("whole-parent","identical appended audit and source",X.strip(newJoin[1]),X.strip(aJoin[1]));
 const appended=prefix(newJoin[1],8,"new result");
 ck("same-frame","all exact aliases",appended.aliases,E.aliases);
 const sCond=X.split(appended.result,"→"),fCond=X.split(sCond[1],"→"),dCond=X.split(fCond[1],"→"),newResult=dCond[1];
 typed("old S16four condition",sCond[0],"ss 16=4");
 typed("old F18four condition",fCond[0],"ff 18=4");
 typed("new D19four stays conclusion-side",dCond[0],"dd 19=4");
 typed("entire new result",newResult,E.result);
 ck("whole-parent","no new caller ledger",L.noNewCallerPremises,[]);
 ck("whole-parent","whole parent ledger",L.wholeParent,true);
 ck("whole-parent","same original24 ledger",L.original24,E.original24);
 ck("same-witnesses","same inherited witness ledger",L.sameWitnesses,[...E.witnesses,E.stop]);
 const assignAt=source.indexOf(S.header)+S.header.length,proofEnd=source.indexOf("\n#print axioms",assignAt),proof=source.slice(assignAt+2,proofEnd).trim();
 ck("proof","theorem assignment",source.slice(assignAt,assignAt+2),":=");
 ck("proof","complete proof equals frozen inverse",proof,inv.proof.trim());
 ck("proof","no copied private theorem",(source.match(/^private theorem /gm)||[]).length,0);
 ck("proof","no holes",/\b(sorry|admit)\b/.test(proof),false);
 const pc=readCall(proof,"ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourSmallPorts."+E.parentEndpoint,24);
 ck("same-witnesses","parent complete24 application",pc.args,E.original24);
 for(const s of [
 "refine ⟨hParent.1,?_⟩","intro hr6 hD5 hThird",
 "obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,","refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,",
 "hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_⟩",
 "obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,","refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,",
 "hNine,hRoomF,hSelected,?_⟩","have hExisting := hCut hPal","refine ⟨hExisting,?_⟩"
 ])ck("same-witnesses","exact inherited reconstruction "+s,proof.includes(s),true);
 ck("same-witnesses","all eight existential witnesses",P.result.includes("∃ (j k m w : Nat → Nat) (J K N Q : Nat),"),true);
 ck("same-witnesses","retained width identities",P.result.includes("J=N+1 ∧ K=N+1 ∧ C=N+1 ∧ B=N+1 ∧ U=N+1 ∧ L=N+4"),true);
 ck("same-witnesses","retained F admissibility",P.result.includes("Admissible U (columnSum f U)"),true);
 for(const[n,t]of Object.entries(E.aliases))ck("same-frame","literal same alias "+n,proof.includes("let "+n+" := "+t),true);
 ck("imports","exact parent, supplier and reused Double guard",(source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),[
 "P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourSmallPorts",
 "P196.Direct196Nongrowth.ElevenFourSmallFuture",
 "P196.Direct196Nongrowth.Double"
 ]);
 for(const[n,raw,oldRaw]of [["source",source,parent],["audit",audit,parentAudit]]){
  const opens=raw.match(/^open .+$/gm)||[];
  ck("namespace",n+" unchanged namespace context",opens,oldRaw.match(/^open .+$/gm));
  for(const ns of ["DecimalDigits","FoldedDecimal","DecimalZeroGap"])ck("namespace",n+" exact visibility "+ns,opens.some(x=>x.slice(5).split(/\s+/).includes(ns)),true);
 }
 const env={U:"Nat",N:"Nat",hAdmF:"Admissible U ff",hDFour:"dd 19=4",hF18Four:"ff 18=4"};
 for(const n of Object.keys(E.aliases))env[n]="Nat → Nat";
 const paths={};
 for(const[k,p]of Object.entries(E.paths)){
  ck("projection-paths","ledger path "+k,L.paths[k],p);
  paths[k]=X.project(oldPal[1],p);projectionRecords.push({label:"hExisting."+p.join("."),role:k,type:paths[k]});
  ck("projection-paths","proof path "+k,proof.includes("hExisting."+p.join(".")),true);
 }
 typed("retained width27",paths.width27,"27≤N");
 const upperPrefix=prefix(paths.upper,8,"retained Upper21 condition");
 const upperS=X.split(upperPrefix.result,"→"),upperF=X.split(upperS[1],"→"),upperPair=X.split(upperF[1],"∧"),upperFour=X.split(upperPair[1],"→");
 typed("upper same S16",upperS[0],"ss 16=4");typed("upper same F18",upperF[0],"ff 18=4");typed("upper same D19four",upperFour[0],"dd 19=4");
 const upperFields=chain(upperFour[1]);
 ck("projection-paths","whole Upper21 tuple length",upperFields.length,13);
 env.hD20Eq=X.project(upperFour[1],[2,2,2,1]);env.hD20Bound=X.project(upperFour[1],[2,2,2,2,1]);
 typed("upper D20/F20 equation",env.hD20Eq,"dd 20+5=ff 20");
 typed("upper D20 bound",env.hD20Bound,"dd 20≤4");
 ck("projection-paths","exact Upper21 equation projection",proof.includes("hUpper.2.2.2.1"),true);
 ck("projection-paths","exact Upper21 bound projection",proof.includes("hUpper.2.2.2.2.1"),true);
 const inletPrefix=prefix(paths.inlet,8,"retained inlet"),inletS=X.split(inletPrefix.result,"→"),inletF=X.split(inletS[1],"→"),inlet=inletF[1];
 typed("inlet S16",inletS[0],"ss 16=4");typed("inlet F18",inletF[0],"ff 18=4");
 const frame=chain(X.project(inlet,[1])),frameNames=["_hIter","_hFG","_hAG","_hEG","hDNG","hUNG","hRNG","hQG","_hAA","_hEA","hDA","hUA","hRA","hQA","hSA","_hVA","_hSNG","_hVNG","_hWNG"];
 ck("projection-paths","retained whole19 frame",frame.length,19);
 frameNames.forEach((n,i)=>{env[n]=frame[i];localTypes.push({name:n,type:frame[i],origin:"same hInlet.1 field"+(i+1)});});
 for(const[n,t]of Object.entries({hDNG:"carry dd (U+3)=0",hUNG:"carry uu (U+3)=0",hRNG:"carry rr (U+3)=0",hQG:"carry qq (U+3)=1",hDA:"Admissible (U+3) dd",hUA:"Admissible (U+3) uu",hRA:"Admissible (U+3) rr",hQA:"Admissible (U+3) qq",hSA:"Admissible (U+4) ss"}))typed("same frame "+n,env[n],t);

 const allGuards=X.project(inlet,[2,2,2,2,2]);
 ck("guard-source","allguards exact inherited projection",proof.includes("have hAllGuards := hInlet.2.2.2.2.2"),true);
 const allRaw=X.strip(allGuards),allPrefix=/^∀\s+i\s*,/.exec(allRaw);
 ck("guard-source","full inherited universal",!!allPrefix,true);
 if(!allPrefix)throw Error("Allguards universal boundary");
 const allPair=X.split(allRaw.slice(allPrefix[0].length),"→");
 typed("same allguards room",allPair[0],"i<(U+3)+1");
 const expectedGuard=i=>"_root_.Direct196Nongrowth.DoubleLowGuard (ss "+i+") (carry ss "+i+"+backCarry ss (U+4) "+(i+1)+") (carry vv "+i+"+backCarry vv (U+4) "+(i+1)+")";
 const guardInstances=[];
 for(const i of [19,20]){
  const g=X.subst(allPair[1],{i:String(i)}),room=X.subst(allPair[0],{i:String(i)});
  typed("S"+i+" exact SAME inherited guard",g,expectedGuard(i));
  env["hGuard"+i]=g;
  ck("guard-source","exact specialization S"+i,proof.includes("have hGuard"+i+" := hAllGuards "+i+" (by omega)"),true);
  guardInstances.push({index:i,type:g,room,room_from:["27≤N","U=N+1"],minimum_guard_width:32});
  ck("room","guard index "+i+" below retained width",i<32,true);
 }
 const noPrefix=prefix(paths.noThree,8,"noThree inherited condition"),noS=X.split(noPrefix.result,"→");
 typed("noThree S16four",noS[0],"ss 16=4");
 const rows=chain(X.project(noS[1],[2]),"∨").map(x=>chain(x));
 ck("projection-paths","noThree retained row count",rows.length,3);
 rows.forEach((x,i)=>ck("projection-paths","noThree row"+i+" complete6",x.length,6));
 for(const[i,value]of [[0,12],[1,4],[2,13]])typed("retained F18 row"+i,rows[i][0],"ff 18="+value);
 env.hD18=rows[1][3];typed("same F18four gives D18eleven",env.hD18,"dd 18=11");
 ck("case-exclusion","other F18 rows contradict four",[12!==4,13!==4],[true,true]);
 for(const s of ["rcases hNoThree.2 with hTwelve | hFour | hThirteen","exact hFour.2.2.2.1","have hValue := hTwelve.1","have hValue := hThirteen.1"])
  ck("case-exclusion","exact source projection "+s,proof.includes(s),true);
 const lowPrefix=prefix(paths.low18,8,"same lower18 predecessor");
 const nextSeven=X.project(lowPrefix.result,[2,2]),atSeven=X.split(nextSeven,"→"),atS=X.split(atSeven[1],"→");
 typed("retained F16seven implication",atSeven[0],"ff 16=7");
 typed("retained S16four implication",atS[0],"ss 16=4");
 const previous=chain(atS[1]),previousNames=["_hD17","_hU17","_hR17","hDL18","hUL18","hRL18","_hDB18","_hUB18","hQ17"];
 ck("projection-paths","whole same previous9 tuple",previous.length,9);
 previousNames.forEach((n,i)=>{env[n]=previous[i];localTypes.push({name:n,type:previous[i],origin:"same hSeventh.2.2 at F16seven/S16four field"+(i+1)});});
 typed("D lower18",env.hDL18,"carry dd 18=0");typed("U lower18",env.hUL18,"carry uu 18=0");typed("R lower18",env.hRL18,"carry rr 18=1");
 const q17Rows=chain(env.hQ17,"∨").map(x=>chain(x));
 ck("projection-paths","both Q17 phases",q17Rows.length,2);
 typed("Q17 first value",q17Rows[0][0],"qq 17=17");
 typed("Q17 second value",q17Rows[1][0],"qq 17=18");
 ck("new-affine-consequence","each inherited Q17 value is at least17",[17>=17,18>=17],[true,true]);
 env.hQ17Large="17≤qq 17";
 ck("exact-indices","source names Q17 lower bound",proof.includes("have hQ17Large : 17≤qq 17"),true);
 const rooms=[
 {type:"0<19 ∧ 19+1<(U+3)",positive:19>0,bound:20<31,from:["27≤N","U=N+1"]},
 {type:"2≤19 ∧ 19<(U+3)",positive:19>=2,bound:19<31,from:["27≤N","U=N+1"]}
 ];
 rooms.forEach((r,i)=>{ck("room","supplier room positivity"+i,r.positive,true);ck("room","supplier room bound"+i,r.bound,true);});
 const maps=[];
 for(const [a,b]of [["dd","uu"],["uu","rr"],["rr","qq"]])for(const i of [18,19,20])maps.push("nextColumns "+a+" (U+3) "+i+"="+b+" "+i);
 for(const i of [18,19,20])maps.push("nextColumns qq (U+3) "+i+"=ss "+i);
 const calls={};
 function infer(arg,required,label){
  if(Object.hasOwn(env,arg))return{type:env[arg],evidence:"same inherited or conditional local fact"};
  if(arg==="19"||arg==="(U+3)")return{type:"Nat",evidence:"literal current index and SAME width"};
  if(arg==="⟨by decide,by omega⟩"){
   ck("room","exact supplier room "+label,rooms.some(x=>norm(x.type)===norm(required)),true);
   return{type:required,evidence:"retained27<=N,U=N+1; no extra caller"};
  }
  if(arg==="rfl"){
   ck("same-maps","exact SAME definitional map "+label,maps.some(x=>norm(x)===norm(required)),true);
   return{type:required,evidence:"literal nextColumns aliases at18/19/20"};
  }
  if(arg.startsWith("⟨")&&arg.endsWith("⟩")){
   const names=arg.slice(1,-1).split(",").map(x=>x.trim());
   ck("typed-applications","all conjunction facts present "+label,names.every(x=>Object.hasOwn(env,x)),true);
   return{type:names.map(x=>env[x]).join(" ∧ "),evidence:"complete conjunction of "+names.join(", ")};
  }
  const guardNatTerms=[19,20].flatMap(i=>["(ss "+i+")","(carry ss "+i+"+backCarry ss (U+4) "+(i+1)+")","(carry vv "+i+"+backCarry vv (U+4) "+(i+1)+")"]);
  if(guardNatTerms.includes(arg))return{type:"Nat",evidence:"exact SAME coefficient and actual lower/next-reflected inlet sums"};
  throw Error("Unknown actual term "+label+": "+arg);
 }
 function checkCall(key){
  const c=E.calls[key],sig=H.signature(files[c.file].raw,c.endpoint),binders=H.binders(sig.header,c.endpoint);
  let scope=proof;
  if(c.label){const at=proof.indexOf("have "+c.label+" :=");if(at<0)throw Error("Missing call label "+c.label);let stop=proof.indexOf("\n  have ",at+1);if(stop<0)stop=proof.length;scope=proof.slice(at,stop);}
  const name=c.name||c.module+"."+c.endpoint,call=readCall(scope,name,c.arity),sub={};
  ck("typed-applications",key+" full arity",binders.length,c.arity);
  ck("typed-applications",key+" all ordered arguments",call.args,c.args);
  if(c.label)ck("typed-applications",key+" complete labelled application",call.remaining.trim(),"");
  else{
   const ledgerCall=L.calls.find(x=>x.endpoint===name);
   ck("typed-applications",key+" ledger exact application",ledgerCall.arguments,c.args);
   ck("typed-applications",key+" no dangling arguments",key==="cases29"?/^\s*rcases hCases/.test(call.remaining):/^\s*have hGuardTwo/.test(call.remaining),true);
  }
  binders.forEach((b,i)=>{
   const required=X.subst(b.type,sub),arg=call.args[i],fact=infer(arg,required,key+"."+b.name);
   typed(key+" argument"+(i+1)+" "+b.name,fact.type,required);
   argumentRecords.push({call:key,index:i+1,binder:b.name,argument:arg,required_type:required,supplied_type:fact.type,evidence:fact.evidence});sub[b.name]=arg;
  });
  const result=X.subst(sig.result,sub);
  calls[key]={source:files[c.file].pin,endpoint:name,arity:c.arity,args:call.args,result};
  if(c.audit){
   const raw=files[c.audit].raw,starts=[...raw.matchAll(/^example\b/gm)].map(m=>m.index),blocks=starts.map((p,i)=>raw.slice(p,i+1<starts.length?starts[i+1]:raw.length));
   const q="P196.Direct196Nongrowth."+name,chosen=blocks.filter(x=>x.includes("exact "+q+" "));
   ck("imported-audit",key+" one matching full example",chosen.length,1);
   if(chosen.length!==1)throw Error("Supplier audit example selection "+key);
   const block=chosen[0],as=H.signature(block,"",true),ab=H.binders(as.header,"example");
   ck("imported-audit",key+" complete typed binders",ab,binders);typed(key+" full imported result",as.result,sig.result);
   const ac=readCall(block.slice(0,block.indexOf("\n#print axioms")<0?block.length:block.indexOf("\n#print axioms")),q,c.arity);
   ck("imported-audit",key+" all applied arguments",ac.args,binders.map(x=>x.name));
   ck("imported-audit",key+" fully qualified axiom query",raw.includes("#print axioms "+q),true);
  }
  return result;
 }
 const residue19=checkCall("residue19"),residue20=checkCall("residue20");
 typed("guard19 excludes only residue3",residue19,"(ss 19)%5≠3");
 typed("guard20 excludes only residue3",residue20,"(ss 20)%5≠3");
 const cases=checkCall("cases29"),branches=chain(cases,"∨");
 ck("supplier-results","all five physical alternatives retained",branches.length,5);
 const mainFields=chain(branches[0]),expectedMain=[
 "2≤dd 20","uu 19=9","rr 19=18","qq 19=17","ss 19=9",
 "backCarry uu (U+3) 19=0","backCarry uu (U+3) 20=0","backCarry rr (U+3) 20=1"
 ];
 ck("supplier-results","complete main8 tuple",mainFields.length,8);
 mainFields.forEach((x,i)=>typed("physical main field"+(i+1),x,expectedMain[i]));
 typed("S19eight alternative",branches[1],"ss 19=8");
 typed("conditional S19two alternative",branches[2],"qq 18=12 ∧ ss 19=2");
 typed("S19three alternative",branches[3],"ss 19=3");
 typed("S20eighteen alternative",branches[4],"ss 20=18");
 const twoFields=chain(branches[2]);env.hQ18=twoFields[0];env.hS2=twoFields[1];
 const lowOne=checkCall("lower11");env.hSL19=lowOne;
 typed("conditional same S19 lower one",lowOne,"carry ss 19=1");

 ck("exact-indices","full11 previous Q18 fact",norm(env.hQ18),norm("qq 18=12"));
 ck("exact-indices","full11 two-back Q17 bound",norm(env.hQ17Large),norm("17≤qq 17"));
 ck("exact-indices","full11 current lowerS19",norm(lowOne),norm("carry ss 19=1"));
 ck("exact-indices","source call uses Q17, not Q19",proof.includes("hQG rfl hQ18 hQ17Large"),true);
 const guardBlock=H.block(files.guardSource.raw,"DoubleLowGuard");
 const guardDef=guardBlock.slice(guardBlock.indexOf(":=")+2).split("\n\n/--")[0].trim();
 const expectedDef="a % 5 = 0 ∨ (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨ (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨ (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))";
 typed("exact inherited DoubleLowGuard definition",guardDef,expectedDef);
 const modBranches=[0,1,2,4].map(x=>(2%5)===x);
 ck("conditional-residue2","only the residue2 definition arm survives",modBranches,[false,false,true,false]);
 const guardTwo="(carry ss 19+backCarry ss (U+4) 20)=0 ∧ (carry vv 19+backCarry vv (U+4) 20)≤1";
 ck("conditional-residue2","literal guard specialization",proof.includes("simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hS2] using hGuard19"),true);
 ck("conditional-residue2","both specialized inlet facts displayed",proof.includes("(carry ss 19+backCarry ss (U+4) 20)=0 ∧")&&proof.includes("(carry vv 19+backCarry vv (U+4) 20)≤1"),true);
 ck("conditional-residue2","only first inlet zero used for contradiction",proof.includes("have hZero := hGuardTwo.1\n    omega"),true);
 ck("conditional-residue2","lower-one supplier is inside the conditional branch",proof.indexOf("obtain ⟨hQ18,hS2⟩ := hTwo")<proof.indexOf("have hSL19 :="),true);
 const certificates=[
 {name:"conditional-residue2-impossible",variables:["lowS19","nextBackS20","constant"],
  assumptions:[{kind:"eq-zero",coefficients:[1,0,-1],meaning:"derived lowerS19=1"},{kind:"eq-zero",coefficients:[-1,-1,0],meaning:"negative of same inlet sum=0"},{kind:"ge-zero",coefficients:[0,1,0],meaning:"next reflected carry is Nat"}],
  multipliers:[1,1,1],target:[0,0,-1],conclusion:"-1>=0 is impossible; no next reflected bit is fixed"},
 {name:"F20-lower-seven",variables:["F20","D20","constant"],
  assumptions:[{kind:"eq-zero",coefficients:[1,-1,-5],meaning:"D20+5=F20"},{kind:"ge-zero",coefficients:[0,1,-2],meaning:"main branch D20>=2"}],
  multipliers:[1,1],target:[1,0,-7],conclusion:"F20>=7"},
 {name:"F20-upper-nine",variables:["F20","D20","constant"],
  assumptions:[{kind:"eq-zero",coefficients:[-1,1,5],meaning:"D20+5=F20"},{kind:"ge-zero",coefficients:[0,-1,4],meaning:"inherited D20<=4"}],
  multipliers:[1,1],target:[-1,0,9],conclusion:"F20<=9"}
 ];
 for(const c of certificates){
  const sum=c.target.map((_,j)=>c.assumptions.reduce((a,r,i)=>a+c.multipliers[i]*r.coefficients[j],0));
  ck("new-affine-consequence",c.name+" exact signed coefficients",sum,c.target);
  ck("new-affine-consequence",c.name+" nonnegative inequality multipliers",c.assumptions.every((r,i)=>r.kind==="eq-zero"||c.multipliers[i]>=0),true);
 }
 const residueChecks=[{index:19,value:8},{index:19,value:3},{index:20,value:18}];
 residueChecks.forEach(x=>ck("residue3-elimination","S"+x.index+" value"+x.value+" has residue3",x.value%5,3));
 ck("residue3-elimination","two exact S19 contradictions",(proof.match(/hResidue19 \(by omega\)/g)||[]).length,2);
 ck("residue3-elimination","one exact S20 contradiction",(proof.match(/hResidue20 \(by omega\)/g)||[]).length,1);
 ck("supplier-results","all five cases explicitly split",proof.includes("rcases hCases with hMain | hEight | hTwo | hThree | hEighteen"),true);
 ck("supplier-results","entire physical main tuple unpacked",proof.includes("obtain ⟨hDLo,hU,hR,hQ,hS,hUB,hUBNext,hRBNext⟩ := hMain"),true);
 ck("supplier-results","all eleven actual fields assembled in order",proof.includes("exact ⟨by omega,by omega,hDLo,hD20Bound,hU,hR,hQ,hS,hUB,hUBNext,hRBNext⟩"),true);
 const actualFields=chain(newResult),expectedFields=chain(E.result);
 ck("supplier-results","actual new field count",actualFields.length,11);
 actualFields.forEach((x,i)=>typed("actual new field"+(i+1),x,expectedFields[i]));
 typed("main lowerD20 maps to result field3",mainFields[0],actualFields[2]);
 typed("inherited upperD20 maps to result field4",env.hD20Bound,actualFields[3]);
 mainFields.slice(1).forEach((x,i)=>typed("main exact correlated field"+(i+2),x,actualFields[i+4]));
 ck("typed-applications","complete29+11 supplier arguments",argumentRecords.filter(x=>["cases29","lower11"].includes(x.call)).length,40);
 ck("typed-applications","complete4+4 guard arguments",argumentRecords.filter(x=>["residue19","residue20"].includes(x.call)).length,8);
 ck("guard-source","all requested guards come from same inherited universal",guardInstances.map(x=>x.index),[19,20]);
 ck("guard-source","no new caller guards",bs.some(x=>/Guard|S19|S20/.test(x.type)),false);
 ck("free-ports","new result adds no M or K phase selector",/columnSum\s+[mk]|backCarry\s+(?:m|k)\b/.test(newResult),false);
 ck("free-ports","future reflectedD/U/R/Q21 not assigned",/backCarry\s+(?:dd|uu|rr|qq)[^∧]*\b21\s*=/.test(newResult),false);
 ck("free-ports","conditional D19four preserved",norm(dCond[0]),norm("dd 19=4"));
 ck("free-ports","only eleven specified correlations",actualFields.length,11);
 const fullAuditName=E.module+"."+E.endpoint;
 const auditProof=audit.slice(audit.indexOf(A.signature.header)+A.signature.header.length+2,audit.indexOf("\n#print axioms")).trim();
 const expectedAudit="by\n  intro "+E.original24.join(" ")+"\n  exact "+fullAuditName+" "+E.original24.join(" ");
 ck("actual-audit","complete universal24 application",auditProof,expectedAudit);
 ck("actual-audit","exact fully qualified query",audit.match(/^#print axioms .+$/gm),["#print axioms "+fullAuditName]);
 ck("actual-audit","one universal example",(audit.match(/^example\b/gm)||[]).length,1);
 ck("actual-audit","one source public",(source.match(/^theorem /gm)||[]).length,1);
 ck("actual-audit","source axiom query",source.match(/^#print axioms .+$/gm),["#print axioms "+E.endpoint]);
 ck("authority","parent selected source",PR.source,files.parentSource.pin);
 ck("authority","parent selected audit",PR.audit,files.parentAudit.pin);
 ck("authority","parent413/20 preserved",[PR.checks,PR.findings],[413,20]);
 ck("authority","parent complete report binding",PP.report.git_blob,files.parentReport.pin.git_blob);
 ck("authority","parent original qualification unchanged",PR.decision,"PASS_SOURCE_ONLY_TRANSPORT_WITH_PENDING_DEPENDENCY");
 const B=JSON.parse(files.upperBinding.raw),BP=JSON.parse(files.upperBindingRepro.raw);
 ck("authority","new separate Upper21 binding",B.decision,"PASS_NAMESPACE_SUCCESSOR_AND_PEER_BINDING");
 ck("authority","Upper21 supplement49/6",[B.checks,B.findings],[49,6]);
 ck("authority","Upper21 exact retained actual report",B.retained_actual_report.git_blob,files.parentReport.pin.git_blob);
 ck("authority","Upper21 supplement complete report binding",BP.report.git_blob,files.upperBinding.pin.git_blob);
 ck("authority","current generic source pin",files.supplierSource.pin.git_blob,E.authority.supplier.source);
 ck("authority","current generic audit pin",files.supplierAudit.pin.git_blob,E.authority.supplier.audit);
 ck("namespace","current generic source required opening",files.supplierSource.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"),true);
 ck("namespace","current generic audit required opening",files.supplierAudit.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"),true);
 const notice=JSON.parse(files.scopeNotice.raw);
 ck("pending-supplier","exact reported source blocker",notice.supplier_source,files.supplierSource.pin);
 ck("pending-supplier","generic proof remains outside this scope",E.authority.supplier.generic_scalar_reproof_here,false);
 ck("pending-supplier","no native failure claim",notice.native_failure,false);
 const AH=JSON.parse(files.history.raw),author=JSON.parse(files.authorReport.raw);
 ck("author-history","artifact-only failure produced no source",AH.failure.sourceProduced,false);
 ck("author-history","artifact-only failure not Lean failure",AH.lean_failure,false);
 ck("author-history","exact preserved artifact history",CR.artifact_history.git_blob,files.history.pin.git_blob);
 ck("author-history","all three recorded preparation corrections",AH.corrections.length,3);
 ck("author-history","original actual source unchanged",CR.author.source_corrections,0);
 ck("author-history","original actual audit unchanged",CR.author.audit_corrections,0);
 ck("author-history","author counts",[CR.author.checks,CR.author.findings],[196,16]);
 ck("author-history","complete original author report",CR.author.report.git_blob,files.authorReport.pin.git_blob);
 ck("author-history","no native claim",CR.native,0);
 const failed=checks.filter(x=>!x.ok);
 const findings=[
 {id:"scope",text:"Incremental actual24 transport only; closed a4d3 413/20 and its separate Upper2149/6 qualification are reused without replay."},
 {id:"domain",text:"The original24 typed domain, universal audit and all eight witnesses plus matchedStop are retained exactly."},
 {id:"inverse",text:"The complete source and expanded-audit inverses recover the whole a4d3 parent, retained as the explicit left conjunct."},
 {id:"namespaces",text:"The actual source/audit preserve their complete required namespace context. The current generic namespace successor is separately identified."},
 {id:"room",text:"Retained27<=N and U=N+1 provide the current19/next20 supplier room and guard indices19/20 internally."},
 {id:"frame",text:"All five new hExisting paths are independently traversed. The same19 frame supplies D/U/R nongrowth, Q growth and exact admissibility."},
 {id:"upper",text:"The D19four parent implication supplies D20+5=F20 and D20<=4 through the exact inherited projections."},
 {id:"previous",text:"The surviving F18four row supplies D18eleven. The prior column17 frame supplies the lowerD/U/R18 triple0/0/1."},
 {id:"cases29",text:"All29 supplier arguments preserve the actual18/19/20 maps and previous carry triple; all five physical alternatives are retained before exclusion."},
 {id:"guards",text:"Both guard applications use the unchanged SAME S/V universal at19/20. Their full4+4 arguments exclude residue3 only."},
 {id:"residue3",text:"S19eight, S19three and S20eighteen are removed by exact residues3 at their respective indices."},
 {id:"conditional2",text:"The S19two branch contains Q18twelve. Full11 uses Q17>=17, not Q19, together with the SAME growing map at18 to derive lowerS19one."},
 {id:"guard2",text:"Only in that branch, the exact DoubleLowGuard definition gives lowerS19+next-reflectedS20=0. Derived lowerS19one and Nat nonnegativity contradict this sum; no blanket residue2 prohibition is used."},
 {id:"range",text:"The retained main branch gives2<=D20<=4. Its inherited D20+5=F20 equation gives7<=F20<=9 by two recorded affine consequences."},
 {id:"ports",text:"The complete result retains U19/R19/Q19/S19=9/18/17/9 and U-back19/U-back20/R-back20=0/0/1 as one correlated tuple."},
 {id:"free",text:"No additional M phase, K alternative or later reflectedD/U/R/Q21 value is selected. The D19three parent remains unchanged."},
 {id:"audit",text:"The full universal24 example applies every original argument and retains the fully qualified axiom query."},
 {id:"supplier-pending",text:"Support388 owns the full29/11 generic proof review. The reported16<=Q to10<=Q proof-term weakening needs its exact successor; this receipt is conditional on that dependency, not generic elaboration."},
 {id:"history",text:"The author preflight failure concerned missing raw-wrapper metadata before source production. Its complete history is retained; it is not a native or Lean failure."},
 {id:"qualification",text:"This review does not execute Lean, replay prior suites, alter actual sources, claim native acceptance, or establish actual-orbit realization."}
 ];
 return {
 schema:"p196-d72c-independent-actual24-review-v1",decision:failed.length?"FAIL":"PASS_SOURCE_ONLY_TRANSPORT_WITH_PENDING_SUPPLIER",
 module:E.module,endpoint:E.endpoint,source:files.source.pin,audit:files.audit.pin,
 checks:checks.length,findings:findings.length,failed_checks:failed.length,
 original_arguments:24,new_supplier_arguments:40,new_guard_arguments:8,
 check_records:checks,findings_detail:findings,argument_records:argumentRecords,calls,
 projection_records:projectionRecords,local_types:localTypes,room_records:rooms,guard_instances:guardInstances,
 specialized_guard2:guardTwo,new_local_affine_certificates:certificates,residue_checks:residueChecks,
 reused:E.authority,supplier_qualification:notice,candidate_history:files.history.pin,
 source_mutations:0,audit_mutations:0,
 activity:{native:0,host:0,activation:0,refs:0,old_review_replays:0,generic_scalar_reproofs:0,author_builder_replays:0},
 qualification:"Actual24 mathematical/API transport with the exact public29/11 interfaces. Generic proof-term successor and independent supplier review remain pending; no imported elaboration or native status is promoted."
 };
}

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


function reviewBoundedUNinth(input){
 const checks=[],findings=[],norm=x=>x.replace(/\s+/g,""),json=x=>JSON.stringify(x,null,2)+"\n";
 function ck(name,ok,evidence=null){if(!ok)throw Error(name);checks.push({name,pass:true,evidence});}
 function eq(name,a,b){ck(name,a===b,{actual:typeof a==="string"&&a.length>400?U.pin(a):a,expected:typeof b==="string"&&b.length>400?U.pin(b):b});}
 function same(name,a,b){eq(name,norm(X.strip(a)),norm(X.strip(b)));}
 function has(name,s,t){ck(name,s.includes(t),t.length>400?U.pin(t):t);}
 function once(name,s,t){eq(name,s.split(t).length-1,1);}
 function pin(name,raw,wanted){const p=U.pin(raw);for(const k of ["bytes","sha256","git_blob"])eq(name+" "+k,p[k],wanted[k]);return p;}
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

 const c={};for(const[k,v]of Object.entries(input.current)){pin("Complete current "+k,v.raw,v.pin);c[k]=v.raw;}
 const source=c.source,audit=c.audit,meta=JSON.parse(c.metadata),delta=JSON.parse(c.edits),ai=JSON.parse(c.author_input);
 eq("Fixed new source",U.pin(source).git_blob,"baafd246d705251765a5e45f8f174ef5e0b1237d");
 eq("Fixed new audit",U.pin(audit).git_blob,"6313744cfc72286e302e393df41064527c40c35c");
 eq("Current status",meta.status,"SOURCE_ONLY_UNCOMPILED");
 eq("Exact module",meta.module,"P196.Direct196Nongrowth.GroupThreeUNineFuture");
 pin("Metadata source",source,meta.source);pin("Metadata audit",audit,meta.audit);
 eq("Three complete source authorities",ai.dependencies.length,3);
 const dep={};for(const d of ai.dependencies){pin("Complete authority "+d.role,d.raw,d.pin);dep[d.role]=d.raw;}
 eq("Metadata exact source dependencies",JSON.stringify(meta.dependencies),JSON.stringify(ai.dependencies.map(d=>({role:d.role,...d.pin}))));
 const old=dep["immutable scalar predecessor"],foundation=dep.Foundation,donor=dep["literal primitive helper source"];
 eq("Immutable scalar predecessor",U.pin(old).git_blob,"82703c7de8e4b7a91d151df3e606d46c447ad382");
 eq("Actual Foundation source",U.pin(foundation).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("Primitive donor source",U.pin(donor).git_blob,"066e8fe4d6baf01518d0b9e0a78f5439351d70e7");
 for(const[k,v]of Object.entries(input.baseline))pin("Baseline "+k,v.raw,v.pin);
 const oldAudit=input.baseline.audit.raw,oldMeta=JSON.parse(input.baseline.metadata.raw);
 eq("Old full5 audit fixed",input.baseline.audit.pin.git_blob,"4416677d99e58693910babae503110d01181c934");
 eq("Old complete metadata fixed",input.baseline.metadata.pin.git_blob,"59643db4a73c15827b30d11729e96dea757294da");
 for(const[k,v]of Object.entries(input.reused))pin("Reused "+k,v.raw,v.pin);
 const peer=JSON.parse(input.reused.report.raw),repro=JSON.parse(input.reused.reproduction.raw);
 eq("Scalar peer exact",input.reused.report.pin.git_blob,"7c3b781faf272daf5480b2249c3d1b2814757739");
 eq("Old peer checks reused",peer.checks,227);eq("Old peer findings reused",peer.findings,15);
 eq("Peer source exact",peer.sourcePins.Source.git_blob,U.pin(old).git_blob);
 eq("Peer audit exact",peer.sourcePins.Audit.git_blob,U.pin(oldAudit).git_blob);
 eq("Reproduction binds exact old peer",repro.report.git_blob,input.reused.report.pin.git_blob);
 const name="u_eight_prefix_bounded_ninth_forces_thirteen",oldName="u_nine_prefix_forces_thirteen";
 const nd=block(source,name),od=block(old,oldName),sig=signature(source,name),osig=signature(old,oldName);
 eq("Old whole full5 declaration literal",block(source,oldName),od);
 eq("Old whole metadata endpoint literal",JSON.stringify(meta.endpoints[0]),JSON.stringify(oldMeta.endpoints[0]));
 eq("Old entire imported audit literal prefix",audit.slice(0,oldAudit.length),oldAudit);
 eq("Exactly two public endpoints",(source.match(/^theorem /gm)||[]).length,2);
 eq("Exactly six existing private helpers",(source.match(/^private theorem /gm)||[]).length,6);
 const helperNames=["back_bit","back_step","back_high","back_small","growing_balance","nongrowing_balance"];
 for(const n of helperNames)eq("Exact unchanged private helper "+n,block(source,n),block(old,n));
 pin("Declared delta predecessor",old,delta.predecessor);
 const expectedEdits=[
 ["theorem "+oldName,"theorem "+name],
 ["(hp : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8] = [2, 15, 11, 3, 14, 8, 6, 9, 12]) :","(hp : [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7] = [2, 15, 11, 3, 14, 8, 6, 9])\n    (h8lo : 10 ≤ u 8) (h8hi : u 8 ≤ 13) :"],
 ["  have hu8 : u 8 = 12 := by\n    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp\n    exact he\n",""],
 ["    rw [hu8, hul8]","    rw [hul8]\n    omega"],
 ["  have hr8 : r 8 = 4 + backCarry u L 9 := by","  have hr8 : r 8 + 20 = 2 * u 8 + backCarry u L 9 := by"],
 ["    rw [hu8, hul9, hub8, hul8] at he","    rw [hul9, hub8, hul8] at he"]
 ];
 eq("Exactly six documented declaration edits",JSON.stringify(delta.changes),JSON.stringify(expectedEdits));
 let forward=od;for(const[i,e]of expectedEdits.entries()){once("Unique exact declaration edit "+i,forward,e[0]);forward=forward.replace(e[0],e[1]);}
 eq("Whole new declaration from exact six edits",forward,nd);
 let inv=nd;for(let i=expectedEdits.length-1;i>=0;i--){const[a,b]=expectedEdits[i];if(b){once("Unique exact inverse edit "+i,inv,b);inv=inv.replace(b,a);}else{const anchor="  have hul0 : carry u 0 = 0 := rfl\n";once("Only removed coefficient restore anchor",inv,anchor);inv=inv.replace(anchor,a+anchor);}}
 eq("Complete new-declaration inverse",inv,od);
 const docAdd=" The second endpoint weakens the ninth coefficient12 to the full interval10..13 while retaining the original endpoint literally.";
 once("Single declared documentation addition",source,docAdd);
 once("Single new declaration insertion",source,nd+"\n\n");
 once("Single new print insertion",source,"#print axioms "+name+"\n");
 const sourceInverse=source.replace(docAdd,"").replace(nd+"\n\n","").replace("#print axioms "+name+"\n","");
 eq("Whole source inverse including helper/options/imports",sourceInverse,old);
 eq("Both public result types byte-identical",sig.result,osig.result);
 const names=["u","L","hu","hL","hp","h8lo","h8hi"];
 eq("All seven explicit arguments",U.args(sig.header,name).join("|"),names.join("|"));
 const bs=binders(sig.header,name),ob=binders(osig.header,oldName);
 const expectedTypes=["Nat → Nat","Nat","Admissible L u","9≤L","[u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7]=[2,15,11,3,14,8,6,9]","10≤u 8","u 8≤13"];
 bs.forEach((b,i)=>same("New full7 premise "+b.name,b.type,expectedTypes[i]));
 for(let i=0;i<4;i++)eq("Original caller type literal "+bs[i].name,bs[i].type,ob[i].type);
 ck("Fixed ninth coefficient removed from new theorem",!/\bhu8\b/.test(nd));
 ck("No hidden old fixed ninth value in new type",!sig.binders.includes("u 8 = 12"));
 const newPrefix=[2,15,11,3,14,8,6,9],oldPrefix=[...newPrefix,12];
 eq("Retained first8 vector",JSON.stringify(oldPrefix.slice(0,8)),JSON.stringify(newPrefix));
 const returnTail=sig.result.replace(/^let r := nextColumns u L\s+let q := nextColumns r L\s+/,"");
 ck("Both exact SAME return lets parsed",returnTail!==sig.result);
 const fields=chain(returnTail);
 const wantFields=["carry u L=0","nextWidth u L=L","Admissible L r","carry r L=0","nextWidth r L=L","Admissible L q","carry q L=1","nextWidth q L=L+1","[q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[11,2,7,16,17,15,7]","nextColumns q L 6=13"];
 eq("Complete correlated ten-field conclusion",fields.length,10);
 fields.forEach((f,i)=>same("Result field "+(i+1),f,wantFields[i]));
 const oldMarker="  have hul9 : carry u 9 = 1 := by",rMarker="  have hr8 :",endMarker="  have hub9 :=";
 const oldPrefixBlock=od.slice(od.indexOf("  let r :="),od.indexOf(oldMarker));
 const expectedPrefix=oldPrefixBlock.replace(expectedEdits[2][0],"");
 eq("All first8 extraction/low-carry proof bytes literal",nd.slice(nd.indexOf("  let r :="),nd.indexOf(oldMarker)),expectedPrefix);
 const u9Block=nd.slice(nd.indexOf(oldMarker),nd.indexOf("  have hub8 :"));
 eq("Complete new carry9 proof",u9Block,"  have hul9 : carry u 9 = 1 := by\n    change (u 8 + carry u 8) / 10 = 1\n    rw [hul8]\n    omega\n");
 const newR8=nd.slice(nd.indexOf(rMarker),nd.indexOf(endMarker)),oldR8=od.slice(od.indexOf(rMarker),od.indexOf(endMarker));
 eq("Only two edits in R8 equation proof",newR8,oldR8.replace(expectedEdits[4][0],expectedEdits[4][1]).replace(expectedEdits[5][0],expectedEdits[5][1]));
 eq("Entire middle proof between carry9 and R8 literal",nd.slice(nd.indexOf("  have hub8 :"),nd.indexOf(rMarker)),od.slice(od.indexOf("  have hub8 :"),od.indexOf(rMarker)));
 eq("Whole remaining R/Q/S proof literal",nd.slice(nd.indexOf(endMarker)),od.slice(od.indexOf(endMarker)));

 const helperSig=n=>signature(block(source,n).replace(/^private theorem /,"theorem "),n);
 same("Exact inherited NG balance contract",helperSig("nongrowing_balance").result,
   "nextColumns q L i+10*(carry q(i+1)+backCarry q L i)=2*q i+carry q i+backCarry q L(i+1)");
 same("Exact inherited high coefficient carry result",helperSig("back_high").result,"backCarry q L i=1");
 same("Exact inherited high coefficient premise",binders(helperSig("back_high").header,"back_high").find(x=>x.name==="hHigh").type,"10≤q i");
 same("Exact inherited small coefficient carry result",helperSig("back_small").result,"backCarry q L i=0");
 same("Exact inherited small coefficient premise",binders(helperSig("back_small").header,"back_small").find(x=>x.name==="hSmall").type,"q i≤8");
 has("Reflected carry bit is actual admissible carry",block(source,"back_bit"),"carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)");
 has("New high reflected U carry uses h8lo",nd,"have hub8 : backCarry u L 8 = 1 :=\n    back_high u L 8 hu (by omega) (by omega)");
 has("SAME original low carry8 remains zero",nd,"have hul8 : carry u 8 = 0 := by\n    change (u 7 + carry u 7) / 10 = 0\n    rw [hu7, hul7]");
 has("New R8 uses exact actual NG column8",newR8,"have he := nongrowing_balance u L 8 hu (by omega) hung");
 has("Literal normalized low/reflected indices",newR8,"change r 8 + 10 * (carry u 9 + backCarry u L 8) =\n      2 * u 8 + carry u 8 + backCarry u L 9 at he");
 has("Actual low1 reflected1 low0 substitution",newR8,"rw [hul9, hub8, hul8] at he\n    omega");
 has("Free back9 retained as bounded bit",nd,"have hub9 := back_bit u L 9 hu");
 has("Only sufficient R8 bound consumed downstream",nd,"have hr8Small : r 8 ≤ 8 := by omega\n  have hrb8 : backCarry r L 8 = 0 :=\n    back_small r L 8 hr (by omega) hr8Small");
 ck("No zero or one chosen for free U-back9",!/\bbackCarry u L 9\s*=\s*[01]\b/.test(nd));
 const interval={
   U8:{lower:10,upper:13},
   lowU8:0,lowU9:1,backU8:1,
   backU9:{lower:0,upper:1},
   R8:{slopeU:2,slopeBack:1,constant:-20,lower:0,upper:7}
 };
 eq("Uniform quotient lower floor",Math.floor(interval.U8.lower/10),1);
 eq("Uniform quotient upper floor",Math.floor(interval.U8.upper/10),1);
 ck("Every integer in input interval has quotient1",interval.U8.lower>=10&&interval.U8.upper<20);
 eq("NG carry contribution",10*(interval.lowU9+interval.backU8),20);
 eq("Uniform R8 lower bound",2*interval.U8.lower+interval.backU9.lower-20,interval.R8.lower);
 eq("Uniform R8 upper bound",2*interval.U8.upper+interval.backU9.upper-20,interval.R8.upper);
 ck("R8 upper bound implies inherited small carry premise",interval.R8.upper<=8);
 ck("R8 affine result stays natural",interval.R8.lower>=0);
 ck("All specialized indices interior from original nine-room",8<9&&7<9&&6<9);
 ck("Exact old coefficient12 belongs to broadened domain",10<=12&&12<=13);
 eq("Old R8 equation is exact special case",2*12-20,4);
 has("R back7 zero follows SAME ninth-row bound",nd,"have hrb7 : backCarry r L 7 = 0 := by\n    have he := back_step r L 7 hr (by omega)\n    rw [hr7, hrb8] at he\n    exact he");
 has("Final growing column6 reuses unchanged frame",nd,"have hs6 : nextColumns q L 6 = 13 := by\n    have he := growing_balance q L 6 hq (by omega) (by omega) hqg");
 has("Final complete tuple remains literal",nd,"exact ⟨hung, hwu, hr, hrng, hwr, hq, hqg, hwq,\n    by rw [hq0, hq1, hq2, hq3, hq4, hq5, hq6], hs6⟩");
 eq("Author full2 endpoint inventory",ai.endpoints.map(x=>x.name).join("|"),[oldName,name].join("|"));
 eq("Author full7 declaration exact",ai.endpoints[1].declaration,nd);
 const oldAuthor=ai.endpoints[0].declaration;
 eq("Author baseline declaration includes all six helpers literally",oldAuthor,source.slice(source.indexOf("private theorem back_bit"),source.indexOf("theorem "+name)).trimEnd());
 eq("Full2 metadata count",meta.endpoints.length,2);
 const starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
 eq("Exactly two complete imported examples",starts.length,2);
 eq("Both audit axiom requests",(audit.match(/^#print axioms /gm)||[]).length,2);
 eq("Both source axiom requests",(source.match(/^#print axioms /gm)||[]).length,2);
 const ep=[];
 for(const[i,n,args]of [[0,oldName,["u","L","hu","hL","hp"]],[1,name,names]]){
   const s=signature(source,n),m=meta.endpoints[i],a=audit.slice(starts[i],i+1<starts.length?starts[i+1]:audit.length),as=signature(a,"",true);
   eq("Full endpoint name "+i,m.name,n);
   eq("Full endpoint arity "+n,m.arity,args.length);
   eq("Exact metadata names "+n,m.arguments.join("|"),args.join("|"));
   eq("Complete metadata header with return lets "+n,m.header,s.header);
   eq("Complete metadata result "+n,m.return_type,s.result);
   same("Complete imported caller "+n,as.binders,s.binders);
   same("Complete imported let-bound result "+n,as.result,s.result);
   has("Literal all-argument audit application "+n,a,"exact "+meta.module+"."+n+" "+args.join(" "));
   has("Exact imported axiom request "+n,a,"#print axioms "+meta.module+"."+n);
   has("Exact source axiom request "+n,source,"#print axioms "+n);
   ep.push({name:n,arity:args.length,arguments:args,complete_public_header:s.header,complete_literal_audit:a.trimEnd()+"\n"});
 }
 eq("Only exact Foundation import",(source.match(/^import .*$/gm)||[]).join("\n"),"import P196.Foundations.LychrelDigitSums");
 eq("Metadata only exact Foundation import",meta.imports.join("|"),"P196.Foundations.LychrelDigitSums");
 has("All primitive lexical namespaces available",source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 has("All audit lexical namespaces available",audit,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 for(const o of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has("Unchanged option "+o,source,o);
 ck("No proof trust bypass",!/\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(nd));
 ck("No actual196 assertion in new public type",!/\b(196|Canonical|Palindrome|Selected|FullProfiledRun)\b/.test(sig.header));
 ck("No altered prior module or imported proof",sourceInverse===old&&audit.startsWith(oldAudit));
 const texts=[
  "The original full5 declaration, six local helper bodies, full5 imported audit, and metadata contract are preserved literally.",
  "The added full7 replaces fixed U8=12 by the first eight exact entries plus 10<=U8<=13, retaining the original admissibility and width>=9 premises.",
  "Both endpoint results are byte-identical, including SAME let-bound R and Q, all three clocks, both same-width states, the growing Q width, seven Q coefficients, and next-column6=13.",
  "The complete new declaration has an exact six-edit forward and inverse mapping to the reviewed scalar; the whole source inverse additionally accounts only for one documentation sentence and one axiom request.",
  "The first eight coefficient extractions and low-carry derivation are literal. In particular the existing carry U8=0 remains available.",
  "The new interval lies inside [10,19], so actual carry U9=(U8+0)/10=1. The unchanged reflected high-carry lemma needs only U8>=10.",
  "The actual nongrowth column8 identity is R8+20=2*U8+backCarry U L9. Both outgoing carry contributions and every index are explicit.",
  "The reflected carry at9 remains free in [0,1]. Uniform affine interval reasoning gives 0<=R8<=7, which supplies the existing R8<=8 premise without a new census.",
  "The entire remaining proof from the back9 bit bound through R/Q carries and growing output6 is literal to the independently reviewed full5.",
  "All specialized positions are interior under the original width>=9 hypothesis. No future Q premise or extra width requirement is added.",
  "The exact U8=12 specialization gives R8=4+backU9, matching the original supplier; the old theorem remains available under its original name.",
  "Both complete literal audits preserve the let-bound returns and all explicit applications; private helper visibility and the physical Foundation import are bound.",
  "The prior227/15 scalar review is reused by exact full report and reproduction identity. No author builder, old scalar enumeration, graph, or model search is executed.",
  "The finite interval analysis proves only the new scalar implication. It makes no global word-realizability, actual196 occurrence, or unrequested branch-exclusion claim.",
  "No source or audit correction was required in this review. Native compilation and actual imported-audit validation remain pending."
 ];
 texts.forEach((text,i)=>findings.push({id:i+1,text}));
 const report={
   schema:"p196-bounded-u-ninth-independent-delta-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
   checks_passed:checks.length,findings_count:findings.length,
   candidate:Object.fromEntries(Object.entries(input.current).map(([k,v])=>[k,v.pin])),
   predecessor:U.pin(old),full_endpoints:ep,complete_result_fields:fields,
   exact_declaration_edits:expectedEdits,whole_source_inverse_verified:true,
   analytic_interval:interval,
   reused_authorities:Object.fromEntries(Object.entries(input.reused).map(([k,v])=>[k,v.pin])),
   baseline_artifacts:Object.fromEntries(Object.entries(input.baseline).map(([k,v])=>[k,v.pin])),
   checks,findings,reviewer_history:input.history||[],
   operations:{author_builder:0,author_checker:0,old_review_suites:0,old_census:0,graph:0,model_search:0,host:0,native:0,provider_original:0,activation:0,refs:0,source_corrections:0,audit_corrections:0}
 };
 return{report:json(report),checks:checks.length,findings:findings.length};
}

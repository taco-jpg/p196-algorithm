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

const PINNED_INPUTS={
  "source": {
    "bytes": 7024,
    "sha256": "0ad503a82557941676cb3a4e2d7703b9af9d60021c523c4077d77421389c6423",
    "git_blob": "4c06956de64f2846ccc65edc4650142b3ade93c8"
  },
  "audit": {
    "bytes": 3546,
    "sha256": "ba6c23a6a902f5ef21a48d9aebec9a83be246ce96b895d5db0b5496ae9d974bc",
    "git_blob": "f665a7f12c7e191177409890b050bac7ba0eed4a"
  },
  "metadata": {
    "bytes": 7707,
    "sha256": "87036e02d6b1720dc30a7eab9d8d24df1eb87aa8000f9be391f9ba02fb4018cc",
    "git_blob": "7357f9156f03ef6d4a471dc3a25a6b6b4895c2b0"
  },
  "authorInput": {
    "bytes": 46179,
    "sha256": "29640239bbccd308dea41de747f1031ec3d1b2fc3b861c55c8abd2ee947e6216",
    "git_blob": "2d8eb2dd74f82ec980ac3fe14e3203f31141f2f4"
  },
  "repro": {
    "bytes": 2436,
    "sha256": "b893a332b000e92c3f2aca2d2630f9de14f08cb7b11ea7df999f3eaa71c460d0",
    "git_blob": "1325a97bd142f6776a556d37ae02bc8c91c7995d"
  },
  "parentSource": {
    "bytes": 3146,
    "sha256": "17f13a42f474ff80d89688291471c775bf68381b83c8694a477df7271665b999",
    "git_blob": "51510c099d746ceeb37d9cc6655bb46d727808a2"
  },
  "parentAudit": {
    "bytes": 1079,
    "sha256": "9a263c1e15681a953dbe43a2aaab61d185bbfd03c8e476a88a0e712ce33e7677",
    "git_blob": "4b80d780d9f933780ab6a10d2f88ba2ce6ae60cf"
  },
  "highSource": {
    "bytes": 7417,
    "sha256": "20fb9fb72b0d8f8b39f7a1ddb26695c59af7675b919356254543533f21fcd219",
    "git_blob": "4a66419e980c81329c1e1f140f9331bfd0e1d482"
  },
  "wrapSource": {
    "bytes": 9104,
    "sha256": "135d17b5250bdae8194552637e35d5d9d7bf7abc88d62f43fdb45b84670e62e7",
    "git_blob": "408b92a0c239bf93a3a87af014d855afae1a964d"
  },
  "tenSource": {
    "bytes": 6308,
    "sha256": "cbf9e3570055a3081908e705037670a4620eee8546bb1d77eac6544e2eaca2b9",
    "git_blob": "8936ce96f01982bb6460738f0946a756955d879d"
  },
  "parentReview": {
    "bytes": 3060,
    "sha256": "c17f43c4ad817433c51efb5898872f8abb439f5e6e73b2fc2bdfae7f7d98ad40",
    "git_blob": "d3b75e9934b28cecd2c268012ff40067ef32573d"
  },
  "highReview": {
    "bytes": 3469,
    "sha256": "7ee0fa8ae19f03323d99add524db05864b38006a72c60ae3f2d728af18b33c0e",
    "git_blob": "2919b29085ffa6324115ad5ca110ff2a73fa815a"
  },
  "wrapReview": {
    "bytes": 4108,
    "sha256": "295f2d19d5df1c3de24297de7a64dc3f861c97a97a2bbf342d6dd4bb5bdd65da",
    "git_blob": "4749347ea8fecde43244b3482869135b91f7e423"
  },
  "tenReview": {
    "bytes": 3431,
    "sha256": "c6c69945c94ab6602e8d2f0573821c1a4e7f3c2b0e5a01f9fc6b0eca341348eb",
    "git_blob": "351a78175a95eb81ae0c88abc633ce6cd7a4bc44"
  }
};

function reviewJointResidual(input){
 const raw=k=>input.files[k].raw,norm=s=>s.replace(/\s+/g,""),checks=[],findings=[],contracts=[],evidence={};
 const ck=(id,b,d)=>{if(!b)throw Error("REVIEW_FAILED "+id+(d?" "+JSON.stringify(d):""));checks.push({id,status:"PASS"});};
 const eq=(id,a,b)=>ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const has=(id,s,t)=>ck(id,norm(s).includes(norm(t)),t);
 function conjs(t,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(t,"∧");out.push(X.strip(p[0]));t=p[1];}out.push(X.strip(t));return out;}
 const arrow=t=>X.split(X.strip(t),"→"),sig=(s,n)=>H.signature(s,n),dec=(s,n)=>H.block(s,n);
 function once(s,t,label){eq(label+".occurrences",s.split(t).length-1,1);return s.replace(t,"");}
 for(const[k,p]of Object.entries(PINNED_INPUTS)){eq("input."+k,U.pin(raw(k)),p);eq("descriptor."+k,input.files[k].pin,p);}
 const s=raw("source"),a=raw("audit"),meta=JSON.parse(raw("metadata")),author=JSON.parse(raw("authorInput"));
 const parentName="actual_seventh_residual_constraints",newName="actual_seventh_joint_residual_constraints";
 const p=sig(raw("parentSource"),parentName),z=sig(s,newName),pb=H.binders(p.header,parentName),zb=H.binders(z.header,newName);
 eq("source.current",U.pin(s).git_blob,"4c06956de64f2846ccc65edc4650142b3ade93c8");eq("audit.current",U.pin(a).git_blob,"f665a7f12c7e191177409890b050bac7ba0eed4a");
 eq("public.inventory",[...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[parentName,newName]);
 eq("old.public.literal",dec(s,parentName),dec(raw("parentSource"),parentName));
 eq("old.audit.literal",a.slice(0,raw("parentAudit").length),raw("parentAudit"));
 eq("new.original8.domain",zb,pb);eq("new.arity",zb.length,8);
 eq("author.parent.source",author.parentSource,raw("parentSource"));eq("author.parent.audit",author.parentAudit,raw("parentAudit"));
 eq("author.new.declaration",dec(s,newName),author.endpoints[0].declaration.trimEnd());
 const extraImports=["P196.Direct196Nongrowth.GroupThreeSevenHighActual","P196.Direct196Nongrowth.GroupThreeCutEightActualFourFollowing","P196.Direct196Nongrowth.GroupThreeSevenTenElevenActual"];
 eq("metadata.imports",meta.additional_imports,extraImports);eq("author.imports",author.additionalImports,extraImports);
 let inverse=s;
 for(const im of extraImports)inverse=once(inverse,"import "+im+"\n","inverse.import."+im);
 inverse=once(inverse,dec(s,newName)+"\n\n#print axioms "+newName+"\n\n","inverse.new.public");
 eq("whole.source.inverse",inverse,raw("parentSource"));
 const oldImports=[...raw("parentSource").matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 eq("complete.imports",[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),extraImports.concat(oldImports));
 for(const line of ["set_option autoImplicit false","set_option Elab.async false","open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization","open Direct196Nongrowth"])has("scope."+line,s,line);
 ck("no.new.private",!/^private /m.test(s));
 ck("no.untrusted.proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s));
 const sourceRoles=["parentSource","parentAudit","highSource","wrapSource","tenSource"];
 eq("author.dependencies",author.dependencies.length,sourceRoles.length);
 for(let i=0;i<sourceRoles.length;i++){eq("author.raw."+i,author.dependencies[i].raw,raw(sourceRoles[i]));eq("author.pin."+i,author.dependencies[i].pin,U.pin(raw(sourceRoles[i])));}
 const rParent=JSON.parse(raw("parentReview")),rHigh=JSON.parse(raw("highReview")),rWrap=JSON.parse(raw("wrapReview")),rTen=JSON.parse(raw("tenReview"));
 eq("prior.parent.identity",rParent.candidate.short_source,U.pin(raw("parentSource")).git_blob);
 eq("prior.parent.audit",rParent.candidate.short_audit,U.pin(raw("parentAudit")).git_blob);
 eq("prior.high.identity",rHigh.candidate.actual_source.git_blob,U.pin(raw("highSource")).git_blob);
 eq("prior.wrap.identity",rWrap.candidate.actual_source,U.pin(raw("wrapSource")).git_blob);
 eq("prior.ten.identity",rTen.candidate.actual_source,U.pin(raw("tenSource")).git_blob);
 eq("prior.review.counts",[rParent.checks,rHigh.checks,rWrap.checks,rTen.checks],[204,324,667,1332]);
 const ex=a.split(/(?=^example\b)/m).slice(1);
 eq("audit.count",ex.length,2);eq("metadata.count",meta.endpoints.length,2);
 for(let i=0;i<2;i++){
  const name=[parentName,newName][i],zz=sig(s,name),bb=H.binders(zz.header,name),az=H.signature(ex[i],"",true),e=meta.endpoints[i];
  eq("audit.domain."+i,norm(az.binders),norm(zz.binders));eq("audit.result."+i,norm(az.result),norm(zz.result));
  eq("metadata.name."+i,e.name,name);eq("metadata.arity."+i,e.arity,8);eq("metadata.arguments."+i,e.arguments,bb.map(x=>x.name));eq("metadata.header."+i,norm(e.header),norm(zz.header));eq("metadata.result."+i,norm(e.return_type),norm(zz.result));
  const fq=meta.module+"."+name,args="t W f ht hf hRoom hPrefix hPal";
  has("audit.all8."+i,ex[i],"exact "+fq+" "+args);has("audit.axioms."+i,ex[i],"#print axioms "+fq);
  contracts.push({name:fq,arity:8,complete_header:zz.header.trim(),arguments:bb,complete_imported_audit:ex[i].trim()});
 }
 const fields=conjs(z.result,5),hHigh=sig(raw("highSource"),"actual_high_seventh_following_six_fifteen_excluded"),hExtra=sig(raw("highSource"),"actual_high_extra_following_excluded"),hWrap=sig(raw("wrapSource"),"actual_tenth_eighth_following_wrap_restrictions"),hTen=sig(raw("tenSource"),"actual_seventh_ten_eleven_correlated_guards");
 eq("new.entire.parent.first",norm(fields[0]),norm(p.result));
 const common=arrow(fields[1]),extra=fields[2],nine=arrow(fields[3]),ten=arrow(fields[4]);
 eq("high.guard",norm(common[0]),norm(H.binders(hHigh.header,"actual_high_seventh_following_six_fifteen_excluded").find(b=>b.name==="hHigh").type));
 eq("high.same.pal",norm(arrow(hHigh.result)[0]),norm(zb.find(b=>b.name==="hPal").type));
 eq("high.complete.result",norm(common[1]),norm(arrow(hHigh.result)[1]));
 eq("high.extra.same.pal",norm(arrow(hExtra.result)[0]),norm(zb.find(b=>b.name==="hPal").type));
 eq("high.extra.complete.result",norm(extra),norm(arrow(hExtra.result)[1]));
 const branches=[
 ["high","highSource","actual_high_seventh_following_six_fifteen_excluded",8,"t W f ht hf hRoom hPrefix hHigh hPal"],
 ["extra","highSource","actual_high_extra_following_excluded",7,"t W f ht hf hRoom hPrefix hPal"],
 ["wrap","wrapSource","actual_tenth_eighth_following_wrap_restrictions",7,"t W f ht hf hRoom hPrefixEight"],
 ["ten","tenSource","actual_seventh_ten_eleven_correlated_guards",8,"t W f ht hf hRoom hPrefix hExit hPal"]
 ];
 const newBody=dec(s,newName);
 for(const[id,key,name,arity,args]of branches){
  const zz=sig(raw(key),name),bb=H.binders(zz.header,name);
  eq("supplier."+id+".arity",bb.length,arity);
  eq("supplier."+id+".same.first6",bb.slice(0,6).map(x=>({name:x.name,type:norm(x.type)})),zb.slice(0,6).map(x=>({name:x.name,type:norm(x.type)})));
  if(id!=="wrap")eq("supplier."+id+".same.prefix",norm(bb[6].type),norm(zb[6].type));
  has("supplier."+id+".complete.call",newBody,name+" "+args);
  eq("supplier."+id+".applied.count",H.words(args).length,arity+(id==="wrap"?0:1));
  ck("supplier."+id+".public",new RegExp("^theorem "+name+"\\b","m").test(raw(key)));
 }
 has("parent.same.full8",newBody,"actual_seventh_residual_constraints t W f ht hf hRoom hPrefix hPal");
 eq("parent.full8.application",H.words("t W f ht hf hRoom hPrefix hPal").length,pb.length);
 has("tuple.outer.order",newBody,"refine ⟨hParent,hCommon,hExtra,?_,?_⟩");
 eq("nine.guard.F7",norm(nine[0]),norm("columnSum f W 7=9"));
 const nineInner=arrow(nine[1]);eq("nine.guard.F8",norm(nineInner[0]),norm("columnSum f W 8=10"));
 const nineFields=conjs(nineInner[1],6);
 eq("nine.all6.exclusions",nineFields.map(norm),[1,3,4,10,12,13].map(n=>norm("columnSum f W 9≠"+n)));
 has("prefix8.exact.same.row",newBody,"[columnSum f W 0,columnSum f W 1,columnSum f W 2, columnSum f W 3,columnSum f W 4,columnSum f W 5, columnSum f W 6,columnSum f W 7] = [18,16,13,5,17,6,9,9]");
 has("prefix8.only.last.rewrite",newBody,"rw [hNine] exact congrArg (fun xs : List Nat => xs ++ [9]) hPrefix");
 eq("prefix8.append.literal",[18,16,13,5,17,6,9].concat([9]),[18,16,13,5,17,6,9,9]);
 const wrap14=X.project(hWrap.result,[1,2]),wrap1013=X.project(hWrap.result,[2]),parent9=X.project(p.result,[2]);
 const wa=arrow(wrap14),wb=arrow(wrap1013),pa=arrow(parent9);
 for(const[id,aa]of[["wrap14",wa],["wrap1013",wb]])eq("projection."+id+".pal",norm(aa[0]),norm(zb[7].type));
 eq("projection.wrap14.F8",norm(arrow(wa[1])[0]),norm(nineInner[0]));
 eq("projection.wrap1013.F8",norm(arrow(wb[1])[0]),norm(nineInner[0]));
 eq("projection.wrap14.values",conjs(arrow(wa[1])[1],2).map(norm),[1,4].map(n=>norm("columnSum f W 9≠"+n)));
 eq("projection.wrap1013.values",conjs(arrow(wb[1])[1],2).map(norm),[10,13].map(n=>norm("columnSum f W 9≠"+n)));
 eq("projection.parent9.guard",norm(pa[0]),norm(nine[0]));
 const parent9Fields=conjs(pa[1],5);
 eq("projection.parent9.allfields",parent9Fields.map(norm),["10≤W","10≤columnSum f W 8","columnSum f W 8≤12","columnSum f W 9≠3","columnSum f W 9≠12"].map(norm));
 has("projection.wrap14.actual",newBody,"obtain ⟨hOne,hFour⟩ := hNext.1.2 hPal hTen");
 has("projection.wrap1013.actual",newBody,"obtain ⟨hTenNine,hThirteen⟩ := hNext.2 hPal hTen");
 has("projection.parent9.actual",newBody,"obtain ⟨_hWidth,_hLo,_hHi,hThree,hTwelve⟩ := hParent.2 hNine");
 has("six.exclusion.tuple.order",newBody,"exact ⟨hOne,hThree,hFour,hTenNine,hTwelve,hThirteen⟩");
 const tenArgs=H.binders(hTen.header,"actual_seventh_ten_eleven_correlated_guards");
 eq("ten.same.guard",norm(X.strip(ten[0])),norm(X.strip(tenArgs[7].type)));
 eq("ten.same.pal",norm(arrow(hTen.result)[0]),norm(zb[7].type));
 eq("ten.whole.correlated.frame",norm(ten[1]),norm(arrow(hTen.result)[1]));
 has("ten.Q6.same",ten[1],"let q := (iterPairs (columnSum f W) W 6).2");
 has("ten.S7.same",ten[1],"let s := (iterPairs (columnSum f W) W 7).2");
 has("ten.next.same",ten[1],"let v := nextColumns s (W+4)");
 has("ten.width.Q",ten[1],"(iterPairs (columnSum f W) W 6).1=W+3");
 has("ten.width.S",ten[1],"(iterPairs (columnSum f W) W 7).1=W+4");
 has("ten.allguards",ten[1],"∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (s i)");
 const types=Object.fromEntries(zb.map(b=>[b.name,norm(b.type)]));
 eq("domain.t",types.t,"Nat");eq("domain.W",types.W,"Nat");eq("domain.f",types.f,norm("Nat→Nat"));
 eq("domain.time",types.ht,norm("3≤t"));eq("domain.same.canonical",types.hf,norm("Canonical (orbit 196 (t-3)) f W"));eq("domain.room",types.hRoom,norm("9≤W"));
 eq("domain.same.future",types.hPal,norm("Palindrome (orbit 196 (t+7))"));
 eq("domain.no.added.tail.bit.guard",zb.map(b=>b.name),["t","W","f","ht","hf","hRoom","hPrefix","hPal"]);
 eq("status",meta.status,"SOURCE_ONLY_UNCOMPILED");
 evidence.source_inverse={old_source:U.pin(raw("parentSource")),removed_imports:extraImports,removed_declaration:U.pin(dec(s,newName)),removed_axiom_print:newName,whole_old_source_exact:true};
 evidence.supplier_contracts=branches.map(([id,key,name,arity,args])=>({id,source:U.pin(raw(key)),name,arity,complete_header:sig(raw(key),name).header.trim(),actual_application:args}));
 evidence.projection_contracts={wrap_1_2:wrap14,wrap_2:wrap1013,parent_2:parent9,assembled_ninth_exclusions:nineFields,whole_ten_frame:ten[1]};
 evidence.reused_reviews=["parentReview","highReview","wrapReview","tenReview"].map(k=>({role:k,pin:U.pin(raw(k)),counts:{checks:JSON.parse(raw(k)).checks,findings:JSON.parse(raw(k)).findings},replayed:false}));
 findings.push(
 {id:"scope",text:"The new declaration is an additive actual8 composition. Its original actual8 parent source body and audit remain literal."},
 {id:"whole_inverse",text:"Removing only the three added imports, new declaration and new axiom-print command reconstructs the complete prior source exactly."},
 {id:"same_callers",text:"The eight original caller arguments are unchanged: same t,W,f, canonical F at t-3, room9, first7 prefix and palindrome at t+7."},
 {id:"parent_retention",text:"The entire prior residual conclusion is the new first conjunct; no earlier alternative or conditional width result is dropped."},
 {id:"high_common",text:"The F7 in14..17 implication directly reuses the complete actual exclusion F8!=6,15 with the same canonical inputs."},
 {id:"high_extra",text:"The extra forbidden F7/F8 pairs are exactly the reviewed high supplier result, under the original future palindrome."},
 {id:"ninth_prefix",text:"F7=9 appends one value to the SAME first7 prefix; no new witness, digit split or future-row premise is introduced."},
 {id:"ninth_six",text:"The six F9 exclusions are assembled in exact order from hNext.1.2, hNext.2 and hParent.2. All three conditional hypotheses are discharged by the current branch."},
 {id:"ten_eleven",text:"Both F7=10 and F7=11 retain the full correlated Q6/S7 frame, widths, three nongrowth clocks, all guards and all six Q7/S7 pairs."},
 {id:"no_old_proof_replay",text:"Prior204,324,667 and1332 reviews are bound by exact source identities and reused. No supplier arithmetic, author builder, old suite or census is rerun."},
 {id:"audit",text:"Both imported examples state the complete public type and explicitly apply all eight arguments."},
 {id:"public_visibility",text:"Only public supplier endpoints are called. No private transport helper is imported by an inaccessible name."},
 {id:"native_boundary",text:"This is source/API/composition review only. All new modules remain uncompiled here; native/provider-original/ref/activation actions are zero."}
 );
 return {schema:"p196-independent-joint-residual-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length},candidate:{source:U.pin(s),audit:U.pin(a),metadata:U.pin(raw("metadata")),author_reproduction:U.pin(raw("repro"))},input_pins:PINNED_INPUTS,checks,findings,complete_public_contracts:contracts,evidence,reviewer_history:input.reviewer_history,excluded_operations:input.excluded_operations};
}

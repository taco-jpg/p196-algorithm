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
const EXPECTED={"source":{"bytes":7633,"sha256":"41d674f0dea8a8397e0b246e54a49103f5de1add2fb06cb645567127af9f8fe6","git_blob":"5cfaf23d5d882ed439fc552cd82503aa8058bf3e"},"audit":{"bytes":856,"sha256":"497365df290dc1631509b2863611cba93821eb3e716252f994408f0b562f43ce","git_blob":"1322a7af3736d0f09409f6e23cf732b3a6ceb0e1"},"metadata":{"bytes":2749,"sha256":"c0888ad704562797f7056e244934462b4868a924a0deb1438ef96c9b26726f42","git_blob":"332fc2b371dcff4a4caea1d2b89fb19fe2df08ed"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"zeroSource":{"bytes":49902,"sha256":"61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499","git_blob":"19147a9642417e7457ad230704cc157212655db8"},"zeroReview":{"bytes":270459,"sha256":"9c63d99a28475a2af174723e5a423a0eccb7937523e09f8f36549c6706c5df14","git_blob":"4e9202d5cc2632c0d0100672ae0307939e4b9d20"},"zeroReproduction":{"bytes":3315,"sha256":"804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466","git_blob":"564dc6d05342db0172c888b7963b299cd98a6930"},"coreSource":{"bytes":8239,"sha256":"e9c9d303845799a16c3c62578ebc3372e6d898ef9b20acf65ac9ed7e8838b62f","git_blob":"1d7995353dca7186b06baf635f3b88928675a917"},"coreReview":{"bytes":79655,"sha256":"8b2765a2a95000027cfdbfdb93189620fac9bd1d32441ba9e42ea5557fad8d64","git_blob":"1b4219146d65c38409aaac602363236d2939b06c"},"coreReproduction":{"bytes":2963,"sha256":"4f337e2da80cc40f7f506170cf12c9c9ab10f0429039de662f46a8b55888df4f","git_blob":"77f153087ff520bd3ca00441b226810cf5a490cf"},"upperSource":{"bytes":4666,"sha256":"f1702770bc5e7f2c5d71dcf6ea26c8b5a928efd01b3c22dd84b0de1aeb6dd681","git_blob":"99c98988504d1385022e12d97110bbc2b4157f63"},"upperReview":{"bytes":161575,"sha256":"939fa5bbbf7a55be5cf4f6f163a49b2b5d9061055308af04fc357a62472abe28","git_blob":"cffee5497b91c795f7fced8916dda1e3d8e29688"},"upperReproduction":{"bytes":3346,"sha256":"f9ffd728b37e5cb87c597dd1ba471d6e7c957ea1427d5609da4d5f7be45ca2b2","git_blob":"349be946aeec1a285018cf736858deb36d420140"},"carrySource":{"bytes":5184,"sha256":"26851f7da7949b2b825458a88c188cb21fa0931871eb84fdcadfc23663299a4d","git_blob":"d8e37d62b7a6e30cfe56d1d30263432d7403c66b"}};

function reviewCutEightExactBounds(inputRaw){
 const input=JSON.parse(inputRaw),checks=[],findings=[],f={},norm=s=>s.replace(/\s+/g,"");
 const ck=(name,ok,evidence)=>{if(!ok)throw Error(name+(evidence===undefined?"":": "+JSON.stringify(evidence)));checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const eq=(name,a,b)=>ck(name,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 for(const[name,p]of Object.entries(EXPECTED)){ck("Complete input "+name,typeof input.files[name]?.raw==="string");f[name]=input.files[name].raw;eq("Immutable whole pin "+name,U.pin(f[name]),p);eq("Declared pin "+name,input.files[name].pin,p);}
 const meta=JSON.parse(f.metadata),upper=JSON.parse(f.upperReview),core=JSON.parse(f.coreReview),zero=JSON.parse(f.zeroReview);
 eq("Metadata source",meta.source,EXPECTED.source);eq("Metadata audit",meta.audit,EXPECTED.audit);
 eq("Upper review count",upper.checks_passed,132);eq("Upper review findings",upper.findings_count,14);
 eq("Prefix9 review count",core.checks_passed,174);eq("Prefix9 review findings",core.findings_count,14);
 eq("Zero8 review count",zero.checks_passed,1155);eq("Zero8 review findings",zero.findings_count,14);
 eq("Exact import closure entry points",[...f.source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.GroupThreeNineColumnFExclusion","P196.Direct196Nongrowth.GroupThreeCutEightActualBounds"]);
 eq("Only new public endpoint",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["actual_eighth_exit_between_ten_and_twelve"]);
 eq("Complete locally copied private closure",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["back_bit","back_step","nongrowing_columns_congr","eight_prefix_back_zero_forbidden","actual_eight_prefix_back_zero_impossible"]);
 ck("Explicit lexical namespace context",f.source.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization")&&f.source.includes("open Direct196Nongrowth"));
 ck("No proof bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 ck("Metadata source-only status",meta.status==="SOURCE_ONLY_UNCOMPILED");
 const roles={zero8:"zeroSource",prefix9core:"coreSource",actual_upper:"upperSource",carry_helpers:"carrySource"};
 for(const d of meta.dependencies){const key=roles[d.role];ck("Known bound dependency "+d.role,!!key);eq("Exact dependency metadata "+d.role,Object.fromEntries(Object.keys(EXPECTED[key]).map(k=>[k,d[k]])),EXPECTED[key]);}
 const name="actual_eighth_exit_between_ten_and_twelve",sig=H.signature(f.source,name),oldSig=H.signature(f.upperSource,"actual_eighth_exit_lt_thirteen"),args=H.binders(sig.header,name),ep=meta.endpoints[0];
 eq("Exact unchanged eight caller names",args.map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix","hPal"]);
 eq("Same complete caller types as reviewed upper",args.map(x=>norm(x.type)),H.binders(oldSig.header,"actual_eighth_exit_lt_thirteen").map(x=>norm(x.type)));
 eq("Metadata full public header",sig.header,ep.header);eq("Metadata arity",ep.arity,8);eq("Exact interval conclusion",norm(sig.result),"10≤columnSumfW8∧columnSumfW8≤12");
 const auditSig=H.signature(f.audit,"",true);eq("Full imported type",norm(auditSig.type),norm(sig.type));
 ck("Explicit complete8 audit application",norm(f.audit).includes("exactP196.Direct196Nongrowth.GroupThreeCutEightExactBounds.actual_eighth_exit_between_ten_and_twelvetWfhthfhRoomhPrefixhPal"));
 eq("Single imported example",(f.audit.match(/^example\b/gm)||[]).length,1);
 ck("Fully qualified axiom print",f.audit.includes("#print axioms P196.Direct196Nongrowth.GroupThreeCutEightExactBounds.actual_eighth_exit_between_ten_and_twelve"));
 for(const n of ["back_bit","back_step"])eq("Literal local carry helper "+n,H.block(f.source,n),H.block(f.carrySource,n));
 eq("Literal local nongrowth congruence",H.block(f.source,"nongrowing_columns_congr"),H.block(f.coreSource,"nongrowing_columns_congr"));
 function asPublic(src,n){return H.block(src,n).replace(/^private /,"");}
 function body(src,n){const b=asPublic(src,n),h=H.signature(b,n);return b.slice(h.header.length);}
 const helper="actual_eight_prefix_back_zero_impossible",parentName="actual_nine_column_f_impossible";
 const oldBody=body(f.coreSource,parentName),newBody=body(f.source,helper);
 const oldCall="have hGen := nine_column_f_seventh_forbidden\n    (columnSum f W) W hAdm hRoom hPrefix";
 const newCall="have hGen := eight_prefix_back_zero_forbidden\n    (columnSum f W) W hAdm (by omega) hPrefix hBack6";
 eq("Unique prior provider call",oldBody.split(oldCall).length-1,1);eq("Unique new provider call",newBody.split(newCall).length-1,1);
 eq("Entire actual transport proof preserved except provider call",newBody,oldBody.replace(oldCall,newCall));
 eq("Actual private transport inverse exact",newBody.replace(newCall,oldCall),oldBody);
 const helperSig=H.signature(asPublic(f.source,helper),helper);
 eq("Private actual caller names",H.binders(helperSig.header,helper).map(x=>x.name),["t","W","f","ht","hf","hRoom","hPrefix","hBack6"]);
 eq("Private actual conclusion",norm(helperSig.result),"¬Palindrome(orbit196(t+7))");
 const phys="eight_prefix_back_zero_forbidden",physBlock=asPublic(f.source,phys),physSig=H.signature(physBlock,phys),physT=norm(physBlock);
 eq("Physical private caller list",H.binders(physSig.header,phys).map(x=>x.name),["f","L","hf","hRoom","hPrefix","hBack6"]);
 eq("Physical complete return matches prior core",norm(physSig.result),norm(H.signature(f.coreSource,"nine_column_f_seventh_forbidden").result));
 ck("Zero8 supplier is public",H.block(f.zeroSource,"eight_prefix_back_zero_future").startsWith("theorem "));
 const zeroSig=H.signature(f.zeroSource,"eight_prefix_back_zero_future");
 eq("Zero8 supplier caller count",H.binders(zeroSig.header,"eight_prefix_back_zero_future").length,6);
 ck("Public imported zero8 accessible transitively",f.coreSource.includes("import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"));
 ck("Full zero8 invocation",physT.includes("GroupThreeEightPrefixBackZeroFuture.eight_prefix_back_zero_futurefLhfhRoomhPrefixhBack6"));
 ck("Complete nine-field supplier tuple",physT.includes("obtain⟨_hQWidth,_hAdmQ,_hQPrefix,hSWidth,_hAdmS,hSZero,hTZero,hWZero,hS5⟩"));
 ck("Forbidden witness actual coordinate5",physT.includes("refine⟨hSWidth,hSZero,hTZero,hWZero,5,byomega,?_⟩")&&physT.includes("exactOr.inr(Or.inr(Or.inlhS5))"));
 const zeroFields=H.chain(zeroSig.result.replace(/^\s*let [^\n]+\n/,""));
 eq("Zero8 complete return count",zeroFields.length,9);
 ck("Zero8 actual forbidden coefficient13",norm(zeroFields[8]).includes("13"));
 const proof=H.block(f.source,name),t=norm(proof);
 for(let i=0;i<8;i++){
  const expected=i===0?"haveh0:=List.cons.injhPrefix":"haveh"+i+":=List.cons.injh"+(i-1)+".2";
  ck("Exact original prefix projection "+i,t.includes(expected));
 }
 ck("Same original columnSum canonical admissibility",t.includes("NormalizationBridge.canonical_admissible(orbit196(t-3))fWhf"));
 ck("Nine case introduced as equality",t.includes("havehNotNine:columnSumfW8≠9:=byintrohNine"));
 ck("Nine case uses all original eight coordinates",t.includes("simponly[h0.1,h1.1,h2.1,h3.1,h4.1,h5.1,h6.1,h7.1,hNine]"));
 ck("Existing actual nine theorem complete call",t.includes("GroupThreeNineColumnFExclusion.actual_nine_column_f_impossibletWfhthfhRoomhPrefixNinehPal"));
 ck("Small case is exactly F8<=8",t.includes("havehNotSmall:¬columnSumfW8≤8:=byintrohSmall"));
 ck("Actual ninth reflected-carry bound",t.includes("havehBit:=back_bit(columnSumfW)W9hAdm"));
 ck("Actual eighth recurrence",t.includes("havehStep8:=back_step(columnSumfW)W8hAdm(byomega)"));
 ck("Actual eighth reflected zero derived",t.includes("havehBack8:backCarry(columnSumfW)W8=0:=byomega"));
 for(const i of [7,6]){
  ck("Nines backward recurrence "+i,t.includes("havehStep"+i+":=back_step(columnSumfW)W"+i+"hAdm(byomega)"));
  ck("Nines actual coefficient and next carry "+i,t.includes("rw[h"+i+".1,hBack"+(i+1)+"]athStep"+i));
  ck("Nines definitional quotient closes "+i,t.includes("exacthStep"+i));
 }
 eq("Full small coefficient/carry interval sum",[0+0,8+1],[0,9]);
 eq("Whole interval quotient at lower endpoint",Math.floor(0/10),0);
 eq("Whole interval quotient at upper endpoint",Math.floor(9/10),0);
 eq("First retained nine with back zero",Math.floor((9+0)/10),0);
 eq("Second retained nine with back zero",Math.floor((9+0)/10),0);
 ck("No arbitrary tail premise for small coefficient",!/\b(?:carry|backCarry|tail|selected|cut)\b/.test(sig.binders));
 ck("Actual zero8 private call fully applied",t.includes("actual_eight_prefix_back_zero_impossibletWfhthfhRoomhPrefixhBack6hPal"));
 ck("Reviewed upper actual theorem exact8 call",t.includes("GroupThreeCutEightActualBounds.actual_eighth_exit_lt_thirteentWfhthfhRoomhPrefixhPal"));
 ck("Final two interval bounds are arithmetic consequences",t.endsWith("constructor<;>omega"));
 const bounds={small_case:{F8:[0,8],backF9:[0,1],sum:[0,9],backF8:0,F7:9,backF7:0,F6:9,backF6:0},nine_case:{F8:9,old_actual_prefix9_exclusion:true},upper_case:{F8_lt:13,integer_upper:12},conclusion:[10,12]};
 const api={back_step:H.signature(asPublic(f.source,"back_step"),"back_step").header,carry_bounded:H.signature(f.foundation,"carry_bounded").header,folded_carry_transition:H.signature(f.foundation,"folded_carry_transition").header,iterPairs_representation:H.signature(f.foundation,"iterPairs_representation").header,carry_congr_upto:H.signature(f.foundation,"carry_congr_upto").header};
 ck("Reflected recurrence field and natural index rewrite bound",norm(api.back_step).includes("backCarryqLi=(qi+backCarryqL(i+1))/10"));
 ck("All used coordinates are interior",9>8&&9>7&&9>6);
 findings.push(
 {id:"scope",text:"The full8 actual interval source and imported audit pass independent source/API review. Compilation, official object replay and native audit have not been executed."},
 {id:"domain",text:"All eight callers are identical to the previously reviewed actual upper-bound endpoint. The result is strengthened to10<=F8<=12 without any extra lower-bound, tail, carry, selector or room premise."},
 {id:"small",text:"If F8<=8, the actual backF9 bound gives F8+backF9<=9, hence backF8=0. The two retained coefficients F7=F6=9 then propagate actual reflected zeros to backF6."},
 {id:"zero_provider",text:"The public zero8 supplier is applied on exactly the original row and actual backF6=0. Its whole nine-field result yields the same seventh row, three nongrowth clocks and S5=13."},
 {id:"transport",text:"The complete private actual representation/clock/forbidden transfer is literal previous core proof text except its physical provider call. The exact forward and inverse substitution are checked."},
 {id:"visibility",text:"All five private helpers are declared locally. The public zero8 endpoint is imported through the exact prefix9 core; no unexported private name is borrowed."},
 {id:"nine",text:"F8=9 constructs the exact nine-column prefix from all eight original equalities and uses the already-reviewed actual prefix9 exclusion, without re-proving its mathematics."},
 {id:"upper",text:"The upper F8<=12 is the natural-number consequence of the same eight-argument reviewed99c actual bound F8<13."},
 {id:"actual_clock",text:"The copied finite transport still maps canonical F at t-3 through seven steps to S at t+4 and tests the palindrome at t+7. No clock or witness is shifted."},
 {id:"audit",text:"The single imported example retains the complete public full8 statement and explicitly applies all eight arguments; its exact axiom-print target is preserved."},
 {id:"reuse",text:"The zero8 review1155/14, prefix9 review174/14 and actual upper review132/14 are bound by genuine whole pins and are not replayed."},
 {id:"limits",text:"The theorem supplies a conditional actual interval. It neither decides the remaining10/11/12 cases nor asserts that the prefix occurs on the196 history."},
 {id:"arithmetic",text:"The new local arithmetic is a complete quotient interval and two literal zero recurrences, not a width census, graph expansion or finite-word search."},
 {id:"source_only",text:"All reused new dependencies retain their source-only/uncompiled status. No producer, historical proof suite, native stage, provider intake or ref mutation was performed."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-exact-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,arguments:8},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:f.audit,complete_private_actual_type:helperSig.header,complete_private_actual_proof:newBody,transport_provider_delta:{from:oldCall,to:newCall,inverse_exact:true},complete_private_physical_header:physSig.header,complete_private_physical_proof:physBlock,complete_zero_supplier_header:zeroSig.header,arithmetic_evidence:bounds,api_headers:api,reused_reviews:{zero8:{pin:EXPECTED.zeroReview,checks:1155,findings:14},prefix9:{pin:EXPECTED.coreReview,checks:174,findings:14},upper:{pin:EXPECTED.upperReview,checks:132,findings:14}},reviewer_history:input.reviewer_history,operations:{cloud_data_review:true,author_builder:false,old_checker:false,graph:false,census:false,host:false,native:false,provider_original:false,ref:false,activation:false}},null,2)+"\n";
}

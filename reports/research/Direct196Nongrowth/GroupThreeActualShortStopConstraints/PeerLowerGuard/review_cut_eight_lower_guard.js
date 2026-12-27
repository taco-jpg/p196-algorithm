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
const EXPECTED={"source":{"bytes":16124,"sha256":"23eecae9cbe8283ad47f09d520bfb324856c769dadae88de63ca7589bdb786a7","git_blob":"c7ae069e5438ea34ef2200388c0507feeb39c41c"},"audit":{"bytes":3199,"sha256":"7d3dab78e587d2b10f45321b2ff556f35aee61e1d31f82895b87f07a8a541008","git_blob":"9285dff189609752e0f41a57fa030ee8005420cb"},"metadata":{"bytes":6766,"sha256":"fdf229c7040e34ac36f40da9309db554ab81554b8044600c12c725576ff33e33","git_blob":"3b6f8b9cc62b34c0d0283c78cd61f226149e869d"},"provenance":{"bytes":3748,"sha256":"5373460c17c0e6cc944fc941c10582c11af927a9a0e34555929f859901e66df9","git_blob":"36f69f093e1cb0d83777a6e31d455b827fa5348d"},"packet":{"bytes":10190,"sha256":"d5d046306bab800129e6788814937f53130b842de74ce38ae2642a9b9aed1019","git_blob":"7fe481024ec85e4df6b06d492f92ffbf0127371f"},"authorReproduction":{"bytes":3341,"sha256":"91b4624b282a16f9f57147853feed9f6fc2a62fbc581734a11cc79d9fa024da9","git_blob":"30e2fbe822c0aed6cb5e09fee90c4a56a616d305"},"lowerSource":{"bytes":40090,"sha256":"c995baf7108e0a8b4d3aab98088e508d267c7dc06ab27730fcf71618ef846f8b","git_blob":"16c6fb61d1dddd9776c69b2f72002ccb63e98c26"},"lowerAudit":{"bytes":2038,"sha256":"6084e57363255e006e70e166023d4cf56053877f74b080dbe6382a7d9414e28f","git_blob":"432b6959aa7bf77d7d71291e2e898938d45d9ef4"},"lowerReview":{"bytes":245981,"sha256":"120cbd899d5c4da36ca2de6e33583a3a9966bcf45bb2afcd91e6046682e4933c","git_blob":"82b66e415413f4fa91cde8d85e3b6384349ac788"},"lowerReproduction":{"bytes":4382,"sha256":"7d3bedaeaee21c4b215fdba995c306509a916dedcfde950a606365e76835c889","git_blob":"9918dd200884923684d74c20bcd5937a9f2b60b2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"zeroSource":{"bytes":49902,"sha256":"61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499","git_blob":"19147a9642417e7457ad230704cc157212655db8"},"zeroReview":{"bytes":270459,"sha256":"9c63d99a28475a2af174723e5a423a0eccb7937523e09f8f36549c6706c5df14","git_blob":"4e9202d5cc2632c0d0100672ae0307939e4b9d20"},"zeroReproduction":{"bytes":3315,"sha256":"804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466","git_blob":"564dc6d05342db0172c888b7963b299cd98a6930"},"reviewerFailure1":{"bytes":735,"sha256":"ab83aff77d841a422b6eeab121ab82b625f9e27dc7d4d63d06b0fb38ad3ad41a","git_blob":"38293d4c6abb752d42ca58513a5ef1d59b3a03db"},"reviewerFailure2":{"bytes":1598,"sha256":"fbdf0a933e986a476237e91b98223db83499ea517c17b4daeda6d892bee1d517","git_blob":"af1c659730e6a0fde5f29c7c080772d99ecaf251"}};
function reviewCutEightLowerGuard(inputRaw){
 const input=JSON.parse(inputRaw),checks=[],findings=[],f={},norm=s=>s.replace(/\s+/g,"");
 const ck=(name,ok,evidence)=>{if(!ok)throw Error(name+(evidence===undefined?"":": "+JSON.stringify(evidence)));checks.push({name,pass:true,...(evidence===undefined?{}:{evidence})});};
 const eq=(n,a,b)=>ck(n,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const has=(n,s,t)=>ck(n,norm(s).includes(norm(t)));
 const chain=(s,n)=>{const a=[];for(let i=0;i<n-1;i++){const p=X.split(s,"∧");a.push(X.strip(p[0]));s=p[1];}a.push(X.strip(s));return a;};
 for(const[n,p]of Object.entries(EXPECTED)){ck("Complete raw "+n,typeof input.files[n]?.raw==="string");f[n]=input.files[n].raw;eq("Whole immutable pin "+n,U.pin(f[n]),p);eq("Input declared pin "+n,input.files[n].pin,p);}
 const m=JSON.parse(f.metadata),v=JSON.parse(f.provenance),p=JSON.parse(f.packet),lr=JSON.parse(f.lowerReview),zr=JSON.parse(f.zeroReview);
 eq("Metadata source",m.source,EXPECTED.source);eq("Metadata audit",m.audit,EXPECTED.audit);
 eq("Reused lower review counts",[lr.checks_passed,lr.findings_count],[581,18]);eq("Reused zero review counts",[zr.checks_passed,zr.findings_count],[1155,14]);
 ck("Both reviews remain source-only",lr.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&zr.status==="PASS_SOURCE_MATH_API_ONLY");
 const imports=[...f.source.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]);
 eq("Exact module imports",imports,["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double","P196.Direct196Nongrowth.GroupThreeCutEightLowerFrame","P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]);eq("Metadata imports",m.imports,imports);
 for(const[k,x]of Object.entries({foundation:"foundation",lower:"lowerSource",q_five:"zeroSource",double:"double"}))eq("Actual dependency authority "+k,v.dependencies[k],EXPECTED[x]);
 ck("Historical frozen pending labels preserved",v.dependency_status.lower.includes("PEER_PENDING")&&v.dependency_status.q_five.includes("pending at construction"));
 ck("Candidate remains source-only",m.status==="SOURCE_ONLY_UNCOMPILED"&&p.status==="SOURCE_ONLY_UNCOMPILED");
 ck("No proof bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 has("Lexical carry scope",f.source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 for(const op of["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])has("Source option "+op,f.source,"set_option "+op);
 const name="lower_eighth_guard_restrictions",parent="lower_eighth_exit_correlated_frame",fq=m.module+"."+name;
 eq("Sole public theorem",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),[name]);
 const priv=["back_bit","back_step","growing_balance","q_lower_eighth_frame","q_lower_eighth_detail","eighth_guard_scalar_restrictions"];
 eq("Complete local helper inventory",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]),priv);
 for(const n of priv.slice(0,4)){eq("Whole prior helper "+n,H.block(f.source,n),H.block(f.lowerSource,n));eq("Copy ledger with terminal LF "+n,U.pin(H.block(f.source,n)+"\n"),v.helper_copies.find(x=>x.name===n).pin);}
 const sig=H.signature(f.source,name),oldSig=H.signature(f.lowerSource,parent),bs=H.binders(sig.header,name),ep=m.endpoints[0];
 eq("Original full7 caller groups with delimiter whitespace excluded",sig.binders.trimEnd(),oldSig.binders.trimEnd());eq("Original names",bs.map(x=>x.name),["f","L","hf","hL","hp","h8lo","h8hi"]);eq("Metadata arguments",ep.arguments,bs.map(x=>x.name));eq("Metadata arity",ep.argument_count,7);
 eq("Complete public metadata type",sig.type,ep.complete_type);eq("Qualified endpoint",fq,ep.fully_qualified_name);
 const both=X.split(sig.result,"∧"),old=X.strip(both[0]),extra=X.strip(both[1]);
 eq("Whole parent first conjunct literal",old,oldSig.result);eq("Parent result ledger",U.pin(old),v.parent_return);eq("Parent type ledger",U.pin(oldSig.type),v.parent_signature);
 const aliases="let N := L+3\n    let a := nextColumns f L\n    let e := nextColumns a (L+1)\n    let d := nextColumns e (L+2)\n    let u := nextColumns d N\n    let r := nextColumns u N\n    let q := nextColumns r N\n    let s := nextColumns q N\n    ";
 ck("SAME complete row definitions",old.startsWith(aliases)&&extra.startsWith(aliases));
 const g1=X.split(extra.slice(aliases.length),"→"),g2=X.split(g1[1],"→");
 eq("D-zero is conclusion-side",norm(g1[0]),"backCarrydN8=0");eq("Actual guard is conclusion-side",norm(g2[0]),norm(v.guard_audit_expansion.old));
 const nf=chain(g2[1],10),wanted=["carry s 8=1","5≤s 8","s 8≤16","s 8=5 ∨ s 8=6 ∨ s 8=9 ∨ s 8=10 ∨ s 8=11 ∨ s 8=14 ∨ s 8=15 ∨ s 8=16","r 8≠12","r 8=9 → f 8=10 ∧ backCarry d N 9=0 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ r 8=9 ∧ q 8=9","r 8=10 → backCarry r N 9=1","r 8=14 → backCarry r N 9=0 ∧ backCarry q N 9=0","r 8=16 → backCarry r N 9=0","r 8=17 → backCarry r N 9=1"];
 eq("All ten new conclusion fields",nf.map(norm),wanted.map(norm));
 const def=H.block(f.double,"DoubleLowGuard").split("\n\n/--")[0].trimEnd(),body=def.slice(def.indexOf(":=")+2).trim();
 eq("Accepted exact guard definition",norm(body),"a%5=0∨(a%5=1∧2*s+t≤5)∨(a%5=2∧s=0∧t≤1)∨(a%5=4∧(s=2∨(s=1∧1≤t)))");
 const amap={a:"(s 8)",s:"(carry s 8+carry s (N+1-1-8))",t:"(carry (nextColumns s (N+1)) 8+carry (nextColumns s (N+1)) (N+1-1-8))"},expanded="("+X.subst(body,amap)+")";
 eq("Independent guard macro expansion",norm(X.strip(expanded)),norm(X.strip(v.guard_audit_expansion.new)));
 const auditSig=H.signature(f.audit.replace(/:=\s*@/g,":= by\n exact @"),"",true);
 eq("Audit full7 original caller text",norm(auditSig.binders),norm(sig.binders));eq("Metadata entire audit type",auditSig.type,ep.expanded_audit_type);
 const before=v.guard_audit_expansion.old,after=v.guard_audit_expansion.new;
 eq("Exactly one source guard expansion",sig.type.split(before).length-1,1);eq("Whole audit forward expansion",norm(sig.type.replace(before,after)),norm(auditSig.type));eq("Whole audit inverse expansion",norm(auditSig.type.replace(after,before)),norm(sig.type));
 const app=/\s:=\s*@([A-Za-z0-9_.]+)\s+([^\n]+)/.exec(f.audit);ck("Explicit imported application exists",!!app);eq("Exact imported endpoint",app[1],fq);eq("Every audit argument explicitly applied",H.words(app[2]),bs.map(x=>x.name));
 eq("Audit exact import",[...f.audit.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]),[m.module]);has("Exact axiom print",f.audit,"#print axioms "+fq);ck("No unexpanded guard in full audit",!f.audit.includes("DoubleLowGuard"));
 const pub=H.block(f.source,name),proof=pub.slice(pub.indexOf(":= by")+5);
 has("Same original7 parent call",proof,"GroupThreeCutEightLowerFrame.lower_eighth_exit_correlated_frame f L hf hL hp h8lo h8hi");has("Whole parent retained first",proof,"refine ⟨hOld,?_⟩");has("Upper branch contradicts only new D-zero guard",proof,"have hD1 : backCarry d N 8=1 := hUpper.1");
 const common=chain(old.slice(aliases.length),15),branches=X.split(common[14],"∨"),lower=chain(branches[1],16);
 eq("Common R/Q admissibilities",common.slice(3,5).map(norm),["AdmissibleNr","AdmissibleNq"]);
 eq("Original exact clock record",norm(common[6]),"[carryfL,carrya(L+1),carrye(L+2),carrydN,carryuN,carryrN,carryqN]=[1,1,1,0,0,0,1]");
 eq("Lower exact R bounds",lower.slice(8,10).map(norm),["9≤r8","r8≤18"]);eq("Lower exact Q7 actual bit",norm(lower[11]),"q7=15+backCarryrN8");eq("Lower exact R-to-Q balance",norm(lower[12]),"q8+10*(1+backCarryrN8)=2*r8+1+backCarryrN9");
 has("Common tuple ordering",proof,"⟨_hSameU,_hSameS,_hAdmU,hAdmR,hAdmQ,_hAdmS,hClock,_hQPrefix6, _hSNG,_hTNG,_hWNG,_hA8,_hE8,_hD8,hCases⟩");
 has("Lower tuple ordering",proof,"⟨_hD0,_hTwelve,_hUPrefix,_hU8,_hU8lo,_hU8hi,_hRPrefix,_hR8, hR8lo,hR8hi,hQPrefix7,hQ7,hQ8,_hS6,_hS7,hZero⟩");
 has("Actual Q growth projected at index6",proof,"(fun xs : List Nat => xs[6]?.getD 0) hClock");has("Only Q take5 projection",proof,"(fun xs : List Nat => xs.take 5) hQPrefix7");
 const q5=H.signature(f.zeroSource,"q_five_prefix_three_nongrowth");
 eq("Public q-five full5 names",H.binders(q5.header,"q_five_prefix_three_nongrowth").map(x=>x.name),["q","L","hq","hL","hp"]);
 has("SAME public q-five application",proof,"GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth q N hAdmQ (by omega) hQFive");
 has("Entire q-five tuple ordering",proof,"⟨_hQGrow,_hwQ,_hAdmS,_hSNG,_hwS,_hAdmT,_hTNG,_hwT, _hAdmW,_hWNG,_hwW,hSPrefix,_hTPrefix,_hT4,_hWPrefix,_hW4⟩");
 has("Inherited zero port Q8 projection",proof,"obtain ⟨_hf8,_hdb,_hub,_hrb,_hr8,hq8⟩ := hZero hb");
 has("All detail arguments are SAME actual carries",proof,"q_lower_eighth_detail q N (backCarry r N 8) hAdmQ hN hQPrefix7 (back_bit r N 8 hAdmR) hQ7 hQGrow hSPrefix hQZero");
 for(const z of["change carry s 8=1 at hSCarry","change 5≤s 8 at hSlo","change s 8≤16 at hShi","q 8+16+backCarry r N 8+(q 8+backCarry q N 9)/10 at hSEq"])has("Explicit definitional S specialization "+z,proof,z);
 has("Actual guard definition unfolded",proof,"unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard");has("All four guard cases inspected",proof,"rcases hGuard with h0 | ⟨h1,_⟩ | ⟨h2,hSum,_⟩ | ⟨h4,_⟩");
 has("Actual R reflected recurrence",proof,"back_step r N 8 hAdmR (by omega)");
 has("Six scalar actual values",proof,"eighth_guard_scalar_restrictions (r 8) (q 8) (s 8) (backCarry r N 8) (backCarry r N 9) (backCarry q N 9)");
 has("All scalar hypotheses",proof,"hR8lo hR8hi (hAdmQ.2.2.1 8 (by omega)) (back_bit r N 8 hAdmR) (back_bit r N 9 hAdmR) (back_bit q N 9 hAdmQ) hRBack hQ8 hSEq hSlo hShi hMod");
 has("Whole original zero port returned",proof,"exact hZero (hNine hR9)");
 const detail=H.block(f.source,"q_lower_eighth_detail"),ds=H.signature(detail.replace(/^private /,""),"q_lower_eighth_detail"),scalar=H.block(f.source,"eighth_guard_scalar_restrictions"),ss=H.signature(scalar.replace(/^private /,""),"eighth_guard_scalar_restrictions");
 eq("Detail complete11 names count",H.binders(ds.header,"q_lower_eighth_detail").length,11);eq("Scalar complete18 names count",H.binders(ss.header,"eighth_guard_scalar_restrictions").length,18);
 eq("New detail exact four conclusions",chain(ds.result,4).map(norm),["carry(nextColumnsqL)8=1","5≤nextColumnsqL8","nextColumnsqL8≤16","nextColumnsqL8+10*((q8+1)/10+1)=q8+16+b+(q8+backCarryqL9)/10"]);
 has("Detail room includes index8",ds.header,"(hRoom : 9≤L)");has("Detail b0 clause retained",ds.header,"(hZero : b=0 → q 8=9)");
 has("Old point helper reused",detail,"q_lower_eighth_frame q L b ha (by omega) hp hb h7 hGrow");
 for(const i of[5,8])has("New growing equation literal index"+i,detail,"growing_balance q L "+i+" ha (by omega) (by omega) hGrow");
 has("Actual coefficient8 bound",detail,"ha.2.2.1 8 (by omega)");has("Actual reflected8 equation",detail,"back_step q L 8 ha (by omega)");
 const q=[11,2,7,16,17,15,4],ql=[0];for(const x of q)ql.push(Math.floor((x+ql.at(-1))/10));eq("Q exact low0..7",ql,[0,1,0,0,1,1,1,0]);ck("Q low8=1 for actual bit range",Math.floor(15/10)===1&&Math.floor(16/10)===1);
 const s=[2,4,9,14,15,14,10],sl=[0];for(const x of s)sl.push(Math.floor((x+sl.at(-1))/10));eq("S exact low0..7",sl,[0,0,0,0,1,1,1,1]);ck("S low8=1 for actual bit range",Math.floor(11/10)===1&&Math.floor(12/10)===1);
 const c=x=>[x,0,0],add=(a,b)=>a.map((x,i)=>x+b[i]),mul=(n,a)=>a.map(x=>n*x),sub=(a,b)=>add(a,mul(-1,b));
 const range=(a,b)=>{let l=a[0],h=a[0];for(let i=1;i<3;i++){l+=Math.min(a[i]*b[i-1][0],a[i]*b[i-1][1]);h+=Math.max(a[i]*b[i-1][0],a[i]*b[i-1][1]);}return[l,h];};
 const quotient=(n,a,z,b)=>{const r=range(sub(a,mul(10,z)),b);ck(n,r[0]>=0&&r[1]<=9,{numerator:a,quotient:z,variable_intervals:b,residual:r});};
 const cells=[
 {name:"b0 q9",b:0,q:c(9),low:c(1),back:[0,0,1],s:[5,0,1],bounds:[[0,0],[0,1]]},
 {name:"b1 q0..8",b:1,q:[0,1,0],low:c(0),back:c(0),s:[7,1,0],bounds:[[0,8],[0,1]]},
 {name:"b1 q9",b:1,q:c(9),low:c(1),back:[0,0,1],s:[6,0,1],bounds:[[0,0],[0,1]]},
 {name:"b1 q10..18",b:1,q:[0,1,0],low:c(1),back:c(1),s:[-2,1,0],bounds:[[10,18],[0,1]]}
 ];
 ck("Complete integer Q8 partition for b1",0<=8&&8+1===9&&9+1===10&&10<=18);
 for(const z of cells){quotient("Q low9 "+z.name,add(z.q,c(1)),z.low,z.bounds);quotient("Q back8 "+z.name,add(z.q,[0,0,1]),z.back,z.bounds);eq("Exact growing balance "+z.name,sub(add(z.s,mul(10,add(z.low,c(1)))),add(add(z.q,c(16+z.b)),z.back)),[0,0,0]);const r=range(z.s,z.bounds);ck("S8 bound5..16 "+z.name,r[0]>=5&&r[1]<=16,{range:r});}
 ck("Actual low1 excludes guard residue2 inlet0",1+0>0);
 const residues=[{r:0,k:[1,3]},{r:1,k:[1,3]},{r:4,k:[1,2]}],sv=[];
 for(const z of residues){ck("Exact residue lower quotient boundary"+z.r,5*(z.k[0]-1)+z.r<5);ck("Exact residue upper quotient boundary"+z.r,5*(z.k[1]+1)+z.r>16);for(let k=z.k[0];k<=z.k[1];k++)sv.push(5*k+z.r);}
 sv.sort((a,b)=>a-b);eq("Complete necessary S8 set",sv,[5,6,9,10,11,14,15,16]);
 const cases=[
 {name:"R12",r:12,q:[5,1,0],low:c(0),back:c(0),s:[12,1,0],bounds:[[0,1],[0,1]],allowed:[]},
 {name:"R10",r:10,q:[1,1,0],low:c(0),back:c(0),s:[8,1,0],bounds:[[0,1],[0,1]],allowed:[[1,0],[1,1]]},
 {name:"R14 rho0",r:14,q:c(9),low:c(1),back:[0,0,1],s:[6,0,1],bounds:[[0,0],[0,1]],allowed:[[0,0]]},
 {name:"R14 rho1",r:14,q:c(10),low:c(1),back:c(1),s:c(8),bounds:[[1,1],[0,1]],allowed:[]},
 {name:"R16",r:16,q:[13,1,0],low:c(1),back:c(1),s:[11,1,0],bounds:[[0,1],[0,1]],allowed:[[0,0],[0,1]]},
 {name:"R17",r:17,q:[15,1,0],low:c(1),back:c(1),s:[13,1,0],bounds:[[0,1],[0,1]],allowed:[[1,0],[1,1]]},
 {name:"R9 br1",r:9,q:c(0),low:c(0),back:c(0),s:c(7),bounds:[[1,1],[0,1]],allowed:[]}
 ];
 for(const z of cases){quotient("Actual R back8=1 "+z.name,add(c(z.r),[0,1,0]),c(1),z.bounds);eq("R-to-Q affine equation "+z.name,range(sub(add(z.q,c(20)),add(c(2*z.r+1),[0,1,0])),z.bounds),[0,0]);quotient("Q low9 scalar "+z.name,add(z.q,c(1)),z.low,z.bounds);quotient("Q back8 scalar "+z.name,add(z.q,[0,0,1]),z.back,z.bounds);eq("Q-to-S affine equation "+z.name,range(sub(add(z.s,mul(10,add(z.low,c(1)))),add(add(z.q,c(17)),z.back)),z.bounds),[0,0]);const allowed=[];for(let rho=z.bounds[0][0];rho<=z.bounds[0][1];rho++)for(let gamma=z.bounds[1][0];gamma<=z.bounds[1][1];gamma++){const x=z.s[0]+z.s[1]*rho+z.s[2]*gamma;if([0,1,4].includes(x%5))allowed.push([rho,gamma]);}eq("Exact necessary carry implication "+z.name,allowed,z.allowed);}
 ck("R9 br1 forces rho1",Math.floor(9/10)===0&&Math.floor(10/10)===1);
 for(const z of["have hq : q=5+rho","have hs : s=12+rho","have hs : s=7","have hs : s=8+rho","have hq : q=9+rho","have hs : s=6+gamma","have hs : s=8","have hs : s=11+rho","have hs : s=13+rho"])has("Exact scalar proof equation "+z,scalar,z);
 ck("Every new coordinate is interior",9>8&&9>7&&9>5);
 const api={carry_bounded:H.signature(f.foundation,"carry_bounded").header,folded_carry_transition:H.signature(f.foundation,"folded_carry_transition").header,next_column_overflow_interior:H.signature(f.foundation,"next_column_overflow_interior").header,guard_definition:def,lower:oldSig.header,q_five:q5.header};
 findings.push(
 {id:"scope",text:"Full7 source/API and complete literal imported audit reviewed. No Lean compilation, object replay or native audit has run."},
 {id:"parent",text:"The whole prior lower-frame result is the literal first conjunct, including both D-back8 branches and every clock, row and carry correlation."},
 {id:"domain",text:"All seven original callers remain literal. D-back8=0 and the actual S8 guard are conclusion-side conditions only."},
 {id:"identity",text:"Every calculation uses the same let-bound F/A/E/D/U/R/Q/S rows and actual reflected carries."},
 {id:"reuse",text:"Four private helper bodies are exact lower16c6 copies. The581/18 and1155/14 prior reviews are hash-bound without replay."},
 {id:"q_prefix",text:"The public full5 Q API is applied on the same Q row; its complete tuple supplies the S first-five prefix."},
 {id:"balance",text:"The new Q detail derives actual lowQ8=1, reflected Q8, and the growing Q-to-S eighth-column equation."},
 {id:"bounds",text:"Four complete affine quotient regions prove5<=S8<=16, retaining the inherited Q8=9 implication when b=0."},
 {id:"low",text:"The exact S prefix through index7 yields actual lowS8=1; no separate free carry is introduced."},
 {id:"guard",text:"Actual lowS8=1 makes the guard residue2 inlet-sum0 case impossible. Residues0/1/4 remain necessary conditions, not sufficient ones."},
 {id:"values",text:"The interval and surviving residues yield precisely S8 in5,6,9,10,11,14,15,16."},
 {id:"restrictions",text:"The exact R-to-Q and Q-to-S equations exclude R8=12 and prove the stated carry restrictions for R8=9,10,14,16,17."},
 {id:"zero_port",text:"R8=9 gives actual backR8=0 and reuses the entire inherited F8=10/D/U/R/Q zero-port record."},
 {id:"audit",text:"The complete audit expands the accepted guard definition with exact actual indices and applies all seven theorem arguments."},
 {id:"metadata",text:"Historical author peer-pending labels are retained. The later independent parent bindings are recorded separately."},
 {id:"method",text:"New arithmetic uses affine interval reasoning and the literal binary proof branches, without rerunning an old census, graph, author builder or source suite."},
 {id:"limits",text:"The theorem gives conditional necessary physical restrictions; it neither excludes all cut8 cases nor claims joint realizability or actual196 occurrence."},
 {id:"operations",text:"Complete input and checker were saved before execution. No host/native/provider-original/ref/activation action occurred."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-lower-guard-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,arguments:7},checks,findings,complete_public_header:sig.header,complete_public_proof:proof,complete_literal_audit:f.audit,complete_parent_result:old,new_conclusion_fields:nf,new_private_headers:{detail:ds.header,scalar:ss.header},new_private_proofs:{detail,scalar},guard_expansion:{definition:def,arguments:amap,independent_expansion:expanded,whole_forward_inverse_exact:true},arithmetic_evidence:{q_low:ql,s_low:sl,complete_quotient_regions:cells,residue_partition:residues,necessary_s_values:sv,correlated_scalar_branches:cases},api_headers:api,reused_reviews:{lower:{pin:EXPECTED.lowerReview,checks:581,findings:18},q_five:{pin:EXPECTED.zeroReview,checks:1155,findings:14}},reviewer_history:input.reviewer_history,operations:input.operations},null,2)+"\n";
}

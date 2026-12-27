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
const EXPECTED={"source":{"bytes":40090,"sha256":"c995baf7108e0a8b4d3aab98088e508d267c7dc06ab27730fcf71618ef846f8b","git_blob":"16c6fb61d1dddd9776c69b2f72002ccb63e98c26"},"audit":{"bytes":2038,"sha256":"6084e57363255e006e70e166023d4cf56053877f74b080dbe6382a7d9414e28f","git_blob":"432b6959aa7bf77d7d71291e2e898938d45d9ef4"},"metadata":{"bytes":2900,"sha256":"6dd88439931d56088d886f728e8ad1c285967dc9fc33250bb1612450176e93f3","git_blob":"bba1d8de0449ad70fdb60e47ef5367e2ddc6e4af"},"provenance":{"bytes":3269,"sha256":"3a32e97836a6aaed9eb6219a46546ad66b9746b6cf9b86bcf39f33d2219d217c","git_blob":"85bf9a5fbbdd96101adccd1a295708f2dc09c8ad"},"packet":{"bytes":6424,"sha256":"3faf2394939b1d9bf9dd33ca7cf8f97b0af109c9d5555f77e5aca47f978c44d9","git_blob":"c7de880877e99e1cc54b279cfc481045d4d91755"},"authorReproduction":{"bytes":3592,"sha256":"2af8a5abe02adcca94605a66bcb7c2d91851d3765b79807fb3ab35ec16aa2d9a","git_blob":"395e36ec4256ea323684b48311c508c4c36fe52b"},"authorReport":{"bytes":26904,"sha256":"4f58fb684896cbfda164900753756c9c3bbfaaaa28880467fcf5c15c10c27f7f","git_blob":"fc2f64fae32949acd0afa96ec50338330c1cf5b1"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"highSource":{"bytes":37469,"sha256":"97166f90894d6b87be1264d9282a7268f4ba401e9b947c3e164d9247411f19e9","git_blob":"fc02054faa0d0a9280201e9b058fc6e8b2afb3e7"},"highReview":{"bytes":128770,"sha256":"86963607a82c1034a7fbd51e9dbce6abc2b5b31a9b2b2244a699baa532561406","git_blob":"1cec4905da55334bb4686ad1a16d26a19cdf2e0c"},"highReproduction":{"bytes":2639,"sha256":"943578b9abf93a867dda1533df43effcea2efdad04ec7281992d132da151e2e3","git_blob":"49a777cf2b4be0de86727be2afcfb03bf4eb7754"},"qSupplier":{"bytes":49902,"sha256":"61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499","git_blob":"19147a9642417e7457ad230704cc157212655db8"},"qSupplierReview":{"bytes":270459,"sha256":"9c63d99a28475a2af174723e5a423a0eccb7937523e09f8f36549c6706c5df14","git_blob":"4e9202d5cc2632c0d0100672ae0307939e4b9d20"},"qSupplierReproduction":{"bytes":3315,"sha256":"804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466","git_blob":"564dc6d05342db0172c888b7963b299cd98a6930"}};

function reviewCutEightLowerFrame(inputRaw){
 const input=JSON.parse(inputRaw),checks=[],findings=[],f={},norm=s=>s.replace(/\s+/g,""),evidence={interval_frames:[],symbolic_frames:[],linear_certificates:[]};
 const ck=(name,ok,detail)=>{if(!ok)throw Error(name+(detail===undefined?"":": "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{evidence:detail})});};
 const eq=(name,a,b)=>ck(name,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 for(const[name,p]of Object.entries(EXPECTED)){ck("Complete raw input: "+name,typeof input.files[name]?.raw==="string");f[name]=input.files[name].raw;eq("Whole immutable pin: "+name,U.pin(f[name]),p);eq("Declared input pin: "+name,input.files[name].pin,p);}
 const meta=JSON.parse(f.metadata),prov=JSON.parse(f.provenance),packet=JSON.parse(f.packet),high=JSON.parse(f.highReview),prior=JSON.parse(f.qSupplierReview);
 eq("Candidate metadata source",meta.source,EXPECTED.source);eq("Candidate metadata audit",meta.audit,EXPECTED.audit);
 eq("Reused high review count",high.checks_passed,453);eq("Reused high findings",high.findings_count,16);
 eq("Reused q-five review count",prior.checks_passed,1155);eq("Reused q-five findings",prior.findings_count,14);
 const roles={foundation:"foundation",high:"highSource",q_five:"qSupplier"};
 for(const[k,v]of Object.entries(prov.dependencies))eq("Exact dependency "+k,v,EXPECTED[roles[k]]);
 eq("Exact module imports",[...f.source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightHighExit","P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]);
 eq("Only new public endpoint",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["lower_eighth_exit_correlated_frame"]);
 const privateNames=["back_bit","back_step","growing_balance","nongrowing_balance","frame_f_lower_eighth","frame_a_lower_eighth","frame_e_lower_eighth","frame_u_lower_eighth","d_lower_eighth_frame","r_lower_eighth_frame","q_lower_eighth_frame"];
 eq("Complete local private closure",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),privateNames);
 ck("Correct lexical scopes",f.source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 ck("Ordinary source proof",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 ck("Uncompiled source status",meta.status==="SOURCE_ONLY_UNCOMPILED"&&packet.status==="SOURCE_ONLY_UNCOMPILED"&&packet.actions.native===false);
 ck("Historical peer-pending provenance retained",prov.dependency_status.high.includes("PEER_PENDING")&&prov.dependency_status.q_five.includes("pending at construction"));
 for(const rec of prov.copied_helpers){
   const b=H.block(f.source,rec.name);eq("Literal copied primitive "+rec.name,b,H.block(f.highSource,rec.name));
   ck("Primitive source span pin "+rec.name,JSON.stringify(U.pin(b))===JSON.stringify(rec.pin)||JSON.stringify(U.pin(b+"\n"))===JSON.stringify(rec.pin));
 }
 const name="lower_eighth_exit_correlated_frame",sig=H.signature(f.source,name),args=H.binders(sig.header,name),ep=meta.endpoints[0];
 eq("Exact full7 argument names",args.map(x=>x.name),["f","L","hf","hL","hp","h8lo","h8hi"]);
 eq("Exact full7 arity",args.length,7);eq("Metadata caller list",ep.arguments,args.map(x=>x.name));
 eq("Entire metadata type",norm(ep.complete_type),norm(sig.type));
 eq("Precise public domain",args.map(x=>norm(x.type)),["Nat→Nat","Nat","AdmissibleLf","9≤L","[f0,f1,f2,f3,f4,f5,f6,f7]=[18,16,13,5,17,6,9,9]","10≤f8","f8≤12"]);
 const start=f.audit.indexOf("example"),end=f.audit.indexOf("\n#print",start),ex=f.audit.slice(start,end).trim(),at=ex.lastIndexOf(":=");
 const auditSig=H.signature(ex.slice(0,at)+":= by\n  exact True.intro","",true);
 eq("Entire expanded imported full7 type",norm(auditSig.type),norm(sig.type));
 eq("All seven explicit imported arguments",norm(ex.slice(at+2)),norm("@"+ep.fully_qualified_name+" f L hf hL hp h8lo h8hi"));
 eq("One audit example",(f.audit.match(/^example\b/gm)||[]).length,1);ck("Exact axiom-print endpoint",f.audit.includes("#print axioms "+ep.fully_qualified_name));
 function proofBody(src,n){const p=H.block(src,n).replace(/^private /,""),h=H.signature(p,n);return p.slice(h.header.length);}
 const copiedFrameBodies=[
  ["frame_f_lower_eighth","frame_f_high_eighth"],
  ["frame_a_lower_eighth","frame_a_small_eighth"],
  ["frame_e_lower_eighth","frame_e_high_eighth"]
 ];
 for(const [n,o]of copiedFrameBodies)eq("Unchanged previous frame proof body "+n,proofBody(f.source,n),proofBody(f.highSource,o));
 const C=n=>[n,0,0,0],AX=[0,1,0,0],AD=[0,0,1,0],AB=[0,0,0,1],add=(...vs)=>vs.reduce((a,b)=>a.map((x,i)=>x+b[i]),C(0)),mul=(n,a)=>a.map(x=>n*x),sub=(a,b)=>add(a,mul(-1,b));
 const range=(v,dom)=>v.reduce((r,a,i)=>i===0?[r[0]+a,r[1]+a]:[r[0]+a*dom[i-1][a>=0?0:1],r[1]+a*dom[i-1][a>=0?1:0]],[0,0]);
 function floorConst(v,dom,label){const r=range(v,dom),a=Math.floor(r[0]/10),b=Math.floor(r[1]/10);ck("Complete quotient interval "+label,r[0]>=0&&a===b,{expression:v,range:r,quotient:a});return C(a);}
 function numericClaims(block,q,low,back,out){
  const n=norm(block),decls=[...n.matchAll(/haveh(q|l|b|n)(\d+):(?:q|carryq|backCarryqL|nextColumnsqL)(\d+)=(\d+):=/g)];
  for(const m of decls){const kind=m[1],id=+m[2],index=+m[3],value=+m[4];eq("Literal claim index "+block.slice(0,70)+"/"+kind+id,id,index);const vec={q, l:low,b:back,n:out}[kind][index];eq("Actual derived numeric claim "+block.slice(0,70)+"/"+kind+id,vec,C(value));}
 }
 function outputs(q,low,back,grow){return q.map((v,i)=>grow===0?sub(add(mul(2,v),low[i],back[i+1]),mul(10,add(low[i+1],back[i]))):i===0?sub(add(v,C(1)),mul(10,low[1])):sub(add(v,q[i-1],low[i],back[i]),mul(10,add(low[i+1],back[i-1]))));}
 function fixed(name,prefix,interval,expectedPrefix,grow,boundary,checkNewClaims){
  const dom=[interval,[0,1],[0,1]],q=prefix.map(C).concat([AX]),low=[C(0)],back=Array(10);back[9]=AB;
  for(let i=0;i<9;i++)low.push(floorConst(add(q[i],low[i]),dom,name+" low"+(i+1)));
  for(let i=8;i>=0;i--)back[i]=floorConst(add(q[i],back[i+1]),dom,name+" back"+i);
  const out=outputs(q,low,back,grow),block=H.block(f.source,name),bs=H.signature(block.replace(/^private /,""),name);
  eq("Uniform frame output prefix "+name,out.slice(0,8),expectedPrefix.map(C));eq("Uniform frame boundary "+name,out[8],boundary);
  eq("Uniform frame clock "+name,back[0],C(grow));
  ck("Exact frame low bound "+name,norm(bs.binders).includes("(h8lo:"+interval[0]+"≤q8)"));
  ck("Exact frame high bound "+name,norm(bs.binders).includes("(h8hi:q8≤"+interval[1]+")"));
  eq("No added frame domain "+name,H.binders(bs.header,name).length,7);
  if(checkNewClaims)numericClaims(block,q,low,back,out);
  evidence.interval_frames.push({name,eighth_interval:interval,actual_tail_carry:[0,1],low,back,output:out,grow,header:bs.header,body_reused:!checkNewClaims});
 }
 fixed("frame_f_lower_eighth",[18,16,13,5,17,6,9,9],[10,12],[9,16,11,9,13,14,16,9],1,[-10,1,0,0],false);
 fixed("frame_a_lower_eighth",[9,16,11,9,13,14,16,9],[0,2],[10,6,9,2,4,9,12,6],1,[10,1,0,0],false);
 fixed("frame_e_lower_eighth",[10,6,9,2,4,9,12,6],[10,12],[1,7,15,11,6,14,2,9],1,[-3,1,0,0],false);
 fixed("frame_u_lower_eighth",[2,15,11,3,14,8,5,18],[14,18],[5,11,3,8,8,17,11,17],0,[-19,2,0,1],true);
 const db=H.block(f.source,"d_lower_eighth_frame"),dt=norm(db);
 {
  const dom=[[7,9],[0,1],[0,1]],q=[1,7,15,11,6,14,2,9].map(C).concat([AX]),low=[C(0)],back=Array(10);back[9]=AB;back[8]=AD;
  for(let i=0;i<9;i++)low.push(floorConst(add(q[i],low[i]),dom,"D low"+(i+1)));
  for(let bit=0;bit<=1;bit++)eq("D reflected-nine identity at actual bit "+bit,Math.floor((9+bit)/10),bit);
  back[7]=AD;for(let i=6;i>=0;i--)back[i]=floorConst(add(q[i],back[i+1]),dom,"D back"+i);
  const out=outputs(q,low,back,0);eq("D clock",back[0],C(0));eq("D U first6",out.slice(0,6),[2,15,11,3,14,8].map(C));
  eq("D U6 affine carry",out[6],[5,0,1,0]);eq("D U7 affine carry",out[7],[18,0,-9,0]);eq("D U8 full affine carry",out[8],[0,2,-10,1]);
  numericClaims(db,q,low,back,out);
  ck("D eighth actual recurrence used",dt.includes("havehe:=back_stepqL8ha(byomega)"));
  ck("D high and low arms explicit",dt.includes("(backCarryqL8=1→q8=9∧backCarryqL9=1)")&&dt.includes("(backCarryqL8=0→q8=9→backCarryqL9=0)"));
  evidence.symbolic_frames.push({name:"D",variables:["D8","backD8","backD9"],domain:dom,required_relation:"backD8=floor((D8+backD9)/10)",low,back,output:out});
 }
 const rb=H.block(f.source,"r_lower_eighth_frame"),rt=norm(rb);
 {
  const dom=[[9,18],[0,1],[0,1]],q=[5,11,3,8,8,17,11,17].map(C).concat([AX]),low=[C(0)],back=Array(10);back[9]=AB;back[8]=AD;
  for(let i=0;i<9;i++)low.push(floorConst(add(q[i],low[i]),dom,"R low"+(i+1)));
  for(let i=7;i>=0;i--)back[i]=floorConst(add(q[i],back[i+1]),dom,"R back"+i);
  const out=outputs(q,low,back,0);eq("R clock",back[0],C(0));eq("R Q first7",out.slice(0,7),[11,2,7,16,17,15,4].map(C));
  eq("R Q7 actual carry",out[7],[15,0,1,0]);eq("R Q8 full affine carry",out[8],[-9,2,-10,1]);
  numericClaims(rb,q,low,back,out);
  ck("R actual zero-reflected implication",rt.includes("(backCarryqL8=0→q8=9∧backCarryqL9=0)"));
  ck("R implication uses eighth recurrence",rt.includes("havehe:=back_stepqL8ha(byomega)constructor<;>omega"));
  evidence.symbolic_frames.push({name:"R",variables:["R8","backR8","backR9"],domain:dom,required_relation:"backR8=floor((R8+backR9)/10)",low,back,output:out});
 }
 const qb=H.block(f.source,"q_lower_eighth_frame"),qt=norm(qb);
 {
  const dom=[[0,0],[0,1],[0,1]],q=[11,2,7,16,17,15,4].map(C).concat([add(C(15),AD)]),low=[C(0)],back=Array(9);back[8]=AB;
  for(let i=0;i<8;i++)low.push(floorConst(add(q[i],low[i]),dom,"Q low"+(i+1)));
  for(let i=7;i>=0;i--)back[i]=floorConst(add(q[i],back[i+1]),dom,"Q back"+i);
  const out=outputs(q,low,back,1);eq("Q/S6",out[6],C(10));eq("Q/S7 actual R carry",out[7],[10,0,1,0]);eq("Q growth consistency",back[0],C(1));
  numericClaims(qb,q,low,back,out);
  eq("Q private full argument list",H.binders(H.signature(qb.replace(/^private /,""),"q_lower_eighth_frame").header,"q_lower_eighth_frame").map(x=>x.name),["q","L","b","ha","hRoom","hp","hb","h7","hGrow"]);
  ck("Q actual free back8 bounded",qt.includes("havehb8Bound:=back_bitqL8ha"));
  ck("Q physical S6/S7 specialized balances",qt.includes("growing_balanceqL6ha(byomega)(byomega)hGrow")&&qt.includes("growing_balanceqL7ha(byomega)(byomega)hGrow"));
  evidence.symbolic_frames.push({name:"Q",variables:["unused","actual backR8","actual backQ8"],domain:dom,low,back,output:out});
 }
 function leCert(name,variables,premises,weights,target){
  ck("Nonnegative linear multipliers "+name,weights.length===premises.length&&weights.every(x=>x>=0));
  const a=variables.map((_,i)=>premises.reduce((z,p,j)=>z+p.a[i]*weights[j],0)),rhs=premises.reduce((z,p,j)=>z+p.rhs*weights[j],0);
  eq("Exact linear coefficients "+name,a,target.a);ck("Exact linear upper bound "+name,rhs<=target.rhs,{derived:rhs,target:target.rhs});
  evidence.linear_certificates.push({name,variables,premises,weights,conclusion:target});
 }
 leCert("D upper branch forces D8>=9",["d","b"],[{a:[-1,-1],rhs:-10},{a:[0,1],rhs:1}],[1,1],{a:[-1,0],rhs:-9});
 leCert("D upper branch forces backD9>=1",["d","b"],[{a:[-1,-1],rhs:-10},{a:[1,0],rhs:9}],[1,1],{a:[0,-1],rhs:-1});
 leCert("D lower branch at D8=9 forces backD9=0",["d","b"],[{a:[1,1],rhs:9},{a:[-1,0],rhs:-9}],[1,1],{a:[0,1],rhs:0});
 leCert("D lower branch U8>=14",["d","b"],[{a:[-1,0],rhs:-7},{a:[0,-1],rhs:0}],[2,1],{a:[-2,-1],rhs:-14});
 leCert("D lower branch U8<=18",["d","b"],[{a:[1,0],rhs:9},{a:[1,1],rhs:9}],[1,1],{a:[2,1],rhs:18});
 leCert("R8>=9 from U actual range",["u","ub"],[{a:[-1,0],rhs:-14},{a:[0,-1],rhs:0}],[2,1],{a:[-2,-1],rhs:-28});
 leCert("R8<=18 from U actual range",["u","ub"],[{a:[1,0],rhs:18},{a:[0,1],rhs:1}],[2,1],{a:[2,1],rhs:37});
 leCert("R reflected zero forces R8<=9",["r","rb"],[{a:[1,1],rhs:9},{a:[0,-1],rhs:0}],[1,1],{a:[1,0],rhs:9});
 leCert("R reflected zero forces backR9=0",["r","rb"],[{a:[1,1],rhs:9},{a:[-1,0],rhs:-9}],[1,1],{a:[0,1],rhs:0});
 leCert("R8=9 forces U8<=14",["u","ub"],[{a:[2,1],rhs:28},{a:[0,-1],rhs:0}],[1,1],{a:[2,0],rhs:28});
 leCert("R8=9 forces backU9=0",["u","ub"],[{a:[2,1],rhs:28},{a:[-1,0],rhs:-14}],[1,2],{a:[0,1],rhs:0});
 leCert("U8=14 forces D8<=7",["d","b"],[{a:[2,1],rhs:14},{a:[0,-1],rhs:0}],[1,1],{a:[2,0],rhs:14});
 leCert("U8=14 forces backD9=0",["d","b"],[{a:[2,1],rhs:14},{a:[-1,0],rhs:-7}],[1,2],{a:[0,1],rhs:0});
 eq("Zero port resulting F8",7+3,10);eq("Zero port resulting Q8",2*9+1-10,9);
 const declaration=H.block(f.source,name),t=norm(declaration);
 const stripped=sig.result.replace(/^(?:\s*let [^\n]+\n)+/,"");
 const fields=H.chain(stripped);eq("Whole common conjunction field count",fields.length,15);
 const expectedCommon=["iterPairs f L 4=(N,u)","iterPairs f L 7=(N+1,s)","Admissible N u","Admissible N r","Admissible N q","Admissible (N+1) s","[carry f L,carry a (L+1),carry e (L+2),carry d N,carry u N,carry r N,carry q N]=[1,1,1,0,0,0,1]","[q 0,q 1,q 2,q 3,q 4,q 5]=[11,2,7,16,17,15]","carry s (N+1)=0","carry (nextColumns s (N+1)) (N+1)=0","carry (nextColumns (nextColumns s (N+1)) (N+1)) (N+1)=0","a 8+10=f 8","e 8=f 8","d 8+3=f 8"];
 for(let i=0;i<expectedCommon.length;i++)eq("Exact common full field "+(i+1),norm(fields[i]),norm(expectedCommon[i]));
 function prefixChain(s,count){const out=[];for(let i=0;i<count-1;i++){const p=X.split(s,"∧");out.push(X.strip(p[0]));s=p[1];}out.push(X.strip(s));return out;}
 const branches=X.split(X.strip(fields[14]),"∨"),highFields=H.chain(X.strip(branches[0])),lowFields=prefixChain(X.strip(branches[1]),16);
 const expectedHigh=["backCarry d N 8=1","f 8=12","d 8=9","backCarry d N 9=1","((s 6=12 ∧ carry s 6=1) ∨ s 6=13 ∨ s 7=8)"];
 eq("Whole upper branch count",highFields.length,5);for(let i=0;i<5;i++)eq("Exact upper field "+(i+1),norm(X.strip(highFields[i])),norm(X.strip(expectedHigh[i])));
 const expectedLow=["backCarry d N 8=0","(f 8=12 → backCarry d N 9=0)","[u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7]=[2,15,11,3,14,8,5,18]","u 8=2*d 8+backCarry d N 9","14≤u 8","u 8≤18","[r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7]=[5,11,3,8,8,17,11,17]","r 8+19=2*u 8+backCarry u N 9","9≤r 8","r 8≤18","[q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[11,2,7,16,17,15,4]","q 7=15+backCarry r N 8","q 8+10*(1+backCarry r N 8)=2*r 8+1+backCarry r N 9","s 6=10","s 7=10+backCarry r N 8","(backCarry r N 8=0 → f 8=10 ∧ backCarry d N 9=0 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ r 8=9 ∧ q 8=9)"];
 eq("Whole lower branch count",lowFields.length,16);for(let i=0;i<16;i++)eq("Exact lower field "+(i+1),norm(X.strip(lowFields[i])),norm(X.strip(expectedLow[i])));
 const calls=[
  "frame_f_lower_eighthfLhfhLhph8loh8hi",
  "frame_a_lower_eightha(L+1)hAdmA(byomega)hAPrefixhA8lohA8hi",
  "frame_e_lower_eighthe(L+2)hAdmE(byomega)hEPrefixhE8lohE8hi",
  "d_lower_eighth_framedNhAdmDhNhDPrefixhD8lohD8hi",
  "frame_u_lower_eighthuNhAdmUhNhULowPrefixhU8lohU8hi",
  "r_lower_eighth_framerNhAdmRhNhRPrefixhR8lohR8hi",
  "q_lower_eighth_frameqN(backCarryrN8)hAdmQ(byomega)hQPrefix7(back_bitrN8hAdmR)hQ7hQGrow",
  "GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowthqNhAdmQ(byomega)hQFive",
  "GroupThreeCutEightHighExit.u_eight_prefix_guard_obstructionuNhAdmU(byomega)hUHighPrefix"
 ];
 for(const call of calls)ck("Exact whole supplier application "+call,t.includes(call));
 ck("Full D reflected-bit split",t.includes("havehDB8Bound:=back_bitdN8hAdmD")&&t.includes("by_caseshD0:backCarrydN8=0")&&t.includes("havehD1:backCarrydN8=1:=byomega"));
 ck("Upper D values derive F12",t.includes("obtain⟨hD9,hDB9⟩:=hDUpperhD1")&&t.includes("havehF12:f8=12:=byomega"));
 ck("Lower twelve correlation retained",t.includes("exacthDLowerhD0hD9"));
 ck("Lower U bound uses actual backward recurrence",t.includes("havehU8hi:u8≤18:=byhavehe:=back_stepdN8hAdmD(byomega)omega"));
 ck("Same U fourth-state identity",t.includes("havehSameU:iterPairsfL4=(N,u):=bysimponly[iterPairs,hwF,hwA,hwE,hwD]"));
 eq("Same seventh-state identity in both branches",(t.match(/havehSameS:iterPairsfL7=\(N\+1,s\):=bysimponly\[iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ\]/g)||[]).length,2);
 eq("All seven actual clocks retained in both branches",(t.match(/simponly\[hFGrow,hAGrow,hEGrow,hDNG,hUNG,hRNG,hQGrow\]/g)||[]).length,2);
 ck("Lower q-prefix follows same R",t.includes("change[q0,q1,q2,q3,q4,q5,q6]=[11,2,7,16,17,15,4]athQPrefix7"));
 ck("Q-five prefix truncation uses same q",t.includes("congrArg(funxs:ListNat=>xs.take5)hQPrefix7"));
 ck("Actual zero-port deductions all retained",t.includes("exact⟨hf8,hdb9,hub9,hrb9,hr8,hq8⟩"));
 ck("No new public bit/tail/palindrome premise",!/\b(?:backCarry|carry|Canonical|Palindrome|selected|tail)\b/.test(sig.binders));
 const importedHeaders={high:H.signature(f.highSource,"u_eight_prefix_guard_obstruction").header,q_five:H.signature(f.qSupplier,"q_five_prefix_three_nongrowth").header};
 eq("High-U call full5",H.binders(importedHeaders.high,"u_eight_prefix_guard_obstruction").length,5);eq("Q-five call full5",H.binders(importedHeaders.q_five,"q_five_prefix_three_nongrowth").length,5);
 findings.push(
 {id:"scope",text:"The new physical full7 is independently source-reviewed; no native compiler, kernel audit, provider-original acquisition, host process, ref or activation was used."},
 {id:"domain",text:"Its public domain is exactly admissible F, width>=9, the fixed first eight coefficients and 10<=F8<=12. No actual future carry, canonical occurrence, selected stop or palindrome premise is added."},
 {id:"reuse",text:"The four primitive helpers are literal high-source copies. The F/A/E proof bodies are literal copies under only new interval headers; their changed ranges are independently verified rather than replaying the old high checker."},
 {id:"ranges",text:"All three lower coefficient choices remain covered by the interval proof: A8=F8-10 in[0,2], E8=F8 in[10,12], and D8=F8-3 in[7,9]."},
 {id:"d_boundary",text:"The actual backD8 is an exhaustive bit split. If it is1, the actual eighth recurrence forces D8=9 and backD9=1, hence F8=12; it is not an independently chosen carry."},
 {id:"high_branch",text:"That upper bit gives the already-reviewed U prefix [2,15,11,3,14,8,6,9]. The same high-U supplier returns all three guard outcomes, including the lowS6=1 correlation for S6=12."},
 {id:"lower_branch",text:"BackD8=0 retains U first8 [2,15,11,3,14,8,5,18] and U8=2D8+backD9. The bound U8<=18 uses the actual recurrence D8+backD9<=9, not merely separate bit bounds."},
 {id:"r_boundary",text:"R8+19=2U8+backU9 is retained with R8 in[9,18]; the actual backU9 remains present."},
 {id:"q_boundary",text:"The lower Q prefix has Q6=4. Q7=15+backR8 and the full Q8 balance preserve both actual reflected R carries."},
 {id:"s_boundary",text:"The lower S values are S6=10 and S7=10+backR8. No value for a later free Q carry is assumed to obtain them."},
 {id:"zero_port",text:"BackR8=0 forces R8=9 and backR9=0. Exact affine equalities and nonnegativity then force U8=14/backU9=0, D8=7/backD9=0, F8=10 and Q8=9. This is a guarded necessary correlation."},
 {id:"same_iterates",text:"Both returned branches retain the same F/A/E/D/U/R/Q/S definitions and exact fourth/seventh iterPairs identities. No row or witness is reselected."},
 {id:"clocks",text:"The actual clocks remain1110001, and the same Q-five source supplies the three later nongrowth clocks. These public API calls and tuple order are checked without replaying prior1155/14 or453/16."},
 {id:"audit",text:"The complete literal imported full7 example includes all common fields, both correlated branches and the guarded zero-port conjunction, with every argument explicitly supplied."},
 {id:"completeness",text:"The analytic interval and linear-certificate checks cover arbitrary admissible widths satisfying the stated room; no finite-word completion, old model census or author producer is executed."},
 {id:"limits",text:"This packet is a necessary correlated frame, not realizability, a whole cut8 exclusion, an actual196 theorem, or an elimination of the M8 zero/nine alternatives."},
 {id:"history",text:"The author's peer-pending dependency labels are preserved as historical metadata. The later high453/16 and q-five1155/14 bindings are recorded separately."},
 {id:"native",text:"Literal indices, carry equations, inequalities and type/audit applications pass the source review. Lean elaboration and kernel acceptance remain pending."}
 );
 return JSON.stringify({schema:"p196-independent-cut-eight-lower-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,packet:EXPECTED.packet,arguments:7},checks,findings,complete_public_header:sig.header,complete_public_proof:declaration,complete_literal_audit:f.audit,private_headers:privateNames.slice(4).map(n=>H.signature(H.block(f.source,n).replace(/^private /,""),n).header),complete_supplier_headers:importedHeaders,common_fields:fields.slice(0,14),upper_branch_fields:highFields,lower_branch_fields:lowFields,analytic_evidence:evidence,reused_reviews:{high:{pin:EXPECTED.highReview,checks:453,findings:16},q_five:{pin:EXPECTED.qSupplierReview,checks:1155,findings:14}},reviewer_history:input.reviewer_history,operations:{cloud_data_review:true,author_builder:false,old_checker:false,graph:false,census:false,host:false,native:false,provider_original:false,ref:false,activation:false}},null,2)+"\n";
}

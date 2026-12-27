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
const EXPECTED={"source":{"bytes":37469,"sha256":"97166f90894d6b87be1264d9282a7268f4ba401e9b947c3e164d9247411f19e9","git_blob":"fc02054faa0d0a9280201e9b058fc6e8b2afb3e7"},"audit":{"bytes":1628,"sha256":"c2d7b989010939a4e29ed9802f668ee73dc75129fb5bc016efdc1d4323e412a3","git_blob":"37e2fd592ec1682127246d42fd3b4a80d9fc29f6"},"metadata":{"bytes":2523,"sha256":"4a9b42299bfd014f14fa2a0dde22ff431b30bd220ee9623a6be31af77195e7a7","git_blob":"18faaee0ed081beaf861a27ac4b8d134a1abe342"},"provenance":{"bytes":2597,"sha256":"9c5b133e7211111420b8a213f7ee90bec6037257027f1bcc2d73cf85a42c2fe8","git_blob":"d058c434e5e4ecc179484fbc365ac93576eacba5"},"packet":{"bytes":6128,"sha256":"7f3d3f3d7eb52ede9e4b2752f0c0d94dc728cb473b22b0dbda3f83c5a3e50bb0","git_blob":"5640e76ff3313d6be08d89623f624e2388290c07"},"authorReproduction":{"bytes":3115,"sha256":"26a458d1a9c7cdbd86936cbe84bbe29e3191b796dd37250e72fe9868a6065c9b","git_blob":"e3eb13cb99744840e16214641b705433dabf880a"},"authorReport":{"bytes":12720,"sha256":"1e7f1b79855f738d046cdff3bceb4d52bf3613682b74a9b05e6b5b86cb723e9c","git_blob":"c833d848a44d3e3bce1a68cea767e516af0292a0"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"primitiveDonor":{"bytes":66845,"sha256":"11d182903a1480cfab7d0dcea438097146646146fa77c5bab359ea2d441cf663","git_blob":"b5d98155cafae5249348654cf6a33d3e02227029"},"qSupplier":{"bytes":49902,"sha256":"61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499","git_blob":"19147a9642417e7457ad230704cc157212655db8"},"qSupplierReview":{"bytes":270459,"sha256":"9c63d99a28475a2af174723e5a423a0eccb7937523e09f8f36549c6706c5df14","git_blob":"4e9202d5cc2632c0d0100672ae0307939e4b9d20"},"qSupplierReproduction":{"bytes":3315,"sha256":"804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466","git_blob":"564dc6d05342db0172c888b7963b299cd98a6930"}};

function reviewCutEightHighExit(inputRaw) {
 const input=JSON.parse(inputRaw), checks=[], findings=[], evidence={frames:[],u_ports:[],r_ports:[],q_guards:[]};
 const norm=s=>s.replace(/\s+/g,"");
 const ck=(name,ok,detail)=>{if(!ok)throw Error(name+(detail===undefined?"":": "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{evidence:detail})});};
 const eq=(name,a,b)=>ck(name,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const f={};
 for(const [name,p]of Object.entries(EXPECTED)){
   ck("Complete raw input: "+name,typeof input.files[name]?.raw==="string");
   f[name]=input.files[name].raw;
   eq("Whole immutable pin: "+name,U.pin(f[name]),p);
   eq("Declared input pin: "+name,input.files[name].pin,p);
 }
 const meta=JSON.parse(f.metadata),prov=JSON.parse(f.provenance),packet=JSON.parse(f.packet),prior=JSON.parse(f.qSupplierReview);
 eq("Candidate source binding",meta.source,EXPECTED.source);eq("Candidate audit binding",meta.audit,EXPECTED.audit);
 eq("Packet source pin",Object.fromEntries(Object.keys(EXPECTED.source).map(k=>[k,packet.source[k]])),EXPECTED.source);
 eq("Packet audit pin",Object.fromEntries(Object.keys(EXPECTED.audit).map(k=>[k,packet.audit[k]])),EXPECTED.audit);
 eq("Exact public names",[...f.source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["u_eight_prefix_guard_obstruction","high_eighth_exit_guard_obstruction"]);
 eq("Exact private declaration closure",[...f.source.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["back_bit","back_step","growing_balance","nongrowing_balance","frame_f_high_eighth","frame_a_small_eighth","frame_e_high_eighth","frame_d_medium_eighth","u_eight_frame","r_six_frame","q_small_sixth_bad"]);
 eq("Exact import identities",[...f.source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"]);
 ck("Explicit lexical scopes",f.source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"));
 ck("No proof bypass declaration",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(f.source));
 ck("Source-only metadata",meta.status==="SOURCE_ONLY_UNCOMPILED"&&packet.native===false);
 ck("Historical dependency status preserved",packet.dependency_status.includes("pending at construction"));
 eq("Later q-supplier review",prior.checks_passed,1155);eq("Later q-supplier findings",prior.findings_count,14);
 eq("Exact q-supplier source",prov.dependencies.q_five,EXPECTED.qSupplier);
 eq("Exact Foundation source",prov.dependencies.foundation,EXPECTED.foundation);
 eq("Exact helper donor",prov.dependencies.short,EXPECTED.primitiveDonor);
 const privateHeaders=[];
 for(const record of prov.copied_helpers){
   const b=H.block(f.source,record.name),old=H.block(f.primitiveDonor,record.name);
   eq("Literal private helper: "+record.name,b,old);
   ck("Helper span pin: "+record.name,JSON.stringify(U.pin(b))===JSON.stringify(record.pin)||JSON.stringify(U.pin(b+"\n"))===JSON.stringify(record.pin));
   const pub=b.replace(/^private /,"");
   if(/:=\s*by\b/.test(pub))privateHeaders.push(H.signature(pub,record.name).header);
 }
 const publicHeaders=[],publicProofs=[];
 const examples=[...f.audit.matchAll(/^example\b/gm)].map((m,i,a)=>f.audit.slice(m.index,i+1<a.length?a[i+1].index:f.audit.indexOf("\n#print",m.index)).trim());
 eq("Complete explicit imported examples",examples.length,2);
 for(let i=0;i<meta.endpoints.length;i++){
   const e=meta.endpoints[i],sig=H.signature(f.source,e.name),names=H.binders(sig.header,e.name).map(x=>x.name),expectedNames=i===0?["u","L","hu","hL","hp"]:["f","L","hf","hL","hp","h8lo"];
   eq("Complete caller list: "+e.name,names,expectedNames);
   eq("Caller arity: "+e.name,names.length,e.argument_count);
   eq("Metadata complete type: "+e.name,norm(sig.type),norm(e.complete_type));
   const pos=examples[i].lastIndexOf(":=");ck("Applied audit delimiter: "+e.name,pos>0);
   const auditSig=H.signature(examples[i].slice(0,pos)+":= by\n  exact True.intro","",true);
   eq("Literal complete imported type: "+e.name,norm(auditSig.type),norm(sig.type));
   eq("Explicit all-argument audit application: "+e.name,norm(examples[i].slice(pos+2)),norm("@"+e.fully_qualified_name+" "+names.join(" ")));
   ck("Full axiom inspection directive: "+e.name,f.audit.includes("#print axioms "+e.fully_qualified_name));
   publicHeaders.push(sig.header);publicProofs.push(H.block(f.source,e.name));
 }
 const foundationHeaders={};
 for(const n of ["folded_carry_transition","carry_bounded","next_column_overflow_outer","next_column_overflow_interior","next_column_no_overflow","admissible_next"]){
   foundationHeaders[n]=H.signature(f.foundation,n).header;
   ck("Existing public Foundation API: "+n,!H.block(f.foundation,n).startsWith("private "));
 }
 ck("Folded low/back recurrence",norm(foundationHeaders.folded_carry_transition).includes(norm("carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")));
 ck("Growing interior balance",norm(foundationHeaders.next_column_overflow_interior).includes(norm("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)")));
 ck("Nongrowing balance",norm(foundationHeaders.next_column_no_overflow).includes(norm("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)")));
 const C=x=>[x,0,0], AX=[0,1,0], AB=[0,0,1], add=(...xs)=>xs.reduce((a,b)=>a.map((v,i)=>v+b[i]),C(0)),mul=(n,a)=>a.map(x=>n*x),sub=(a,b)=>add(a,mul(-1,b));
 const rng=(a,domain)=>a.reduce((r,c,i)=>i===0?[r[0]+c,r[1]+c]:[r[0]+c*domain[i-1][c>=0?0:1],r[1]+c*domain[i-1][c>=0?1:0]],[0,0]);
 function floorConstant(a,domain,label){
   const r=rng(a,domain),lo=Math.floor(r[0]/10),hi=Math.floor(r[1]/10);
   ck("Uniform division interval: "+label,r[0]>=0&&lo===hi,{expression:a,range:r,quotient:lo});
   return C(lo);
 }
 function fixedFrame(name,prefix,domain,expectedPrefix,growth,boundary){
   const b=H.block(f.source,name),t=norm(b),q=prefix.map(C).concat([AX]),lo=[C(0)],back=Array(10);back[9]=AB;
   for(let i=0;i<9;i++)lo.push(floorConstant(add(q[i],lo[i]),domain,name+" low "+(i+1)));
   for(let i=8;i>=0;i--)back[i]=floorConstant(add(q[i],back[i+1]),domain,name+" back "+i);
   eq("Whole-frame clock: "+name,back[0],C(growth));
   const out=q.map((v,i)=>growth===0?sub(add(mul(2,v),lo[i],back[i+1]),mul(10,add(lo[i+1],back[i]))):
     i===0?sub(add(v,C(1)),mul(10,lo[1])):sub(add(v,q[i-1],lo[i],back[i]),mul(10,add(lo[i+1],back[i-1]))));
   eq("Whole derived prefix: "+name,out.slice(0,8),expectedPrefix.map(C));
   eq("Exact boundary affine identity: "+name,out[8],boundary);
   for(let i=0;i<8;i++){
     ck("Literal premise coordinate: "+name+"/"+i,t.includes("havehq"+i+":q"+i+"="+prefix[i]+":=by"));
     ck("Literal result coordinate: "+name+"/"+i,t.includes("havehn"+i+":nextColumnsqL"+i+"="+expectedPrefix[i]+":=by"));
     const call=i===0&&growth===1?"next_column_overflow_outerqL(byomega)hGrow":
       (growth===1?"growing_balanceqL"+i+"ha(byomega)(byomega)hGrow":"nongrowing_balanceqL"+i+"ha(byomega)hGrow");
     ck("Exact specialized balance call: "+name+"/"+i,t.includes("havehe:="+call));
   }
   for(let i=0;i<=9;i++)ck("Actual low-carry claim: "+name+"/"+i,t.includes("havehl"+i+":carryq"+i+"="+lo[i][0]+":="));
   for(let i=0;i<=8;i++)ck("Actual reflected-carry claim: "+name+"/"+i,t.includes("havehb"+i+":backCarryqL"+i+"="+back[i][0]+":=by"));
   for(let i=1;i<=8;i++)ck("Explicit low recurrence: "+name+"/"+i,t.includes("change(q"+(i-1)+"+carryq"+(i-1)+")/10="+lo[i][0]));
   ck("Actual bounded tail carry: "+name,t.includes("havehb9Bound:=back_bitqL9ha"));
   ck("Full-interior premise: "+name,t.includes("(hRoom:9≤L)"));
   ck("No stronger prefix or tail premise: "+name,H.binders(H.signature(b.replace(/^private /,""),name).header,name).length===7);
   evidence.frames.push({name,domain:{eighth:domain[0],actual_back9:domain[1]},low:lo,back,output:out,growth,source_header:H.signature(b.replace(/^private /,""),name).header});
 }
 fixedFrame("frame_f_high_eighth",[18,16,13,5,17,6,9,9],[[13,18],[0,1]],[9,16,11,9,13,14,16,9],1,[-10,1,0]);
 fixedFrame("frame_a_small_eighth",[9,16,11,9,13,14,16,9],[[3,8],[0,1]],[10,6,9,2,4,9,12,6],1,[10,1,0]);
 fixedFrame("frame_e_high_eighth",[10,6,9,2,4,9,12,6],[[13,18],[0,1]],[1,7,15,11,6,14,2,9],1,[-3,1,0]);
 fixedFrame("frame_d_medium_eighth",[1,7,15,11,6,14,2,9],[[10,15],[0,1]],[2,15,11,3,14,8,6,9],0,[-20,2,1]);
 function localPort(q,tail,grow){
   const low=[0],back=Array(q.length+1);back[q.length]=tail;
   for(const x of q)low.push(Math.floor((x+low[low.length-1])/10));
   for(let i=q.length-1;i>=0;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
   const out=q.map((x,i)=>grow===0?2*x+low[i]+back[i+1]-10*(low[i+1]+back[i]):
     i===0?x+1-10*low[1]:x+q[i-1]+low[i]+back[i]-10*(low[i+1]+back[i-1]));
   return {q,tail,low,back,out,clock:back[0]};
 }
 const ub=H.block(f.source,"u_eight_frame"),ut=norm(ub);
 for(let bit=0;bit<=1;bit++){
   const row=localPort([2,15,11,3,14,8,6,9],bit,0);
   eq("U actual tail-bit "+bit+" clock",row.clock,0);
   eq("U actual tail-bit "+bit+" R prefix",row.out.slice(0,6),[5,11,3,8,8,17]);
   eq("U actual tail-bit "+bit+" R6",row.out[6],12+bit);
   eq("U actual tail-bit "+bit+" R7",row.out[7]+9*bit,18);
   eq("U actual tail-bit "+bit+" low",row.low,[0,0,1,1,0,1,0,0,0]);
   eq("U actual tail-bit "+bit+" back",row.back,[0,1,1,0,1,0,0,bit,bit]);
   evidence.u_ports.push(row);
 }
 ck("U bound and backward step preserve actual bit",ut.includes("havehb8Bound:=back_bitqL8ha")&&ut.includes("havehb7:backCarryqL7=backCarryqL8"));
 ck("U returns both correlated coefficients",ut.includes("nextColumnsqL6=12+backCarryqL8∧nextColumnsqL7+9*backCarryqL8=18"));
 const rb=H.block(f.source,"r_six_frame"),rt=norm(rb);
 for(let bit=0;bit<=1;bit++)for(let tail=0;tail<=1;tail++){
   const row=localPort([5,11,3,8,8,17,12+bit,18-9*bit],tail,0);
   eq("R correlated port "+bit+"/"+tail+" clock",row.clock,0);
   eq("R correlated port "+bit+"/"+tail+" Q prefix",row.out.slice(0,6),[11,2,7,16,17,15]);
   ck("R correlated port "+bit+"/"+tail+" complete trichotomy",row.out[6]===6||row.out[6]===7||(row.out[6]===8&&row.out[7]===0),row);
   evidence.r_ports.push({...row,original_u_back8:bit});
 }
 ck("R splitting is exhaustive actual bounded bit",rt.includes("by_caseshb0':b=0")&&rt.includes("havehb1':b=1:=byomega")&&rt.includes("by_caseshb7':backCarryqL7=0"));
 ck("R eighth branch retains zero next column",rt.includes("(nextColumnsqL6=8∧nextColumnsqL7=0)"));
 ck("R no unrelated future premise",H.binders(H.signature(rb.replace(/^private /,""),"r_six_frame").header,"r_six_frame").map(x=>x.name).join(",")==="q,L,b,ha,hRoom,hp,hb,h6,h7");
 const qb=H.block(f.source,"q_small_sixth_bad"),qt=norm(qb);
 for(const six of [6,7])for(let tail=0;tail<=1;tail++){
   const row=localPort([11,2,7,16,17,15,six],tail,1);
   eq("Q small port "+six+"/"+tail+" S5",row.out[5],14);
   eq("Q small port "+six+"/"+tail+" S6",row.out[6],six+6);
   const slow=[0];for(const x of [2,4,9,14,15,row.out[5]])slow.push(Math.floor((x+slow[slow.length-1])/10));
   eq("Q small port "+six+"/"+tail+" actual S low6",slow[6],1);
   evidence.q_guards.push({...row,s_guard:six===6?"S6=12 and actual lowS6=1":"S6=13",s_low:slow});
 }
 for(let tail=0;tail<=1;tail++){
   const row=localPort([11,2,7,16,17,15,8,0],tail,1);
   eq("Q eight-zero port "+tail+" S7",row.out[7],8);
   eq("Q eight-zero port "+tail+" actual low8",row.low[8],0);
   eq("Q eight-zero port "+tail+" actual back7",row.back[7],0);
   evidence.q_guards.push({...row,s_guard:"S7=8"});
 }
 ck("Q case source retains actual S low6",qt.includes("(nextColumnsqL6=12∧carry(nextColumnsqL)6=1)"));
 ck("Q low6 proof uses all six actual outputs",qt.includes("change(nextColumnsqL5+carry(nextColumnsqL)5)/10=1")&&qt.includes("rw[hs5,hsl5]"));
 ck("Q zero case uses actual back8 bound",qt.includes("havehb8Bound:=back_bitqL8ha")&&qt.includes("havehSeven:=growing_balanceqL7ha(byomega)(byomega)hGrow"));
 const qSig=H.signature(f.qSupplier,"q_five_prefix_three_nongrowth");
 eq("Reused q-supplier arity",H.binders(qSig.header,"q_five_prefix_three_nongrowth").length,5);
 ck("Reused q-supplier lexical public endpoint",H.block(f.qSupplier,"q_five_prefix_three_nongrowth").startsWith("theorem "));
 const tU=norm(H.block(f.source,"u_eight_prefix_guard_obstruction")),tF=norm(H.block(f.source,"high_eighth_exit_guard_obstruction"));
 ck("Exact actual R port supplier application",tU.includes("r_six_framerL(backCarryuL8)hAdmRhLhRPrefix(back_bituL8hu)hR6hR7"));
 ck("Exact q-five application",tU.includes("GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowthqLhAdmQ(byomega)hQFive"));
 ck("Q prefix truncation from same q",tU.includes("congrArg(funxs:ListNat=>xs.take5)hQPrefix"));
 ck("Exact q-five sixteen-field projection",tU.includes("obtain⟨hQGrow,hwQ,hAdmS,hSNG,_hwS,_hAdmT,hTNG,_hwT,_hAdmW,hWNG,_hwW,hSPrefix,_hTPrefix,_hT4,_hWPrefix,_hW4⟩"));
 ck("Exact bad-row call",tU.includes("q_small_sixth_badqLhAdmQhLhQPrefixhQGrowhSPrefixhQCases"));
 ck("No ninth U assumption",!H.signature(f.source,"u_eight_prefix_guard_obstruction").binders.includes("u 8"));
 ck("High upper bound derived from admissibility",tF.includes("haveh8hi:f8≤18:=hf.2.2.18(byomega)"));
 for(const call of [
   "frame_f_high_eighthfLhfhLhph8loh8hi",
   "frame_a_small_eightha(L+1)hAdmA(byomega)hAPrefixhA8lohA8hi",
   "frame_e_high_eighthe(L+2)hAdmE(byomega)hEPrefixhE8lohE8hi",
   "frame_d_medium_eighthd(L+3)hAdmD(byomega)hDPrefixhD8lohD8hi",
   "u_eight_prefix_guard_obstructionu(L+3)hAdmU(byomega)hUPrefix"
 ])ck("Complete SAME-row application: "+call,tF.includes(call));
 ck("Exact seventh-state identity",tF.includes("havehSameS:iterPairsfL7=(L+4,s):=bysimponly[iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]"));
 ck("All six outputs transported on same seventh state",(tF.match(/simpaonly\[hSameS\]/g)||[]).length===5&&tF.includes("congrArg(funst:Nat×(Nat→Nat)=>st.1)hSameS"));
 const clocks=[1,1,1,0,0,0,1],widthOffsets=[0];for(const c of clocks)widthOffsets.push(widthOffsets.at(-1)+c);
 eq("Exact seven-stage width offsets",widthOffsets,[0,1,2,3,3,3,3,4]);
 const fResult=H.chain(H.signature(f.source,"high_eighth_exit_guard_obstruction").result.replace(/^\s*let s :=[^\n]+\n/,""));
 eq("Six complete high-exit fields",fResult.length,6);
 ck("No hidden selected/tail/canonical hypotheses",!/\b(?:Canonical|selected|Palindrome|tail)\b/.test(H.signature(f.source,"high_eighth_exit_guard_obstruction").binders));
 findings.push(
  {id:"scope",text:"The new physical result is source-reviewed only. No Lean compiler, kernel replay, imported audit process, provider acquisition, host process, ref mutation or activation was executed."},
  {id:"identity",text:"Both public source types and both explicit imported examples are literal and fully applied to all 5 and 6 arguments; source and audit pins are fixed independently of their metadata."},
  {id:"foundation",text:"The import is the exact bound P196.Foundations.LychrelDigitSums source. Four private balance helpers are literal donor copies; all new helper names are declared locally."},
  {id:"uniformity",text:"The F/A/E/D frame checks use affine interval endpoints over the full stated coefficient ranges and an actual carry in [0,1]. They do not sample word widths or rebuild a word/model census."},
  {id:"clock",text:"Actual seven-step clocks are 1,1,1,0,0,0,1, with widths L,L+1,L+2,L+3,L+3,L+3,L+3,L+4."},
  {id:"f8",text:"The physical F endpoint assumes only 13<=F8; F8<=18 follows from admissibility and the stated interior room. The proof transports A8=F8-10, E8=F8 and D8=F8-3."},
  {id:"u8",text:"The independent U endpoint has no ninth-U coefficient premise. It preserves the actual backU8 bit and the correlated R6/R7 alternatives."},
  {id:"r_cases",text:"The R proof retains Q6=6, Q6=7 and the joint Q6=8/Q7=0 arm. The four local bit-port derivations are an exhaustive check of those two explicitly bounded bits, not an additional source assumption."},
  {id:"q_low",text:"Q6=6 yields S6=12 together with actual carry S6=1. That carry is derived from the complete actual S0..5 prefix; it is not inferred from S6 alone."},
  {id:"q_other",text:"Q6=7 yields S6=13; Q6=8 and Q7=0 yield S7=8. Both coefficient13 and coefficient8 arms are retained literally."},
  {id:"q_reuse",text:"The three S/T/W nongrowing clocks are supplied by the exact previously reviewed q-five endpoint. The prior 1155/14 review is bound and not replayed."},
  {id:"same_state",text:"All six high-exit conclusions refer to the same iterPairs F L 7 state after the explicit width identity. No future word or witness is chosen independently."},
  {id:"historical",text:"The author's dependency-peer-pending wording remains immutable historical provenance. This report binds the later q-supplier review separately."},
  {id:"remaining",text:"This leaf does not eliminate F8=10,11,12, any M8 zero/nine arm, or an entire actual current-six branch. The actual palindrome consumer is a separate review."},
  {id:"elaboration",text:"Every literal specialized carry index and mathematical balance has been checked. This is not evidence that Lean has elaborated the tactics or completed any native audit."},
  {id:"no_old_execution",text:"No author builder, old mathematical checker, graph, candidate search, source producer, or historical native stage was executed."}
 );
 return JSON.stringify({
  schema:"p196-independent-cut-eight-high-exit-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
  checks_passed:checks.length,findings_count:findings.length,candidate:{source:EXPECTED.source,audit:EXPECTED.audit,packet:EXPECTED.packet,arguments:[5,6]},
  checks,findings,complete_public_headers:publicHeaders,complete_public_proofs:publicProofs,
  complete_literal_audit:f.audit,exact_primitive_headers:privateHeaders,foundation_api_headers:foundationHeaders,
  reused_q_supplier_header:qSig.header,reused_prior_review:{pin:EXPECTED.qSupplierReview,checks:1155,findings:14,replayed:false},
  interval_and_port_evidence:evidence,seven_step_identity:{clocks,widthOffsets},reviewer_history:input.reviewer_history,
  operations:{cloud_data_review:true,author_builder:false,prior_checker:false,graph:false,census:false,host:false,native:false,provider_original:false,ref:false,activation:false}
 },null,2)+"\n";
}

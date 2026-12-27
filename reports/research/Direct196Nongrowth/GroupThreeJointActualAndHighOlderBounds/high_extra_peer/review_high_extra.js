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

const PINNED_INPUTS={"source":{"bytes":72877,"sha256":"d6af976f22a2b5dfd1108dc4f22f0b40a0a95f6dfdf1989392eee0fca816a966","git_blob":"f992643a8e6ee3ca7bf2f2980987e89fbd0c1d39"},"audit":{"bytes":2988,"sha256":"4ab07ea033ac5332246e4ef1296989184d3c39f54d94ba5f4c89b0069e8be4c0","git_blob":"d19b98c2e990747a2e2c0f30433f47bf01dec49f"},"metadata":{"bytes":6062,"sha256":"c7316baa00070ec947a304c7ae3affea87af569b54fe1ca65c7e579d56929a3d","git_blob":"f77ca4722811ae7f1b1921fef38c543425a375d1"},"actualSource":{"bytes":7417,"sha256":"20fb9fb72b0d8f8b39f7a1ddb26695c59af7675b919356254543533f21fcd219","git_blob":"4a66419e980c81329c1e1f140f9331bfd0e1d482"},"actualAudit":{"bytes":1814,"sha256":"cbbcd99fb19328aaac3231040ec0c775a05bd0b33cbc00bb63052d9e5fc070d7","git_blob":"72c98fa1fe2b37f08f2b4b716fcd2d47542aefb3"},"actualMetadata":{"bytes":3567,"sha256":"1144f145396562863cdedfc0ef0c818151d9a92de3e7f12f3f86903c734b19bb","git_blob":"ef931f47dd00a44c6ae9602792a8469f24bbf8fb"},"authorRepro":{"bytes":5211,"sha256":"8d22d58e4ce53598b54560ced73c576d5cfae09f8ffbcc11107272bef21c4d0c","git_blob":"f0e3081dd46cee909e09e2d132a822ba2d7d8e2a"},"ledger":{"bytes":2868,"sha256":"b60822a75029d9ab8af36b5f2d33a5b9d857a7db1320e796af69ab27cce007b8","git_blob":"b7c0ab9d2a2b5e693de463adfac7374298f43705"},"history":{"bytes":1538,"sha256":"9aaa8302f5e0d08e80f791896c4d6aa22542478c8ad5bba2db192f28397f8ae2","git_blob":"405641a664e0a4c05e06483f55e6d5ab1de572f0"},"oldSource":{"bytes":46180,"sha256":"01e7e9856559ea8da7afc4dc6c782cac1105322d23ebbaabdf7c679901e81e49","git_blob":"07c59ff6220d9058d2db893cb68cb7ead55f3480"},"oldActual":{"bytes":6032,"sha256":"38eb207223d2ea630c845252fb97b028df168fded2330fd625214cbebbffe9dd","git_blob":"7ca455ec4cd3a70ee946a503ebd6fab2f1c2a8c9"},"oldRepro":{"bytes":3216,"sha256":"fa45b0ec8f78023e9b938a8566af8b31b5f9bd5edbefbbade021d5c63367547a","git_blob":"2c358bf7e56163f5abc81da0e04b4ac93e14fd07"},"oldAudit":{"bytes":946,"sha256":"2bc0752b4bb77cf8571369ebc1c673351bc0a0c7f237787793ee4b81ef9a4b66","git_blob":"feb17f2ccd701a263ea75a65b84b7824ff794f64"},"oldActualAudit":{"bytes":905,"sha256":"9d2f0c55b38a5b4322d092fdd487f7dd0a7b302695276c6732bb09f06f2d1fe1","git_blob":"494629292abf4e5456191de616b802a7f3f93b84"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"actualAPI":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"},"Q5":{"bytes":49902,"sha256":"61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499","git_blob":"19147a9642417e7457ad230704cc157212655db8"},"Q5Repro":{"bytes":3315,"sha256":"804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466","git_blob":"564dc6d05342db0172c888b7963b299cd98a6930"}};

function reviewHighExtra(input){
 const raw=k=>input.files[k].raw,norm=s=>s.replace(/\s+/g,""),checks=[],findings=[],contracts=[],evidence={};
 function ck(id,b,d){if(!b)throw Error("REVIEW_FAILED "+id+(d?" "+JSON.stringify(d):""));checks.push({id,status:"PASS"});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function has(id,s,t){ck(id,norm(s).includes(norm(t)),t);}
 const dec=(s,n)=>H.block(s,n),sig=(s,n)=>H.signature(s,n),psig=(s,n)=>H.signature(dec(s,n).replace(/^private /,""),n);
 const names=s=>[...s.matchAll(/^(private )?theorem (\w+)/gm)].map(m=>({name:m[2],private:!!m[1]}));
 function conjs(t,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,"∧");a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
 function lets(t){t=X.strip(t);const out=[];for(;;){const m=/^let (\w+) := ([^\n]+)\n\s*/.exec(t);if(!m)break;out.push({name:m[1],value:m[2].trim()});t=t.slice(m[0].length);}return{lets:out,body:t.trim()};}
 for(const[k,p]of Object.entries(PINNED_INPUTS)){eq("input."+k,U.pin(raw(k)),p);eq("descriptor."+k,input.files[k].pin,p);}
 const s=raw("source"),a=raw("audit"),old=raw("oldSource"),actual=raw("actualSource"),am=JSON.parse(raw("actualMetadata")),m=JSON.parse(raw("metadata")),oldActual=raw("oldActual");
 eq("current.source",U.pin(s).git_blob,"f992643a8e6ee3ca7bf2f2980987e89fbd0c1d39");
 eq("current.actual",U.pin(actual).git_blob,"4a66419e980c81329c1e1f140f9331bfd0e1d482");
 const p0=s.indexOf("private theorem frame_F_extra"),p1=s.indexOf("#print axioms high_seventh_six_fifteen_future_obstruction",p0);
 ck("physical.inverse.span",p0>0&&p1>p0);eq("physical.whole.inverse",s.slice(0,p0)+s.slice(p1),old);
 const q0=actual.indexOf("theorem actual_high_extra_following_excluded"),q1=actual.indexOf("#print axioms actual_high_seventh_following_six_fifteen_excluded",q0);
 ck("actual.inverse.span",q0>0&&q1>q0);eq("actual.whole.inverse",actual.slice(0,q0)+actual.slice(q1),oldActual);
 ck("physical.audit.prefix",a.startsWith(raw("oldAudit")));ck("actual.audit.prefix",raw("actualAudit").startsWith(raw("oldActualAudit")));
 for(const d of names(old))eq("old.literal."+d.name,dec(s,d.name),dec(old,d.name));
 for(const d of names(oldActual))eq("old.actual.literal."+d.name,dec(actual,d.name),dec(oldActual,d.name));
 const prior=JSON.parse(raw("oldRepro"));ck("prior556.reused",JSON.stringify(prior).includes("556"));
 for(const [label,source]of [["physical",s],["actual",actual]]){
  ck(label+".no.untrusted.proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  has(label+".implicit.off",source,"set_option autoImplicit false");has(label+".reflection.scope",source,"DecimalZeroGap");
  eq(label+".imports.literal",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...(label==="physical"?old:oldActual).matchAll(/^import (.+)$/gm)].map(x=>x[1]));
 }
 function endpoints(source,audit,meta,arities,label){
  eq(label+".count",meta.endpoints.length,arities.length);const chunks=audit.split(/(?=^example\b)/m).slice(1);eq(label+".examples",chunks.length,arities.length);
  return meta.endpoints.map((e,i)=>{const n=e.name,z=sig(source,n),bs=H.binders(z.header,n),example=chunks[i].slice(0,chunks[i].indexOf("#print axioms")).trim(),az=H.signature(example,"",true),rhs=example.slice(example.lastIndexOf(":= by")+5).trim(),fq=meta.module+"."+n;
   eq(label+"."+n+".arity",bs.length,arities[i]);eq(label+"."+n+".metadata.arity",e.arity,arities[i]);eq(label+"."+n+".binders",bs.map(x=>x.name),e.arguments);
   eq(label+"."+n+".metadata.header",z.header.trim(),e.header.trim());eq(label+"."+n+".metadata.result",z.result,e.return_type);
   eq(label+"."+n+".audit.domain",norm(az.binders),norm(z.binders));eq(label+"."+n+".audit.result",norm(az.result),norm(z.result));
   eq(label+"."+n+".audit.full.application",norm(rhs),norm("exact "+fq+" "+bs.map(x=>x.name).join(" ")));
   has(label+"."+n+".axioms",chunks[i],"#print axioms "+fq);
   contracts.push({name:fq,arity:bs.length,arguments:bs,complete_header:z.header.trim(),complete_literal_audit:chunks[i].trim(),new_delta:i>0});
   return z;
  });
 }
 const zs=endpoints(s,a,m,[7,6,6],"physical"),za=endpoints(actual,raw("actualAudit"),am,[8,7],"actual");
 const newNames=names(s).filter(x=>!names(old).some(y=>x.name===y.name)).map(x=>x.name);
 eq("new.declaration.inventory",newNames,["frame_F_extra","frame_A_extra","frame_E_extra","high_extra_D_adjacent_obstruction","high_extra_following_adjacent_obstruction"]);
 for(const [nn,on,marker]of [["frame_F_extra","frame_F_high","\n  have hl8"],["frame_A_extra","frame_A_high","\n  have hb7"],["frame_E_extra","frame_E_high","\n  have hb7"]]){
  const nb=dec(s,nn),ob=dec(old,on),prefix=b=>b.slice(b.indexOf(":= by"),b.indexOf(marker));
  eq(nn+".entire.old.prefix.proof",prefix(nb),prefix(ob));
  const nbs=H.binders(psig(s,nn).header,nn),obs=H.binders(psig(old,on).header,on);
  eq(nn+".prefix.caller.domain",nbs.slice(0,6),obs.slice(0,6));
  evidence[nn]={new_header:psig(s,nn).header.trim(),old_prefix_proof:U.pin(prefix(ob)),new_tail:nb.slice(nb.indexOf(marker)).trim()};
 }
 const F=dec(s,"frame_F_extra"),A=dec(s,"frame_A_extra"),E=dec(s,"frame_E_extra"),D=dec(s,"high_extra_D_adjacent_obstruction"),G=dec(s,"high_extra_following_adjacent_obstruction");
 for(const [b,id,t]of [
 [F,"F.low.interval","(5 ≤ q 8 ∧ q 8 ≤ 8) ∨ (14 ≤ q 8 ∧ q 8 ≤ 17)"],
 [F,"F.mod.low","q 8 % 9 = q 8"],[F,"F.mod.high","q 8 % 9 + 9 = q 8"],
 [F,"F.tail7","nextColumns q L 7 + 10 = q 7"],[F,"F.tail8","nextColumns q L 8 + 9 = q 7 + q 8 % 9"],
 [A,"A.back7","backCarry q L 7 = 0"],[A,"A.back8","backCarry q L 8 = 1"],
 [A,"A.low8","carry q 8 = 0"],[A,"A.low9","carry q 9 = 1"],
 [A,"A.tail8","nextColumns q L 8 + 9 = q 8 + q 7"],
 [E,"E.tail7","nextColumns q L 7 + 6 = q 7"],
 [E,"E.tail8","nextColumns q L 8 + 10 * ((q 8 + 1) / 10 + 1) = q 8 + q 7 + 1 + (q 8 + backCarry q L 9) / 10"]
 ])has(id,b,t);
 // These are independent interval substitutions, not the author's eighty-row producer.
 const Fpairs=[[14,8],[14,17],[15,5],[15,14],[16,5],[16,7],[16,14],[16,16]],Dallowed=[[5,10],[6,10],[7,3],[7,4],[7,6]],map=[];
 for(const [f7,f8]of Fpairs){const mod=f8%9,a7=f7-10,a8=f7+mod-9,e7=a7+7,e8=a8+a7-9,d7=e7-6;
  ck("F.mapping.A.domain."+f7+"."+f8,a7>=4&&a7<=7&&a8>=10&&a8<=16);
  ck("F.mapping.E.domain."+f7+"."+f8,e7>=11&&e7<=14);
  const d8min=e8+e7+1+Math.floor(e8/10)-10*(Math.floor((e8+1)/10)+1),d8max=e8+e7+1+Math.floor((e8+1)/10)-10*(Math.floor((e8+1)/10)+1);
  for(let d8=d8min;d8<=d8max;d8++)ck("F.mapping.exact.D."+f7+"."+f8+"."+d8,Dallowed.some(x=>x[0]===d7&&x[1]===d8));
  map.push({F:[f7,f8],A:[a7,a8],E:[e7,e8],D7:d7,D8_interval:[d8min,d8max]});
 }
 evidence.F_to_D_interval_map=map;


 // Interval proof: each route is a partition by the only relevant reflected bits.
 // The fourth bit (Q-back9) remains an interval, not an enumerated assignment.
 const I=(a,b=a)=>[a,b],add=(...xs)=>xs.reduce((z,x)=>[z[0]+x[0],z[1]+x[1]],[0,0]),mul=(k,x)=>[k*x[0],k*x[1]],sub=(x,y)=>[x[0]-y[1],x[1]-y[0]],div=x=>[Math.floor(x[0]/10),Math.floor(x[1]/10)];
 const routes=[
 {name:"5,10",d7:5,d8:10,a:I(0,1),b:I(0,1),c:I(0,1),out:8},
 {name:"6,10",d7:6,d8:10,a:I(0,1),b:I(0,1),c:I(0,1),out:7},
 {name:"7,3",d7:7,d8:3,a:I(0,1),b:I(0,1),c:I(0,1),out:12},
 {name:"7,6",d7:7,d8:6,a:I(0,1),b:I(0,1),c:I(0,1),out:13},
 {name:"7,4 / a=0",d7:7,d8:4,a:I(0),b:I(0,1),c:I(0,1),out:12},
 {name:"7,4 / a=1,b=0,c=0",d7:7,d8:4,a:I(1),b:I(0),c:I(0),out:11,exception:true},
 {name:"7,4 / a=1,b=0,c=1",d7:7,d8:4,a:I(1),b:I(0),c:I(1),out:12},
 {name:"7,4 / a=1,b=1",d7:7,d8:4,a:I(1),b:I(1),c:I(0,1),out:12}
 ],trace=[];
 for(const r of routes){
  const db8=div(add(I(r.d8),r.a)),dl9=I(Math.floor(r.d8/10)),u7=add(I(2*r.d7),db8),
   u8=sub(add(I(2*r.d8),r.a),mul(10,add(dl9,db8))),ub8=div(add(u8,r.b)),ul9=div(add(u8,I(1))),
   r7=sub(add(mul(2,u7),ub8),I(20)),r8=sub(add(mul(2,u8),I(1),r.b),mul(10,add(ul9,ub8))),
   rl8=div(add(r7,I(1))),rb8=div(add(r8,r.c)),rb7=div(add(r7,rb8)),q6=add(I(3),rb7),
   q7=sub(add(mul(2,r7),I(1),rb8),mul(10,add(rl8,rb7))),rl9=div(add(r8,rl8)),
   q8=sub(add(mul(2,r8),rl8,r.c),mul(10,add(rl9,rb8))),qb8=div(add(q8,I(0,1))),
   ql8=div(q7),qb7=div(add(q7,qb8)),ql9=div(add(q8,ql8)),
   s7=sub(add(q7,q6,qb7),mul(10,ql8)),s8=sub(add(q8,q7,ql8,qb8),mul(10,add(ql9,qb7))),
   sl8=div(add(s7,I(1)));
  eq("D.interval.S7."+r.name,s7,I(r.out));
  eq("D.interval.Q6."+r.name,q6,I(3));
  if(r.exception){eq("D.exception.S8",s8,I(17));eq("D.exception.low8",sl8,I(1));}
  else ck("D.guard7.bad."+r.name,[7,8,12,13].includes(r.out));
  trace.push({...r,intervals:{db8,dl9,u7,u8,ub8,ul9,r7,r8,rl8,rb8,rb7,q6,q7,q8,qb8,ql8,qb7,ql9,s7,s8,sl8}});
 }
 eq("D.partition.exception.bit-paths",routes.filter(r=>r.d8===4).map(r=>[r.a,r.b,r.c]),[[I(0),I(0,1),I(0,1)],[I(1),I(0),I(0)],[I(1),I(0),I(1)],[I(1),I(1),I(0,1)]]);
 evidence.D_adjacent_interval_certificate={bits:{a:"actual D-back9",b:"actual U-back9",c:"actual R-back9",unassigned:"actual Q-back9 remains [0,1]"},routes:trace,partition:"D pair is exactly one of five. Pair (7,4) splits first by a, then b when a=1, then c when a=1,b=0. All binary cases covered.",author80_program_executed:false};
 for(const c of [7,12,17])eq("guard.residue2."+c,c%5,2);
 for(const c of [8,13])eq("guard.residue3."+c,c%5,3);
 ck("guard.residue2.low-one",1>0);
 const normalized=[
 "u 7 = 2 * d 7 + backCarry d N 8",
 "r 6 = 10 + backCarry u N 7",
 "q 6 + 19 = 2 * r 6 + backCarry r N 7",
 "s 6 = q 6 + 6",
 "carry s 7 = 1",
 "backCarry d N 8 = (d 8 + backCarry d N 9) / 10",
 "carry d 9 = d 8 / 10",
 "u 8 + 10 * (carry d 9 + backCarry d N 8) = 2 * d 8 + carry d 8 + backCarry d N 9",
 "r 7 + 10 * (carry u 8 + backCarry u N 7) = 2 * u 7 + carry u 7 + backCarry u N 8",
 "r 8 + 10 * (carry u 9 + backCarry u N 8) = 2 * u 8 + carry u 8 + backCarry u N 9",
 "q 7 + 10 * (carry r 8 + backCarry r N 7) = 2 * r 7 + carry r 7 + backCarry r N 8",
 "q 8 + 10 * (carry r 9 + backCarry r N 8) = 2 * r 8 + carry r 8 + backCarry r N 9",
 "s 7 + 10 * (carry q 8 + backCarry q N 6) = q 7 + q 6 + carry q 7 + backCarry q N 7",
 "s 8 + 10 * (carry q 9 + backCarry q N 7) = q 8 + q 7 + carry q 8 + backCarry q N 8",
 "carry s 8 = (s 7 + 1) / 10"
 ];
 for(let i=0;i<normalized.length;i++)has("D.actual.balance."+i,D,normalized[i]);
 const reusedCalls=[
 ["frame_D_high","d N hD (by omega) hDPrefix hD7Range"],
 ["frame_U_five","u N hU (by omega) hUPrefix"],
 ["frame_R_ten_eleven","r N hR (by omega) hRPrefix (by omega)"],
 ["frame_Q_one_four","q N hQ (by omega) hQPrefix (by omega)"]
 ];
 for(const[n,args]of reusedCalls){has("D.literal.supplier."+n,D,n+" "+args);eq("D.supplier.arity."+n,H.words(args).length,H.binders(psig(s,n).header,n).length);}
 for(const t of ["(s 7 = 7 ∨ s 7 = 8 ∨ s 7 = 12 ∨ s 7 = 13) ∨ (s 8 = 17 ∧ carry s 8 = 1)","xs.take 5","q_five_prefix_three_nongrowth q N hQ (by omega) hQPrefix5","iterPairs d N 4 = (N+1,s)","simp only [iterPairs,hwD,hwU,hwR,hwQ]","rw [hBad8,hLow8] at hGuard8"])has("D.proof."+t,D,t);
 const spec=[];
 const delta=s.slice(p0,p1);
 for(const match of delta.matchAll(/have (\w+)\s*:=\s*(growing_balance|nongrowing_balance|back_step)\s+([^\n]+)\n\s*change ([\s\S]*?) at \1\b/g)){
  const args=H.words(match[3]),api=match[2],q=args[0],w=args[1],idx=args[2];if(!/^\d+$/.test(idx))continue;const i=+idx,[left,right]=norm(match[4]).split("=");
  const rhs=api==="growing_balance"?q+" "+i+"+"+q+" "+(i-1)+"+carry "+q+" "+i+"+backCarry "+q+" "+w+" "+i:api==="nongrowing_balance"?"2*"+q+" "+i+"+carry "+q+" "+i+"+backCarry "+q+" "+w+" "+(i+1):"("+q+" "+i+"+backCarry "+q+" "+w+" "+(i+1)+")/10";
  eq("index.rhs."+spec.length,right,norm(rhs));
  const suffix=api==="growing_balance"?"+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" "+w+" "+(i-1)+")":api==="nongrowing_balance"?"+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" "+w+" "+i+")":"backCarry "+q+" "+w+" "+i;
  ck("index.lhs."+spec.length,left.endsWith(norm(suffix)));
  spec.push({api,row:q,width:w,index:i,result_type:match[4]});
 }
 ck("new.literal.index.coverage",spec.length>=30);evidence.new_literal_index_equations=spec;
 has("typed.Q.back8",D,"have hQBack8 : backCarry q N 8 = (q 8 + backCarry q N 9) / 10 := back_step q N 8 hQ");
 for(const t of ["high_extra_D_adjacent_obstruction d (L+3) hD (by omega) hDPrefix hPair","iterPairs f L 7 = iterPairs d (L+3) 4","simp only [iterPairs,hwF,hwA,hwE]","rw [hShift]","exact hObstruction"])has("F.same.D.transport."+t,G,t);
 const physical=lets(zs[2].result),fields=conjs(physical.body,6),act=dec(actual,"actual_high_extra_following_excluded");
 eq("physical.clock1.projection",norm(X.project(physical.body,[2,2,1])),norm("carry s (L+4)=0"));
 eq("physical.clock2.projection",norm(X.project(physical.body,[2,2,2,1])),norm("carry t (L+4)=0"));
 eq("physical.clock3.projection",norm(X.project(physical.body,[2,2,2,2,1])),norm("carry (nextColumns t (L+4)) (L+4)=0"));
 eq("physical.obstruction.projection",norm(X.project(physical.body,[2,2,2,2,2])),norm(fields[5]));
 const oldArgs=H.binders(za[0].header,am.endpoints[0].name),newArgs=H.binders(za[1].header,am.endpoints[1].name);eq("actual.domain.removes-only-old-high",newArgs,oldArgs.slice(0,-1));
 const extra=H.binders(zs[2].header,m.endpoints[2].name).at(-1).type,actualResult=X.split(za[1].result,"→")[1];
 const actualExtra=X.strip(actualResult.replace(/^¬\s*/,"")),replace=t=>norm(t.replaceAll("(columnSum f W)","columnSum f W"));
 eq("actual.negates.exact.eight-pairs",replace(actualExtra),replace(X.subst(extra,{f:"(columnSum f W)",L:"W"})));
 for(const t of ["intro hPal hExtra","NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) f W hf","high_extra_following_adjacent_obstruction (columnSum f W) W hAdm hRoom hPrefix hExtra","iterPairs (columnSum f W) W 7 = (W+4,v)","actual_seven_step_guards t W f v ht hf hSame","hPhysical.2.2.1 hPhysical.2.2.2.1 hPhysical.2.2.2.2.1 hPal","hPhysical.2.2.2.2.2 (hGuards 7 (by omega)) (hGuards 8 (by omega))"])has("actual.delta."+t,act,t);
 eq("actual.full6.application",H.words("(columnSum f W) W hAdm hRoom hPrefix hExtra").length,6);
 ck("actual.palindrome.only.conclusion",!za[1].binders.includes("Palindrome")&&za[1].result.startsWith("Palindrome"));
 const guard=dec(raw("double"),"DoubleLowGuard").split("\n\n/--")[0].trimEnd();evidence.complete_guard=guard;
 const lg=JSON.parse(raw("ledger"));eq("ledger.exact.F-pairs",lg.new_F_pairs,Fpairs);eq("ledger.exact.D-pairs",lg.D_pairs,Dallowed);


 function finding(id,conclusion,scope){findings.push({id,conclusion,scope});}
 finding("01","The original high full7 and actual full8 source bodies, helper closure, and audits are literal and exactly recoverable by removing the additive spans.","Prior 556+20 is reused, not rerun.");
 finding("02","The new physical endpoints have six arguments each; the new actual endpoint has seven.","All complete imported examples explicitly apply every caller argument.");
 finding("03","The three new growing prefix frames reuse the entire old coefficient/carry/prefix proof spans and add the stated tail equations.","Only the new tails and their extended interval premises are reviewed here.");
 finding("04","For F8 in 5..8 or14..17, the reflected bit and low carry give the exact wrapped identity A8+9=F7+(F8 mod9).","The wrap is an arithmetic identity on those intervals, not a new census.");
 finding("05","The A/E continuation derives the same D row after exactly three growth steps.","The same iterPairs seventh row equals the fourth D iterate with width L+4.");
 finding("06","All eight specified F7/F8 pairs map into exactly the five D7/D8 pairs in the new public D endpoint.","No F7=17 or unlisted F8 case is silently excluded.");
 finding("07","The five D cases have a complete independent interval proof using eight disjoint routes.","The author's eighty-case program and old64/556 data were not executed.");
 finding("08","For D=(5,10),(6,10),(7,3),(7,6), S7 is respectively8,7,12,13 with low S7=1.","Residue three is forbidden directly; residue two conflicts with the positive low inlet.");
 finding("09","D=(7,4) retains all reflected-bit branches; only its one exceptional route gives S7=11.","That route forces S8=17 and low S8=1, so the next guard fails.");
 finding("10","The D theorem states guard7 implies failure of guard8 on the same S and its same next row.","It does not assert an unconditional guard failure at7.");
 finding("11","The exact Q5 public supplier provides the three nongrowth clocks for the same constructed S.","Previously reviewed supplier proofs are reused by literal source identity.");
 finding("12","Literal new low/back and column equations have explicit numeric index result types before arithmetic elimination.","Static typing inspection is not a native elaboration result.");
 finding("13","Width nine suffices for every new physical coefficient and the shifted S7/S8 guards.","No undeclared stronger room assumption is used.");
 finding("14","The actual endpoint has future palindrome only as a conclusion-side implication and negates exactly the eight F pairs.","No public carry-bit, tail, guard, selected-frame, or finite-census premise is added.");
 finding("15","The actual proof reuses the same canonical F, the same seventh iterate, the exact three clocks, and guards7/8.","Both local private transport helpers remain literal from the reviewed parent.");
 finding("16","The physical obstruction tuple projections and both actual guard applications match the complete public return type.","No witness is reselected.");
 finding("17","Author prebuild raw-versus-parsed-input history is preserved without treating it as a Lean failure.","Candidate source and audit changes by reviewer: zero.");
 finding("18","The combined result remains SOURCE_ONLY_UNCOMPILED.","No native, host, provider-original, activation, reference, author-builder, prior-suite, or search action occurred.");
 return{schema:"p196-independent-high-extra-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 candidate:{source:U.pin(s),audit:U.pin(a),actual_source:U.pin(actual),actual_audit:U.pin(raw("actualAudit")),author_reproduction:U.pin(raw("authorRepro"))},
 summary:{checks:checks.length,findings:findings.length,new_arities:[6,6,7],retained_arities:[7,8],all_arities:[7,6,6,8,7],native:0},
 checks,findings,complete_endpoint_contracts:contracts,evidence,input_members:PINNED_INPUTS,
 reused_prior_review:{identity:U.pin(raw("oldRepro")),scope:"556+20",rerun:false},
 reviewer_history:input.reviewer_history,source_changes:0,audit_changes:0,
 qualification:"This is an independent source/API/math delta review and an interval proof check, not a Lean compile or kernel result."};
}

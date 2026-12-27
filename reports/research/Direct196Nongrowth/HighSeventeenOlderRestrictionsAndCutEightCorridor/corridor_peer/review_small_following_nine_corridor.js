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
    "bytes": 26327,
    "sha256": "6a3bb0bce6652628c1b59cd9bcfb616b5331728fd9e2adfadc05e1979b000c76",
    "git_blob": "54b87e20e2bcd26631dd8493c6e4eb1ec974375c"
  },
  "audit": {
    "bytes": 11483,
    "sha256": "63a310c88d3f76bdf6e72fdc63472a74c1091f9d0c952a892a02f0b25acef0fd",
    "git_blob": "c725eff183509adcf65dd8ee52eb14fc15de0579"
  },
  "metadata": {
    "bytes": 23790,
    "sha256": "d2ffc5beff551321f1d14ecc8f3795e92f2628df147f77ffe1578da0463d8bc8",
    "git_blob": "b7dfb4be4439075fbc15e6276fe6d3afff16082f"
  },
  "provenance": {
    "bytes": 9945,
    "sha256": "01de1122b0370c4003f6ca150028f98f97c335a598ef189063b4011345ba362f",
    "git_blob": "d6017c1beea941d7e1d1afa85c03218cbd23e632"
  },
  "authorRepro": {
    "bytes": 3062,
    "sha256": "52c2733f99ad8aff790d654a62a2cb64bb1a996196f265e8517440742d87703a",
    "git_blob": "4bd8aa908eb4ad43ae5fe06c435f1ff113818412"
  },
  "parentSource": {
    "bytes": 21652,
    "sha256": "2fd3c5c529930a366dd395d38254d66c1b3596cefb5e7ec85dc47e0637af4d9b",
    "git_blob": "c3e7fa01abfdf1baca55f9648814053dce7db693"
  },
  "parentAudit": {
    "bytes": 7471,
    "sha256": "fe45cb06cf5d33c118ad394872f1615ebe5ca59970bd316e6a9f667e55edc66f",
    "git_blob": "1b5bfe9703b8841268d34355dceea0b5de5e38c5"
  },
  "parentAuthorRepro": {
    "bytes": 4028,
    "sha256": "72352909ac1ce6d04ec541391cbb744a77e217142c5b028b4f4c0daee673c2c5",
    "git_blob": "8cd5f81706d8b72f33947308d5d6c63cf3fe2720"
  },
  "parentProvenance": {
    "bytes": 4623,
    "sha256": "dcdaa79a678bf559a666e8f0a9f8f260e0860f87c97d989de9798e07d0aa0bee",
    "git_blob": "451c3bed6e436c07ca2969382f97894ad5ea2a9b"
  },
  "authorHistory": {
    "bytes": 1144,
    "sha256": "bbdf0d8ea9bf1c805c2991e059cad00c792604d87f6c1a955c5a3f29443a45d2",
    "git_blob": "fe26d21c29cdc02907aae1fb433a852b4cb27ea2"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "literalPrimitiveDonor": {
    "bytes": 19925,
    "sha256": "092e380ca5e72e7b7f07e897cab030ef3b224762d6b561fc73ae6987b059a7f4",
    "git_blob": "33125dacccdaf4874dd1522b1428fbd35e5dc9d4"
  },
  "literalPrimitivePeer": {
    "bytes": 4227,
    "sha256": "2b40e3e16c1febbdd6405265aa34ed8dd85bbea246bd87b84801e5150d4e7388",
    "git_blob": "0cd035a391e35fd677c28b1df90cc9506d89da78"
  }
};

function reviewSmallFollowingNineCorridor(I){
 const checks=[],findings=[],contracts=[],symbolic=[],certificates=[];
 function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
 function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>500?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
 function norm(s){return X.strip(s).replace(/\s+/g,"");}
 function same(id,a,b){eq(id,norm(a),norm(b));}
 function has(id,s,t){ck(id,s.includes(t),{required:t});}
 function seq(t,op,n){const out=[];for(let i=0;i<n-1;i++){const p=X.split(X.strip(t),op);out.push(X.strip(p[0]));t=p[1];}out.push(X.strip(t));return out;}
 function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
 function psig(s,n){let t=H.block(s,n).replace(/^private /,"");if(!/:=\s*by\b/.test(t)){const at=t.lastIndexOf(":=");t=t.slice(0,at)+":= by\nexact "+t.slice(at+2);}return H.signature(t,n);}
 function argsAt(s,n,num,occ=0){
  let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}
  let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Incomplete external call "+n);}if(st.pop()!==C[c])throw Error("Call grouping "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}
  throw Error("Incomplete call "+n);
 }
 const F={};eq("input.schema",I.schema,"p196-independent-nine-corridor-input-v1");
 for(const[k,p]of Object.entries(PINNED_INPUTS)){ck("input.present."+k,typeof I.files[k]?.raw==="string");for(const f of ["bytes","sha256","git_blob"])eq("input.pin."+k+"."+f,U.pin(I.files[k].raw)[f],p[f]);F[k]=I.files[k].raw;}
 const module="P196.Direct196Nongrowth.GroupThreeSmallFollowingNineCorridor",meta=JSON.parse(F.metadata),prov=JSON.parse(F.provenance);
 const names=["small_following_nine_corridor_step","small_following_nine_corridor_first_exit","small_following_nine_corridor_first_exit_of_nongrowth"],sigs=names.map(n=>H.signature(F.source,n));
 const commonNames="m k j c b f N i hm hk hj hc hb hi0 hi hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hPrevious hMLow hMBack hLow hBack".split(" ");
 eq("source.only_exact_Foundation_import",[...F.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
 eq("source.public_inventory",[...F.source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names);
 eq("metadata.module",meta.module,module);eq("metadata.source",meta.source,U.pin(F.source));eq("metadata.audit",meta.audit,U.pin(F.audit));eq("metadata.only_Foundation",meta.imports,["P196.Foundations.LychrelDigitSums"]);
 has("source.autoimplicit",F.source,"set_option autoImplicit false");has("source.async",F.source,"set_option Elab.async false");
 for(const t of ["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization","set_option autoImplicit false"]){has("source.scope."+t,F.source,t);has("audit.scope."+t,F.audit,t);}
 ck("source.ordinary_proofs",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(F.source.replace(/\/-[\s\S]*?-\//g,"")));
 const starts=[...F.audit.matchAll(/^example\b/gm)].map(x=>x.index),ex=starts.map((p,i)=>F.audit.slice(p,i+1<starts.length?starts[i+1]:F.audit.length));
 eq("audit.count",ex.length,3);eq("metadata.endpoint_order",meta.endpoints.map(x=>x.name),names);
 for(let j=0;j<3;j++){
  const n=names[j],sig=sigs[j],bs=H.binders(sig.header,n),a=H.signature(ex[j],"",true),ba=H.binders(a.header,"example"),md=meta.endpoints[j],expected=j===1?[...commonNames,"hOuterNotNine"]:commonNames;
  eq("contract."+j+".arity",bs.length,[30,31,30][j]);eq("contract."+j+".names",bs.map(x=>x.name),expected);eq("contract."+j+".metadata_args",md.arguments,expected);eq("contract."+j+".metadata_arity",md.argument_count,expected.length);
  same("contract."+j+".metadata_complete_type",sig.type,md.complete_type);same("contract."+j+".metadata_expanded_type",a.type,md.expanded_audit_type);same("contract."+j+".whole_imported_type",a.type,sig.type);
  for(let z=0;z<bs.length;z++){eq("contract."+j+".audit_binder_name."+z,ba[z].name,bs[z].name);same("contract."+j+".audit_binder_type."+z,ba[z].type,bs[z].type);}
  const app=/^\s*exact\s+(\S+)\s+([^\n]+)$/m.exec(ex[j]);ck("audit."+j+".application",!!app);eq("audit."+j+".fq",app[1],module+"."+n);eq("audit."+j+".all_args",app[2].trim().split(/\s+/),expected);
  has("audit."+j+".axioms",F.audit,"#print axioms "+module+"."+n);
  contracts.push({name:module+"."+n,arity:bs.length,complete_public_header:sig.header,complete_imported_audit:ex[j]});
 }
 eq("contract.complete_explicit_arguments",91,contracts.reduce((s,v)=>s+v.arity,0));
 for(const n of names.slice(0,2))eq("parent.literal_declaration."+n,H.block(F.source,n),H.block(F.parentSource,n));
 eq("parent.whole_source_inverse",F.source.replace(prov.addition,""),F.parentSource);
 eq("parent.whole_audit_inverse",F.audit.replace(prov.audit_addition,""),F.parentAudit);
 eq("parent.source_identity",prov.old_source,U.pin(F.parentSource));eq("parent.author_repro_identity",prov.old_reproduction,U.pin(F.parentAuthorRepro));
 eq("parent.source_addition_unique",F.source.split(prov.addition).length-1,1);eq("parent.audit_addition_unique",F.audit.split(prov.audit_addition).length-1,1);
 const parentRepro=JSON.parse(F.parentAuthorRepro);eq("parent.author_only_checks",parentRepro.author_checks,92);ck("parent.no_prior_peer_promoted",parentRepro.qualification.includes("independent review and native execution pending"));
 const commonTypes=[
 ["m","Nat → Nat"],["k","Nat → Nat"],["j","Nat → Nat"],["c","Nat → Nat"],["b","Nat → Nat"],["f","Nat → Nat"],["N","Nat"],["i","Nat"],
 ["hm","Admissible N m"],["hk","Admissible (N+1) k"],["hj","Admissible (N+1) j"],["hc","Admissible (N+1) c"],["hb","Admissible (N+1) b"],
 ["hi0","0<i"],["hi","i<N"],["hMGrow","carry m N=1"],["hKNG","carry k (N+1)=0"],["hJNG","carry j (N+1)=0"],["hCNG","carry c (N+1)=0"],["hBNG","carry b (N+1)=0"],
 ["hPrevious","m (i-1)=9"],["hMLow","carry m i=1"],["hMBack","backCarry m N i=0"],
 ["hLow","carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=0"],
 ["hBack","backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧ backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1"]
 ];
 for(let j=0;j<3;j++){
  const bs=H.binders(sigs[j].header,names[j]);for(const[n,t]of commonTypes)same("domain."+j+"."+n,bs.find(z=>z.name===n).type,t);
  for(const[n,q,r,width]of [["hMK","m","k","N"],["hKJ","k","j","(N+1)"],["hJC","j","c","(N+1)"],["hCB","c","b","(N+1)"],["hBF","b","f","(N+1)"]]){
   const expected=j===0?"nextColumns "+q+" "+width+" i="+r+" i":"∀ r, r<N+1 → nextColumns "+q+" "+width+" r="+r+" r";
   same("domain."+j+".map."+n,bs.find(z=>z.name===n).type,expected);
  }
 }
 same("domain.finite.explicit_outer",H.binders(sigs[1].header,names[1]).find(z=>z.name==="hOuterNotNine").type,"m 0≠9");
 eq("domain.derived_outer_removes_one_binder",H.binders(sigs[1].header,names[1]).filter(b=>b.name!=="hOuterNotNine").map(b=>({name:b.name,type:norm(b.type)})),H.binders(sigs[2].header,names[2]).map(b=>({name:b.name,type:norm(b.type)})));
 same("domain.derived_finite_result_literal",sigs[2].result,sigs[1].result);
 const helpers=["ng_emission","low_bounds","back_bounds","ng_relation","back_bit","growth_identity","first_nonzero_upto"];
 eq("helpers.local_visibility",[...F.source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),helpers);
 for(const n of helpers)eq("helpers.parent_literal."+n,H.block(F.source,n),H.block(F.parentSource,n));
 for(const n of helpers.slice(0,4))eq("helpers.reviewed33125_literal."+n,H.block(F.source,n),H.block(F.literalPrimitiveDonor,n));
 eq("helpers.reviewed935_binding",JSON.parse(F.literalPrimitivePeer).report.passed,935);
 for(const n of ["column_equation","back_column_equation","carry_bounded","output_bounded","next_column_overflow_interior","next_column_overflow_outer"])ck("Foundation.public."+n,new RegExp("^theorem "+n+"\\b","m").test(F.foundation));
 same("helper.growth_identity.result",psig(F.source,"growth_identity").result,"nextColumns q N i+10*carry q (N-(i-1))=output q i+q (i-1)+carry q (N-i)");
 has("helper.growth_identity.correct_api",H.block(F.source,"growth_identity"),"next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg");
 has("helper.growth_identity.index",H.block(F.source,"growth_identity"),"have hind : N-i+1 = N-(i-1) := by omega");
 has("helper.growth_identity.equation",H.block(F.source,"growth_identity"),"rw [hind] at he");
 same("Foundation.growth_balance",H.signature(F.foundation,"next_column_overflow_interior").result,"nextColumns q L i+10*(carry q (i+1)+carry q (L-i+1))=q i+q (i-1)+carry q i+carry q (L-i)");
 same("Foundation.low_balance",H.signature(F.foundation,"column_equation").result,"output q i+10*carry q (i+1)=q i+carry q i");
 same("Foundation.outer_balance",H.signature(F.foundation,"next_column_overflow_outer").result,"nextColumns q L 0+10*carry q 1=q 0+1");
 same("helper.back_bit.result",psig(F.source,"back_bit").result,"backCarry q L i≤1");
 has("helper.back_bit.bounded_index",H.block(F.source,"back_bit"),"carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le _ _)");

 const low=v=>"("+["k","j","c","b"].map((q,z)=>"carry "+q+" (i+1)="+v[z]).join(" ∧ ")+")";
 const back=v=>"("+["k","j","c","b"].map((q,z)=>"backCarry "+q+" (N+1) (i+1)="+v[z]).join(" ∧ ")+")";
 const band=(a)=>a.join(" ∧ ");
 const repeatFields=["k i=9","j i=9","c i=9","b i=9","f i=9","carry m (i+1)=1","backCarry m N (i+1)=0",low([0,1,0,0]),back([1,0,1,1])];
 const twoFields=["k i=12","j i=4","c i=9","b i=9","f i=9","carry m (i+1)=0",low([1,0,0,0]),back([0,0,1,1])];
 const threeZero=["j i=6","c i=14","b i=9","f i=9",low([1,0,1,0]),back([0,1,1,1])];
 const threeOne=["j i=7","c i=15+backCarry j (N+1) (i+1)","b i=10+2*backCarry j (N+1) (i+1)+backCarry c (N+1) (i+1)","f i=4*backCarry j (N+1) (i+1)+2*backCarry c (N+1) (i+1)+backCarry b (N+1) (i+1)","f i≤7",low([1,0,1,1]),"backCarry k (N+1) (i+1)=1"];
 const fourZero=["j i=8","c i=17+backCarry j (N+1) (i+1)","b i=14+2*backCarry j (N+1) (i+1)+backCarry c (N+1) (i+1)","f i=8+4*backCarry j (N+1) (i+1)+2*backCarry c (N+1) (i+1)+backCarry b (N+1) (i+1)","8≤f i","f i≤15",low([1,0,1,1]),"backCarry k (N+1) (i+1)=0"];
 const fourOne=["j i=9","c i=9","b i=9","f i=9",low([1,1,0,0]),back([1,0,1,1])];
 const components=seq(sigs[0].result,"∧",5);
 same("step.complete_current_coefficient_set",components[0],"m i=2 ∨ m i=3 ∨ m i=4 ∨ m i=9");
 for(const [idx,ant,expected]of [[1,"m i=9",repeatFields],[2,"m i=2",twoFields]]){
  const p=X.split(components[idx],"→");same("step.implication."+idx,p[0],ant);
  const actual=seq(p[1],"∧",expected.length);for(let z=0;z<expected.length;z++)same("step.family."+idx+".field."+z,actual[z],expected[z]);
 }
 for(const[idx,mi,ki,left,right]of [[3,3,13,threeZero,threeOne],[4,4,14,fourZero,fourOne]]){
  const p=X.split(components[idx],"→");same("step.implication."+idx,p[0],"m i="+mi);
  const pre=seq(p[1],"∧",3);same("step.exit.K."+mi,pre[0],"k i="+ki);same("step.exit.lowM."+mi,pre[1],"carry m (i+1)=0");
  const alt=seq(pre[2],"∨",2);
  for(const[z,row]of [[0,left],[1,right]]){const fields=seq(alt[z],"∧",row.length);for(let k=0;k<row.length;k++)same("step.family."+idx+"."+z+".field."+k,fields[k],row[k]);}
 }
 const families=[
 {id:"repeat9",m:9,k:9,j:9,c:9,b:9,f:9,lowM:1,backM:0,low:[0,1,0,0],back:[1,0,1,1]},
 {id:"exit2",m:2,k:12,j:4,c:9,b:9,f:9,lowM:0,low:[1,0,0,0],back:[0,0,1,1]},
 {id:"exit3Kback0",m:3,k:13,j:6,c:14,b:9,f:9,lowM:0,low:[1,0,1,0],back:[0,1,1,1]},
 {id:"exit3Kback1",m:3,k:13,j:7,c:"15+Jback",b:"10+2*Jback+Cback",f:"4*Jback+2*Cback+Bback",fRange:[0,7],lowM:0,low:[1,0,1,1],backK:1,free_actual_ports:["Jback","Cback","Bback"]},
 {id:"exit4Kback0",m:4,k:14,j:8,c:"17+Jback",b:"14+2*Jback+Cback",f:"8+4*Jback+2*Cback+Bback",fRange:[8,15],lowM:0,low:[1,0,1,1],backK:0,free_actual_ports:["Jback","Cback","Bback"]},
 {id:"exit4Kback1",m:4,k:14,j:9,c:9,b:9,f:9,lowM:0,low:[1,1,0,0],back:[1,0,1,1]}
 ];
 eq("step.exactly_one_repeat_five_exit_families",families.length,6);
 const point=body(F.source,names[0]),finite=body(F.source,names[1]),derived=body(F.source,names[2]);
 for(const marker of [
 "have hPrevIndex : (i-1)+1=i := by omega",
 "simpa only [hPrevIndex] using (back_bounds m N (i-1) hm (by omega))",
 "have hPrevBack : backCarry m N (i-1)=0 := by omega",
 "change nextColumns m N i+10*backCarry m N (i-1) =\n    output m i+m (i-1)+backCarry m N i at gm",
 "have hSmall : m i≠9 →","have hMUpper4 : m i≤4 := by omega",
 "have hMLower2 : 2≤m i := by","by_cases hTiny : m i≤1",
 "by_cases hLarge : 10≤c i","by_cases hKZero : backCarry k (N+1) (i+1)=0"
 ])has("step.proof."+U.pin(marker).sha256.slice(0,12),point,marker);
 eq("step.only_two_K_port_splits",(point.match(/by_cases hKZero/g)||[]).length,2);
 const finiteStart=sigs[1].result.indexOf(",")+1,fr=seq(sigs[1].result.slice(finiteStart),"∧",5);
 same("finite.cut_lower",fr[0],"i≤cut");same("finite.strict_width",fr[1],"cut<N");same("finite.stop_small",fr[2],"m cut=2 ∨ m cut=3 ∨ m cut=4");
 const expectedHistory="∀ r, i≤r → r<cut → m r=9 ∧ k r=9 ∧ j r=9 ∧ c r=9 ∧ b r=9 ∧ f r=9 ∧ m (r-1)=9 ∧ carry m r=1 ∧ backCarry m N r=0 ∧ (carry k r=0 ∧ carry j r=1 ∧ carry c r=0 ∧ carry b r=0) ∧ (backCarry k (N+1) r=1 ∧ backCarry j (N+1) r=0 ∧ backCarry c (N+1) r=1 ∧ backCarry b (N+1) r=1)";
 same("finite.every_complete_earlier_frame",fr[3],expectedHistory);
 same("finite.whole_terminal_classification_same_cut",fr[4],X.subst(sigs[0].result,{i:"cut"}));
 const firstHelper=H.block(F.source,"first_nonzero_upto"),firstSig=psig(F.source,"first_nonzero_upto");
 same("finite.first_helper_type",firstSig.result,"∃ j,a≤j ∧ j≤a+n ∧ q j≠0 ∧ ∀ i,a≤i→i<j→q i=0");
 for(const marker of ["induction n generalizing a with","| zero =>","| succ n ih =>","by_cases hZero : q a=0","have hIndex : (a+1)+n=a+(n+1) := by omega","ih (a+1) hEnd'","by_cases hAt : i=a","exact hpre i (by omega) hij"])has("finite.first_helper."+U.pin(marker).sha256.slice(0,12),firstHelper,marker);
 const inductiveProof=[
 {obligation:"least-nonzero base",premises:"q(a+0)!=0",conclusion:"j=a, a<=j<=a+0, empty strict prefix",identity:"a+0=a"},
 {obligation:"least-nonzero zero-current step",premises:"q a=0, q(a+(n+1))!=0",conclusion:"reuse IH at a+1 and SAME endpoint; extend prefix by a",identity:"(a+1)+n=a+(n+1)"},
 {obligation:"least-nonzero nonzero-current step",premises:"q a!=0",conclusion:"j=a, empty strict prefix"},
 {obligation:"finite endpoint exists",premises:"M0!=9 and Admissible symmetry M0=M(N-1); i<N",conclusion:"indicator of M!=9 is nonzero at N-1; distance N-1-i is natural",identity:"i+(N-1-i)=N-1"},
 {obligation:"frame offset base",premises:"original30 frame at i",conclusion:"frame(i+0)",identity:"i+0=i"},
 {obligation:"frame offset successor",premises:"i+d+1<=cut<N, full frame(i+d), M(i+d)=9",conclusion:"repeat clause returns every required current frame at i+d+1",identity:"(i+d+1)-1=i+d"},
 {obligation:"SAME cut return",premises:"frame(cut), M(cut)!=9, point classification",conclusion:"M(cut)=2/3/4, complete terminal point result"},
 {obligation:"complete earlier records",premises:"i<=r<cut, frame(r), M(r)=9",conclusion:"all six rows nine and every incoming low/reflected carry retained"}
 ];
 for(const marker of [
 "have hSymM : m 0=m (N-1) := by",
 "simpa only [Nat.sub_zero] using (hm.2.2.2.1 0 (by omega))",
 "exact hOuterNotNine (hSymM.trans hNine)",
 "have hEndIndex : i+(N-1-i)=N-1 := by omega",
 "first_nonzero_upto (fun r => if m r=9 then 0 else 1) i (N-1-i) hEnd",
 "have hCutRoom : cut<N := by omega","have hCutNotNine : m cut≠9 := by",
 "have hBeforeNine : ∀ r, i≤r → r<cut → m r=9 := by",
 "have hFramesByOffset : ∀ d, i+d≤cut →","induction d with",
 "simpa only [Nat.add_zero] using","have hIndex : i+Nat.succ d=(i+d)+1 := by omega",
 "rw [hIndex] at hNext ⊢","ih (by omega)","hPoint.2.1 hNine",
 "have hPrevIndex : ((i+d)+1)-1=i+d := by omega",
 "exact ⟨hPrevNext,hMLNext,hMBNext,hLoNext,hBaNext⟩",
 "have hAt := hFramesByOffset (r-i) (by omega)","have hIndex : i+(r-i)=r := by omega",
 "hFrames cut hLower (Nat.le_refl _)","have hOptions := hStop.1",
 "refine ⟨cut,hLower,hCutRoom,hSmallExit,?_,hStop⟩",
 "exact ⟨hNine,hK9,hJ9,hC9,hB9,hF9,hPrevR,hMLR,hMBR,hLoR,hBaR⟩"
 ])has("finite.proof."+U.pin(marker).sha256.slice(0,12),finite,marker);
 const callFrames=[
 {r:"(i+d)",ports:["hPrev","hML","hMB","hLo","hBa"]},
 {r:"cut",ports:["hPrev","hML","hMB","hLo","hBa"]},
 {r:"r",ports:["hPrevR","hMLR","hMBR","hLoR","hBaR"]}
 ];
 const callEvidence=[];
 for(let z=0;z<3;z++){
  const q=callFrames[z],expected=["m","k","j","c","b","f","N",q.r,"hm","hk","hj","hc","hb","(by omega)","(by omega)","hMGrow","hKNG","hJNG","hCNG","hBNG",...["hMK","hKJ","hJC","hCB","hBF"].map(n=>"("+n+" "+q.r+" (by omega))"),...q.ports];
  const got=argsAt(finite,names[0],30,z);eq("finite.all30_SAME_step_arguments."+z,got.map(norm),expected.map(norm));callEvidence.push({cursor:q.r,arguments:got});
 }
 const repeatReturn=X.split(components[1],"→")[1];
 same("finite.repeat_projection",X.project(sigs[0].result,[2,1]),components[1]);
 const repeatSeq=seq(repeatReturn,"∧",9);same("finite.repeat.lowM",repeatSeq[5],"carry m (i+1)=1");same("finite.repeat.backM",repeatSeq[6],"backCarry m N (i+1)=0");
 same("finite.repeat.low_KJCB",repeatSeq[7],low([0,1,0,0]));same("finite.repeat.back_KJCB",repeatSeq[8],back([1,0,1,1]));
 for(const marker of [
 "have hNotNine : m 0≠9 := by","have hMCarryZero : carry m 0=0 := rfl",
 "have hMLowOne : carry m 1=0 := by omega","next_column_overflow_outer m N hm.1 hMGrow",
 "rw [hMK 0 (by omega)] at hOuter","have hKZero : k 0=10 := by omega",
 "have hIndex : (N+1)-1-0=N := by omega","simpa only [hIndex] using (hk.2.2.2.1 0 (by omega))",
 "have hKLast : k N=10 := hSymK.symm.trans hKZero","have lkTop := low_bounds k N"
 ])has("derived_outer.proof."+U.pin(marker).sha256.slice(0,12),derived,marker);
 eq("derived_outer.complete31_application",argsAt(derived,names[1],31).map(norm),[...commonNames,"hNotNine"].map(norm));
 symbolic.push({kind:"complete_induction_audit",obligations:inductiveProof,complete_step_calls:callEvidence,assumption_status:"No prior finite parent peer assumed; this review inspects both original declarations and the additive full30 wrapper."});
  function deriveIntervals(model){
    const b=JSON.parse(JSON.stringify(model.bounds)),trace=[];
    for(let pass=0;pass<256;pass++){
      let changed=false;
      for(let ci=0;ci<model.constraints.length;ci++){
        const c=model.constraints[ci],terms=Object.entries(c.terms);
        let min=0;
        for(const[n,a]of terms){if(!b[n])throw Error("Unknown model variable "+n);min+=a*(a>=0?b[n][0]:b[n][1]);}
        if(min>c.rhs)return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,minimum:min,rhs:c.rhs},passes:pass+1};
        for(const[n,a]of terms){
          if(!a)continue;
          let other=0;for(const[m,z]of terms)if(m!==n)other+=z*(z>=0?b[m][0]:b[m][1]);
          const numerator=c.rhs-other,proposal=a>0?Math.floor(numerator/a):Math.ceil(numerator/a),before=b[n].slice(),after=before.slice();
          if(a>0)after[1]=Math.min(after[1],proposal);else after[0]=Math.max(after[0],proposal);
          if(after[0]!==before[0]||after[1]!==before[1]){
            trace.push({constraint:ci,id:c.id,variable:n,coefficient:a,minimum_other:other,numerator,denominator:a,proposal,before,after});
            b[n]=after;changed=true;
            if(after[0]>after[1])return{bounds:b,trace,contradiction:{constraint:ci,id:c.id,variable:n,empty_interval:after},passes:pass+1};
          }
        }
      }
      if(!changed)return{bounds:b,trace,contradiction:null,passes:pass+1};
    }throw Error("Interval fixed point limit");
  }
  function replayIntervals(model,result){
    const b=JSON.parse(JSON.stringify(model.bounds));
    for(let i=0;i<result.trace.length;i++){
      const t=result.trace[i],c=model.constraints[t.constraint],a=c.terms[t.variable];
      if(JSON.stringify(b[t.variable])!==JSON.stringify(t.before)||a!==t.coefficient||c.id!==t.id)return false;
      let other=0;for(const[n,z]of Object.entries(c.terms))if(n!==t.variable)other+=z*(z>=0?b[n][0]:b[n][1]);
      const v=a>0?Math.floor((c.rhs-other)/a):Math.ceil((c.rhs-other)/a);
      const after=b[t.variable].slice();if(a>0)after[1]=Math.min(after[1],v);else after[0]=Math.max(after[0],v);
      if(other!==t.minimum_other||v!==t.proposal||JSON.stringify(after)!==JSON.stringify(t.after))return false;
      b[t.variable]=after;
    }
    if(JSON.stringify(b)!==JSON.stringify(result.bounds))return false;
    if(result.contradiction){
      const q=result.contradiction;
      if(q.variable)return b[q.variable][0]>b[q.variable][1];
      const c=model.constraints[q.constraint];
      let min=0;for(const[n,a]of Object.entries(c.terms))min+=a*(a>=0?b[n][0]:b[n][1]);
      return min===q.minimum&&min>c.rhs;
    }
    return Object.values(b).every(([l,u])=>l<=u);
  }


 function model(name){
  const q={name,bounds:{},constraints:[],equations:[]};
  const v=(n,l,u)=>{q.bounds[n]=[l,u];return n;};
  const le=(id,t,r,a)=>q.constraints.push({id,terms:t,rhs:r,authority:a});
  const e=(id,t,r,a)=>{q.equations.push({id,terms:t,rhs:r,authority:a});le(id+".le",t,r,a);le(id+".ge",Object.fromEntries(Object.entries(t).map(([k,z])=>[k,-z])),-r,a);};
  const fix=(n,x,a)=>e("fix."+n,{[n]:1},x,a);
  const div=(id,out,terms,c,a)=>{
   const lo=Object.fromEntries(Object.entries(terms).map(([k,z])=>[k,-z]));lo[out]=(lo[out]||0)+10;le(id+".low",lo,c,a);
   const hi={...terms};hi[out]=(hi[out]||0)-10;le(id+".high",hi,9-c,a);
  };
  return{q,v,le,e,fix,div};
 }
 function cell(name){
  const B=model(name),{v,le,e,div}=B;
  for(const q of ["M","K","J","C","B"])v(q,0,18);
  v("F",0,37);
  for(const q of ["M","K","J","C","B"]){v(q+"L",0,1);v(q+"B",0,1);}
  v("MPB",0,1);
  le("previous_reflected_low",{MPB:10},9,"Previous M=9, current reflected M=0, exact previous reflected column");
  le("previous_reflected_high",{MPB:-10},0,"Previous M=9, current reflected M=0");
  div("M.current_low","ML",{M:1},1,"low_bounds with incoming M carry1");
  le("M.current_reflected_low",{M:-1,MB:-1},0,"back_bounds with incoming M reflected0");
  le("M.current_reflected_high",{M:1,MB:1},9,"back_bounds with incoming M reflected0");
  e("M.growing_balance",{K:1,ML:10,MPB:10,M:-1},10,"growth_identity plus column_equation and Mprevious9/current low1/back0");
  for(const[q,next,lo,ba]of [["K","J",0,1],["J","C",1,0],["C","B",0,1],["B","F",0,1]]){
   div(q+".low",q+"L",{[q]:1},lo,"Foundation low_bounds");
   le(q+".back_low",{[q]:-1,[q+"B"]:-1},-10*ba,"Foundation back_bounds");
   le(q+".back_high",{[q]:1,[q+"B"]:1},10*ba+9,"Foundation back_bounds");
   e(q+".NG",{[next]:1,[q+"L"]:10,[q]:-2,[q+"B"]:-1},lo-10*ba,"ng_relation and SAME "+q+"->"+next+" map");
  }
  return B;
 }
 function trace(label,B){
  const r=deriveIntervals(B.q);ck("arithmetic."+label+".independent_trace",replayIntervals(B.q,r));certificates.push({model:B.q,result:r});return r;
 }
 function fixed(label,r,m){for(const[n,x]of Object.entries(m))eq("arithmetic."+label+".forced."+n,r.bounds[n],[x,x]);}
 function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const t=a%b;a=b;b=t;}return a||1;}
 function rat(a,b=1){if(b===0)throw Error("zero rational denominator");if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b))throw Error("unsafe rational");if(b<0){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
 const ra=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),rn=a=>[-a[0],a[1]],rm=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),rd=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
 function linearCertificate(q,result,terms,rhs){
  const variables=Object.keys(q.bounds),equations=q.equations.slice();
  for(const[n,[l,u]]of Object.entries(result.bounds))if(l===u)equations.push({id:"interval_fixed."+n,terms:{[n]:1},rhs:l,authority:"Independently replayed interval trace"});
  const vec=(t,r)=>[...variables.map(n=>rat(t[n]||0)),rat(-r)],basis=[],width=variables.length+1;
  for(let z=0;z<equations.length;z++){
   let v=vec(equations[z].terms,equations[z].rhs),co=equations.map((_,i)=>rat(i===z?1:0));
   for(let p=0;p<width;p++){
    if(!v[p][0])continue;
    if(basis[p]){const a=v[p];v=v.map((x,i)=>ra(x,rn(rm(a,basis[p].v[i]))));co=co.map((x,i)=>ra(x,rn(rm(a,basis[p].co[i]))));}
    else{const a=v[p];basis[p]={v:v.map(x=>rd(x,a)),co:co.map(x=>rd(x,a))};break;}
   }
  }
  const target=vec(terms,rhs);let remain=target.slice(),out=equations.map(()=>rat(0));
  for(let p=0;p<width;p++)if(remain[p][0]){
   if(!basis[p])return{proved:false,terms,rhs,remaining:remain,variables};
   const a=remain[p];remain=remain.map((x,i)=>ra(x,rn(rm(a,basis[p].v[i]))));out=out.map((x,i)=>ra(x,rm(a,basis[p].co[i])));
  }
  let rebuilt=Array.from({length:width},()=>rat(0));
  for(let z=0;z<equations.length;z++)if(out[z][0]){const v=vec(equations[z].terms,equations[z].rhs);rebuilt=rebuilt.map((x,i)=>ra(x,rm(out[z],v[i])));}
  return{proved:remain.every(x=>x[0]===0)&&JSON.stringify(rebuilt)===JSON.stringify(target),terms,rhs,combination:equations.flatMap((e,z)=>out[z][0]?[{coefficient:out[z],equation:e}]:[]),variables};
 }
 const base=cell("base_full_point"),baseR=trace("base",base);ck("arithmetic.base.consistent",!baseR.contradiction);eq("arithmetic.base.M_upper",baseR.bounds.M[1],9);eq("arithmetic.base.J_upper",baseR.bounds.J[1],9);fixed("base.previous_reflected",baseR,{MPB:0});
 const small=cell("M_not_nine"),tiny=cell("M_at_most_one");
 small.le("analytic.M<=8",{M:1},8,"Complement of M=9 given M<=9");
 tiny.le("analytic.M<=1",{M:1},1,"Potential omitted nonnegative coefficients0/1");
 const sr=trace("small",small),tr=trace("tiny",tiny);
 ck("arithmetic.small.consistent",!sr.contradiction);ck("arithmetic.small.M_upper4",sr.bounds.M[1]<=4);fixed("small",sr,{ML:0,KL:1});
 ck("arithmetic.tiny_impossible",!!tr.contradiction);
 const smallRelation=linearCertificate(small.q,sr,{J:1,M:-2,KB:-1},0);ck("arithmetic.small.J_linear_relation",smallRelation.proved,smallRelation);symbolic.push({kind:"linear_consequence",name:"small_J=2M+Kback",certificate:smallRelation});
 const expectedFixed={
 repeat9:{M:9,K:9,J:9,C:9,B:9,F:9,ML:1,MB:0,KL:0,JL:1,CL:0,BL:0,KB:1,JB:0,CB:1,BB:1},
 exit2:{M:2,K:12,J:4,C:9,B:9,F:9,ML:0,KL:1,JL:0,CL:0,BL:0,KB:0,JB:0,CB:1,BB:1},
 exit3Kback0:{M:3,K:13,J:6,C:14,B:9,F:9,ML:0,KL:1,JL:0,CL:1,BL:0,KB:0,JB:1,CB:1,BB:1},
 exit3Kback1:{M:3,K:13,J:7,ML:0,KL:1,JL:0,CL:1,BL:1,KB:1},
 exit4Kback0:{M:4,K:14,J:8,ML:0,KL:1,JL:0,CL:1,BL:1,KB:0},
 exit4Kback1:{M:4,K:14,J:9,C:9,B:9,F:9,ML:0,KL:1,JL:1,CL:0,BL:0,KB:1,JB:0,CB:1,BB:1}
 };
 const twoHigh=cell("exit2_potential_C_ge10");twoHigh.fix("M",2,"First exit coefficient");twoHigh.le("C>=10",{C:-1},-10,"Analytic high-C arm");
 ck("arithmetic.exit2.C_high_impossible",!!trace("exit2_C_high",twoHigh).contradiction);
 for(const fam of families){
  const B=cell(fam.id);B.fix("M",fam.m,"Existing classified coefficient");
  if(fam.id==="exit2")B.le("C<=9",{C:1},9,"Other C arm after C>=10 contradiction");
  if(fam.id.includes("Kback"))B.fix("KB",fam.id.endsWith("0")?0:1,"Actual binary K reflected-next split");
  const r=trace(fam.id,B);ck("arithmetic."+fam.id+".consistent",!r.contradiction);fixed(fam.id,r,expectedFixed[fam.id]);
  if(fam.id!=="repeat9")eq("arithmetic."+fam.id+".M_reflected_next_not_assigned",r.bounds.MB,[0,1]);
  if(fam.free_actual_ports){
   const off=fam.m===3?0:8,targets=[
    {name:"C",terms:{C:1,JB:-1},rhs:fam.m===3?15:17},
    {name:"B",terms:{B:1,JB:-2,CB:-1},rhs:fam.m===3?10:14},
    {name:"F",terms:{F:1,JB:-4,CB:-2,BB:-1},rhs:off}
   ];
   for(const t of targets){const p=linearCertificate(B.q,r,t.terms,t.rhs);ck("arithmetic."+fam.id+".symbolic_"+t.name,p.proved,p);symbolic.push({family:fam.id,name:t.name,certificate:p});}
   eq("arithmetic."+fam.id+".full_F_range",r.bounds.F,fam.fRange);
   for(const bit of ["JB","CB","BB"])eq("arithmetic."+fam.id+".unfixed_actual_"+bit,r.bounds[bit],[0,1]);
  }
 }
 const outer=model("derive_outer_M0_not_nine");
 for(const[n,l,u]of [["M0",0,18],["ML1",0,1],["K0",0,18],["KN",0,18],["KLN",0,1],["KLTop",0,1]])outer.v(n,l,u);
 outer.fix("M0",9,"Contradiction hypothesis only");
 outer.div("M0.low","ML1",{M0:1},0,"Actual carry M0=0");
 outer.e("M0.growing_outer",{K0:1,ML1:10,M0:-1},1,"Foundation next_column_overflow_outer and SAME map0");
 outer.e("K.symmetry",{KN:1,K0:-1},0,"Admissible K widthN+1; reflected index of0 isN");
 outer.fix("KLTop",0,"Original K nongrowth");
 outer.le("K.last_low_upper",{KN:1,KLN:1,KLTop:-10},9,"low_bounds K N; next carry index exactlyN+1");
 ck("arithmetic.outer_M9_impossible",!!trace("outer_M9",outer).contradiction);
 const completeness={coefficient_partition:"M<=9 follows actual reflectedM=0. M=9 repeats. Under M<=8, K=M+10 and J=2M+Kback with J<=9 force M<=4; M<=1 contradicts reflectedC=1. Thus the remaining natural values are2,3,4.",families:"M2 has one feasible C branch. M3 and M4 each split the actual binary reflected K-next bit, giving two families each. Total one repeat plus five exits.",free_ports:"J/C/B reflected-next values remain actual bit expressions in the two affine families. ExitM reflected-next is not assigned. The checker does not infer finite-word or actual-orbit realizability from locally consistent bounds.",finite_termination:"The finite helper uses a bounded first-nonzero indicator, not an assumed endless-nine contradiction. Admissible M symmetry and M0!=9 supply an actual final non-nine coefficient. The new full30 derives M0!=9 from growing M->K plus K nongrowth."};
 findings.push(
  "Current Foundation-only module has exactly three publics of30/31/30 arguments; all91 explicit imported-audit arguments are applied.",
  "Both old public declarations, their complete proofs and complete imported audit remain literal inside the current additive successor.",
  "The prior corridor parent was author-only. This review independently covers its point classification and finite induction instead of promoting that author report.",
  "The four primitive ng/low/back helpers are exact33125 copies bound to935+24; the new growth_identity and first_nonzero_upto helpers are separately inspected.",
  "Actual incoming M low1/reflected0 and previous M9 force previous reflected M0 and the growing relation K=M+10-10*nextLowM.",
  "The admissible reflected bounds force M<=9 and J<=9. The non-nine branch has M2/3/4; M0/1 is excluded analytically without a scalar census.",
  "The only repeat is M=9 with all K/J/C/B/F nine and the complete incoming carry pattern restored at the next index.",
  "The five exits are M2; M3 with actual reflectedK-next0/1; and M4 with that same bit0/1. Several exits also have F9 but are not repeat cases.",
  "The two affine exit families preserve all three actual J/C/B reflected-next bits, with F in0..7 or8..15. No new port witness is chosen.",
  "Every advertised coefficient and low/reflected carry field is checked against the full source and audit, and independently derived by affine interval and exact rational linear-combination certificates.",
  "The ordinary first_nonzero_upto induction preserves its endpoint under the a+1 shift and returns the least qualifying index in the finite interval.",
  "The finite theorem obtains cut<N from the actual N-1 endpoint, keeps the same cut, and reuses the step theorem at i+d,cut,and r with all30 exact arguments.",
  "The offset induction retains previous M9, M low1/reflected0 and complete K/J/C/B low/reflected frames; every earlier row result is returned in full.",
  "The terminal result retains the complete point classification at the same cut, including all five correlated small-exit alternatives.",
  "The new full30 endpoint derives M0!=9 internally: M0=9 gives K0=10, K symmetry gives K_N=10, and K nongrowth contradicts the last low-column bound.",
  "Only the original explicit outer binder is removed by the successor. All maps, admissibility, room, width and clock hypotheses remain exact.",
  "No parity, center-position, large-width, actual196 reachability, selected-time or forward history assumption is added.",
  "No author builder, old census, graph, prior review suite, host or native process is executed. Local analytic feasibility is not a full-word existence claim.",
  "All source and audit bytes remain unchanged; the review is SOURCE_ONLY_UNCOMPILED pending the separate native owner."
 );
 return{schema:"p196-independent-nine-corridor-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,source:U.pin(F.source),audit:U.pin(F.audit),metadata:U.pin(F.metadata),arities:[30,31,30],explicit_arguments:91,complete_contracts:contracts,six_families:families,complete_partition_argument:completeness,affine_interval_certificates:certificates,exact_symbolic_certificates:symbolic,parent_inverse:{source:U.pin(F.parentSource),audit:U.pin(F.parentAudit),current_reproduction:U.pin(F.authorRepro),parent_author_reproduction:U.pin(F.parentAuthorRepro),old_declarations_and_audit_literal:true,parent_independent_review_previously_pending:true},check_records:checks,findings_text:findings,reviewer_history:I.reviewer_history||[],limits:{native_calls:0,host_calls:0,provider_original_intake:0,ref_actions:0,activation:0,author_builder_runs:0,old_suite_replay:0,old_data_replay:0,graph_search:0,new_model_search:0},qualification:"Complete source/API/mathematics review only. No Lean elaboration, kernel replay, runtime/object validation, actual196 occurrence or native admission. Full31 retains explicit outer inequality; current full30 proves it from the original SAME growing-to-nongrowing edge."};
}

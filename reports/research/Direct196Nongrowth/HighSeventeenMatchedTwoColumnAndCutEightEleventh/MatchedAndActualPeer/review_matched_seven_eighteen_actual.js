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
  "packet": {
    "bytes": 7170,
    "sha256": "d6f037c483855a8133a3596715f16528070d03ca19798449fa92f32d93edfc7f",
    "git_blob": "740bd1bb4225d101032cf175663cbcce78cd5b5c"
  },
  "repro": {
    "bytes": 4934,
    "sha256": "a4eaf0c92feb41bccacbbcf378918d9fc0e2663aa6b44a614be92407a3845997",
    "git_blob": "346b5869337e1f3008c063f649f0fd81a99c169f"
  },
  "source": {
    "bytes": 164060,
    "sha256": "3eed058ba66c8b8c8fd62914382c8a4a30cd3939c7ffe26913d80ad1f4ef9fe5",
    "git_blob": "2863f9bb15e7a1ddf3f34cae9a89e118c324fb20"
  },
  "audit": {
    "bytes": 190038,
    "sha256": "e9cf4a1f21e20a9518a0d1eeae28aed4f7a6b06906e41bd35b8a8af5f6504f9f",
    "git_blob": "073134953adf09ea3080fc50dc3fa95616ee67eb"
  },
  "metadata": {
    "bytes": 348018,
    "sha256": "5a50f0728e55fc0b004f27befa63b744d504413aa0eb50cde94d9ea93ed3d1cb",
    "git_blob": "225fde4785cec6030351efda1d8ff65126631243"
  },
  "ledger": {
    "bytes": 3810,
    "sha256": "bb7b2d666ebd2df529ffc5e268273a428b7b84d2e3100bde9cbb30b3c8e01a31",
    "git_blob": "c487a81130600a131f6fdf91ed5e7f4fd6aa7440"
  },
  "highPacket": {
    "bytes": 8038,
    "sha256": "1c5e49bf4c3204aeaef32b34ed4a4cfa283de68c1d93ab2080d82d3048b4195a",
    "git_blob": "693fa46ac6f6b5887ede22c44b93ee78e89490ae"
  },
  "highRepro": {
    "bytes": 4658,
    "sha256": "27e2188a7cd705db01fd785dbf063f9ddedd06883bfb17e1f623b4c50ee36dfe",
    "git_blob": "2db97cd425cd4a5caa7f21df4d712b81b51d39e3"
  },
  "highSource": {
    "bytes": 158324,
    "sha256": "9eaa39050ae58461f0982ee1efb405a1405e4b0487eb25a5af3a6cd239a82dab",
    "git_blob": "b1444f704eff68a66127738450aa56bcd4faf600"
  },
  "highAudit": {
    "bytes": 191525,
    "sha256": "0a61712506474bd406785c6d97985cbf7b550d22cd2c60b8bae42072e8611116",
    "git_blob": "5030ef4b0ba2736c26927f6d65cadd6098defba7"
  },
  "highMetadata": {
    "bytes": 350706,
    "sha256": "7ae7feaa25e6dc6894e753c0923af1c84b1a82df87c86e023559e4f21ef499f0",
    "git_blob": "49a586a81db42ae58794c8e0a5baf7737c0187a6"
  },
  "highLedger": {
    "bytes": 4096,
    "sha256": "735110493cd59fe0976782a9b273df969d2e9fbd6f71a2d4e360c3b5e23f66dd",
    "git_blob": "43425f474e3ba853cc863cf7044f609b97eccf92"
  },
  "coreSource": {
    "bytes": 1365,
    "sha256": "2e19d1517ca2a10d60e73077ed4a970870f8d78658b5a9e382c17d2aaaed90f5",
    "git_blob": "13cff7498e699b8379dd68dfc85997aedac47ca5"
  },
  "coreAudit": {
    "bytes": 529,
    "sha256": "656837f32d20f290a6d89bf86f6e38f4612f708e0cf0258cb01c796dc0bd944a",
    "git_blob": "5754f24aabef9d01571e0a89d3d6a2a97d234d86"
  },
  "coreMetadata": {
    "bytes": 1624,
    "sha256": "9c3c066e61ee671c7e2de5a2a476e0850836bbae457971de6e3de0885333b0b0",
    "git_blob": "7fb04dcbffe73e13cf86aa9b890b3ae571d5b164"
  },
  "supplierSource": {
    "bytes": 4150,
    "sha256": "36064e24d8d9cd10d672a328e1970c8e15669871b851a3ce0857c8d0303e1780",
    "git_blob": "5fa823b9c153c03465454e207c14a8e2238045ca"
  },
  "supplierAudit": {
    "bytes": 3539,
    "sha256": "7960afea0053a7b7b4b30c2d1a1d9f494305a0cd57d7a38506898b4b33f6ec2d",
    "git_blob": "732abb32244b8fc5a909bf54b65b29e0157e771d"
  },
  "supplierMetadata": {
    "bytes": 8007,
    "sha256": "d19e1e6db8743a20ad9f154fabd46bf68ad056cc1801e332259a56e2a441cc84",
    "git_blob": "0caafc9365df6335e98d79bddd5dc5f13ad5e48a"
  },
  "supplierRepro": {
    "bytes": 3695,
    "sha256": "b843ff4aa8721959efe04e66091619957ecc8e555ed072a2de3662c1986bab24",
    "git_blob": "17b3d25c0223633a8ddb39c626c5760d73b34158"
  },
  "supplierProvenance": {
    "bytes": 6514,
    "sha256": "c49c41ee67b77a8b4acd92028a6d9ae28f4b1f6448b3406c274555a5eab8c890",
    "git_blob": "477423e058203db3633bf50a206e748d4a7ce241"
  },
  "parentSource": {
    "bytes": 168748,
    "sha256": "3bfd839f5fc7c99d0d243f11764c00571118d249404e44799526b603e48a9a53",
    "git_blob": "541ff8b259861e267e991b67bf0b48a7d062d746"
  },
  "parentAudit": {
    "bytes": 189687,
    "sha256": "6bc2ebd90587d79d78909b7f72298f2f3bddaa3e74170ba73a5c2579343905d4",
    "git_blob": "ace99b5ae4fa6a5c84264e6c367d99dac8a90d7a"
  },
  "donorSource": {
    "bytes": 164801,
    "sha256": "460e06cb25054a6a5b17d37c0189bb7338c3c123c96bd2d09cd3d712bbb3f247",
    "git_blob": "847a7e9da58ecf48216cd1b7e92e7135b2c5e03f"
  },
  "portsSource": {
    "bytes": 43639,
    "sha256": "95c84d3449c282c735d44c12224069ab5b4ad4543454b1662f083a07c829d539",
    "git_blob": "48125cee3647ce408865faf870298a52e5d003e1"
  },
  "portsAudit": {
    "bytes": 10450,
    "sha256": "72bdd53cdcd35547bfd71ee3fd1a091a20074e89f80893dfd925023cb26671f0",
    "git_blob": "53fbd046aa4b41783277b92e735806a6a2c0ab15"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "prefixObstruction": {
    "bytes": 11637,
    "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da",
    "git_blob": "bddb63494cb05566e4013ecc37bb0ad00c35c7d6"
  },
  "parent265Review": {
    "bytes": 3428,
    "sha256": "22fb5297035d9f9872a8a7233584dccf9f55a97bf960612a48504ae019189332",
    "git_blob": "3cf314be594f82385450faff31c925d4eb56820d"
  },
  "parent846Review": {
    "bytes": 7706,
    "sha256": "f81c987b8d530ae1b136b10593dab94700db900d4165adf8368d14efe1109db8",
    "git_blob": "325d37e6f7871112d9a30104f913e91819eebb98"
  },
  "high579Review": {
    "bytes": 4148,
    "sha256": "36d84ce573f0a864682d1859bbd90770a9f52a34283533e595ade1234e719d34",
    "git_blob": "d3a2beb0f6c36ff89069f1bf8d9e0ba2e62e3aca"
  },
  "canonicalHighSource": {
    "bytes": 7058,
    "sha256": "419d64ccfe75c8c08a8a5361016422a4221e64dd9fa6bc1764a9aa168923689c",
    "git_blob": "7fab7b3427d1dcdc2f2745839b657c336feba3d9"
  },
  "canonicalHighAudit": {
    "bytes": 1660,
    "sha256": "55684a4d9c651b0b86f52239d7a781ae3f905910354e23a63c23e7bf37207b5c",
    "git_blob": "0cc738cb2f2dc6cb2ebb97b8aeeffd58b05b0786"
  },
  "adjacentSource": {
    "bytes": 20054,
    "sha256": "4565d0f13092fe7627a8b738bff3ea567a3b37123d7ae77103efa742f3f25ce1",
    "git_blob": "b3287b287a378db912fa018eab323bd9a769d43f"
  }
};
function reviewMatchedSevenEighteenActualDeltas(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){const aa=JSON.stringify(a),bb=JSON.stringify(b);ck(id,aa===bb,aa.length+bb.length>1200?{actual:U.pin(typeof a==="string"?a:aa),expected:U.pin(typeof b==="string"?b:bb)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function ex(t){t=X.strip(t);if(!t.startsWith("∃"))throw Error("Expected existential");const st=[],C={")":"(","]":"[","}":"{"};for(let i=1;i<t.length;i++){const c=t[i];if(c===","&&!st.length)return{quantifier:t.slice(0,i+1),body:t.slice(i+1).trim()};if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Existential delimiters");}throw Error("Existential comma");}
  function actual(t){const top=X.split(t,"∧"),g=im(top[1],3),outer=ex(g.result),of=seq(outer.body,"∧",12),ig=im(of[11],3),cut=ex(ig.result),cf=seq(cut.body,"∧",8);return{old:top[0],guards:g.guards,outer,of,ig,cut,cf};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function privateNames(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function auditSig(s){const a=H.signature(s,"",true);let t=a.result;if(!t.startsWith("∀"))throw Error("Expected full universal audit");t=t.slice(1).trim();const st=[],C={")":"(","]":"[","}":"{"};for(let i=0;i<t.length;i++){const c=t[i];if(c===","&&!st.length){const binder=t.slice(0,i);return H.signature("theorem audited "+binder+" : "+t.slice(i+1)+" := by\n  trivial","audited");}if("([{".includes(c))st.push(c);else if(")]}".includes(c)&&st.pop()!==C[c])throw Error("Audit universal delimiters");}throw Error("Audit comma");}
  function psig(s,n){return H.signature(H.block(s,n).replace(/^private /,""),n);}
  function proofSpan(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i);if(i<0||j<i)throw Error("Missing proof span");return s.slice(i,j);}
  function application(id,src,call,signature,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,signature.header.match(/^theorem\s+(\w+)/)[1]);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);return bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}));}

  const endpointTable=[],applications={},projections={},arithmetic=[];
  function fact(id,text){findings.push({id,text});}
  function declNames(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function localBlock(s,n){return H.block(s,n).replace(/\s*\/-[\s\S]*$/,"").trim();}
  function requireSegments(id,s,ts){ts.forEach((t,i)=>has(id+"."+String(i+1).padStart(2,"0"),s,t));}
  for(const [key,pin] of Object.entries(PINNED_INPUTS)){
    ck("input."+key+".present",!!I.files[key]&&typeof I.files[key].raw==="string");
    F[key]=I.files[key].raw;
    const got=U.pin(F[key]);
    for(const field of ["bytes","sha256","git_blob"]){
      eq("input."+key+"."+field,got[field],pin[field]);
      eq("envelope."+key+"."+field,I.files[key][field],pin[field]);
    }
  }
  eq("input.exact_file_set",Object.keys(I.files).sort(),Object.keys(PINNED_INPUTS).sort());
  eq("scope.modules_endpoints_arguments",[I.scope.current_modules,I.scope.public_endpoints,I.scope.explicit_arguments],[4,4,86]);
  for(const k of ["author_replay","old_suite_replay","census","native","host","provider_original","refs"])eq("scope.zero."+k,I.scope[k],0);
  const parent265=JSON.parse(F.parent265Review),parent846=JSON.parse(F.parent846Review),high579=JSON.parse(F.high579Review);
  eq("reuse.265.status",parent265.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.265.counts",[parent265.checks,parent265.findings],[265,14]);
  eq("reuse.265.source",parent265.target.source.git_blob,PINNED_INPUTS.parentSource.git_blob);
  eq("reuse.265.audit",parent265.target.audit.git_blob,PINNED_INPUTS.parentAudit.git_blob);
  eq("reuse.846.status",parent846.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.846.counts",[parent846.checks,parent846.findings],[846,22]);
  eq("reuse.846.ports",parent846.targets.additional_ports31.source.git_blob,PINNED_INPUTS.portsSource.git_blob);
  eq("reuse.846.ports_audit",parent846.targets.additional_ports31.audit.git_blob,PINNED_INPUTS.portsAudit.git_blob);
  eq("reuse.846.donor",parent846.targets.small_actual24.source.git_blob,PINNED_INPUTS.donorSource.git_blob);
  eq("reuse.579.status",high579.status,"PASS_SOURCE_ONLY_UNCOMPILED");
  eq("reuse.579.counts",[high579.counts.checks,high579.counts.findings],[579,20]);
  eq("reuse.579.canonical_source",high579.candidate.canonical_source.git_blob,PINNED_INPUTS.canonicalHighSource.git_blob);
  eq("reuse.579.canonical_audit",high579.candidate.canonical_audit.git_blob,PINNED_INPUTS.canonicalHighAudit.git_blob);
  const targets=[
    {id:"core",src:"coreSource",audit:"coreAudit",meta:"coreMetadata",name:"nongrowing_nine_column_outputs",module:"P196.Direct196Nongrowth.NongrowingNineColumn",arity:7},
    {id:"matched",src:"supplierSource",audit:"supplierAudit",meta:"supplierMetadata",name:"matched_seven_forces_following_eighteen",module:"P196.Direct196Nongrowth.GroupThreeMatchedSevenFollowingEighteen",arity:31},
    {id:"actual",src:"source",audit:"audit",meta:"metadata",name:"actual196_older_third_small_ninth_eighteen",module:"P196.Direct196Nongrowth.ActualElevenOlderThirdSmallNinthEighteen",arity:24,universal:true},
    {id:"high_actual",src:"highSource",audit:"highAudit",meta:"highMetadata",name:"actual196_older_third_seventeen_future_guards",module:"P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenFutureGuard",arity:24,universal:true}
  ];
  const S={};
  for(const target of targets){
    const src=F[target.src],audit=F[target.audit],meta=JSON.parse(F[target.meta]),e=meta.endpoints[0],
      sig=H.signature(src,target.name),bs=H.binders(sig.header,target.name),
      aud=target.universal?auditSig(audit):H.signature(audit,"",true),
      fq=target.module+"."+target.name,names=bs.map(x=>x.name);
    S[target.id]={sig,bs,aud,meta,e,proof:body(src,target.name)};
    eq(target.id+".public_declarations",declNames(src),[target.name]);
    eq(target.id+".arity",bs.length,target.arity);
    eq(target.id+".metadata_endpoint_count",meta.endpoints.length,1);
    eq(target.id+".metadata_module",meta.module,target.module);
    eq(target.id+".metadata_name",e.name,target.name);
    eq(target.id+".metadata_qualified",e.fully_qualified_name,fq);
    eq(target.id+".metadata_arity",e.argument_count??e.arity,target.arity);
    eq(target.id+".metadata_arguments",e.arguments,names);
    same(target.id+".audit_domain",aud.binders,sig.binders);
    if(target.universal){
      same(target.id+".metadata_source_type",e.complete_type,"∀ "+sig.binders.trim()+", "+sig.result);
      same(target.id+".metadata_expanded_type",e.expanded_audit_type,H.signature(audit,"",true).result);
      has(target.id+".all_audit_introductions",audit,"intro "+names.join(" "));
    }else{
      same(target.id+".audit_full_type",aud.type,sig.type);
      same(target.id+".metadata_statement",e.statement,sig.type);
      eq(target.id+".metadata_literal_audit",e.literal_audit,audit);
    }
    eq(target.id+".audit_example_count",(audit.match(/^example\b/gm)||[]).length,1);
    eq(target.id+".audit_import",imports(audit),[target.module]);
    const call=(target.universal?"":"@")+fq;
    eq(target.id+".audit_complete_application",argsAt(audit,call,target.arity),names);
    eq(target.id+".audit_axiom_queries",audit.match(/^#print axioms .+$/gm),["#print axioms "+fq]);
    has(target.id+".autoimplicit_disabled",src,"set_option autoImplicit false");
    has(target.id+".namespace",src,"namespace "+target.module+"\n");
    has(target.id+".namespace_closed",src,"\nend "+target.module);
    for(const [kind,text] of [["source",src],["audit",audit]]){
      ck(target.id+"."+kind+".no_trust_escape",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|opaque)\s/m.test(text));
      ck(target.id+"."+kind+".balanced_delimiters",H.words(text).length>0);
    }
    endpointTable.push({module:target.module,name:target.name,fully_qualified_name:fq,arity:target.arity,
      source:PINNED_INPUTS[target.src],audit:PINNED_INPUTS[target.audit],
      arguments:bs,complete_public_header:sig.header,complete_literal_audit:audit,
      imported_audit_application:names,status:"PASS_SOURCE_ONLY_UNCOMPILED"});
  }
  eq("endpoint_total",endpointTable.reduce((n,e)=>n+e.arity,0),86);


  eq("core.imports",imports(F.coreSource),["P196.Foundations.LychrelDigitSums"]);
  eq("core.private_closure",privateNames(F.coreSource),["ng_emission"]);
  eq("core.helper_literal",localBlock(F.coreSource,"ng_emission"),localBlock(F.adjacentSource,"ng_emission"));
  eq("core.helper_provenance",localBlock(F.coreSource,"ng_emission"),JSON.parse(F.supplierProvenance).helper.raw.trim());
  eq("core.opens",opens(F.coreSource),["open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"]);
  eq("core.audit_scopes",opens(F.coreAudit),opens(F.coreSource));
  const coreExpected=[["q","Nat → Nat"],["L","Nat"],["i","Nat"],["ha","Admissible L q"],["hi","i<L"],["hNG","carry q L=0"],["hNine","q i=9"]];
  coreExpected.forEach(([n,t],i)=>{eq("core.binder."+i+".name",S.core.bs[i].name,n);same("core.binder."+i+".type",S.core.bs[i].type,t);});
  same("core.result",S.core.sig.result,"nextColumns q L i=0 ∨ nextColumns q L i=9 ∨ nextColumns q L i=18");
  requireSegments("core.Foundation.definitions",F.foundation,[
    "def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)",
    "def backOutput (q : Nat → Nat) (L i : Nat) : Nat := output q (L - 1 - i)",
    "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i))",
    "def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i"
  ]);
  const API=[
    ["carry_bounded","(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18)","∀ i, i ≤ L → carry q i ≤ 1"],
    ["column_equation","(q : Nat → Nat) (i : Nat)","output q i + 10 * carry q (i + 1) = q i + carry q i"],
    ["back_column_equation","(q : Nat → Nat) (L i : Nat) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L)","backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"],
    ["output_bounded","(q : Nat → Nat) (i : Nat)","output q i ≤ 9"]
  ];
  const apiTable=[];
  for(const[n,bs,result]of API){const sig=H.signature(F.foundation,n);same("core.API."+n+".domain",sig.binders,bs);same("core.API."+n+".result",sig.result,result);apiTable.push({name:n,complete_header:sig.header});}
  requireSegments("core.proof",S.core.proof,[
    "carry_bounded q L ha.2.2.1 i (by omega)",
    "carry_bounded q L ha.2.2.1 (L-(i+1)) (Nat.sub_le _ _)",
    "have hc := column_equation q i",
    "have hr := back_column_equation q L i ha.2.2.2.1 hi",
    "have ho := output_bounded q i",
    "have hro : backOutput q L i≤9 :=\n    output_bounded q (L-1-i)",
    "have hLow : output q i=0 ∨ output q i=9 := by omega",
    "have hBack : backOutput q L i=0 ∨ backOutput q L i=9 := by omega",
    "have he := ng_emission q L i hNG",
    "rcases hLow with hLow | hLow <;>\n    rcases hBack with hBack | hBack <;> omega"
  ]);
  const digitCases=[];
  for(const inlet of [0,1]){
    const total=9+inlet,lo=Math.max(0,Math.ceil((total-9)/10)),hi=Math.floor(total/10);
    eq("core.digit."+inlet+".unique_next_carry",lo,hi);
    eq("core.digit."+inlet+".next_carry",lo,inlet);
    const out=total-10*lo;
    eq("core.digit."+inlet+".output",out,9*(1-inlet));
    ck("core.digit."+inlet+".digit_bound",0<=out&&out<=9);
    digitCases.push({inlet,total,equation:"output+10*nextCarry=9+inlet",output_interval:[0,9],quotient_interval:[lo,hi],output:out});
  }
  const lowBackSums=[];
  for(const a of [0,1])for(const b of [0,1]){
    const o=digitCases[a].output,d=digitCases[b].output,n=o+d;
    ck("core.sum."+a+b,[0,9,18].includes(n),{actual_low_inlet:a,actual_reflected_inlet:b,low_output:o,reflected_output:d,next_column:n});
    lowBackSums.push({low_inlet:a,reflected_inlet:b,value:n});
  }
  arithmetic.push({id:"nongrowing_nine",basis:apiTable,digit_cases:digitCases,independent_two_bit_sum:lowBackSums,
    scope:"All admissible widths and interior indices. Both actual inlet carries are bounded by the pinned Foundation source. The two-case quotient argument is not a finite-word or ancestry census."});


  eq("matched.imports",imports(F.supplierSource),[
    "P196.Direct196Nongrowth.GroupThreeCutEightMatchedFollowing","P196.Direct196Nongrowth.NongrowingNineColumn"]);
  eq("matched.no_private_dependencies",privateNames(F.supplierSource),[]);
  eq("matched.lexical_scopes",opens(F.supplierSource),opens(F.coreSource));
  const oldPorts=H.signature(F.portsSource,"matched_seven_eight_following_ports");
  eq("matched.exact_old31_binder_bytes",S.matched.sig.binders,oldPorts.binders);
  const oldNames=H.binders(oldPorts.header,"matched_seven_eight_following_ports").map(b=>b.name);
  const matchedParts=X.split(S.matched.sig.result,"∧");
  same("matched.retains_entire_old31_result",matchedParts[0],oldPorts.result);
  const oldAuditAt=F.portsAudit.lastIndexOf("\nexample",F.portsAudit.indexOf("matched_seven_eight_following_ports"));
  ck("matched.old_imported_example_found",oldAuditAt>=0);
  same("matched.parent_audit_old31",H.signature(F.portsAudit.slice(oldAuditAt+1),"",true).type,oldPorts.type);
  const strong=im(matchedParts[1],1);
  eq("matched.seven_only_guard",strong.guards,["f i=7"]);
  const strongExpected=[
    "c (i+1)=9","b (i+1)=9","f (i+1)=18",
    "carry c (i+2)=0","carry b (i+2)=0",
    "backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=1","backCarry b (N+1) (i+2)=0"
  ];
  const strongFields=seq(strong.result,"∧",8);
  strongFields.forEach((f,i)=>same("matched.strong_field."+i,f,strongExpected[i]));
  applications.old31=application("matched.parent_application",S.matched.proof,
    "GroupThreeCutEightMatchedFollowing.matched_seven_eight_following_ports",oldPorts,oldNames);
  applications.core7=application("matched.core_application",S.matched.proof,
    "NongrowingNineColumn.nongrowing_nine_column_outputs",S.core.sig,
    ["j","(N+1)","(i+1)","hj","(by omega)","hJNG","hJNine"]);
  const small=im(X.project(oldPorts.result,[2,1]),1),seven=im(X.project(oldPorts.result,[2,2,1]),1);
  same("matched.small_guard",small.guards[0],"f i≤8");
  same("matched.small_Jnext",X.project(small.result,[1]),"j (i+1)=9");
  same("matched.seven_guard",seven.guards[0],"f i=7");
  const alternatives=X.split(seven.result,"∨");
  same("matched.left_branch_is_whole_strong_result",alternatives[0],strong.result);
  same("matched.right_branch_C10",X.project(alternatives[1],[1]),"c (i+1)=10");
  same("matched.actual_JC_premise",S.matched.bs.find(b=>b.name==="hJC").type,"∀ r, r<N+1 → nextColumns j (N+1) r=c r");
  requireSegments("matched.proof",S.matched.proof,[
    "refine ⟨hOld,?_⟩","intro hSeven",
    "have hJNine : j (i+1)=9 := (hOld.2.1 (by omega)).1",
    "have hJCAt : nextColumns j (N+1) (i+1)=c (i+1) :=\n    hJC (i+1) (by omega)",
    "rw [hJCAt] at hImage",
    "rcases hOld.2.2.1 hSeven with hEighteen | hTen",
    "· exact hEighteen","· have hCTen : c (i+1)=10 := hTen.1\n    omega"
  ]);
  ck("matched.seven_implies_small",7<=8);
  for(const n of [0,9,18])ck("matched.no_image_10."+n,n!==10,{output:n,forbidden_old_coarse_branch:10});
  projections.matched={small,seven,retained_parent:U.pin(oldPorts.result),strong_fields:strongFields};


  const parentName="actual196_older_third_seventeen_small_phase",
    parentModule="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenSmallPhase",
    parentSig=H.signature(F.parentSource,parentName),parentAud=auditSig(F.parentAudit),
    full24=H.binders(parentSig.header,parentName).map(b=>b.name);
  const D={};
  function actualDelta(id,currentSig,oldSig,currentAudit,oldAudit,currentName,oldName,currentModule,oldModule,ledger){
    const cur=actual(currentSig.result),old=actual(oldSig.result),
      acur=actual(auditSig(currentAudit).result),aold=actual(auditSig(oldAudit).result);
    eq(id+".domain_literal",currentSig.binders,oldSig.binders);
    eq(id+".retains_original_main_result",cur.old,old.old);
    eq(id+".retains_outer_guards",cur.guards,old.guards);
    eq(id+".same_eight_witness_binders",cur.outer.quantifier,old.outer.quantifier);
    cur.of.slice(0,11).forEach((v,i)=>eq(id+".same_outer_field."+i,v,old.of[i]));
    eq(id+".same_three_inner_guards",cur.ig.guards,old.ig.guards);
    eq(id+".same_stop_binder",cur.cut.quantifier,old.cut.quantifier);
    cur.cf.slice(0,7).forEach((v,i)=>eq(id+".same_stop_field."+i,v,old.cf[i]));
    const cp=im(cur.cf[7],1),op=im(old.cf[7],1),cap=im(acur.cf[7],1),oap=im(aold.cf[7],1),
      add=X.split(cp.result,"∧"),aadd=X.split(cap.result,"∧");
    eq(id+".same_future_palindrome",cp.guards,op.guards);
    same(id+".same_old_pal_result",add[0],op.result);
    same(id+".same_old_expanded_pal_result",aadd[0],oap.result);
    same(id+".new_literal_conclusion_matches_audit",add[1],aadd[1]);
    same(id+".new_conclusion_matches_ledger",add[1],ledger.new_result);
    eq(id+".whole_source_header_inverse",currentSig.header.replace(cur.cf[7],old.cf[7]).replace(currentName,oldName),oldSig.header);
    eq(id+".whole_imported_audit_inverse",currentAudit.replace(acur.cf[7],aold.cf[7]).replaceAll(currentModule,oldModule).replaceAll(currentName,oldName),oldAudit);
    const lp=ledger.full_parent_inverse||ledger.parent_inverse;
    for(const [k,raw]of[["source_old",old.cf[7]],["source_new",cur.cf[7]],["audit_old",aold.cf[7]],["audit_new",acur.cf[7]]]){
      eq(id+".ledger_inverse_pin."+k,U.pin(raw),lp[k]);
    }
    eq(id+".ledger_original_domain",currentSig.binders.trim(),ledger.domain);
    eq(id+".ledger_same_witnesses",ledger.same_witnesses,["j","k","m","w","J","K","N","Q","matchedStop"]);
    return {cur,old,acur,aold,cp,op,add,aadd};
  }
  const ledger=JSON.parse(F.ledger),highLedger=JSON.parse(F.highLedger);
  D.actual=actualDelta("actual",S.actual.sig,parentSig,F.audit,F.parentAudit,
    targets[2].name,parentName,targets[2].module,parentModule,ledger);
  D.high=actualDelta("high_actual",S.high_actual.sig,S.actual.sig,F.highAudit,F.audit,
    targets[3].name,targets[2].name,targets[3].module,targets[2].module,highLedger);
  eq("actual.imports",imports(F.source),[
    parentModule,"P196.Direct196Nongrowth.GroupThreeMatchedSevenFollowingEighteen",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("high_actual.imports",imports(F.highSource),[
    targets[2].module,"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard",
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]);
  eq("actual.lexical_context_retained",opens(F.source),opens(F.parentSource));
  eq("high_actual.lexical_context_retained",opens(F.highSource),opens(F.source));
  eq("actual.helper_closure",privateNames(F.source),["same_canonical_next_columns","same_canonical_next_width","same_actual_previous_step","equal_next_width_carry_zero","growing_next_width_carry_one"]);
  for(const n of privateNames(F.source))eq("actual.helper_literal."+n,localBlock(F.source,n),localBlock(F.donorSource,n));
  eq("high_actual.no_unavailable_private_calls",privateNames(F.highSource),[]);
  applications.actual_parent=application("actual.parent_call",S.actual.proof,
    "ActualElevenOlderThirdSeventeenSmallPhase."+parentName,parentSig,full24);
  applications.high_parent=application("high_actual.parent_call",S.high_actual.proof,
    "ActualElevenOlderThirdSmallNinthEighteen."+targets[2].name,S.actual.sig,full24);
  const retainedOpening="  refine ⟨hParent.1,?_⟩",openingEnd="  have hWhole := hCut hPal";
  eq("actual.same_witness_refinement",proofSpan(S.actual.proof,retainedOpening,openingEnd),
    proofSpan(body(F.parentSource,parentName),retainedOpening,"  have hExisting := hCut hPal"));
  eq("high_actual.same_witness_refinement",proofSpan(S.high_actual.proof,retainedOpening,openingEnd),
    proofSpan(S.actual.proof,retainedOpening,openingEnd));
  eq("actual.main_guard",D.actual.cur.guards.map(norm),[
    norm("r=6"),norm("columnSum d L 5=14"),norm("wordPrefix (columnSum c C) 5=[4,14,2,16,8]")]);
  eq("actual.inner_guard",D.actual.cur.ig.guards.map(norm),[
    norm("columnSum m N 1=11"),norm("wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]"),norm("columnSum f U 5=6")]);
  eq("actual.new_guard",im(D.actual.add[1],3).guards.map(norm),[
    norm("matchedStop=8"),norm("columnSum f U 8=10"),norm("columnSum f U 9=7")]);
  same("actual.midpoint_retained",D.actual.cur.cf[1],"2*matchedStop≤N");
  same("actual.Fwidth",D.actual.cur.of[8],"U=N+1");
  same("actual.Dwidth",D.actual.cur.of[9],"L=N+4");
  same("actual.cut_minimum",X.project(D.actual.cur.cf[0],[1,1]),"7≤matchedStop");
  eq("actual.future_guard",D.actual.cp.guards,["Palindrome (orbit 196 (t+7))"]);
  eq("high_actual.new_guard",im(D.high.add[1],1).guards,["columnSum f U 7=17"]);


  const p=S.actual.proof,oldProof=body(F.donorSource,"actual196_older_third_small_ninth_restrictions");
  eq("actual.literal_canonical_and_carry_preparation",
    proofSpan(p,"  have hN : 16≤N","  have hPorts :="),
    proofSpan(oldProof,"  have hN : 16≤N","  have hPorts :="));
  has("actual.retained_parent_projection",p,"have hExisting := hWhole.1.1");
  const existing=X.project(D.actual.op.result,[1,1]);
  const eightImp=im(X.project(existing,[1,1,1,1,1,2,2,2,2]),1);
  same("actual.exact_eighth_guard",eightImp.guards[0],"matchedStop=8");
  const eighth=seq(X.project(eightImp.result,[1]),"∧",11);
  const eighthExpected=[
    "(columnSum k K) 8=6","(columnSum j J) 8=13","(columnSum c C) 8=7",
    "(columnSum b B) 8=15+backCarry (columnSum c C) (N+1) 9",
    "(columnSum f U) 8=10+2*backCarry (columnSum c C) (N+1) 9+backCarry (columnSum b B) (N+1) 9",
    "carry (columnSum k K) 9=0","carry (columnSum j J) 9=1","carry (columnSum c C) 9=0","carry (columnSum b B) 9=1",
    "backCarry (columnSum k K) (N+1) 9=0","backCarry (columnSum j J) (N+1) 9=1"
  ];
  eighth.forEach((v,i)=>same("actual.retained_eighth_field."+i,v,eighthExpected[i]));
  const tenImp=im(X.project(eightImp.result,[2,2,2]),1),tenFields=seq(tenImp.result,"∧",7);
  same("actual.ten_guard",tenImp.guards[0],"(columnSum f U) 8=10");
  same("actual.K9five",tenFields[0],"(columnSum k K) 9=5");
  same("actual.M9both",tenFields[1],"(columnSum m N) 9=5 ∨ (columnSum m N) 9=14");
  same("actual.M9actual_match",tenFields[2],"(columnSum m N) 9=5+9*backCarry (columnSum m N) N 9");
  requireSegments("actual.projection_application",p,[
    "have hEight := hExisting.1.1.1.1.1.2.2.2.2 hAtEight",
    "have hTen := hEight.2.2.2 hF8Ten",
    "obtain ⟨hKFive,_hMChoice,hMExact,_hNinePhase,_hOldTight,_hOldRemaining,_hOldEighteen⟩ := hTen",
    "obtain ⟨_hK8,_hJ8,_hC8,_hB8,hF8,\n    hLK9,hLJ9,hLC9,hLB9,hBK9,hBJ9⟩ := hEight.1",
    "have hCBack9 : backCarry (columnSum c C) (N+1) 9=0 := by omega",
    "have hBBack9 : backCarry (columnSum b B) (N+1) 9=0 := by omega"
  ]);
  arithmetic.push({id:"actual_back9",equation:"10=10+2*backC9+backB9",domains:"Both actual carries are natural numbers.",deduction:"2*backC9+backB9=0 gives backC9=backB9=0; no carry matching is assumed."});
  const exact31=[
    "(columnSum m N)","(columnSum k K)","(columnSum j J)","(columnSum c C)","(columnSum b B)","(columnSum f U)",
    "N","9","hmA","hkA","hjA","hcA","hbA","(by omega)",
    "hMGrow","hKNG","hJNG","hCNG","hBNG","(hMK 10 (by omega))",
    "hKJ","hJC","hCB","(hBF 9 (by omega))","hLow9","hBack9","hKFive","hMatched",
    "(hBF 10 (by omega))","(by omega)","hMK"
  ];
  applications.actual31=application("actual.new31_call",p,
    "GroupThreeMatchedSevenFollowingEighteen.matched_seven_forces_following_eighteen",S.matched.sig,exact31);
  eq("actual.new31_old31_argument_identity",
    argsAt(p,"GroupThreeMatchedSevenFollowingEighteen.matched_seven_forces_following_eighteen",31),
    argsAt(oldProof,"GroupThreeCutEightMatchedFollowing.matched_seven_eight_following_ports",31));
  requireSegments("actual.strong_return",p,[
    "have hStrong := hPorts.2 hF9Seven",
    "change columnSum c C 10=9 ∧ columnSum b B 10=9 ∧ columnSum f U 10=18 ∧\n    carry (columnSum c C) 11=0 ∧ carry (columnSum b B) 11=0 ∧\n    backCarry (columnSum j J) (N+1) 11=0 ∧\n    backCarry (columnSum c C) (N+1) 11=1 ∧\n    backCarry (columnSum b B) (N+1) 11=0 at hStrong",
    "exact hStrong"
  ]);
  const actualEight=[
    "columnSum c C 10=9","columnSum b B 10=9","columnSum f U 10=18",
    "carry (columnSum c C) 11=0","carry (columnSum b B) 11=0",
    "backCarry (columnSum j J) (N+1) 11=0","backCarry (columnSum c C) (N+1) 11=1","backCarry (columnSum b B) (N+1) 11=0"
  ];
  seq(im(D.actual.add[1],3).result,"∧",8).forEach((v,i)=>same("actual.full_eight_result."+i,v,actualEight[i]));
  const appliedStrong=X.subst(strong.result,{i:"9",m:"(columnSum m N)",k:"(columnSum k K)",j:"(columnSum j J)",c:"(columnSum c C)",b:"(columnSum b B)",f:"(columnSum f U)"})
    .replaceAll("(9+1)","10").replaceAll("(9+2)","11");
  const strongAppliedFields=seq(appliedStrong,"∧",8);
  // Function application parentheses differ only at the three first-order columnSum applications.
  strongAppliedFields.forEach((v,i)=>same("actual.instantiated_field."+i,
    v.replace(/\(columnSum ([a-z]) ([A-Z])\) (10)/g,"columnSum $1 $2 $3"),actualEight[i]));
  const widthSig=H.signature(F.foundation,"numeric196_width_bounds"),
    agreeSig=H.signature(F.prefixObstruction,"canonical_columns_agree");
  same("actual.width_API",widthSig.result,"∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7");
  same("actual.canonical_width_API",agreeSig.result,"L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i");
  applications.actualWidth=application("actual.width_call",p,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]);
  applications.actualAgree=application("actual.canonical_width_call",p,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,
    ["(orbit 196 t)","d","z","L","Z","hd","hz"]);
  const edges=[
    {shift:8,left:"m",right:"k",LW:"N",RW:"K",hleft:"hm",hright:"hk",step:"hKStep",map:"hMK",clock:"hMGrow"},
    {shift:7,left:"k",right:"j",LW:"K",RW:"J",hleft:"hk",hright:"hj",step:"hJStep",map:"hKJ",clock:"hKNG"},
    {shift:6,left:"j",right:"c",LW:"J",RW:"C",hleft:"hj",hright:"hc",step:"hCStep",map:"hJC",clock:"hJNG"},
    {shift:5,left:"c",right:"b",LW:"C",RW:"B",hleft:"hc",hright:"hb",step:"hBStep",map:"hCB",clock:"hCNG"},
    {shift:4,left:"b",right:"f",LW:"B",RW:"U",hleft:"hb",hright:"hf",step:"hFStep",map:"hBF",clock:"hBNG"}
  ];
  for(const e of edges){
    has("actual.edge."+e.shift+".time",p,"same_actual_previous_step t "+e.shift+" (by decide) (by omega)");
    has("actual.edge."+e.shift+".column_transport",p,"same_canonical_next_columns (orbit 196 (t-"+e.shift+"))\n    "+[e.left,e.right,e.LW,e.RW,e.hleft,e.step].join(" "));
    has("actual.edge."+e.shift+".width_transport",p,"same_canonical_next_width (orbit 196 (t-"+e.shift+"))\n      "+[e.left,e.right,e.LW,e.RW,e.hleft,e.step].join(" "));
    has("actual.edge."+e.shift+".actual_clock",p,"have "+e.clock+" : carry (columnSum "+e.left+" "+e.LW+") "+(e.shift===8?"N=1":"(N+1)=0"));
  }
  const bounds8={stop:8,minN:16,minL:20,minTime:33,minU:17};
  eq("actual.room.N_from_midpoint",bounds8.minN,2*bounds8.stop);
  eq("actual.room.L_from_same_N",bounds8.minL,bounds8.minN+4);
  eq("actual.time.from_numeric_width",bounds8.minTime,2*bounds8.minL-7);
  ck("actual.room.all_needed",bounds8.minN>11&&bounds8.minTime>=8&&bounds8.minU===bounds8.minN+1,bounds8);
  arithmetic.push({id:"actual_same_history_room",formula:"N>=2*stop; L=N+4; U=N+1; 2*L<=t+7. All bounds are monotone affine consequences.",minimum_at_stop8:bounds8,canonical_edges:edges});
  projections.actual={eighth_guard:eightImp.guards[0],eighth_frame:eighth,ten_guard:tenImp.guards[0],same_matched_frame:tenFields.slice(0,3),actual31_complete_fields:actualEight};


  const hp=S.high_actual.proof,canon=H.signature(F.canonicalHighSource,"actual_high_seventeen_zero_guard_profiles");
  const highOld=im(X.project(D.high.op.result,[1,1,1,2]),1);
  same("high_actual.old_F17_guard",highOld.guards[0],"columnSum f U 7=17");
  same("high_actual.old_F8zero",X.project(highOld.result,[1]),"columnSum f U 8=0");
  has("high_actual.retained_M8_alternatives",highOld.result,"(columnSum m N 8=6 ∨ columnSum m N 8=15)");
  requireSegments("high_actual.projections",hp,[
    "have hNineFrame := hWhole.1.1.1.2 hSeventeen",
    "have hF8Zero : columnSum f U 8=0 := hNineFrame.1",
    "have hStopMin : 7≤matchedStop := hRich.1.1",
    "have ht : 3≤t := by omega"
  ]);
  same("high_actual.prefix6",D.high.cur.cf[3],
    "[columnSum f U 0,columnSum f U 1,columnSum f U 2,columnSum f U 3,columnSum f U 4,columnSum f U 5]=[18,16,13,5,17,6]");
  same("high_actual.nine_interval",D.high.cur.cf[4],"∀ i, 6≤i → i<matchedStop → columnSum f U i=9");
  const prefixSix=[18,16,13,5,17,6];
  prefixSix.forEach((v,i)=>has("high_actual.prefix_projection."+i,hp,
    "have hF"+i+" : columnSum f U "+i+"="+v+" :=\n      congrArg (fun xs : List Nat => xs["+i+"]!) hPrefixSix"));
  has("high_actual.prefix_seventh_from_same_interval",hp,"have hF6Nine : columnSum f U 6=9 := hNine 6 (by omega) (by omega)");
  has("high_actual.prefix_reconstruction",hp,"simp only [hF0,hF1,hF2,hF3,hF4,hF5,hF6Nine]");
  applications.highWidth=application("high_actual.width_call",hp,"DecimalWidthGrowth.numeric196_width_bounds",widthSig,["t"]);
  applications.highAgree=application("high_actual.canonical_width_call",hp,"DecimalPrefixObstruction.canonical_columns_agree",agreeSig,
    ["(orbit 196 t)","d","z","L","Z","hd","hz"]);
  applications.highCanonical=application("high_actual.canonical7_call",hp,
    "HighSeventeenZeroActualGuard.actual_high_seventeen_zero_guard_profiles",canon,
    ["t","U","f","ht","hf","(by omega)","hPrefixSeven"]);
  eq("high_actual.conclusion_arguments",argsAt(hp,"HighSeventeenZeroActualGuard.actual_high_seventeen_zero_guard_profiles",10),
    ["t","U","f","ht","hf","(by omega)","hPrefixSeven","hPal","hSeventeen","hF8Zero"]);
  same("high_actual.canonical_audit_type",H.signature(F.canonicalHighAudit,"",true).type,canon.type);
  const canonicalImp=im(canon.result,3),actualImp=im(D.high.add[1],1);
  eq("high_actual.canonical_guard_count",canonicalImp.guards.length,3);
  canonicalImp.guards.forEach((g,i)=>same("high_actual.canonical_conclusion_guard."+i,X.subst(g,{W:"U"}),
    ["Palindrome (orbit 196 (t+7))","columnSum f U 7=17","columnSum f U 8=0"][i]));
  const alias={W:"U",ff:"forwardF",N:"forwardWidth",a:"forwardA",e:"forwardE",d:"forwardD",u:"forwardU",r:"forwardR",q:"forwardQ",s:"forwardS",v:"forwardT"};
  eq("high_actual.alias_map_matches_ledger",alias,highLedger.local_alias_map);
  same("high_actual.entire_canonical_result_alpha_inverse",actualImp.result,X.subst(canonicalImp.result,alias));
  const profileAt=actualImp.result.indexOf("iterPairs forwardF");
  ck("high_actual.full_profile_after_local_lets",profileAt>0);
  const profile=actualImp.result.slice(profileAt),profileFields=seq(profile,"∧",15);
  const expectedProfile=[
    "iterPairs forwardF U 7=(forwardWidth+1,forwardS)",
    "Admissible (forwardWidth+1) forwardS",
    "carry forwardS (forwardWidth+1)=0",
    "carry forwardT (forwardWidth+1)=0",
    "carry (nextColumns forwardT (forwardWidth+1)) (forwardWidth+1)=0",
    "forwardD 7=8","forwardD 8=11","forwardU 7=17","forwardR 7=14","forwardQ 7=9","forwardS 7=14",
    "carry forwardS 7=1","carry forwardS 8=1",
    "forwardS 8=1+4*backCarry forwardD forwardWidth 9+2*backCarry forwardU forwardWidth 9+backCarry forwardR forwardWidth 9"
  ];
  expectedProfile.forEach((v,i)=>same("high_actual.complete_field."+i,profileFields[i],v));
  const corr=seq(profileFields[14],"∨",3),corrExpected=[[0,1,1,4],[1,0,0,5],[1,0,1,6]];
  corr.forEach((branch,i)=>{
    const b=seq(branch,"∧",4),v=corrExpected[i];
    ["forwardD","forwardU","forwardR"].forEach((n,j)=>same("high_actual.correlation."+i+"."+j,b[j],"backCarry "+n+" forwardWidth 9="+v[j]));
    same("high_actual.correlation."+i+".S8",b[3],"forwardS 8="+v[3]);
    eq("high_actual.correlation."+i+".affine",1+4*v[0]+2*v[1]+v[2],v[3]);
  });
  const aliasRows=[
    ["forwardF","columnSum f U"],["forwardWidth","U+3"],
    ["forwardA","nextColumns forwardF U"],["forwardE","nextColumns forwardA (U+1)"],
    ["forwardD","nextColumns forwardE (U+2)"],["forwardU","nextColumns forwardD forwardWidth"],
    ["forwardR","nextColumns forwardU forwardWidth"],["forwardQ","nextColumns forwardR forwardWidth"],
    ["forwardS","nextColumns forwardQ forwardWidth"],["forwardT","nextColumns forwardS (forwardWidth+1)"]
  ];
  aliasRows.forEach(([n,v])=>has("high_actual.same_forward_alias."+n,actualImp.result,"let "+n+" := "+v));
  eq("high_actual.forward_alias_count",(actualImp.result.match(/\blet\s+/g)||[]).length,10);
  const highBounds={minimumStop:7,minimumN:14,minimumU:15,minimumL:18,minimumTime:29};
  eq("high_actual.room.N",highBounds.minimumN,2*highBounds.minimumStop);
  eq("high_actual.room.U",highBounds.minimumU,highBounds.minimumN+1);
  eq("high_actual.room.L",highBounds.minimumL,highBounds.minimumN+4);
  eq("high_actual.room.time",highBounds.minimumTime,2*highBounds.minimumL-7);
  ck("high_actual.internal_domain_suffices",highBounds.minimumStop>6&&highBounds.minimumU>=9&&highBounds.minimumTime>=3,highBounds);
  arithmetic.push({id:"high_actual_internal_time_room",monotone_formula:"7<=stop, 2*stop<=N, U=N+1, L=N+4, 2*L<=t+7",bounds:highBounds});
  projections.high={old_F17_profile:highOld,alias_map:alias,complete_profile_fields:profileFields,correlated_back_bits:corrExpected};
  for(const target of targets){
    const m=S[target.id].meta;
    eq(target.id+".metadata_source_pin",m.source,PINNED_INPUTS[target.src]);
    eq(target.id+".metadata_audit_pin",m.audit,PINNED_INPUTS[target.audit]);
  }
  eq("actual.historical_peer_pending_label_preserved",S.actual.meta.supplier_status,"AUTHOR_FROZEN_INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING");
  eq("high_actual.historical_parent_pending_label_preserved",S.high_actual.meta.parent_status,"AUTHOR_FROZEN_PEER_PENDING");
  fact("scope","This review covers exactly the new Foundation7, matched31 and two same-witness actual24 deltas. It reuses prior846/22,265/14 and579/20 source reviews without executing them.");
  fact("source_only","All four modules remain SOURCE_ONLY_UNCOMPILED. No Lean elaboration, kernel/original acceptance, native process, provider acquisition or ref operation is claimed.");
  fact("bound_inputs","Every complete input member is hash-bound to its genuine blob. The independent input and checker are saved before report execution; author programs and old suites are not executed.");
  fact("core_API","The new Foundation-only seven-input theorem uses the exact actual low/reflected column balances. Both inlet carries are bounded from Admissible at the same interior index.");
  fact("core_math","For q_i=9, each emitted digit is9 or0 according to its actual inlet bit. Nongrowing emission is their sum, hence only0/9/18. The independent quotient-interval calculation covers both bits uniformly in width and position.");
  fact("core_visibility","The sole private ng_emission helper is copied literally and locally. Imported Foundation identity and lexical scopes are exact; no private imported name is assumed public.");
  fact("matched_domain","The full31 header is byte-identical to the reviewed parent. The entire older coarse result remains the first conjunct, including its historical alternative.");
  fact("matched_exclusion","At f_i=7 the reviewed small-output branch supplies j_(i+1)=9. The new seven-input theorem on this same nongrowing J row excludes c_(i+1)=10 through the actual J-to-C map.");
  fact("matched_correlations","The retained other branch supplies all eight fields: C/Bnext9,Fnext18, lower C/Bnext-next0, reflected J/C/Bnext-next0/1/0. No field is dropped or inferred from a different row.");
  fact("complete_audits","All four imported examples apply every explicit argument. The actual24 audits retain their full universally expanded result, introduce all24 callers, and print the qualified endpoint axioms.");
  fact("actual_domain","The new actual24 caller list is literal541ff. The whole source header and expanded audit invert exactly by removing only the new palindrome consequence.");
  fact("actual_witnesses","The SAME j,k,m,w,J,K,N,Q and matchedStop are retained. Original outer r6/currentD5/third-prefix and inner M1/group3/F5=6 guards are unchanged.");
  fact("actual_guard","The new C10=B10=9,F10=18 result is conditional on the existing palindrome, stop8,F8=10,F9=7. No time, width, carry, selected-frame or future-prefix caller is introduced.");
  fact("actual_canonical_maps","All five private helpers and the complete M-to-K-to-J-to-C-to-B-to-F preparation are literal reviewed846 spans. Same canonical widths derive clocks1/0/0/0/0 and all actual pointwise maps internally.");
  fact("actual_ports","Exact nested parent projections provide the stop8 frame, K9=5 and M9=5+9*backM9. F8=10 in its retained nonnegative formula forces reflected C/B9=0; the lower9 and other reflected9 fields are retained.");
  fact("actual_application","The same31 arguments at i=9 are applied to the new supplier. Explicit typed change normalizes only9+1/9+2 to10/11 and exposes all eight exact fields.");
  fact("actual_time_room","The original midpoint and same widths yield N>=16 at stop8; accepted numeric width bounds give t>=33. This supplies every adjacent-time subtraction and later room without new assumptions.");
  fact("high_parent_inverse","The second actual24 delta retains the entire newly reviewed2863 result and the same rows/stop. Its new consequence is only under the existing palindrome and F7=17.");
  fact("high_same_F","The old high17 result supplies F8=0. The retained six-entry F prefix plus the same nine interval at6 yields the seven-entry prefix required by the reviewed canonical7 theorem.");
  fact("high_full_profile","All ten definitional forward aliases and all15 fields of the reviewed canonical7 result are preserved by an exact alpha-renaming, including the whole iterPairs7 pair equality and all three nongrowing clocks.");
  fact("high_correlations","The same S8 alternatives4/5/6 retain respectively the actual D/U/R reflected-bit triples011/100/101. No future guard is added as a caller, and both inherited M8=6/15 remain.");
  fact("preserved_history","Frozen author metadata's earlier peer-pending labels remain unchanged. This report supplies a separate new coverage receipt; it does not rewrite historical scope or imply native success.");
  return {
    schema:"p196-independent-matched-seven-eighteen-and-high17-actual-deltas-report-v1",
    status:"PASS_SOURCE_ONLY_UNCOMPILED",
    check_count:checks.length,finding_count:findings.length,
    counts:{checks:checks.length,findings:findings.length},
    inputs:PINNED_INPUTS,full_endpoint_table:endpointTable,
    complete_new_proofs:{core:S.core.proof,matched:S.matched.proof,actual:S.actual.proof,high_actual:S.high_actual.proof},
    applications,projections,independent_arithmetic:arithmetic,
    source_and_audit_inverses:{matched_retains_old31:true,actual_to_541ff:true,high_actual_to_2863:true},
    checks,findings,performed:I.scope,
    source_changes:0,audit_changes:0,author_producer_replay:0,old_review_replay:0,census:0,native:0,
    qualification:"Independent source/type/API and bounded mathematical review only; no elaboration, kernel, native or original-evidence acceptance."
  };
}

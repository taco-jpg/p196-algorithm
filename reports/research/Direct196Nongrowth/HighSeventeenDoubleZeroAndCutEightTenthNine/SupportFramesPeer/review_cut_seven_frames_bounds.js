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

const EXPECTED_FILES={
  "frameSource": {
    "bytes": 39102,
    "sha256": "5fa7ed627e5c1d0e4c41554109f599ef87db5b65db8fc1fc71499f069cd0f78b",
    "git_blob": "44825ef6c4362b1878888913bf019401e52a634d"
  },
  "frameAudit": {
    "bytes": 6757,
    "sha256": "abaa39fa567573abeac5c27474dacba93ab7193b6a97ecd1036ed9344cbeb165",
    "git_blob": "734449cff49093870abf298a06cb8a812fedff8e"
  },
  "frameMetadata": {
    "bytes": 13895,
    "sha256": "6961915fa7af4a65d651ec1734d36ad85d7228ae29597253d2508d0772220d19",
    "git_blob": "7f3cf37602e03d2ac7d6b16234f38290d8c8cd27"
  },
  "actualFrameSource": {
    "bytes": 13875,
    "sha256": "4dad4b15cbb9a3883b5b7529d7bee968c02fd0e7d058d2fb6e116c6a7856b1f5",
    "git_blob": "6650b5c9d72fcc4c81d3cd40bbefcaa3e8d84ac2"
  },
  "actualFrameAudit": {
    "bytes": 11019,
    "sha256": "0c72d839387dcbb8c9e8a62937793e0c826cce4e2a852f5f25a840847a27e4fc",
    "git_blob": "e892fa06f93214b4943ca2727f9c5f30cab69520"
  },
  "actualFrameMetadata": {
    "bytes": 22414,
    "sha256": "f4eb2fb54077bf42632fe3d5580ff91bee43ebf260ae01cdb8e6af9e1fc5441d",
    "git_blob": "40198195567a8ccdf475eed76404c2ab76a1f96c"
  },
  "boundsSource": {
    "bytes": 15423,
    "sha256": "6c33943a4d6a535f689f7844af06af31a66e367df8806e60dccef687e67f6c33",
    "git_blob": "25fed4541960c49d5a4864298abaf1af8943dec6"
  },
  "boundsAudit": {
    "bytes": 1626,
    "sha256": "97a7f8cb495c8f5fde0b4f2cebd84ed18599ed5b6e082a63dd37bfb1a4cf61c6",
    "git_blob": "bac47a8d640298242bbe2cd4bee697dd9dcde824"
  },
  "boundsMetadata": {
    "bytes": 3680,
    "sha256": "90501d7bb13e698b1b325571670982b03e4d0914823ba7e829d264ffa9408c54",
    "git_blob": "cf64a7b16b4905a5ecc6e244fe303e1cd09b9cc3"
  },
  "actualBoundsSource": {
    "bytes": 8249,
    "sha256": "6c0954107f454b766614b0c869740726e08e1ae78b853c72ab168c0592b7c390",
    "git_blob": "aac8e6f89b59d13c45a0fde01e39e5f29898c3ea"
  },
  "actualBoundsAudit": {
    "bytes": 6529,
    "sha256": "97c2a7f0153b3113680cd691f24c5271ecf014ebe034ddd9f5d873d581ffbb36",
    "git_blob": "6b9731991b66852e1de72458847376bf960f73c6"
  },
  "actualBoundsMetadata": {
    "bytes": 13613,
    "sha256": "78624cc485f4330bbe6f38d450c50c95651a7a9f2bba4425b8715ed6845af8f2",
    "git_blob": "86420bfab6492508d3d7ef0b1178cc58a3058af0"
  },
  "frameRepro": {
    "bytes": 3651,
    "sha256": "c1411fd5792bd25d0ecdca30a9991b87a65366e7229a30e78b7d24bfe8cd246e",
    "git_blob": "4a723d82411000df35fb10186e97295b7a8c8d49"
  },
  "boundsRepro": {
    "bytes": 2769,
    "sha256": "bd7857e51298725207db3ef890ec107ff5e16ab4a9899c34dd18f0fd2d17a956",
    "git_blob": "3457165eeff4695eb2b08216d21b51399e97ff7f"
  },
  "actualBoundsRepro": {
    "bytes": 2782,
    "sha256": "ab9ded5d307b4037a37368bd140269d97623c45bc5c417582d1436be11ce3169",
    "git_blob": "006d46ef19f0f6585b45c8c723136c1a7e242861"
  },
  "delta": {
    "bytes": 26287,
    "sha256": "4b0871ce318476e4e8c59142243cf459d506c2a39555282ec41396b581636da2",
    "git_blob": "3e6c51b305bf611b78a1cd0e14f4f33c22819213"
  },
  "boundsProvenance": {
    "bytes": 3235,
    "sha256": "3a31030492c21cf777f077edee7685d601630e45792211d98ad4e3d659a7121e",
    "git_blob": "46c60ec37c3b4eda22adb9eb3145fbe2ddc1f545"
  },
  "actualBoundsProvenance": {
    "bytes": 7261,
    "sha256": "43a6d4ccaa42e78c9e940372870a026e1a9c7b247c6a7f5e7098c9d5c878402f",
    "git_blob": "ce7cd8485fd28d32ef521c6e08ef3b33a8ec4574"
  },
  "baseFrameSource": {
    "bytes": 30951,
    "sha256": "a69eeb53001f4cfe2488b14e98861a4df5e402c4bcdcc9475545efae206a9e9e",
    "git_blob": "801b136e827028c467d1337c6aba36b4e74f0bb4"
  },
  "baseFrameAudit": {
    "bytes": 3001,
    "sha256": "9a50a57bdfc97342a4f8ef9d943dbf992ac06de0758353fb55f63d57ad82ebcb",
    "git_blob": "84519bbdd0fdeab9c0f2ac7383907b3974d4aa6d"
  },
  "baseActualFrameSource": {
    "bytes": 7061,
    "sha256": "f9d0ba00ec631312bdff5ff160d0fd8c93e452cd6437ddff9d89e4cfb638a2ba",
    "git_blob": "bcd6d4518a798da99a9d84fc67d806e953380f17"
  },
  "baseActualFrameAudit": {
    "bytes": 5370,
    "sha256": "ed0f5b980694f748fbf9cd3aef223be010b3762352338dc2d88184a72ab30186",
    "git_blob": "30507033d80213147ee369fc3c5852d71ac8d17b"
  },
  "oldPhysicalSource": {
    "bytes": 15099,
    "sha256": "abaa6ad93311247c5ec92b6dce9e44a0f3d042a9f51416d5faae0479daf860e3",
    "git_blob": "ebd7e8492a38229362ed1aef6fa599e86ccfe970"
  },
  "oldPhysicalAudit": {
    "bytes": 1054,
    "sha256": "3280f6bcc4aa404aa1cd66bbb3ec132ccc80bea72942fc6b0fcb046154c72a83",
    "git_blob": "4f7554ff142aa219cf632da76b3fff94d9c22586"
  },
  "oldActualSource": {
    "bytes": 5421,
    "sha256": "2c26a456cb4c1cd986c6c230a444a8be31f2a7553f68fdf1d44bdb1f6b342340",
    "git_blob": "b7aaabf1fb0a34e945d7a60e859ce85371a2f5cf"
  },
  "oldActualAudit": {
    "bytes": 3828,
    "sha256": "2a0b49d07f30541af1022202603214dce256f1fefa66f444a49f8200ae242297",
    "git_blob": "1bcb08807fd1342fd1f2cf91f5dbebe0941d00d0"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "adjacentSource": {
    "bytes": 20054,
    "sha256": "4565d0f13092fe7627a8b738bff3ea567a3b37123d7ae77103efa742f3f25ce1",
    "git_blob": "b3287b287a378db912fa018eab323bd9a769d43f"
  },
  "adjacentReview": {
    "bytes": 3832,
    "sha256": "04cb538f7b5d3afe5f477e133ab45858556b010674d3f39d580d9659367638f9",
    "git_blob": "ec5ab45e5fc9fff3d1caa95729ad66cc385cd58c"
  },
  "sevenZeroReview": {
    "bytes": 4532,
    "sha256": "0e64a9d6f83517425eb639e11400b23b5e7b15b4760ba984cf68d0137162d2bc",
    "git_blob": "605403234237218c9a8b7902878873ff0fc97a8f"
  },
  "doubleSource": {
    "bytes": 1556,
    "sha256": "6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd",
    "git_blob": "a10df83304707039c299ff7737d31a057e5f1749"
  }
};

function reviewCutSevenFramesAndBounds(I){
  const checks=[],findings=[],F={},endpoints=[],copies=[],applications=[],symbolic=[];
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
  function norm(s){return X.strip(s).replace(/\s+/g,"");}
  function same(id,a,b){eq(id,norm(a),norm(b));}
  function has(id,s,t){ck(id,s.includes(t),{required:t});}
  function hasN(id,s,t){ck(id,norm(s).includes(norm(t)),{required:t});}
  function count(s,t){return s.split(t).length-1;}
  function seq(t,op,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,op);a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
  function im(t,n){const guards=[];for(let i=0;i<n;i++){const p=X.split(t,"→");guards.push(X.strip(p[0]));t=p[1];}return{guards,result:X.strip(t)};}
  function argsAt(s,n,num,occ=0){let at=-1;for(let i=0;i<=occ;i++){at=s.indexOf(n,at+1);if(at<0)throw Error("Missing call "+n);}let p=at+n.length,out=[],st=[],start=-1;const C={")":"(","]":"[","}":"{","⟩":"⟨"};for(;p<=s.length;p++){const c=s[p]||" ";if(start<0&&!/\s/.test(c))start=p;if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)){if(!st.length){if(start>=0){out.push(s.slice(start,p));start=-1;}if(out.length===num)return out;throw Error("Call close "+n);}if(st.pop()!==C[c])throw Error("Call delimiters "+n);}if(/\s/.test(c)&&!st.length&&start>=0){out.push(s.slice(start,p));start=-1;if(out.length===num)return out;}}throw Error("Incomplete call "+n);}
  function body(s,n){const b=H.block(s,n),h=H.signature(b,n).header;return b.slice(h.length);}
  function priv(s){return [...s.matchAll(/^private (?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]);}
  function opens(s){return s.match(/^open .+$/gm)||[];}
  function cleanBlock(s,n){return H.block(s,n).replace(/\s*\/-[\s\S]*$/,"").trim();}
  function application(id,src,call,signature,name,expected){const got=argsAt(src,call,expected.length),bs=H.binders(signature.header,name);eq(id+".arity",bs.length,expected.length);eq(id+".arguments",got,expected);applications.push({id,call,arguments:bs.map((b,i)=>({position:i+1,binder:b.name,type:b.type,argument:got[i]}))});}
  function letPrefix(s){s=X.strip(s);const p=s.indexOf("backCarry d N 8=0");if(p<0)throw Error("Missing physical guard boundary");return{aliases:s.slice(0,p),after:s.slice(p)};}
  function stripComments(s){return s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");}
  eq("input.schema",I.schema,"p196-independent-cut-eight-ninth-seven-frame-bounds-input-v1");
  eq("input.scope",I.scope,{current_modules:4,complete_public_endpoints:6,explicit_arguments:42,new_mathematics:["two F10 branches, four tenth frames","S10=0 guard obstruction","conditional A11 and E11/D11 bounds","two retained F11 intervals"],reuse_only:[{review:"311+16",reproduction:"605403234237218c9a8b7902878873ff0fc97a8f"},{review:"456+20",reproduction:"ec5ab45e5fc9fff3d1caa95729ad66cc385cd58c"}],author_builder_replay:false,old_suite_replay:false,graph_or_census:false,native:false,host:false,provider_original:false,ref_mutation:false});
  eq("input.files",Object.keys(I.files).sort(),Object.keys(EXPECTED_FILES).sort());
  for(const[k,p]of Object.entries(EXPECTED_FILES)){const v=I.files[k];eq("whole."+k,U.pin(v.raw),p);eq("declared."+k,{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob},p);F[k]=v.raw;}
  const groups=[
    ["frame","GroupThreeCutEightNinthSevenTenthFrame",["eighth_ten_ninth_seven_tenth_correlated_frame","eighth_ten_ninth_seven_tenth_nonzero_frame"]],
    ["actualFrame","GroupThreeCutEightActualNinthSevenTenthFrame",["actual_eighth_ten_ninth_seven_tenth_correlated_frame","actual_eighth_ten_ninth_seven_tenth_nonzero_frame"]],
    ["bounds","GroupThreeCutEightNinthSevenEleventhBounds",["eighth_ten_ninth_seven_eleventh_bounds"]],
    ["actualBounds","GroupThreeCutEightActualNinthSevenEleventhBounds",["actual_eighth_ten_ninth_seven_eleventh_bounds"]]
  ];
  const SIG={};
  for(const[key,module,names]of groups){
    const src=F[key+"Source"],audit=F[key+"Audit"],meta=JSON.parse(F[key+"Metadata"]);
    eq(key+".module",meta.module,"P196.Direct196Nongrowth."+module);
    eq(key+".source_pin",meta.source,EXPECTED_FILES[key+"Source"]);
    eq(key+".audit_pin",meta.audit,EXPECTED_FILES[key+"Audit"]);
    eq(key+".endpoint_names",meta.endpoints.map(x=>x.name),names);
    eq(key+".public_inventory",[...src.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),names);
    const starts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index);
    eq(key+".audit_count",starts.length,names.length);
    for(const[ni,name]of names.entries()){
      const sig=H.signature(src,name),bs=H.binders(sig.header,name),m=meta.endpoints[ni];
      const ex=audit.slice(starts[ni],ni+1<starts.length?starts[ni+1]:audit.length),as=H.signature(ex,"",true);
      eq(key+"."+name+".argument_count",bs.length,7);
      eq(key+"."+name+".metadata_count",m.argument_count,7);
      eq(key+"."+name+".argument_names",m.arguments,bs.map(x=>x.name));
      same(key+"."+name+".metadata_fulltype",sig.type,m.complete_type);
      same(key+"."+name+".literal_audit",sig.type,as.type);
      same(key+"."+name+".metadata_audit",sig.type,m.expanded_audit_type);
      const fq="P196.Direct196Nongrowth."+module+"."+name;
      eq(key+"."+name+".qualified_name",m.fully_qualified_name,fq);
      has(key+"."+name+".audit_target",ex,"exact @"+fq);
      eq(key+"."+name+".audit_arguments",argsAt(ex,"exact @"+fq,7),bs.map(x=>x.name));
      has(key+"."+name+".audit_axiom_request",ex,"#print axioms "+fq);
      has(key+"."+name+".source_axiom_request",src,"#print axioms "+name);
      SIG[name]=sig;
      endpoints.push({module:meta.module,name,fully_qualified_name:fq,argument_count:7,arguments:bs,complete_public_header:sig.header,complete_public_type:sig.type,complete_literal_audit:ex.trim(),source:EXPECTED_FILES[key+"Source"],audit:EXPECTED_FILES[key+"Audit"],actual_kernel_or_elaboration_claim:false});
    }
    has(key+".source_status",src,"SOURCE_ONLY_UNCOMPILED");
    for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])has(key+"."+t,src,t);
    const lexical=stripComments(src);
    ck(key+".no_untrusted_proof_escape",!/\b(sorry|admit|native_decide|unsafe|axiom|by_contra|run_tac)\b/.test(lexical));
    ck(key+".balanced_delimiters",H.words(lexical.replace(/⟨|⟩/g," ")).length>0);
    has(key+".scope_zero_gap",src,"DecimalZeroGap");
    has(key+".audit_scope_zero_gap",audit,"DecimalZeroGap");
  }
  eq("frame.imports",imports(F.frameSource),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightNinthSevenObstruction"]);
  eq("actual_frame.imports",imports(F.actualFrameSource),["P196.Direct196Nongrowth.GroupThreeCutEightActualSmallNinthObstruction","P196.Direct196Nongrowth.GroupThreeCutEightNinthSevenTenthFrame"]);
  eq("bounds.imports",imports(F.boundsSource),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightNinthSevenTenthFrame"]);
  eq("actual_bounds.imports",imports(F.actualBoundsSource),["P196.Direct196Nongrowth.GroupThreeCutEightActualNinthSevenTenthFrame","P196.Direct196Nongrowth.GroupThreeCutEightNinthSevenEleventhBounds"]);
  has("old_physical.transitive_public_adjacent",F.oldPhysicalSource,"import P196.Direct196Nongrowth.GroupThreeCutEightAdjacentGuards");
  const delta=JSON.parse(F.delta);
  for(const[key,sk,ak,bsk,bak]of [["generic","frameSource","frameAudit","baseFrameSource","baseFrameAudit"],["actual","actualFrameSource","actualFrameAudit","baseActualFrameSource","baseActualFrameAudit"]]){
    const d=delta[key];
    eq(key+".insertion_count",count(F[sk],d.insertion),1);
    eq(key+".whole_source_inverse",F[sk].replace(d.insertion,""),F[bsk]);
    eq(key+".whole_audit_inverse",F[ak],F[bak]+d.audit_addition);
    eq(key+".delta_old_pin",d.old,EXPECTED_FILES[bsk]);
    eq(key+".delta_current_pin",d.current,EXPECTED_FILES[sk]);
    eq(key+".delta_old_audit_pin",d.old_audit,EXPECTED_FILES[bak]);
  }
  const names=groups.flatMap(x=>x[2]),[g0,g1,a0,a1,b0,b1]=names;
  const oldG=H.signature(F.oldPhysicalSource,"eighth_ten_ninth_seven_small_tenth_forces_zero");
  const oldA=H.signature(F.oldActualSource,"actual_eighth_ten_small_ninth_following_restrictions");
  for(const name of [g0,g1,b0])same(name+".same_physical_domain",SIG[name].binders,oldG.binders);
  for(const name of [a0,a1,b1])same(name+".same_actual_domain",SIG[name].binders,oldA.binders);
  same("first_physical.parent_result",X.split(SIG[g0].result,"∧")[0],oldG.result);
  same("nonzero_physical.parent_result",X.split(SIG[g1].result,"∧")[0],SIG[g0].result);
  same("first_actual.whole_parent",X.split(SIG[a0].result,"∧")[0],oldA.result);
  same("nonzero_actual.whole_parent",X.split(SIG[a1].result,"∧")[0],SIG[a0].result);
  same("bounds_actual.whole_parent",X.split(SIG[b1].result,"∧")[0],SIG[a1].result);
  const copied=["ng_emission","ng_relation","low_bit","low_bounds","back_bit","back_bounds","growth_identity"];
  eq("frame.private_inventory",priv(F.frameSource),copied.concat(["nongrowing_eleven_four_zero_guard_impossible"]));
  for(const n of copied){eq("frame.literal_helper."+n,cleanBlock(F.frameSource,n),cleanBlock(F.oldPhysicalSource,n));copies.push({target:"frameSource",name:n,origin:EXPECTED_FILES.oldPhysicalSource.git_blob,body:U.pin(cleanBlock(F.frameSource,n))});}
  const boundsHelpers=["low_bit","low_bounds","back_bit","back_bounds","growth_identity"];
  eq("bounds.private_inventory",priv(F.boundsSource),boundsHelpers);
  for(const n of boundsHelpers){eq("bounds.literal_helper."+n,cleanBlock(F.boundsSource,n),cleanBlock(F.frameSource,n));copies.push({target:"boundsSource",name:n,origin:EXPECTED_FILES.frameSource.git_blob,body:U.pin(cleanBlock(F.boundsSource,n))});}
  eq("actual_frame.private_inventory",priv(F.actualFrameSource),[]);
  eq("actual_bounds.private_inventory",priv(F.actualBoundsSource),[]);
  for(const n of ["column_equation","output_bounded","back_column_equation","carry_bounded","next_column_overflow_interior","admissible_next","canonical_admissible"]){
    ck("foundation.public."+n,new RegExp("^(?:theorem|def) "+n+"\\b","m").test(F.foundation));
  }
  has("double_guard.exact_definition",F.doubleSource,"def DoubleLowGuard");
  hasN("double_guard.residue_four",F.doubleSource,"a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t))");


  const frame=body(F.frameSource,g0),nonzero=body(F.frameSource,g1),bounds=body(F.boundsSource,b0);
  const pSig=H.signature(F.adjacentSource,"lower_eighth_adjacent_guard_restrictions");
  const baseResult=X.project(pSig.result,[1,1,1]);
  function tailAliases(s){s=X.strip(s);const x="let s := nextColumns q N",p=s.indexOf(x);if(p<0)throw Error("Missing last same-row alias");return s.slice(p+x.length).trim();}
  const baseFields=seq(tailAliases(baseResult),"∧",15);
  eq("adjacent.base_field_count",baseFields.length,15);
  same("adjacent.s_admissible",baseFields[5],"Admissible (N+1) s");
  same("adjacent.clocks",baseFields[6],"[carry f L,carry a (L+1),carry e (L+2),carry d N,carry u N,carry r N,carry q N]=[1,1,1,0,0,0,1]");
  same("adjacent.s_nongrowth",baseFields[8],"carry s (N+1)=0");
  same("adjacent.a8",baseFields[11],"a 8+10=f 8");
  same("adjacent.e8",baseFields[12],"e 8=f 8");
  same("adjacent.d8",baseFields[13],"d 8+3=f 8");
  const guard8=im(tailAliases(X.project(pSig.result,[1,1,2])),2);
  same("adjacent.r8_not12_projection",X.project(guard8.result,[2,2,2,2,1]),"r 8≠12");
  const guard9=im(tailAliases(X.project(pSig.result,[2])),2);
  same("adjacent.r8_11_projection",X.project(guard9.result,[2,1]),"r 8=11 → backCarry r N 9=1");
  hasN("frame.reused_r8_not12",frame,"have hR8NotTwelve : r 8≠12 := (hGen.2 hD0 hGuard8).2.2.2.2.1");
  hasN("frame.reused_r8_11",frame,"have hREleven : r 8=11 → backCarry r N 9=1 := (hParent.2 hD0 hGuard9).2.1");
  application("frame.old_full7",frame,"GroupThreeCutEightNinthSevenObstruction.eighth_ten_ninth_seven_small_tenth_forces_zero",oldG,"eighth_ten_ninth_seven_small_tenth_forces_zero",["f","L","hf","hL","hp","hF8","hF9"]);
  application("frame.adjacent_full7",frame,"GroupThreeCutEightAdjacentGuards.lower_eighth_adjacent_guard_restrictions",pSig,"lower_eighth_adjacent_guard_restrictions",["f","L","hf","(by omega)","hp","(by omega)","(by omega)"]);
  const baseCases=X.split(baseFields[14],"∨");
  hasN("frame.reject_upper_only",frame,"have hOne : backCarry d N 8=1 := hUpper.1");
  hasN("adjacent.upper_contradiction",baseCases[0],"backCarry d N 8=1");
  for(const t of ["u 8=2*d 8+backCarry d N 9","r 8+19=2*u 8+backCarry u N 9","q 7=15+backCarry r N 8","q 8+10*(1+backCarry r N 8)=2*r 8+1+backCarry r N 9"])hasN("adjacent.lower."+t,baseCases[1],t);
  const widths={f:["L","hf"],a:["(L+1)","hAdmA"],e:["(L+2)","hAdmE"],d:["N","hAdmD"],u:["N","hAdmU"],r:["N","hAdmR"],q:["N","hAdmQ"]};
  function typedCells(label,src,rows,lo,hi){
    for(const r of rows){
      const[w,h]=widths[r];
      for(let i=lo;i<=hi+1;i++){
        hasN(label+".lowbit."+r+i,src,"have hLowBit_"+r+"_"+i+" : carry "+r+" "+i+"≤1 := low_bit "+r+" "+w+" "+i+" "+h+" (by omega)");
        hasN(label+".backbit."+r+i,src,"have hBackBit_"+r+"_"+i+" : backCarry "+r+" "+w+" "+i+"≤1 := back_bit "+r+" "+w+" "+i+" "+h);
      }
      for(let i=lo;i<=hi;i++){
        hasN(label+".low_bounds."+r+i,src,"have hLowBounds_"+r+"_"+i+" : 10*carry "+r+" "+(i+1)+"≤"+r+" "+i+"+carry "+r+" "+i+" ∧ "+r+" "+i+"+carry "+r+" "+i+"≤10*carry "+r+" "+(i+1)+"+9 := low_bounds "+r+" "+i);
        hasN(label+".back_bounds."+r+i,src,"have hBackBounds_"+r+"_"+i+" : 10*backCarry "+r+" "+w+" "+i+"≤"+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+" ∧ "+r+" "+i+"+backCarry "+r+" "+w+" "+(i+1)+"≤10*backCarry "+r+" "+w+" "+i+"+9 := back_bounds "+r+" "+w+" "+i+" "+h+" (by omega)");
        hasN(label+".column."+r+i,src,"have hColumn_"+r+"_"+i+" : output "+r+" "+i+"+10*carry "+r+" "+(i+1)+"="+r+" "+i+"+carry "+r+" "+i+" := column_equation "+r+" "+i);
      }
    }
  }
  typedCells("frame",frame,["f","a","e","d","u","r","q"],8,10);
  typedCells("bounds",bounds,["f","a","e"],9,11);
  const growthPairs=[["f","a",9,10],["a","e",9,10],["e","d",9,10],["q","s",8,10]];
  for(const[r,z,lo,hi]of growthPairs){
    const[w,h]=widths[r];
    for(let i=lo;i<=hi;i++){
      hasN("frame.growth.specialization."+r+i,frame,"have hGrowth_"+r+"_"+i+" := growth_identity "+r+" "+w+" "+i+" "+h+" h"+r.toUpperCase()+"Grow (by decide) (by omega)");
      hasN("frame.growth.normalized."+r+i,frame,"change "+z+" "+i+"+10*backCarry "+r+" "+w+" "+(i-1)+"=output "+r+" "+i+"+"+r+" "+(i-1)+"+backCarry "+r+" "+w+" "+i+" at hGrowth_"+r+"_"+i);
    }
  }
  for(const[r,z,h]of [["d","u","hDNG"],["u","r","hUNG"],["r","q","hRNG"]])for(const i of [9,10]){
    hasN("frame.ng.specialization."+r+i,frame,"have hNG_"+r+"_"+i+" := ng_relation "+r+" N "+i+" "+widths[r][1]+" (by omega) "+h);
    hasN("frame.ng.normalized."+r+i,frame,"change "+z+" "+i+"+10*(carry "+r+" "+(i+1)+"+backCarry "+r+" N "+i+")=2*"+r+" "+i+"+carry "+r+" "+i+"+backCarry "+r+" N "+(i+1)+" at hNG_"+r+"_"+i);
  }
  for(const[r,z]of [["f","a"],["a","e"],["e","d"]]){
    const[w,h]=widths[r];
    hasN("bounds.growth.specialization."+r,bounds,"have hGrowth_"+r+"_11 := growth_identity "+r+" "+w+" 11 "+h+" h"+r.toUpperCase()+"Grow (by decide) (by omega)");
    hasN("bounds.growth.normalized."+r,bounds,"change "+z+" 11+10*backCarry "+r+" "+w+" 10=output "+r+" 11+"+r+" 10+backCarry "+r+" "+w+" 11 at hGrowth_"+r+"_11");
  }
  for(const [src,label]of [[frame,"frame"],[bounds,"bounds"]]){
    hasN(label+".admissibleA",src,"have he := NormalizationBridge.admissible_next f L hf");
    hasN(label+".admissibleE",src,"have he := NormalizationBridge.admissible_next a (L+1) hAdmA");
    hasN(label+".admissibleD",src,"have he := NormalizationBridge.admissible_next e (L+2) hAdmE");
  }
  const aliasPhys="let N := L+3 let a := nextColumns f L let e := nextColumns a (L+1) let d := nextColumns e (L+2) let u := nextColumns d N let r := nextColumns u N let q := nextColumns r N let s := nextColumns q N";
  const frameTail=letPrefix(X.split(SIG[g0].result,"∧")[1]),frameImp=im(frameTail.after,5);
  same("frame.exact_alias_chain",frameTail.aliases,aliasPhys);
  same("frame.guard_d8",frameImp.guards[0],"backCarry d N 8=0");
  for(let k=0;k<3;k++){
    const i=8+k;
    same("frame.guard_s"+i,frameImp.guards[k+1],"_root_.Direct196Nongrowth.DoubleLowGuard (s "+i+") (carry s "+i+"+carry s (N+1-1-"+i+")) (carry (nextColumns s (N+1)) "+i+"+carry (nextColumns s (N+1)) (N+1-1-"+i+"))");
  }
  same("frame.f10_disjunction",frameImp.guards[4],"f 10=0 ∨ f 10=18");
  const frameFields=seq(frameImp.result,"∧",24);
  const commonExpected=["a 9=8","e 9=8","d 9=9","e 10=15","d 10=14","f 10=0 → a 10=7","f 10=18 → a 10=16","u 8=15","u 9=9","r 8=11","r 9=9","q 8=4","q 9=0","s 8=11","s 9=4","carry d 10=0","carry u 10=1","carry r 10=1","carry q 10=0","carry s 10=0","backCarry d N 10=1","backCarry u N 10=0","backCarry r N 10=1"];
  for(let i=0;i<commonExpected.length;i++)same("frame.common_field."+i,frameFields[i],commonExpected[i]);
  const ports=seq(frameFields[23],"∨",4),portData=[
    {bits:[1,0,1],values:[9,9,0,0],extra:[]},
    {bits:[0,0,0],values:[8,17,15,6],extra:[]},
    {bits:[0,0,1],values:[8,17,16,7],extra:["backCarry s (N+1) 11=0","carry (nextColumns s (N+1)) 10+carry (nextColumns s (N+1)) (N+1-1-10)≤1"]},
    {bits:[0,1,1],values:[8,18,18,9],extra:["backCarry s (N+1) 11=1","1≤carry (nextColumns s (N+1)) 10+carry (nextColumns s (N+1)) (N+1-1-10)"]}
  ];
  for(let i=0;i<4;i++){
    const p=portData[i],expected=["backCarry d N 11="+p.bits[0],"backCarry u N 11="+p.bits[1],"backCarry r N 11="+p.bits[2],...["u","r","q","s"].map((r,j)=>r+" 10="+p.values[j]),...p.extra];
    eq("frame.port."+i,seq(ports[i],"∧",expected.length).map(norm),expected.map(norm));
  }
  hasN("frame.port_guard_index",frame,"have hIndex : N+1-1-10=N+1-11 := by omega");
  hasN("frame.inner_bit_split",frame,"by_cases hDInner : backCarry d N 11=1");
  hasN("frame.inner_u_split",frame,"by_cases hUInner : backCarry u N 11=0");
  hasN("frame.inner_r_split",frame,"by_cases hRInner : backCarry r N 11=0");
  const nzTail=letPrefix(X.split(SIG[g1].result,"∧")[1]),nzImp=im(nzTail.after,5);
  same("nonzero.same_aliases",nzTail.aliases,aliasPhys);
  eq("nonzero.same_guards",nzImp.guards.map(norm),frameImp.guards.map(norm));
  same("nonzero.new_conclusion",nzImp.result,"s 10≠0 ∧ backCarry d N 11=0 ∧ u 10=8 ∧ (s 10=6 ∨ s 10=7 ∨ s 10=9)");
  hasN("nonzero.same_S_ng",nonzero,"have hSNGAt : carry s (N+1)=0 := hSNG");
  eq("nonzero.helper_application",argsAt(nonzero,"exact nongrowing_eleven_four_zero_guard_impossible",9),["s","(N+1)","hAdmS","(by dsimp only [N]; omega)","hSNGAt","hS8At","hS9At","hz","hGuard9"]);
  hasN("nonzero.no_reselection",nonzero,"rcases hPorts with hZero | hSix | hSeven | hNine");
  hasN("nonzero.zero_only_rejection",nonzero,"exact False.elim (hNonzero hs)");
  const nz=cleanBlock(F.frameSource,"nongrowing_eleven_four_zero_guard_impossible");
  for(const t of ["have hIndex : L-1-9=L-10 := by omega","rw [hIndex] at hGuard","change _root_.Direct196Nongrowth.DoubleLowGuard (q 9) (carry q 9+backCarry q L 10) (carry v 9+backCarry v L 10) at hGuard","unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard"])hasN("nonzero.helper."+t,nz,t);
  const bTail=letPrefix(SIG[b0].result),bImp=im(bTail.after,5);
  same("bounds.same_aliases",bTail.aliases,aliasPhys);
  eq("bounds.same_guards",bImp.guards.map(norm),frameImp.guards.map(norm));
  same("bounds.full_result",bImp.result,"12≤L ∧ 9≤e 11 ∧ e 11≤12 ∧ 5≤d 11 ∧ d 11≤9 ∧ (f 10=0 → 2≤a 11 ∧ a 11≤5) ∧ (f 10=18 → 11≤a 11 ∧ a 11≤14) ∧ ((2≤f 11 ∧ f 11≤5) ∨ (11≤f 11 ∧ f 11≤14))");
  hasN("bounds.symmetry_before_column11",bounds,"have hSym := hf.2.2.2.1 1 (by omega)");
  hasN("bounds.reflected_index9",bounds,"have hi : L-1-1=9 := by omega");
  ck("bounds.room_derived_before_use",bounds.indexOf("have hL12")<bounds.indexOf("have hLowBounds_f_11"));
  hasN("bounds.retained_F1",bounds,"have hF1 : f 1=16 := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp");
  hasN("bounds.retained_D_back11",bounds,"have hDB11Zero : backCarry d N 11=0 := hNZ.2.1");
  hasN("bounds.D_back11_normalized",bounds,"have hDBack11Bounds : 10*backCarry d N 11≤d 11+backCarry d N 12 ∧ d 11+backCarry d N 12≤10*backCarry d N 11+9 := back_bounds d N 11 hAdmD (by omega)");


  for(const[key,name,generic,prior,projection]of [
    ["actualFrameSource",a0,g0,"GroupThreeCutEightActualSmallNinthObstruction.actual_eighth_ten_small_ninth_following_restrictions","hParent"],
    ["actualFrameSource",a1,g1,"actual_eighth_ten_ninth_seven_tenth_correlated_frame","hBase"],
    ["actualBoundsSource",b1,b0,"GroupThreeCutEightActualNinthSevenTenthFrame.actual_eighth_ten_ninth_seven_tenth_nonzero_frame","hBase"]
  ]){
    const ab=body(F[key],name),as=SIG[name],post=im(X.split(as.result,"∧")[1],4);
    const caller=["t","W","f","ht","hf","hRoom","hPrefix"];
    eq(name+".actual_parent_application",argsAt(ab,prior,7),caller);
    hasN(name+".retains_parent_proof",ab,"refine ⟨hParent,?_⟩");
    eq(name+".new_guards",post.guards.map(norm),["Palindrome (orbit 196 (t+7))","columnSum f W 8=10","columnSum f W 9=7","columnSum f W 10=0 ∨ columnSum f W 10=18"].map(norm));
    const gp=generic===b0?bImp:generic===g0?frameImp:nzImp;
    const mapped=X.subst(aliasPhys+" "+gp.result,{f:"(columnSum f W)",L:"W"});
    same(name+".same_iterated_rows_and_result",post.result,mapped);
    hasN(name+".canonical_admissible",ab,"have hAdm := NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf");
    hasN(name+".width_parent_projection",ab,"obtain ⟨hWidth,_hNotThree,_hNotTwelve⟩ := "+projection+".1.1.2 hPal");
    hasN(name+".guards_parent_projection",ab,"obtain ⟨_hF8lo,_hF8hi,_hLower,hForward⟩ := "+projection+".1.1.1 hPal");
    hasN(name+".same_guard_tuple",ab,"obtain ⟨hD0,hGuards,_hRestrictions⟩ := hForward");
    hasN(name+".symmetry_width10",ab,"have hSym := hAdm.2.2.2.1 0 (by omega)");
    hasN(name+".same_reflected_index",ab,"have hIndex : W-1-0=9 := by omega");
    hasN(name+".same_first_coefficient",ab,"have hF0 : columnSum f W 0=18 := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix");
    ck(name+".width_before_new_call",ab.indexOf("have hWidthEleven")<ab.indexOf("have hNew"));
    const mod=generic===b0?"GroupThreeCutEightNinthSevenEleventhBounds":"GroupThreeCutEightNinthSevenTenthFrame";
    application(name+".physical_full7",ab,mod+"."+generic,SIG[generic],generic,["(columnSum f W)","W","hAdm","hWidthEleven","hPrefix","hF8","hF9"]);
    for(const i of [8,9,10])hasN(name+".actual_guard"+i,ab,"have hGuard"+i+" := hGuards "+i+" (by dsimp only [N]; omega)");
    hasN(name+".conclusion_application",ab,"exact hNew"+(generic===b0?"":".2")+" hD0 hGuard8 hGuard9 hGuard10 hF10");
    ck(name+".no_new_canonical_row",!/let\s+[a-zA-Z0-9_]+\s*:=\s*(?:digits|canonicalDigits)|Classical\.choose|representation_next/.test(ab));
  }
  hasN("actual_nonzero.base_depth",body(F.actualFrameSource,a1),"have hBase := hParent.1");
  hasN("actual_bounds.base_depth",body(F.actualBoundsSource,b1),"have hBase := hParent.1.1");
  const oldActualTop=X.project(oldA.result,[1,1,1]);
  const actualWidth=X.project(oldA.result,[1,1,2]);
  hasN("actual.width10_exact_public",actualWidth,"Palindrome (orbit 196 (t+7)) → 10≤W");
  hasN("actual.full_S_guard_existing",oldActualTop,"∀ i, i<N+1 → _root_.Direct196Nongrowth.DoubleLowGuard (s i)");
  ck("reflection.W10_conflict",10-1-0===9&&18!==7,{width:10,index:0,reflection:9,left:18,right:7});
  ck("reflection.L11_conflict",11-1-1===9&&16!==7,{width:11,index:1,reflection:9,left:16,right:7});
  function model(id){return{id,bounds:{},constraints:[]};}
  function variable(m,n,lo=0,hi=18){if(!m.bounds[n])m.bounds[n]=[lo,hi];else{m.bounds[n][0]=Math.max(m.bounds[n][0],lo);m.bounds[n][1]=Math.min(m.bounds[n][1],hi);}return n;}
  function le(m,id,terms,rhs){m.constraints.push({id,terms,rhs});}
  function equal(m,id,terms,rhs){le(m,id+".le",terms,rhs);le(m,id+".ge",Object.fromEntries(Object.entries(terms).map(([n,a])=>[n,-a])),-rhs);}
  function fixed(m,n,v){variable(m,n,v,v);}
  function cell(m,r,i){
    const q=variable(m,r+i),l=variable(m,"l"+r+i,0,1),ln=variable(m,"l"+r+(i+1),0,1),b=variable(m,"b"+r+i,0,1),bn=variable(m,"b"+r+(i+1),0,1),o=variable(m,"o"+r+i,0,9);
    equal(m,"column."+r+i,{[o]:1,[ln]:10,[q]:-1,[l]:-1},0);
    le(m,"back.lower."+r+i,{[b]:10,[q]:-1,[bn]:-1},0);
    le(m,"back.upper."+r+i,{[q]:1,[bn]:1,[b]:-10},9);
  }
  function growth(m,r,z,i){
    for(const[n,lo,hi]of [[z+i,0,18],["b"+r+(i-1),0,1],["o"+r+i,0,9],[r+(i-1),0,18],["b"+r+i,0,1]])variable(m,n,lo,hi);
    equal(m,"growth."+r+z+i,{[z+i]:1,["b"+r+(i-1)]:10,["o"+r+i]:-1,[r+(i-1)]:-1,["b"+r+i]:-1},0);
  }
  function ng(m,r,z,i){
    variable(m,z+i);
    equal(m,"nongrowth."+r+z+i,{[z+i]:1,["l"+r+(i+1)]:10,["b"+r+i]:10,[r+i]:-2,["l"+r+i]:-1,["b"+r+(i+1)]:-1},0);
  }
  function clone(m,id){const n=JSON.parse(JSON.stringify(m));n.id=id;return n;}
  function derive(id,m,expect,contradiction=false){
    const r=deriveIntervals(m);
    ck(id+".trace_replay",replayIntervals(m,r));
    ck(id+".contradiction_status",Boolean(r.contradiction)===contradiction,{contradiction:r.contradiction});
    if(!contradiction)for(const[n,range]of Object.entries(expect||{}))ck(id+"."+n,r.bounds[n][0]>=range[0]&&r.bounds[n][1]<=range[1],{derived:r.bounds[n],required:range});
    symbolic.push({id,model:m,result:r});
    return r;
  }
  function refineFrom(m,r,id){const z=clone(m,id);z.bounds=JSON.parse(JSON.stringify(r.bounds));return z;}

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


  function frameModel(f10){
    const m=model("common_frame_F10_"+f10);
    for(const r of ["f","a","e","d","u","r","q"])for(let i=8;i<=10;i++)cell(m,r,i);
    cell(m,"q",7);cell(m,"s",8);cell(m,"s",9);
    for(const[n,v]of Object.entries({f8:10,f9:7,f10,a8:0,e8:10,d8:7,bd8:0}))fixed(m,n,v);
    for(const[r,z]of [["f","a"],["a","e"],["e","d"]])for(const i of [9,10])growth(m,r,z,i);
    for(const i of [8,9,10])growth(m,"q","s",i);
    for(const[r,z]of [["d","u"],["u","r"],["r","q"]])for(const i of [9,10])ng(m,r,z,i);
    equal(m,"parent.lower.u8",{u8:1,d8:-2,bd9:-1},0);
    equal(m,"parent.lower.r8",{r8:1,u8:-2,bu9:-1},-19);
    equal(m,"parent.lower.q7",{q7:1,br8:-1},15);
    equal(m,"parent.lower.q8",{q8:1,br8:10,r8:-2,br9:-1},-9);
    return m;
  }
  const commonModels=[];
  for(const f10 of [0,18]){
    let m=frameModel(f10);
    const early=derive("frame.F"+f10+".upstream",m,{a9:[8,8],a10:[f10===0?7:16,f10===0?7:16],e9:[8,8],e10:[15,15],d9:[9,9],d10:[14,14],u8:[15,15],u9:[9,9],r8:[11,12]});
    m=refineFrom(m,early,m.id+".S8guard");
    variable(m,"r8",11,11);
    const eleven=derive("frame.F"+f10+".r8_not12",m,{r8:[11,11],bu9:[0,0],bu10:[0,0]});
    m=refineFrom(m,eleven,m.id+".S9guard");
    fixed(m,"br9",1);
    const common=derive("frame.F"+f10+".common",m,{a9:[8,8],e9:[8,8],d9:[9,9],e10:[15,15],d10:[14,14],u8:[15,15],u9:[9,9],r8:[11,11],r9:[9,9],q7:[16,16],q8:[4,4],q9:[0,0],s8:[11,11],s9:[4,4],ld10:[0,0],lu10:[1,1],lr10:[1,1],lq10:[0,0],ls10:[0,0],bd10:[1,1],bu10:[0,0],br10:[1,1]});
    commonModels.push(refineFrom(m,common,m.id+".ports"));
  }
  for(const [ix,cm]of commonModels.entries()){
    const f10=ix===0?0:18;
    const p0=clone(cm,"port_zero_"+f10);fixed(p0,"bd11",1);
    derive("ports.F"+f10+".zero",p0,{bd11:[1,1],bu11:[0,0],br11:[1,1],u10:[9,9],r10:[9,9],q10:[0,0],s10:[0,0]});
    const low=clone(cm,"port_low_"+f10);fixed(low,"bd11",0);
    const lr=derive("ports.F"+f10+".low_family",low,{u10:[8,8],lu11:[0,0],r10:[17,18],lr11:[1,1],q10:[15,18],lq11:[1,1],bq10:[1,1],s10:[6,9]});
    for(const [tag,uBit,rBit,sValue]of [["six",0,0,6],["seven",0,1,7],["eight_rejected",1,0,8],["nine",1,1,9]]){
      const p=refineFrom(low,lr,"port_"+tag+"_"+f10);fixed(p,"bu11",uBit);fixed(p,"br11",rBit);
      derive("ports.F"+f10+"."+tag,p,{u10:[8,8],r10:[17+uBit,17+uBit],q10:[15+2*uBit+rBit,15+2*uBit+rBit],s10:[sValue,sValue]});
    }
  }
  ck("guard8_residue_impossible",[0,1,2,4].every(r=>8%5!==r),{value:8,residue:8%5,allowed_residues:[0,1,2,4]});
  const guard7=model("s10_seven_guard");variable(guard7,"inlet",0,1);variable(guard7,"nextInlet",0,2);fixed(guard7,"inlet",0);le(guard7,"residue2.next_small",{nextInlet:1},1);
  derive("guard7.correlations",guard7,{inlet:[0,0],nextInlet:[0,1]});
  ck("guard7.only_residue_two",7%5===2&&7%5!==0&&7%5!==1&&7%5!==4);
  const guard9m=model("s10_nine_guard");variable(guard9m,"inlet",0,1);variable(guard9m,"nextInlet",0,2);le(guard9m,"residue4.inlet_at_least1",{inlet:-1},-1);le(guard9m,"residue4.next_positive",{nextInlet:-1},-1);
  derive("guard9.correlations",guard9m,{inlet:[1,1],nextInlet:[1,2]});
  ck("guard9.two_inlet_arm_impossible",1<2&&9%5===4,{known_inlet_upper:1,residue:4});
  const nzModel=model("nongrowing_11_4_0");
  for(const i of [8,9,10])cell(nzModel,"q",i);
  for(const i of [8,10])cell(nzModel,"v",i);
  fixed(nzModel,"q8",11);fixed(nzModel,"q9",4);fixed(nzModel,"q10",0);
  for(const i of [8,10])ng(nzModel,"q","v",i);
  const nzResult=derive("nonzero.necessary_frame",nzModel,{lq9:[1,1],lq10:[0,0],lq11:[0,0],bq8:[1,1],bq9:[0,0],bq10:[0,0],v8:[2,3],v10:[0,1],lv9:[0,0],bv10:[0,0]});
  const impossible=refineFrom(nzModel,nzResult,"nongrowing_11_4_0_guard");
  le(impossible,"residue4.guard9_positive_next",{lv9:-1,bv10:-1},-1);
  derive("nonzero.guard9_contradiction",impossible,{},true);
  ck("nonzero.guard_reduction",4%5===4&&1+0===1&&0+0===0,{current_inlet:1,next_inlet:0,required_next_min:1});


  function boundsModel(f10){
    const m=model("eleventh_bounds_F10_"+f10);
    for(const r of ["f","a","e"])for(let i=9;i<=11;i++)cell(m,r,i);
    cell(m,"d",11);
    for(const[n,v]of Object.entries({f9:7,f10,a9:8,a10:f10===0?7:16,e9:8,e10:15,bd11:0}))fixed(m,n,v);
    for(const[r,z]of [["f","a"],["a","e"],["e","d"]])growth(m,r,z,11);
    return m;
  }
  for(const f10 of [0,18]){
    let bm=boundsModel(f10);
    const br=derive("bounds.F"+f10+".preliminary",bm,{lf10:[0,0],la10:[0,0],le11:[1,1],be10:[1,1],d11:[5,9],e11:[6,18]});
    bm=refineFrom(bm,br,bm.id+".E");
    const eSmall=clone(bm,bm.id+".E_le8");variable(eSmall,"e11",0,8);
    derive("bounds.F"+f10+".E_le8_contradiction",eSmall,{},true);
    const eNine=clone(bm,bm.id+".E_eq9");fixed(eNine,"e11",9);
    derive("bounds.F"+f10+".E_eq9",eNine,{e11:[9,9]});
    const eLarge=clone(bm,bm.id+".E_ge10");variable(eLarge,"e11",10,18);
    derive("bounds.F"+f10+".E_ge10_upper",eLarge,{e11:[10,12],be11:[1,1],le12:[1,1]});
    variable(bm,"e11",9,12);
    const merged=derive("bounds.F"+f10+".E_merged",bm,{e11:[9,12],d11:[5,9]});
    bm=refineFrom(bm,merged,bm.id+".A");
    if(f10===0){
      const wrong=clone(bm,bm.id+".A_overflows");fixed(wrong,"la12",1);
      derive("bounds.F0.A_overflow_contradiction",wrong,{},true);
      fixed(bm,"la12",0);
      const ar=derive("bounds.F0.A_range",bm,{a11:[2,5],ba11:[0,0],lf11:[0,0],bf10:[0,0]});
      bm=refineFrom(bm,ar,bm.id+".F");
      const lo=clone(bm,bm.id+".F_le9");variable(lo,"f11",0,9);
      derive("bounds.F0.F_low_interval",lo,{f11:[2,5],lf12:[0,0],bf11:[0,0]});
      const hi=clone(bm,bm.id+".F_ge10");variable(hi,"f11",10,18);
      derive("bounds.F0.F_high_interval",hi,{f11:[11,14],lf12:[1,1],bf11:[1,1]});
    }else{
      const wrong=clone(bm,bm.id+".A_no_overflow");fixed(wrong,"la12",0);
      derive("bounds.F18.A_no_overflow_contradiction",wrong,{},true);
      fixed(bm,"la12",1);
      const ar=derive("bounds.F18.A_range",bm,{a11:[11,14],ba11:[1,1],lf11:[1,1],bf10:[1,1]});
      bm=refineFrom(bm,ar,bm.id+".F");
      const lo=clone(bm,bm.id+".F_le8");variable(lo,"f11",0,8);
      derive("bounds.F18.F_low_interval",lo,{f11:[2,5],lf12:[0,0],bf11:[0,0]});
      const nine=clone(bm,bm.id+".F_eq9");fixed(nine,"f11",9);
      derive("bounds.F18.F_nine_contradiction",nine,{},true);
      const hi=clone(bm,bm.id+".F_ge10");variable(hi,"f11",10,18);
      derive("bounds.F18.F_high_interval",hi,{f11:[11,14],lf12:[1,1],bf11:[1,1]});
    }
  }
  const sourceLinks=[
    ["frame.F0.branch","have hA10Zero : f 10=0 → a 10=7 := by"],
    ["frame.F18.branch","have hA10Eighteen : f 10=18 → a 10=16 := by"],
    ["frame.D10","have hD10 : d 10=14 := by omega"],
    ["frame.u10_affine","have hU10 : u 10=8+backCarry d N 11 := by omega"],
    ["frame.r10_affine","have hR10 : r 10=17+backCarry u N 11 := by omega"],
    ["frame.q10_affine","have hQ10 : q 10=15+2*backCarry u N 11+backCarry r N 11 := by omega"],
    ["frame.s10_affine","have hS10 : s 10=6+2*backCarry u N 11+backCarry r N 11 := by omega"]
  ];
  for(const[id,s]of sourceLinks)hasN(id+".source_link",frame,s);
  for(const t of ["have hE11Range : 9≤e 11 ∧ e 11≤12 := by","have hA11Zero : f 10=0 → 2≤a 11 ∧ a 11≤5 := by","have hA11Eighteen : f 10=18 → 11≤a 11 ∧ a 11≤14 := by","by_cases hSmall : f 11≤9","by_cases hSmall : f 11≤8","have hF11Ten : 10≤f 11 := by"])hasN("bounds.source_link."+t,bounds,t);
  const findingsText=[
    ["scope","Four frozen modules expose six complete seven-argument endpoints. The two original frame endpoints were author-only before this review; their new mathematics is inspected here. No native, kernel, elaboration or admission claim is made."],
    ["prior_reuse","The prior 311+16 seven-zero and 456+20 adjacent-guard reviews are reused by exact reproduction pins. Their old mathematical suites, producers and census are not executed."],
    ["literal_history","The current nonzero physical and actual sources invert byte-for-byte to the original frame pair by deleting the single recorded additions. Both old imported audits are literal prefixes."],
    ["full_audits","Each of six imported examples has the complete source type, correct module and endpoint, all seven applied arguments, and an axiom-print request. Metadata carries the complete statements."],
    ["visibility","Seven frame helpers and five bounds helpers are exact local copies; actual modules introduce no private helpers. Imports bind the actual Foundation module and public parent APIs."],
    ["domain","Physical endpoints retain f,L,Admissible,width11,first8,F8=10,F9=7. Actual endpoints retain exactly t,W,f,time3,Canonical,width9,first8. New guards and F10 alternatives remain conclusion-side."],
    ["same_rows","All formulas use the same F,A,E,D,U,R,Q,S chain at widths L,L+1,L+2,L+3, with the existing 1110001 clock. No new word or witness is selected."],
    ["guard_projections","The adjacent S8 guard supplies R8!=12; the S9 guard supplies R8=11 implies backR9=1. Exact conjunction projections and complete applications are checked."],
    ["upstream_common","Both F10 alternatives force A9=E9=8,D9=9,E10=15,D10=14. A10 is 7 in the zero arm and 16 in the eighteen arm; neither arm is deleted."],
    ["tenth_common","The common chain forces U8=15,U9=9,R8=11,R9=9,Q8=4,Q9=0,S8=11,S9=4; low10 bits D/U/R/Q/S are 0/1/1/0/0 and back10 D/U/R are 1/0/1."],
    ["ports","The symbolic branch proof retains the four correlated D/U/R back11 and U/R/Q/S10 tuples stated in the source. The remaining candidate S10=8 is excluded by residue three of the same S10 guard."],
    ["guard_correlations","At S10=7 the residue-two guard forces backS11=0 and next inlet sum<=1. At S10=9, lowS10=0 and binary backS11 force backS11=1 and positive next inlet sum."],
    ["nonzero_obstruction","For a nongrowing admissible source with coefficients 11,4,0 at8,9,10, the next source has coefficient8<=3 and coefficient10<=1. The guard at9 would require positive next inlet sum, but both next carries vanish."],
    ["nonzero_scope","Only the S10=0 port is removed. The successor retains the entire original frame and yields Dback11=0,U10=8,S10 in{6,7,9}."],
    ["widths","The actual wrappers exclude W=10 using folded coefficient0=18 versus coefficient9=7. The physical bounds exclude L=11 using coefficient1=16 versus coefficient9=7, before using column11."],
    ["eleventh_ED","The retained Dback11=0 gives D11<=9. Growing E-to-D balances give D11>=5 and, with the common frame, E11 in[9,12]. Integer interval proofs cover E11=9 and E11>=10 separately."],
    ["eleventh_A","F10=0 gives A11 in[2,5]; F10=18 gives A11 in[11,14]. The proof retains the exact low/reflected carry correlations in both branches."],
    ["eleventh_F","Each F10 branch yields F11 in[2,5] or[11,14]. The eighteen branch explicitly rejects F11=9; no extra tail or carry premise is used."],
    ["canonical_composition","All actual wrappers take admissibility from the same canonical F, recover the same all-column S guards from the retained parent, and apply physical endpoints to that same folded word. Parent conclusions remain literal first conjuncts."],
    ["normalization","All repeated low/back bounds and column equations use explicit integer successor types. Growth and nongrowth applications normalize indices before omega; the new private guard helper also normalizes L-1-9 to L-10."],
    ["independent_method","New arithmetic is checked with exact symbolic integer interval constraints and replayable traces generated independently from Foundation balances. There is no candidate, graph, finite-word or author-producer enumeration."],
    ["limits","These are necessary conditional source statements, not existence, actual196 reachability, unconditional branch elimination or completed native verification. Original author pending labels are preserved and this review is a separate binding."]
  ];
  findingsText.forEach(([id,text])=>findings.push({id,status:"PASS",text}));
  const systems={},proofs=symbolic.map(x=>{
    const raw=JSON.stringify(x.model.constraints),pin=U.pin(raw);if(!systems[pin.git_blob])systems[pin.git_blob]={pin,constraints:x.model.constraints};
    return{id:x.id,model:{id:x.model.id,bounds:x.model.bounds,constraint_system:pin.git_blob},result:x.result};
  });
  return{schema:"p196-independent-cut-eight-ninth-seven-frame-bounds-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"verification_route",scope:I.scope,check_count:checks.length,finding_count:findings.length,checks,findings,files:EXPECTED_FILES,complete_endpoints:endpoints,copied_helpers:copies,application_maps:applications,independent_symbolic_constraint_systems:systems,independent_symbolic_proofs:proofs,execution_limits:{native:0,host:0,provider_original:0,refs:0,author_builder_replay:0,prior_suite_replay:0,graph_or_census:0},reviewer_corrections:[]};
}

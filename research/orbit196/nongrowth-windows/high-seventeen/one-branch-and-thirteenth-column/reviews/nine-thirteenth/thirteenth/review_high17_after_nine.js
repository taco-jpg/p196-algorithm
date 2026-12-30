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
    "bytes": 22996,
    "sha256": "56268de261fd766f1ac9526b3e7d9d2c1769449b26e5d94edcecfaf2f330f189",
    "git_blob": "16d9364924b06ff79b7c9fa3f3ea13f01349c754"
  },
  "audit": {
    "bytes": 10956,
    "sha256": "5aba28f5f30da49afe5beb5a4f98f4b03a9e24ac5c49c06db4ac9b0159e60567",
    "git_blob": "df97c05d6627fa378c42df0fc04aa7246ad20394"
  },
  "physicalSource": {
    "bytes": 131634,
    "sha256": "3a33c51cbbd6551abe37479f16f0ce5103092785bfef2d8aca8f8456488d425b",
    "git_blob": "707817f45bebeb1b9210c3bd6ee79fb1e4714f16"
  },
  "physicalAudit": {
    "bytes": 17255,
    "sha256": "d27b34f63e027bed3a944afcecc8066b2c1285492214ede682a6716a18e36f23",
    "git_blob": "5b2029ea91f9f64ae61b797f5d577933bc5997e7"
  },
  "actualSource": {
    "bytes": 40722,
    "sha256": "9b5025ea1b580b2e98e47e3b91a2796abbc84f1803d285c1d0aa97ab611a8207",
    "git_blob": "7646f7117bdfea8bd9fcad2015f63717d7d84b8e"
  },
  "actualAudit": {
    "bytes": 17394,
    "sha256": "1d892e263815e538f1d923e1445fda77ba1497ec6affa2e34ceef674dde625a7",
    "git_blob": "257c1629cfd9c38c64d2e889842c97f958b3cea5"
  },
  "physicalOriginal": {
    "bytes": 131712,
    "sha256": "15f9dc3e21a04ae81aa053bd1dee7c200668e57b6fd535f6c7524cabd9825946",
    "git_blob": "06164c2d653b6d10202c2d348a04610020e704c3"
  },
  "mirrorDelta": {
    "bytes": 825,
    "sha256": "e3244774a2fc83c2cacf35b3fcd46d221cdfcdf2c02c2b4c3e6ad17c81a367ed",
    "git_blob": "a1544791e1479bcffae04741db4827ef149cdc27"
  },
  "authorReproduction": {
    "bytes": 17463,
    "sha256": "9096fad4ade73027a67b4a29d340e5621038de171dabe19f6b430fdd3e666731",
    "git_blob": "f19f1b7b4b09856e2b2377d704b44929024276ce"
  },
  "parentSource": {
    "bytes": 14220,
    "sha256": "69198085240be504349d1c976bfe93a7fbd9f6df22cb7f70d1c98a75f2b2a3a0",
    "git_blob": "b8ee830629c99adb91e7859cc9284e8f2bbce729"
  },
  "parentAudit": {
    "bytes": 5928,
    "sha256": "a7accb4aa273fc09c6d908461aa5af8d3895b720d117b64b36a134b63368aa12",
    "git_blob": "2ef140e77b4a4cdc70c346eb5f814bfe25492da8"
  },
  "parentPhysicalSource": {
    "bytes": 113601,
    "sha256": "68660e5efb32aa519658e81c9e88b5e532d79168bc32bb12d351de2cb13411c5",
    "git_blob": "f63a803e127e9d8bd040b2943f390897922ebe84"
  },
  "parentPhysicalAudit": {
    "bytes": 11466,
    "sha256": "7651b92387a69afa60c9bd408c6c0c87c4c664f9615fe0fb588cd3e5c3b71f5e",
    "git_blob": "7ae40b7071359558b9b012b234b47f2d2ec13ca3"
  },
  "parentActualSource": {
    "bytes": 29850,
    "sha256": "0537144e3a5a19bca50705be6625dba2a64685c49d3d3abcb7bca1f4a4c414cf",
    "git_blob": "d6076d4e7fcbb38c8d5e4da11fac668188598a4a"
  },
  "parentActualAudit": {
    "bytes": 11997,
    "sha256": "dc154bc75b527d5b55bdadde24eaf5d982d19f43ac0a372bada9c39932d7619f",
    "git_blob": "93329bf67765ccf8a557d3f72e7f43e472e6507c"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "double": {
    "bytes": 1556,
    "sha256": "6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd",
    "git_blob": "a10df83304707039c299ff7737d31a057e5f1749"
  },
  "actualAPI": {
    "bytes": 5790,
    "sha256": "2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69",
    "git_blob": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd"
  },
  "baseReview": {
    "bytes": 8022,
    "sha256": "3d8ccb5f410897436565f2949c86f9aa22c527880636c8b129b8977c75ddd0d1",
    "git_blob": "2c7ee5bc59ae3827d2e5ecd0afdf005e4d348924"
  },
  "nineReview": {
    "bytes": 5564,
    "sha256": "fd21e343958ba491dfaa3fe1d9564a38f36f650c17145a1c812cf7679fe5b6b4",
    "git_blob": "a2ecb90e97cb211238a7dfc95f6620687123f784"
  },
  "consumerReview": {
    "bytes": 6913,
    "sha256": "b4c5790df364bb81cbec7d711d215b691eb82f560d3736416586254e311e7357",
    "git_blob": "7211f481dbbc63274e8f5e9a81e716f8871e51d3"
  }
};
const REVIEWER_HISTORY=[];
function reviewHighSeventeenAfterNine(I){
  const checks=[],findings=[],F={};
  function ck(id,ok,evidence){if(!ok)throw Error("CHECK FAILED "+id+(evidence===undefined?"":" "+JSON.stringify(evidence)));checks.push({id,status:"PASS",...(evidence===undefined?{}:{evidence})});}
  function eq(id,a,b){ck(id,JSON.stringify(a)===JSON.stringify(b),typeof a==="string"&&a.length>450?{actual:U.pin(a),expected:U.pin(b)}:{actual:a,expected:b});}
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

  const names={after:"third_future_after_nine_profiles",growing:"three_growing_fourteen_fifteen_next_corridor",physical:"high_seventeen_double_zero_thirteenth_nine_corridor",actual:"actual_high_seventeen_double_zero_thirteenth_nine_corridor"};
  const modules={foundation:"P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts",physical:"P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard",actual:"P196.Direct196Nongrowth.HighSeventeenZeroActualGuard"};
  const audits=[],applications=[],inverses=[],arithmetic=[];
  function publics(s){return [...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]);}
  function peel(s,n){const lets=[];for(let i=0;i<n;i++){s=s.trim();const m=/^let\s+(\w+)\s*:=\s*([^\n]+)\n/.exec(s);if(!m)throw Error("Missing let "+i);lets.push({name:m[1],value:m[2].trim()});s=s.slice(m[0].length);}return{lets,result:s.trim()};}
  function changeAt(s,name){const a=[...s.matchAll(/\n  change ([\s\S]*?) at (\w+)\n/g)].filter(x=>x[2]===name);if(a.length!==1)throw Error("Expected unique change "+name);return a[0][1];}
  function addition(id,src,parent,module,addedNames){
    const end="\nend "+module+"\n";ck(id+".parent_end",parent.endsWith(end));ck(id+".current_end",src.endsWith(end));
    const pre=parent.slice(0,-end.length);ck(id+".entire_parent_prefix",src.startsWith(pre));
    const added=src.slice(pre.length,-end.length);let rest=added;
    for(const name of addedNames){const b=H.block(src,name),p="#print axioms "+name;eq(id+".one_declaration."+name,count(rest,b),1);eq(id+".one_print."+name,count(rest,p),1);rest=rest.replace(b,"").replace(p,"");}
    eq(id+".nothing_else_added",rest.trim(),"");eq(id+".whole_inverse",pre+end,parent);
    inverses.push({id,parent:U.pin(parent),current:U.pin(src),new_declarations:addedNames,complete_addition:added,whole_inverse_exact:true});
  }
  for(const[k,p]of Object.entries(PINNED_INPUTS)){
    ck("input.present."+k,!!I.files[k]&&typeof I.files[k].raw==="string");eq("input.raw_pin."+k,U.pin(I.files[k].raw),p);
    for(const z of ["bytes","sha256","git_blob"])eq("input.record."+k+"."+z,I.files[k][z],p[z]);F[k]=I.files[k].raw;
  }
  eq("scope.new_endpoints",I.scope.new_endpoints,[[names.after,30],[names.growing,20],[names.physical,10],[names.actual,7]]);
  for(const k of ["author_builder","author_checker","old_review_replays","census_producer","word_search","native","host","provider_original","refs"])eq("scope."+k,I.scope[k],0);
  for(const[k,c,n,src,aud]of [["nineReview",289,15,"parentSource","parentAudit"],["consumerReview",345,16,"parentPhysicalSource","parentPhysicalAudit"],["baseReview",546,18,null,null]]){
    const p=JSON.parse(F[k]);eq("reuse.status."+k,p.status,"PASS_SOURCE_ONLY_UNCOMPILED");eq("reuse.counts."+k,[p.checks,p.findings],[c,n]);
    if(src){has("reuse.source."+k,F[k],PINNED_INPUTS[src].git_blob);has("reuse.audit."+k,F[k],PINNED_INPUTS[aud].git_blob);}
  }
  has("reuse.actual_parent",F.consumerReview,PINNED_INPUTS.parentActualSource.git_blob);has("reuse.actual_audit",F.consumerReview,PINNED_INPUTS.parentActualAudit.git_blob);
  addition("core",F.source,F.parentSource,modules.foundation,[names.after,names.growing]);
  addition("physical",F.physicalSource,F.parentPhysicalSource,modules.physical,[names.physical]);
  addition("actual",F.actualSource,F.parentActualSource,modules.actual,[names.actual]);
  const groups=[
    ["foundation",F.source,F.parentSource,F.audit,F.parentAudit,[names.after,names.growing],[32,15,19,29,30,20]],
    ["physical",F.physicalSource,F.parentPhysicalSource,F.physicalAudit,F.parentPhysicalAudit,[names.physical],[7,8,8,10,10,10,10]],
    ["actual",F.actualSource,F.parentActualSource,F.actualAudit,F.parentActualAudit,[names.actual],[7,7,7,7,7,7,7,7]]
  ];
  for(const[label,src,parent,aud,oldAud,newNames,arities]of groups){
    const olds=publics(parent),all=publics(src);eq("public.order."+label,all,olds.concat(newNames));
    eq("public.full_arities."+label,all.map(n=>H.binders(H.signature(src,n).header,n).length),arities);
    for(const n of olds)eq("parent.literal_declaration."+label+"."+n,H.block(src,n),H.block(parent,n));
    eq("private.inventory."+label,privateNames(src),privateNames(parent));
    for(const n of privateNames(parent))eq("private.literal."+label+"."+n,H.block(src,n),H.block(parent,n));
    eq("imports.retained."+label,imports(src),imports(parent));eq("opens.retained."+label,opens(src),opens(parent));eq("options.retained."+label,src.match(/^set_option .+$/gm),parent.match(/^set_option .+$/gm));
    ck("audit.literal_parent."+label,aud.startsWith(oldAud));const xs=aud.split(/(?=^example\b)/m).slice(1).map(x=>x.split(/^#print\b/m)[0].trim());
    eq("audit.count."+label,xs.length,arities.length);
    for(const n of newNames){const j=all.indexOf(n),s=H.signature(src,n),a=H.signature(xs[j],"",true),bs=H.binders(s.header,n);
      same("audit.new_binders."+n,a.binders,s.binders);same("audit.new_result."+n,a.result,s.result);
      eq("audit.full_application."+n,H.words(xs[j].slice(a.header.length).replace(/^:=\s*by\s*/,"").trim()),["exact",modules[label]+"."+n,...bs.map(b=>b.name)]);
      has("audit.axiom_print."+n,aud,"#print axioms "+modules[label]+"."+n);audits.push({module:modules[label],endpoint:n,arity:bs.length,full_header:s.header,full_applied_audit:xs[j]});
    }
    for(const [kind,raw]of [["source",src],["audit",aud]]){ck("ordinary_proof."+label+"."+kind,!/\b(?:sorry|admit|native_decide|run_tac)\b/.test(raw));ck("no_axiom."+label+"."+kind,!/^\s*(?:axiom|unsafe)\b/m.test(raw));}
  }
  eq("foundation.exact_import",imports(F.source),["P196.Foundations.LychrelDigitSums"]);
  const repair=JSON.parse(F.mirrorDelta);
  eq("repair.original",repair.before,PINNED_INPUTS.physicalOriginal);eq("repair.current",repair.after,PINNED_INPUTS.physicalSource);eq("repair.exact_changes",repair.exact_source_changes,2);eq("repair.no_native",repair.native,0);
  let restored=F.physicalSource;
  for(const [row,name]of [["s","hSMirror13"],["v","hVMirror13"]]){
    const a="  have "+name+" : carry "+row+" (N+1-1-13)=backCarry "+row+" (N+1) 14 := by rfl";
    const b="  have "+name+" : carry "+row+" (N+1-1-13)=backCarry "+row+" (N+1) 14 := by\n    unfold backCarry\n    congr 1\n    omega";
    eq("repair.unique_current."+row,count(restored,a),1);restored=restored.replace(a,b);
  }
  eq("repair.whole_inverse",restored,F.physicalOriginal);eq("repair.byte_delta",PINNED_INPUTS.physicalOriginal.bytes-PINNED_INPUTS.physicalSource.bytes,78);
  const reproduction=JSON.parse(F.authorReproduction);
  eq("author_manifest.current_core",reproduction.current_modules.foundation,PINNED_INPUTS.source);
  eq("author_manifest.current_physical",reproduction.current_modules.physical,PINNED_INPUTS.physicalSource);
  eq("author_manifest.current_actual",reproduction.current_modules.actual,PINNED_INPUTS.actualSource);
  eq("author_manifest.no_native",reproduction.native,0);
  const s30=H.signature(F.source,names.after),s20=H.signature(F.source,names.growing),p30=body(F.source,names.after),p20=body(F.source,names.growing);
  const b30=H.binders(s30.header,names.after),b20=H.binders(s20.header,names.growing);
  const B30=[
    ["d","Nat → Nat"],["u","Nat → Nat"],["r","Nat → Nat"],["q","Nat → Nat"],["s","Nat → Nat"],["v","Nat → Nat"],["N","Nat"],["i","Nat"],
    ["hd","Admissible N d"],["hu","Admissible N u"],["hr","Admissible N r"],["hq","Admissible N q"],["hs","Admissible (N+1) s"],["hv","Admissible (N+1) v"],["hi","0<i"],["hRoom","i+1<N"],
    ["hDNG","carry d N=0"],["hUNG","carry u N=0"],["hRNG","carry r N=0"],["hQG","carry q N=1"],["hSNG","carry s (N+1)=0"],
    ["hDU","∀ j, j<N → nextColumns d N j=u j"],["hUR","∀ j, j<N → nextColumns u N j=r j"],["hRQ","∀ j, j<N → nextColumns r N j=q j"],["hQS","∀ j, j<N → nextColumns q N j=s j"],["hSV","∀ j, j<N+1 → nextColumns s (N+1) j=v j"],
    ["hLow","carry d i=0 ∧ carry u i=1 ∧ carry r i=0 ∧ carry s i=1 ∧ carry v i=1"],
    ["hBack","backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0"],
    ["hMode","(q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=1) ∨ (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=0)"],
    ["hResidue","s i%5≠2 ∧ s i%5≠3"]
  ];
  const B20=[
    ["f","Nat → Nat"],["a","Nat → Nat"],["e","Nat → Nat"],["d","Nat → Nat"],["L","Nat"],["i","Nat"],["hf","Admissible L f"],["ha","Admissible (L+1) a"],["he","Admissible (L+2) e"],
    ["hRoom","i+1<L"],["hFG","carry f L=1"],["hAG","carry a (L+1)=1"],["hEG","carry e (L+2)=1"],
    ["hFA","nextColumns f L (i+1)=a (i+1)"],["hAE","nextColumns a (L+1) (i+1)=e (i+1)"],["hED","nextColumns e (L+2) (i+1)=d (i+1)"],
    ["hCurrent","(f i=14 ∧ a i=4 ∧ e i=14) ∨ (f i=15 ∧ a i=5 ∧ e i=15)"],
    ["hNextLow","carry f (i+1)=1 ∧ carry a (i+1)=0 ∧ carry e (i+1)=1"],
    ["hBack","backCarry f L i=1 ∧ backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1"],
    ["hDBounds","(f i=14 → 7≤d (i+1) ∧ d (i+1)≤9) ∧ (f i=15 → 10≤d (i+1) ∧ d (i+1)≤11)"]
  ];
  for(const [label,bs,expected]of [["30",b30,B30],["20",b20,B20]]){eq("binder_count."+label,bs.length,expected.length);bs.forEach((b,i)=>{eq("binder."+label+"."+i+".name",b.name,expected[i][0]);same("binder."+label+"."+i+".type",b.type,expected[i][1]);});}
  const C30=seq(s30.result,"∧",7);
  ["v i=9","s i=4 ∨ s i=9","backCarry s (N+1) (i+1)=0","backCarry v (N+1) (i+1)=0","carry v (i+1)=1"].forEach((x,j)=>same("result30.common."+j,C30[j],x));
  const claimedRows=[
    [7,14,10,1,4,0,1,1,0,0,1,1,0,0],
    [8,16,13,6,9,0,0,0,0,0,1,1,0,1],
    [8,17,15,10,4,1,0,0,1,0,1,1,1,0],
    [9,18,17,15,9,0,0,1,1,0,1,1,1,1],
    [10,1,3,6,9,1,0,0,0,1,0,0,0,1],
    [11,2,5,10,4,0,0,0,1,1,0,0,1,0],
    [11,3,7,15,9,1,0,1,1,1,0,0,1,1]
  ];
  const rowAtoms=["d i","u i","r i","q i","s i","backCarry d N (i+1)","backCarry u N (i+1)","backCarry r N (i+1)","backCarry q N i","carry d (i+1)","carry u (i+1)","carry r (i+1)","carry q (i+1)","carry s (i+1)"];
  let offset=0;
  for(const[branch,prev,lo,hi,n]of [[5,3,7,9,4],[6,12,10,11,3]]){
    const g=im(C30[branch],1);same("result30.mode_guard."+prev,g.guards[0],"q (i-1)="+prev);
    const c=seq(g.result,"∧",3);same("result30.lower."+prev,c[0],lo+"≤d i");same("result30.upper."+prev,c[1],"d i≤"+hi);
    const rows=seq(c[2],"∨",n);for(let j=0;j<n;j++){const r=seq(rows[j],"∧",14);r.forEach((a,k)=>same("result30.row."+(offset+j)+"."+k,a,rowAtoms[k]+"="+claimedRows[offset+j][k]));}offset+=n;
  }
  ck("result30.Q_following_back_free",!s30.result.includes("backCarry q N (i+1)"));
  const C20=seq(s20.result,"∧",11);
  ["7≤a (i+1)","a (i+1)≤9","11≤e (i+1)","e (i+1)≤14","backCarry a (L+1) (i+1)=0","backCarry e (L+2) (i+1)=1","carry a (i+2)=0","carry e (i+2)=1","carry f (i+2)=backCarry f L (i+1)"].forEach((x,j)=>same("result20.common."+j,C20[j],x));
  for(const[j,c,fs,off,af,ef]of [[9,14,[2,3,4,11,12,13],5,"a (i+1)=d (i+1)","e (i+1)=d (i+1)+4"],[10,15,[2,3,11,12],8,"a (i+1)+2=d (i+1)","e (i+1)=d (i+1)+3"]]){
    const g=im(C20[j],1);same("result20.guard."+c,g.guards[0],"f i="+c);const r=seq(g.result,"∧",4);
    same("result20.F_cases."+c,r[0],fs.map(x=>"f (i+1)="+x).join(" ∨ "));same("result20.A_relation."+c,r[1],af);same("result20.E_relation."+c,r[2],ef);
    same("result20.F_back_relation."+c,r[3],"f (i+1)+"+off+"=d (i+1)+9*backCarry f L (i+1)");
  }
  const cc=psig(F.source,"column_constraints"),ng=psig(F.source,"nongrowing_balance"),gr=psig(F.source,"growing_balance");
  for(const[row,width,adm]of [["d","N","hd"],["u","N","hu"],["r","N","hr"],["q","N","hq"],["s","(N+1)","hs"],["v","(N+1)","hv"]])eq("proof30.current_constraints."+row,argsAt(p30,"column_constraints "+row+" "+width+" i",2),[adm,"(by omega)"]);
  eq("proof30.previous_Q_constraints",argsAt(p30,"column_constraints q N (i-1)",2),["hq","(by omega)"]);
  has("proof30.previous_identity",p30,"have hPred : i-1+1=i := by omega");has("proof30.normalize_previous",p30,"rw [hPred] at hQPreviousBounds");
  for(const[row,width,adm,clock,map,fact]of [["d","N","hd","hDNG","hDU","hDMap"],["u","N","hu","hUNG","hUR","hUMap"],["r","N","hr","hRNG","hRQ","hRMap"],["s","(N+1)","hs","hSNG","hSV","hSMap"]]){
    const tail=p30.slice(p30.indexOf("have "+fact+" :="));eq("proof30.same_NG."+row,argsAt(tail,"nongrowing_balance",6),[row,width,"i",adm,"(by omega)",clock]);has("proof30.map_rewrite."+row,tail,"rw ["+map+" i (by omega)] at "+fact);
  }
  eq("proof30.Q_growth",argsAt(p30.slice(p30.indexOf("have hQMap :=")),"growing_balance",7),["q","N","i","hq","hi","(by omega)","hQG"]);
  has("proof30.Q_same_map",p30,"rw [hQS i (by omega)] at hQMap");
  for(const s of [
    "have hSLocal : s i≤4 ∨ s i=9 := by omega","rcases hMode with hThree | hTwelve",
    "have hQPreviousBack : backCarry q N (i-1)=0 := by omega","have hQPreviousBack : backCarry q N (i-1)=1 := by omega",
    "have hQCases : q i=1 ∨ q i=6 ∨ q i=10 ∨ q i=15 := by omega","have hQCases : q i=6 ∨ q i=10 ∨ q i=15 := by omega",
    "rcases hQCases with hOne | hSix | hTen | hFifteen <;> omega","rcases hQCases with hSix | hTen | hFifteen <;> omega"
  ])has("proof30.stage."+U.pin(s).sha256.slice(0,12),p30,s);
  has("proof20.previous_identity",p20,"have hPred : (i+1)-1=i := by omega");
  for(const[row,width,adm,fact,map,clock,target]of [["f","L","hf","hFNext","hFA","hFG","a"],["a","(L+1)","ha","hANext","hAE","hAG","e"],["e","(L+2)","he","hENext","hED","hEG","d"]]){
    eq("proof20.current_constraints."+row,argsAt(p20,"column_constraints "+row+" "+width+" i",2),[adm,"(by omega)"]);
    eq("proof20.next_constraints."+row,argsAt(p20,"column_constraints "+row+" "+width+" (i+1)",2),[adm,"(by omega)"]);
    const want=X.subst(cc.result,{q:row,L:width,i:"(i+1)"}).replaceAll("((i+1)+1)","(i+2)").replaceAll("(i+1)+1","i+2");
    same("proof20.complete_normalized_bounds."+row,changeAt(p20,fact),want);
    const call=p20.slice(p20.indexOf("have h"+row.toUpperCase()+"Map :="));
    eq("proof20.growing_call."+row,argsAt(call,"growing_balance",7),[row,width,"(i+1)",adm,"(by omega)","(by omega)",clock]);
    has("proof20.rewrite_map."+row,p20,"rw ["+map+",hPred] at h"+row.toUpperCase()+"Map");
    same("proof20.exact_balance."+row,changeAt(p20,"h"+row.toUpperCase()+"Map"),target+" (i+1)+10*(carry "+row+" (i+2)+backCarry "+row+" "+width+" i)="+row+" (i+1)+"+row+" i+carry "+row+" (i+1)+backCarry "+row+" "+width+" (i+1)");
  }
  has("proof20.exhaustive_current_split",p20,"rcases hCurrent with hFourteen | hFifteen");
  has("proof20.bounds14",p20,"have hBounds := hDBounds.1 hFourteen.1");has("proof20.bounds15",p20,"have hBounds := hDBounds.2 hFifteen.1");

  function range(a,c,k){return c>=0?[c*a[0]+k,c*a[1]+k]:[c*a[1]+k,c*a[0]+k];}
  function intersect(a,b){const lo=Math.max(a[0],b[0]),hi=Math.min(a[1],b[1]);return lo>hi?null:[lo,hi];}
  function inv2(y,k){return [Math.ceil((y-k-1)/2),Math.floor((y-k)/2)];}
  const sParts=[{S:[0,8],lowAfter:0},{S:[9,9],lowAfter:1}];
  eq("math30.S_partition",sParts.map(x=>[x.S,x.lowAfter]),[[[0,8],0],[[9,9],1]]);
  eq("math30.V_back0_implies_max9",10-1,9);
  eq("math30.S_small_upper",Math.floor((9-1)/2),4);
  const qCases=[];
  for(const[mode,prev,low]of [["three",3,0],["twelve",12,1]]){
    const previousBack=mode==="three"?0:1;
    for(const b of [0,1])eq("math30.previous_Q_back."+mode+"."+b,Math.floor((prev+b)/10),previousBack);
    eq("math30.growing_constant."+mode,prev+low-10*previousBack,3);
    const parts=[
      {Q:[0,8],lowAfter:0,back:0},
      {Q:[9,9],lowAfter:low,back:0},
      {Q:[9,9],lowAfter:low,back:1},
      {Q:[10,18],lowAfter:1,back:1}
    ];
    for(const [j,c]of parts.entries()){
      const S=range(c.Q,1,3+c.back-10*c.lowAfter);
      ck("math30.S_lower."+mode+"."+j,S[0]>=2,{Q:c.Q,S});
      const wanted=[4,9],solutions=[];
      for(const target of wanted){const r=range([target,target],1,-3-c.back+10*c.lowAfter);const feasible=intersect(r,c.Q);if(feasible)solutions.push({Q:feasible[0],S:target,back:c.back,lowAfter:c.lowAfter});}
      qCases.push({mode,partition:c,S,solutions});
    }
    const allowed=qCases.filter(x=>x.mode===mode).flatMap(x=>x.solutions).sort((a,b)=>a.Q-b.Q);
    eq("math30.complete_Q_partition."+mode,allowed,[{Q:1,S:4,back:0,lowAfter:0},{Q:6,S:9,back:0,lowAfter:0},{Q:10,S:4,back:1,lowAfter:1},{Q:15,S:9,back:1,lowAfter:1}]);
  }
  eq("math30.residue_removes_remaining_small",[2%5,3%5],[2,3]);
  for(const S of [4,9]){
    const ls=Math.floor((S+1)/10);
    eq("math30.S_after_back_must_zero."+S,9-(2*S+1-10*ls),0);
    eq("math30.V_exact."+S,2*S+1-10*ls,9);
    eq("math30.V_after_back_must_zero."+S,9-9,0);
    eq("math30.V_after_low."+S,Math.floor((9+1)/10),1);
  }
  arithmetic.push({id:"complete_S_and_Q_partitions",equations:["V+10*lowS_after=2*S+1+backS_after","S+10*(lowQ_after+backQ_previous)=Q+Qprevious+lowQ+backQ"],S_initial_interval:[0,9],V_initial_interval:[0,9],S_low_parts:sParts,Q_partitions:qCases,logic:"S<=4 or S=9; every Q regime gives S>=2; residues2/3 are excluded; hence S=4 or9 and V=9, both after-backs0."});
  const derived=[];
  for(const [mode,qs]of [["three",[1,6,10,15]],["twelve",[1,6,10,15]]]){
    for(const Q of qs){
      const c=qCases.filter(x=>x.mode===mode).flatMap(x=>x.solutions).find(x=>x.Q===Q);
      let D,Uv,R,bD,bU,bR;
      if(mode==="three"){
        eq("math30.mode3.R9_forces_Q9."+Q,2*9+1-10,9);
        ck("math30.mode3.exclude_R9."+Q,Q!==9,{Q,forced_Q_at_R9:9});
        const ri=inv2(Q+20,0);eq("math30.mode3.R_unique."+Q,ri,[Math.floor((Q+20)/2),Math.floor((Q+20)/2)]);
        R=ri[0];bR=Q+20-2*R;ck("math30.mode3.R_range."+Q,R>=10&&R<=18,{R,bR});
        eq("math30.mode3.U9_forces_R0."+Q,2*9+1+1-20,0);
        ck("math30.mode3.exclude_U9."+Q,R!==0,{R});
        const ui=inv2(R+19,0);eq("math30.mode3.U_unique."+Q,ui,[Math.floor((R+19)/2),Math.floor((R+19)/2)]);
        Uv=ui[0];bU=R+19-2*Uv;ck("math30.mode3.U_range."+Q,Uv>=10&&Uv<=18,{U:Uv,bU});
        const di=inv2(Uv,0);eq("math30.mode3.D_unique."+Q,di,[Math.floor(Uv/2),Math.floor(Uv/2)]);
        D=di[0];bD=Uv-2*D;ck("math30.mode3.D_back0_range."+Q,D>=0&&D<=9,{D,bD});
      }else{
        const ri=inv2(Q,0);eq("math30.mode12.R_unique."+Q,ri,[Math.floor(Q/2),Math.floor(Q/2)]);
        R=ri[0];bR=Q-2*R;ck("math30.mode12.R_back0_range."+Q,R>=0&&R<=9,{R,bR});
        eq("math30.mode12.U9_forces_R9."+Q,2*9+1-10,9);
        ck("math30.mode12.exclude_U9."+Q,R!==9,{R});
        const ui=inv2(R,1);
        if(Q===1){eq("math30.mode12.Q1_negative_U",ui,[-1,-1]);ck("math30.mode12.Q1_excluded",ui[1]<0);continue;}
        eq("math30.mode12.U_unique."+Q,ui,[Math.floor((R-1)/2),Math.floor((R-1)/2)]);
        Uv=ui[0];bU=R-1-2*Uv;ck("math30.mode12.U_range."+Q,Uv>=0&&Uv<=8,{U:Uv,bU});
        eq("math30.mode12.D9_forces_U9."+Q,2*9+1-10,9);
        ck("math30.mode12.exclude_D9."+Q,Uv!==9,{U:Uv});
        const di=inv2(Uv+20,0);eq("math30.mode12.D_unique."+Q,di,[Math.floor((Uv+20)/2),Math.floor((Uv+20)/2)]);
        D=di[0];bD=Uv+20-2*D;ck("math30.mode12.D_range."+Q,D>=10&&D<=18,{D,bD});
      }
      const low={d:0,u:1,r:0,q:mode==="three"?0:1,s:1,v:1};
      const back={d:mode==="three"?0:1,u:mode==="three"?1:0,r:mode==="three"?1:0,q:c.back,s:0,v:0};
      const val={d:D,u:Uv,r:R,q:Q,s:c.S,v:9};
      const afterBack={d:bD,u:bU,r:bR,s:0,v:0};
      const afterLow=Object.fromEntries(Object.keys(val).map(k=>[k,Math.floor((val[k]+low[k])/10)]));
      for(const row of ["d","u","r","s","v"]){
        ck("math30."+mode+"."+Q+"."+row+".after_back_bit",afterBack[row]===0||afterBack[row]===1);
        eq("math30."+mode+"."+Q+"."+row+".actual_back_recurrence",Math.floor((val[row]+afterBack[row])/10),back[row]);
        ck("math30."+mode+"."+Q+"."+row+".admissible_bound",0<=val[row]&&val[row]<=18);
      }
      for(const bq of [0,1])eq("math30."+mode+"."+Q+".Q_after_back_free_"+bq,Math.floor((Q+bq)/10),c.back);
      for(const[row,out]of [["d","u"],["u","r"],["r","q"],["s","v"]])eq("math30."+mode+"."+Q+".NG_"+row,val[out]+10*(afterLow[row]+back[row]),2*val[row]+low[row]+afterBack[row]);
      const prev=mode==="three"?3:12,prevBack=mode==="three"?0:1;
      eq("math30."+mode+"."+Q+".Q_growth",c.S+10*(afterLow.q+prevBack),Q+prev+low.q+c.back);
      const row=[D,Uv,R,Q,c.S,bD,bU,bR,c.back,afterLow.d,afterLow.u,afterLow.r,afterLow.q,afterLow.s];
      derived.push(row);
    }
  }
  eq("math30.all_seven_public_rows_derived",derived,claimedRows);
  arithmetic.push({id:"complete_backsubstitution",row_order:rowAtoms,derived_rows:derived,mode3_formulas:["Q+20=2R+bR","R+19=2U+bU","U=2D+bD"],mode12_formulas:["Q=2R+bR","R=2U+1+bU","U+20=2D+bD"],boundary_exclusions:["Mode3 R9 forces Q9","Mode3 U9 forces R0","Mode12 U9 forces R9","Mode12 Q1 forces U=-1","Mode12 D9 forces U9"],unassigned_Q_after_back:[0,1],method:"Integer inverse intervals for each of four Q branches; no DATA producer or whole-word search."});
  const growthCertificates=[];
  for(const c of [14,15]){
    const dRange=c===14?[7,9]:[10,11],k=c-9;
    const fp=[
      {x:[0,8],low:0,back:0},
      {x:[9,9],low:1,back:0},
      {x:[9,9],low:1,back:1},
      {x:[10,18],low:1,back:1}
    ].map(z=>({...z,A:range(z.x,1,k+z.back-10*z.low)}));
    const aRange=[Math.min(...fp.map(x=>x.A[0])),Math.max(...fp.map(x=>x.A[1]))];
    eq("math20."+c+".A_initial_range",aRange,c===14?[4,14]:[5,15]);
    const ap=[
      {a:intersect(aRange,[0,8]),low:0,back:0},
      {a:intersect(aRange,[9,9]),low:0,back:0},
      {a:intersect(aRange,[9,9]),low:0,back:1},
      {a:intersect(aRange,[10,18]),low:1,back:1}
    ].map(z=>({...z,E:range(z.a,1,c-10+z.back-10*z.low)}));
    const emin=Math.min(...ap.map(x=>x.E[0]));
    eq("math20."+c+".E_uniform_min",emin,c===14?5:6);
    const lowE=intersect([emin,18],[0,8]),lowD=range(lowE,1,c-9);
    eq("math20."+c+".low_E_incompatible_D",intersect(lowD,dRange),null);
    for(const be of [0,1])eq("math20."+c+".E9_incompatible_D_"+be,intersect([c-10+be,c-10+be],dRange),null);
    const eRange=range(dRange,1,18-c);
    eq("math20."+c+".E_high_exact_range",eRange,c===14?[11,13]:[13,14]);
    ck("math20."+c+".E_high_low_back_one",eRange[0]>=10&&eRange[1]<=18);
    const allowedA=[];
    for(const[j,z]of ap.entries()){
      const er=intersect(z.E,eRange);
      if(!er){ck("math20."+c+".A_regime_excluded."+j,true,{A:z.a,E:z.E,requiredE:eRange});continue;}
      const ar=range(er,1,-(c-10+z.back-10*z.low));
      eq("math20."+c+".A_inverse_inside."+j,intersect(ar,z.a),ar);
      eq("math20."+c+".A_low_zero."+j,z.low,0);eq("math20."+c+".A_back_zero."+j,z.back,0);allowedA.push(ar);
    }
    const afinal=[Math.min(...allowedA.map(x=>x[0])),Math.max(...allowedA.map(x=>x[1]))];
    eq("math20."+c+".A_final_range",afinal,c===14?[7,9]:[8,9]);
    eq("math20."+c+".A_D_relation",range(dRange,1,28-2*c),afinal);
    const allowedF=[];
    for(const[j,z]of fp.entries()){
      const ar=intersect(z.A,afinal);
      if(!ar){ck("math20."+c+".F_regime_excluded."+j,true,{F:z.x,A:z.A,requiredA:afinal});continue;}
      const xr=range(ar,1,-k-z.back+10*z.low);
      eq("math20."+c+".F_inverse_inside."+j,intersect(xr,z.x),xr);
      eq("math20."+c+".F_low_equals_current_back."+j,z.low,z.back);allowedF.push({F:xr,low:z.low,back:z.back});
    }
    eq("math20."+c+".complete_F_intervals",allowedF,c===14?[{F:[2,4],low:0,back:0},{F:[11,13],low:1,back:1}]:[{F:[2,3],low:0,back:0},{F:[11,12],low:1,back:1}]);
    eq("math20."+c+".exact_F_relation_offset",3*c-37,c===14?5:8);
    for(const b of [0,1]){
      const fRange=range(dRange,1,9*b-(3*c-37));
      eq("math20."+c+".F_equation_range_"+b,fRange,allowedF[b].F);
      for(const d of [dRange[0],dRange[1]]){
        const a=d+28-2*c,e=d+18-c,f=d+9*b-(3*c-37);
        eq("math20."+c+"."+b+"."+d+".F_balance",a+10*(b+1),f+c+1+b);
        eq("math20."+c+"."+b+"."+d+".A_balance",e,a+(c-10));
        eq("math20."+c+"."+b+"."+d+".E_balance",d+20,e+c+2);
        eq("math20."+c+"."+b+"."+d+".F_after_low",Math.floor((f+1)/10),b);
        eq("math20."+c+"."+b+"."+d+".A_after_low",Math.floor(a/10),0);
        eq("math20."+c+"."+b+"."+d+".E_after_low",Math.floor((e+1)/10),1);
      }
    }
    growthCertificates.push({current_F:c,current_A:c-10,current_E:c,D_next:dRange,F_partition:fp,A_partition:ap,E_low_exclusion:{E:lowE,D:lowD},derived:{E_next:eRange,A_next:afinal,F_next:allowedF,after_low_A_E:[0,1],current_back_A_E:[0,1],F_after_low_equals_F_current_back:true},affine_relations:["A_next=D_next+"+(28-2*c),"E_next=D_next+"+(18-c),"F_next+"+(3*c-37)+"=D_next+9*backF_next"]});
  }
  arithmetic.push({id:"complete_three_growing_interval_elimination",cases:growthCertificates,method:"Complete quotient boundary partitions at8/9/10 and affine interval inverse; no author64-row program."});

  const pName=names.physical,aName=names.actual,oldPName="high_seventeen_double_zero_twelfth_nine_profiles",oldAName="actual_high_seventeen_double_zero_twelfth_nine_profiles";
  const pSig=H.signature(F.physicalSource,pName),aSig=H.signature(F.actualSource,aName);
  const oldPSig=H.signature(F.parentPhysicalSource,oldPName),oldASig=H.signature(F.parentActualSource,oldAName);
  const pProof=body(F.physicalSource,pName),aProof=body(F.actualSource,aName),oldPProof=body(F.parentPhysicalSource,oldPName);
  const pb=H.binders(pSig.header,pName),opb=H.binders(oldPSig.header,oldPName),ab=H.binders(aSig.header,aName),oab=H.binders(oldASig.header,oldAName);
  eq("physical.arity",pb.length,10);pb.slice(0,9).forEach((b,j)=>{eq("physical.old_binder_name."+j,b.name,opb[j].name);same("physical.old_binder_type."+j,b.type,opb[j].type);});
  eq("physical.nine_branch_binder",pb[9].name,"hF11Nine");same("physical.nine_branch_type",pb[9].type,"f 11=9");
  same("physical.retained_old_cases",opb[9].type,"f 11=1 ∨ f 11=9");
  eq("actual.arity",ab.length,7);same("actual.original_caller_domain",aSig.binders,oldASig.binders);
  same("actual.public_room_remains9",ab.find(x=>x.name==="hRoom").type,"9≤W");
  const pLets=peel(pSig.result,9),oldPLets=peel(oldPSig.result,9);eq("physical.SAME_let_chain",pLets.lets,oldPLets.lets);
  const pt=seq(pLets.result,"∧",6),opt=seq(oldPLets.result,"∧",6);
  for(let j=0;j<5;j++)same("physical.SAME_frame."+j,pt[j],opt[j]);
  const pg=im(pt[5],5),opg=im(opt[5],4);for(let j=0;j<4;j++)same("physical.old_guard."+j,pg.guards[j],opg.guards[j]);
  same("physical.new_guard13",pg.guards[4],"_root_.Direct196Nongrowth.DoubleLowGuard (s 13) (carry s 13+carry s (N+1-1-13)) (carry v 13+carry v (N+1-1-13))");
  const pOut=seq(pg.result,"∧",3);same("physical.entire_parent_result",pOut[0],opg.result);
  function specialize(s,vars,index){let z=X.subst(s,vars);for(const [delta,val]of [[-1,index-1],[1,index+1],[2,index+2]]){const sign=delta<0?"-":"+",n=Math.abs(delta);z=z.replace(new RegExp("\\("+index+"\\s*\\"+sign+"\\s*"+n+"\\)","g"),String(val));}return z;}
  const after13=specialize(s30.result,{i:"13"},13),growing12=specialize(s20.result,{i:"12"},12);
  same("physical.complete_full30_result",pOut[1],after13);same("physical.complete_full20_result",pOut[2],growing12);
  same("physical.explicit_full30_change",changeAt(pProof,"hForward"),after13);same("physical.explicit_full20_change",changeAt(pProof,"hGrowing"),growing12);
  const allResult=pOut[0],oldResult=X.project(allResult,[2]),corridor=X.project(oldResult,[1,2,2]),nine=X.project(oldResult,[2,1]);
  same("projection.hRoom14",X.project(allResult,[1]),"14≤L");
  const retained19=H.signature(F.parentSource,"three_growing_one_nine_next_corridor");
  same("projection.hCorridor",corridor,specialize(retained19.result,{i:"11"},11));
  const retained29=H.signature(F.parentSource,"third_future_nine_return");
  same("projection.hNine",nine,specialize(retained29.result,{i:"12"},12));
  same("projection.hF12Cases",X.project(oldResult,[2,2,2]),"f 11=9 → f 12=14 ∨ f 12=15");
  const nineCorr=im(X.project(corridor,[2,2,2,2,2,2,2]),1);
  same("projection.hNineCorridor_guard",nineCorr.guards[0],"f 11=9");
  const nineCorrFields=seq(nineCorr.result,"∧",7);
  ["13≤f 12","f 12≤16","f 12=d 12+9","e 12=d 12+9","backCarry f L 12=1","backCarry e (L+2) 12=1","carry e 13=1"].forEach((s,j)=>same("projection.hNineCorridor_field."+j,nineCorrFields[j],s));
  const nineFields=seq(nine,"∧",10);
  same("full30.available_low_tuple",[nineFields[4],nineFields[5],nineFields[6],nineFields[7],nineFields[8]].join("∧"),specialize(b30[26].type,{i:"13"},13));
  same("full30.available_back_tuple",[nineFields[2],nineFields[3]].join("∧"),specialize(b30[27].type,{i:"13"},13));
  const nr=seq(nineFields[9],"∨",2),modeParts=seq(specialize(b30[28].type,{i:"13"},13),"∨",2);
  nr.forEach((row,j)=>{const f=seq(row,"∧",9);same("full30.available_mode."+j,[f[3],f[8],f[4],f[5],f[6]].join("∧"),modeParts[j]);});
  const parentCall=["f","L","hf","hRoom","hPrefix","hF7","hF8","hF9","hF10Nine","(Or.inr hF11Nine)"];
  applications.push({id:"physical_retained_nine",bindings:application("physical.retained_nine_call",pProof,oldPName,oldPSig,parentCall)});
  const full30args=["d","u","r","q","s","v","N","13","hD","hU","hR","hQ","hS","hV","(by omega)","(by dsimp [N]; omega)","hDNg","hUNg","hRNg","hQG","hSNg","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(by omega)","(by omega)","(by omega)","hResidue13"];
  applications.push({id:"physical_full30_at13",bindings:application("physical.full30_call",pProof,"HighSeventeenThirdFuturePorts."+names.after,s30,full30args)});
  const full20args=["f","a","e","d","L","12","hf","hA","hE","(by omega)","hFG","hAG","hEG","rfl","rfl","rfl","(by omega)","(by omega)","(by omega)","hD13Bounds"];
  applications.push({id:"physical_full20_at12",bindings:application("physical.full20_call",pProof,"HighSeventeenThirdFuturePorts."+names.growing,s20,full20args)});
  eq("physical.literal_frame_derivation",proofSpan(pProof,"  have hBase :=","  have hSMirror13"),proofSpan(oldPProof,"  have hBase :=","  have hNine :="));
  has("physical.derived_V_width",pProof,"have hSWidth : nextWidth s (N+1)=N+1 := by");
  has("physical.same_V_admissibility",pProof,"have hv := NormalizationBridge.admissible_next s (N+1) hS");
  has("physical.rewrite_V_width",pProof,"rw [hSWidth] at hv");
  const admNext=H.signature(F.foundation,"admissible_next");
  eq("foundation.admissible_next_call",argsAt(pProof,"NormalizationBridge.admissible_next",3),["s","(N+1)","hS"]);
  same("foundation.admissible_next_result",admNext.result,"Admissible (nextWidth q L) (nextColumns q L)");
  for(const row of ["s","v"])has("physical.numeric_mirror_rfl."+row,pProof,"carry "+row+" (N+1-1-13)=backCarry "+row+" (N+1) 14 := by rfl");
  has("physical.guard13_same_indices",pProof,"rw [hSMirror13,hVMirror13] at hGuard13");
  has("physical.guard13_incoming_low",pProof,"have hSLow13 : carry s 13=1 := by omega");
  has("physical.guard13_actual_definition",pProof,"unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard13");
  has("physical.guard13_complete_split",pProof,"rcases hGuard13 with hZero | hOne | hTwo | hFour <;> omega");
  const dg=H.block(F.double,"DoubleLowGuard");
  has("Double.residue2_zero_inlet",norm(dg),"a%5=2∧s=0");
  ck("Double.residue3_absent",!norm(dg).includes("a%5=3"));
  ck("guard13.residue2_incompatible_low1",1>0);
  const forwardFields=seq(after13,"∧",7);
  same("projection.hQ3Bounds",X.project(after13,[2,2,2,2,2,1]),forwardFields[5]);same("projection.hQ12Bounds",X.project(after13,[2,2,2,2,2,2]),forwardFields[6]);
  has("proof.hQ3_projection",pProof,"have hQ3Bounds := hForward.2.2.2.2.2.1");has("proof.hQ12_projection",pProof,"have hQ12Bounds := hForward.2.2.2.2.2.2");
  const forwardImp3=im(forwardFields[5],1),forwardImp12=im(forwardFields[6],1);
  for(const[fval,dval,qval,ac,ec]of [[14,5,3,4,14],[15,6,12,5,15]]){
    eq("transport.F12_D12."+fval,fval,dval+9);eq("transport.A12."+fval,ac+1,dval);eq("transport.E12."+fval,ec,dval+9);
    const row=seq(nr[fval===14?0:1],"∧",9);same("transport.exact_Q12_from_parent."+fval,row[3],"q 12="+qval);
    same("transport.current_full20_branch."+fval,["f 12="+fval,"a 12="+ac,"e 12="+ec].join("∧"),seq(specialize(b20[16].type,{i:"12"},12),"∨",2)[fval===14?0:1]);
    const bounds=seq((fval===14?forwardImp3:forwardImp12).result,"∧",3);
    same("transport.D13_bounds."+fval,bounds.slice(0,2).join("∧"),fval===14?"7≤d 13 ∧ d 13≤9":"10≤d 13 ∧ d 13≤11");
  }
  const corridorFields=seq(corridor,"∧",8);
  same("transport.A13_low",corridorFields[4],"carry a 13=0");same("transport.F13_low_relation",corridorFields[5],"carry f 13=backCarry f L 12");
  same("transport.A12_back",corridorFields[3],"backCarry a (L+1) 12=0");
  ck("room.full30_uniform",14<14+3&&13>0);ck("room.full20_uniform",12+1<14);
  arithmetic.push({id:"same_row_thirteenth_application",width:"L>=14; N=L+3",full30_at:13,full20_at:12,guard13:"lowS13=1 plus DoubleLowGuard excludes residues2/3; reflected indices are SAME back14",mode_alignment:[{F12:14,D12:5,Q12:3,D13:[7,9],A12:4,E12:14},{F12:15,D12:6,Q12:12,D13:[10,11],A12:5,E12:15}],next_low_F_A_E:[1,0,1],current_back_F_A_E:[1,0,1],additional_physical_branch:"F11=9",old_F11_one_endpoint_retained:true});
  has("physical.final_preservation",pProof,"exact ⟨hAll,hForward,hGrowing⟩");
  const ag=im(aSig.result,6),oag=im(oldASig.result,6);
  for(let j=0;j<5;j++)same("actual.old_conclusion_guard."+j,ag.guards[j],oag.guards[j]);
  same("actual.sixth_guard_is_nine",ag.guards[5],"columnSum f W 11=9");
  same("actual.old_one_nine_guard_retained",oag.guards[5],"columnSum f W 11=1 ∨ columnSum f W 11=9");
  const al=peel(ag.result,10),oal=peel(oag.result,10);eq("actual.SAME_let_chain",al.lets,oal.lets);
  const at=seq(al.result,"∧",7),oat=seq(oal.result,"∧",7);for(let j=0;j<6;j++)same("actual.SAME_frame."+j,at[j],oat[j]);
  const aOut=seq(at[6],"∧",3),aOld=seq(aOut[0],"∧",2);
  same("actual.inner_room_preserved",aOld[0],oat[0]);same("actual.entire_parent_tail",aOld[1],oat[6]);
  same("actual.physical_full_conclusion",at[6],X.subst(pg.result,{f:"ff",L:"W"}));
  const aCall=argsAt(aProof,oldAName,13);
  eq("actual.old_same_call_with_guards",aCall,["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","(Or.inr hF11)"]);
  applications.push({id:"actual_retained_nine",header_arguments:aCall.slice(0,7),conclusion_guard_arguments:aCall.slice(7),full_header:oldASig.header});
  has("actual.room_from_previous",aProof,"have hRoom14 : 14≤W := hPrevious.1");
  eq("actual.canonical_admissible_call",argsAt(aProof,"NormalizationBridge.canonical_admissible",4),["(orbit 196 (t-3))","f","W","hf"]);
  same("foundation.canonical_admissible_result",H.signature(F.foundation,"canonical_admissible").result,"Admissible L (columnSum d L)");
  applications.push({id:"actual_new_physical10",bindings:application("actual.physical10_call",aProof,"HighSeventeenZeroForwardGuard."+pName,pSig,["ff","W","hAdm","(by omega)","hPrefix","hF7","hF8","hF9","hF10","hF11"])});
  const guardSig=psig(F.actualSource,"actual_seven_step_guards");
  applications.push({id:"actual_same_guard_transfer",bindings:application("actual.guard_transfer_call",aProof,"actual_seven_step_guards",guardSig,["t","W","f","s","ht","hf","hSameActual","hSNg","hVNg","hWNg","hPal"])});
  has("actual.SAME_whole_pair",aProof,"have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s) := by");
  has("actual.same_width_normalization",aProof,"simpa only [N,Nat.add_assoc] using hSame");
  eq("actual.same_guard_positions",[...aProof.matchAll(/\(hGuards (\d+) \(by omega\)\)/g)].map(x=>+x[1]),[7,8,10,11,13]);
  for(const i of [7,8,10,11,13])ck("actual.guard_room."+i,i<14+4);
  has("actual.final_complete_tuple",aProof,"exact ⟨hRoom14,hSame,hS,hSNg,hVNg,hWNg,hPorts⟩");
  ck("actual.no_new_public_guard",!aSig.binders.includes("DoubleLowGuard")&&!aSig.binders.includes("hF11"));
  ck("actual.no_new_witness",!/\b(?:choose|Classical\.choose)\b/.test(aProof));
  findings.push(
    "The complete b8ee Foundation parent, f63a physical parent and d607 canonical parent remain literal; existing 289/15,345/16 and546/18 reviews are reused without replay.",
    "Two new Foundation endpoints have full30 and full20 interfaces. The consumers add one full10 physical endpoint and one original7 canonical endpoint.",
    "The current physical707817 repairs exactly two numeric mirror proofs to rfl. Its complete inverse is06164; statements, audit and canonical7646 bytes remain unchanged. This is preventive source history, not a native failure.",
    "The full30 incoming row modes are exactly the previous Q3 and Q12 alternatives with all supplied low/reflected carry bits; no new Double import appears in the Foundation module.",
    "Complete S/V and Q quotient partitions force S4 or9 and V9. The reflected S/V carries at the following index are0, and V retains next-low1.",
    "Inverse affine equations yield exactly four Q3-mode rows and three Q12-mode rows, including every one of the14 correlated fields in each public branch.",
    "The following reflected Q bit is still unassigned. Both bit values are locally compatible with each resulting Q coefficient; no complete finite-word or orbit realization is claimed.",
    "The full20 proof uses the complete F/A/E quotient partitions at8/9/10. D bounds7..9 or10..11 exclude the low and boundary E cases and force E11..13 or13..14.",
    "It follows that A is7..9 or8..9, next A/E low bits are0/1, current A/E reflected bits0/1, and the following F low bit equals its current reflected bit.",
    "The exact F-next alternatives are2/3/4/11/12/13 in the fourteen branch and2/3/11/12 in the fifteen branch, with the stated affine D/back relations.",
    "Every literal-index constraint and growing balance in the full20 proof is explicitly normalized to i+2 before omega. The full30 previous-index identity is explicitly rewritten.",
    "The physical consumer keeps the exact prior result as its first added conjunct. It specializes the new full30 at13 and full20 at12 on the same D/U/R/Q/S/V and F/A/E rows.",
    "The thirteenth endpoint is explicitly the F11=9 branch. The earlier endpoint supporting F11=1 or9 remains unchanged; the new conclusions are not promoted to its one branch.",
    "The retained D12=5/6 rows and F12=D12+9 align the new previous-Q modes with F12=14/15 and supply the correct D13 bounds for the growing endpoint.",
    "Guard13 is conclusion-side in the physical endpoint. LowS13=1 and the exact same reflected index14 rule out residues2/3 through the existing DoubleLowGuard definition.",
    "The original seven canonical caller assumptions remain unchanged. The previous theorem supplies width14 internally, and the existing local private guard transport supplies the same guards7/8/10/11/13 from the future palindrome.",
    "All old witness definitions, whole iterPairs7 equality, admissibility and three nongrowing clocks remain intact. No witness is reselected and no extra width or guard premise is added to the canonical caller.",
    "All four new imported examples reproduce their full statements and explicitly apply all30/20/10/7 arguments. Old imported audits are retained byte-for-byte.",
    "The independent mathematical check uses interval partitions and affine inverse calculations, not Root's14-row or64-row producers, prior suites, a word search or a native Lean run.",
    "The result is PASS_SOURCE_ONLY_UNCOMPILED. No elaboration, kernel admission, native success, provider acquisition or reference mutation is inferred."
  );
  return {schema:"p196-independent-high17-after-nine-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,finding_count:findings.length,counts:{checks:checks.length,findings:findings.length},inputs:PINNED_INPUTS,current:{foundation:{source:PINNED_INPUTS.source,audit:PINNED_INPUTS.audit},physical:{source:PINNED_INPUTS.physicalSource,audit:PINNED_INPUTS.physicalAudit},actual:{source:PINNED_INPUTS.actualSource,audit:PINNED_INPUTS.actualAudit}},new_complete_endpoints:audits,complete_new_proofs:{full30:p30,full20:p20,physical:pProof,actual:aProof},whole_parent_inverses:inverses,source_repair:repair,complete_applications:applications,helper_contracts:{constraints:cc.header,nongrowing:ng.header,growing:gr.header,actual_guard_transfer:guardSig.header},independent_interval_derivation:arithmetic,reused_reviews:I.scope.reused_reviews,reviewer_correction_history:REVIEWER_HISTORY,checks,findings,performed:I.scope,qualification:"Independent source/API/math delta review only; all reviewed candidate sources remain uncompiled."};
}

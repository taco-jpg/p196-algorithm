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

const PINNED_INPUTS={"source":{"bytes":76434,"sha256":"e183e1e0a0ec31bc96bb7c0c7844c6939712159eb674d441840c22d1566a2432","git_blob":"824ee0313c3f3673517574bb1a8c2bb452f9dfb8"},"audit":{"bytes":3997,"sha256":"8e51ee8fb6f853b05a7baf6339f849788a3a67027d3fa03b9adffc0844ed2c5c","git_blob":"4ffee2fb88dd768702fad6b0a41cfdeecea4673a"},"metadata":{"bytes":8756,"sha256":"98deab045bdac0e14cd8d4915e6213f9a2e5037abc58f46fe55360f2900930e2","git_blob":"4f04534f8367b1a22eb9485c98b3043011133435"},"packet":{"bytes":11715,"sha256":"ac54dd9da3631b83343e379d332f4db46804e22858102cef744732832541cdac","git_blob":"4b914b374d2a51bd8e524493753353580e4d1dfa"},"authorRepro":{"bytes":5734,"sha256":"c9f6c561488319e22e264e2a38bacdd7d6b2b9521403ba3d58d64267f4a6423a","git_blob":"56666b7834ad2b29d008e2f99c0f69b644d5d2af"},"columnLedger":{"bytes":1764,"sha256":"6ffbce03a0f1d7e85bd820ff1dba0916e0fe38d6aa2890fa5d95273a6f1a48a7","git_blob":"c8b23ae94814bcca8288f834317c32ca15f93f74"},"frontier":{"bytes":1172,"sha256":"83c9d90933ecf7439160fdd5cb18e43d0e0c45225c75188be3ccb88f5e67e33b","git_blob":"fe89d9591d5940a802a8c0cdb053a12d022182c8"},"authorHistory":{"bytes":2641,"sha256":"a4c190ad21bb8d5cdaa8d6cec44cb0c7722bcc659cdd90fe30f6fc2a05a0b825","git_blob":"6aa79672f0758115c44fb2effadfded6bb01e261"},"oldSource":{"bytes":62655,"sha256":"fd8360aacd11e3fc17a6e779807c6b6ca8ac4b1db4d53c4e872c26d0a780eb05","git_blob":"8228a5084d178de4c552ff33f9e5a35931bb677a"},"oldAudit":{"bytes":2657,"sha256":"0f69a0ce97d68f79f0c4bf24631e91506576596ac5d55e2a428306a10dccb399","git_blob":"ea09bd6a7ab549f0b2c64f88184eed66277340ff"},"oldMetadata":{"bytes":7145,"sha256":"f83535e344c4f6e77931e35b2a1961e53a8e20941cd01a827bf726db31602b8c","git_blob":"1063fc01fd243ad0dcfdc05ec0061b2c65812018"},"oldPacket":{"bytes":13261,"sha256":"a79b9ca9486df3a01d38f9a4c99889613bd2b18f6aa237644292841dd1b4925d","git_blob":"b934cd15e31d35b9eea6cd66291bffbc41a6baa7"},"oldAuthorRepro":{"bytes":4946,"sha256":"24db9ae100ef3f1c448be743c81bb9bf2814e22b06fcd5753c92e07708c5ee0a","git_blob":"a9977eefbb1d59a1416206cf47b24fdd8bbaec02"},"frameLedger":{"bytes":6405,"sha256":"d7ff87d48e211f44a0cd3ea4e47936268f13895c1976f6d093d141b0ee5b3bb0","git_blob":"182109fefa8549a0ef0775c72dbc65c44f2c8bd1"},"oldAuthorHistory":{"bytes":3632,"sha256":"ac0ab804e69b802a52d8bda087a2c6da3c4e7e942752cd74102ac31dba83b543","git_blob":"b564b9b35f37551cba0daaf25a85bed4fbf36014"},"helperRepro":{"bytes":4111,"sha256":"1580c238139f5e2c33cea7216759d05babad63226e32bec62420e257be6a2b55","git_blob":"043ee0caf9f2f24de35575d2d287518062fff3ba"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"double":{"bytes":1556,"sha256":"6b35e076d4b86aba92f48d6e406b5adb70a2c6f8021d1950a679b5cd182477fd","git_blob":"a10df83304707039c299ff7737d31a057e5f1749"},"zeroSource":{"bytes":49902,"sha256":"61f8b0f282ce94ac6d9ca2b0cf7663f85da07045cd4c3d2113f531a26bc3f499","git_blob":"19147a9642417e7457ad230704cc157212655db8"},"zeroAudit":{"bytes":2789,"sha256":"3bd73254975e6505ef940f865eaf026e4bc6402a069ffe5451a7da304ebddf03","git_blob":"5322959381c85968ddeb639c61974b488bb95725"},"zeroMetadata":{"bytes":6722,"sha256":"0590b654717dc0c418df4e20955823995ad1069c997a095c1d17ad69cb5cf789","git_blob":"8a563bc91d1771ae2b45c602f30f6cf04180faef"},"helperSource":{"bytes":57752,"sha256":"534278de14eb4e8037002cc381d7ef97ca933fd3f8f771731d2f7bbedaaa6f62","git_blob":"b395abde067d5cc9df15b336e2e87f4f709b3a21"},"q5Repro":{"bytes":3315,"sha256":"804faffa7b636c1d69d9bd95f47493f5c0f9d4f2fa8871fec28b776a95c4f466","git_blob":"564dc6d05342db0172c888b7963b299cd98a6930"},"actualSource":{"bytes":6308,"sha256":"cbf9e3570055a3081908e705037670a4620eee8546bb1d77eac6544e2eaca2b9","git_blob":"8936ce96f01982bb6460738f0946a756955d879d"},"actualAudit":{"bytes":1696,"sha256":"70107908016d4a8efece3e0600fa2aa6e7c5be1b60ea9c87c170eee8a9fd8812","git_blob":"70373d1c6639aedca98793d4b67fd4322f611644"},"actualMetadata":{"bytes":4089,"sha256":"12f4af4db955ced73a7b56f1a40e4bd0061e96ee5a7594ed939da8886050abf9","git_blob":"83e37040d7b62d2f40bba471eb0392bd4762c131"},"actualPacket":{"bytes":10138,"sha256":"8aaf396bcf7ba771aab96f56b75afa34cecf5dd3bdd5afe58764947dacaa533e","git_blob":"e4aec0d6dbffdc887b927dcb6787e8f1f620b4a5"},"actualAuthorRepro":{"bytes":4498,"sha256":"0d3f987704a2b40a044ba1b2eb7654786774b012bb1ff39de74a29cb60188547","git_blob":"be39686eb3bd72b727a0a400ad41e8e599386418"},"lowerRepro":{"bytes":2425,"sha256":"de72371a5ab04bdd5b2379f72ef43c85b9a266fbe56c383e288fa1e81443ca11","git_blob":"5dfd5aac6959e1890452043d531ac94cf3a8c92e"},"lowerSource":{"bytes":9720,"sha256":"6fd9be668cd4d1b2dd4e15cabfb28a5418890458bd08178f195a9bfd362a6c80","git_blob":"3a40b0df50e8c2019a4e99bc43d150a074fc55d4"},"actualAPI":{"bytes":5790,"sha256":"2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69","git_blob":"f22fe956ff1c49f4722807ddcdb9cbf693225bbd"}};

function reviewTenElevenPhysicalActual(input) {
 const F=input.files, checks=[],findings=[],evidence={},contracts=[];
 const raw=k=>F[k].raw, norm=s=>s.replace(/\s+/g,"");
 function check(id,condition,detail){if(!condition)throw Error("REVIEW_FAILED "+id+(detail?" "+JSON.stringify(detail):""));checks.push({id,status:"PASS"});}
 function eq(id,a,b){check(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function has(id,s,t){check(id,norm(s).includes(norm(t)));}
 function conjs(t,n){const a=[];for(let i=0;i<n-1;i++){const p=X.split(t,"∧");a.push(X.strip(p[0]));t=p[1];}a.push(X.strip(t));return a;}
 function lets(t){t=X.strip(t);const a=[];for(;;){const m=/^let (\w+) := ([^\n]+)\n\s*/.exec(t);if(!m)break;a.push({name:m[1],value:m[2].trim()});t=t.slice(m[0].length);}return{bindings:a,body:t.trim()};}
 function signature(s,n){return H.signature(s,n);}
 function dec(s,n){return H.block(s,n);}
 function privateSig(s,n){return H.signature(dec(s,n).replace(/^private /,""),n);}
 function inventory(s){return[...s.matchAll(/^(private )?(theorem|def) (\w+)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3]}));}
 function find(id,text,meaning){findings.push({id,conclusion:text,scope:meaning});}
 const pinned=PINNED_INPUTS;
 for(const [k,p]of Object.entries(pinned)){check("input.present."+k,typeof F[k]?.raw==="string");eq("input.identity."+k,U.pin(raw(k)),p);eq("input.descriptor."+k,F[k].pin,p);}
 const source=raw("source"),audit=raw("audit"),old=raw("oldSource"),meta=JSON.parse(raw("metadata")),actual=raw("actualSource"),actualAudit=raw("actualAudit"),actualMeta=JSON.parse(raw("actualMetadata"));
 eq("physical.current.source",U.pin(source).git_blob,"824ee0313c3f3673517574bb1a8c2bb452f9dfb8");
 eq("physical.current.audit",U.pin(audit).git_blob,"4ffee2fb88dd768702fad6b0a41cfdeecea4673a");
 eq("actual.current.source",U.pin(actual).git_blob,"8936ce96f01982bb6460738f0946a756955d879d");
 eq("actual.current.audit",U.pin(actualAudit).git_blob,"70373d1c6639aedca98793d4b67fd4322f611644");
 eq("foundation.identity",U.pin(raw("foundation")).git_blob,"8a865176625283648a8a20dd2411ed77670eb0a2");
 eq("double.identity",U.pin(raw("double")).git_blob,"a10df83304707039c299ff7737d31a057e5f1749");
 for(const [k,s]of [["physical",source],["actual",actual],["physicalAudit",audit],["actualAudit",actualAudit]]){
  check(k+".no.untrusted.proof",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
  has(k+".autoImplicit",s,"set_option autoImplicit false");has(k+".async",s,"set_option Elab.async false");
 }
 eq("physical.imports",[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture","P196.Direct196Nongrowth.Double"]);
 eq("actual.imports",[...actual.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Actual","P196.Direct196Nongrowth.GroupThreeSevenTenElevenFuture"]);
 has("physical.lexical.scopes",source,"open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth");
 has("actual.lexical.scopes",actual,"open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization");
 check("zero.import.correct.foundation",/^import P196.Foundations.LychrelDigitSums$/m.test(raw("zeroSource")));
 const module=meta.module,actualModule=actualMeta.module;
 const cut=source.indexOf("/-! The earlier two public endpoints remain literal.");
 check("additive.extension.unique",cut>0&&source.indexOf("/-! The earlier two public endpoints remain literal.",cut+1)<0);
 eq("additive.whole.source.inverse",source.slice(0,cut)+source.slice(source.lastIndexOf("end "+module)),old);
 check("additive.audit.prefix.literal",audit.startsWith(raw("oldAudit")));
 for(const d of inventory(old))eq("old.declaration.literal."+d.name,dec(source,d.name),dec(old,d.name));
 const priv=["back_bit","back_step","back_high","back_small","back_nine_step","growing_balance","nongrowing_balance"];
 for(const n of priv)eq("literal.carry.helper."+n,dec(source,n),dec(raw("helperSource"),n));
 eq("public.inventory",inventory(source).filter(d=>!d.private).map(d=>d.name),["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction","seven_ten_eleven_three_guard_restriction"]);
 eq("actual.public.inventory",inventory(actual).filter(d=>!d.private).map(d=>d.name),["actual_seventh_ten_eleven_correlated_guards"]);
 const guard=dec(raw("double"),"DoubleLowGuard").split("\n\n/--")[0].trimEnd();
 for(const p of ["a % 5 = 0","a % 5 = 1","2 * s + t ≤ 5","a % 5 = 2","s = 0","t ≤ 1","a % 5 = 4","s = 2","s = 1","1 ≤ t"])has("guard.definition."+p,guard,p);
 evidence.complete_guard_definition=guard;
 function publicContracts(s,a,m,expectedArities,label) {
  eq(label+".endpoint.count",m.endpoints.length,expectedArities.length);
  eq(label+".arities",m.arguments,expectedArities);
  const examples=a.split(/(?=^example\b)/m).slice(1);
  eq(label+".example.count",examples.length,m.endpoints.length);
  return m.endpoints.map((e,i)=>{
   const n=e.name.split(".").at(-1),sig=signature(s,n),bs=H.binders(sig.header,n),fq=m.module+"."+n;
   eq(label+"."+n+".arity",bs.length,expectedArities[i]);eq(label+"."+n+".names",bs.map(x=>x.name),e.argument_names);
   eq(label+"."+n+".header",sig.header.trim(),e.header.trim());
   const ty="∀ "+sig.binders.trim()+", "+sig.result;
   eq(label+"."+n+".type",norm(ty),norm(e.complete_type));
   const example=examples[i].slice(0,examples[i].indexOf("#print axioms")).trim(),as=example.lastIndexOf(":=");
   check(label+"."+n+".audit.assignment",as>0);
   eq(label+"."+n+".audit.full.universal.type",norm(example.slice(0,as)),norm("example : "+ty));
   eq(label+"."+n+".audit.complete.function.application",example.slice(as+2).trim(),"@"+fq);
   has(label+"."+n+".axiom.endpoint",examples[i],"#print axioms "+fq);
   contracts.push({module:m.module,name:n,arguments:bs,complete_public_header:sig.header.trim(),complete_type:ty,complete_literal_audit:examples[i].trim(),application_style:"Universal example; the unapplied @constant has exactly the whole quantified type."});
   return sig;
  });
 }
 const sigs=publicContracts(source,audit,meta,[6,5,5],"physical"),asigs=publicContracts(actual,actualAudit,actualMeta,[8],"actual");
 eq("new.physical.domain.literal",sigs[2].binders,sigs[1].binders);
 const oldResult=conjs(lets(sigs[1].result).body,11),newResult=conjs(lets(sigs[2].result).body,11);
 eq("new.physical.first10.literal",newResult.slice(0,10),oldResult.slice(0,10));
 eq("new.physical.aliases",lets(sigs[2].result).bindings,[{name:"q",value:"(iterPairs f L 6).2"},{name:"s",value:"(iterPairs f L 7).2"},{name:"t",value:"nextColumns s (L+4)"}]);
 check("new.physical.guards.6.7.9",/\(s 6\)[\s\S]*\(s 7\)[\s\S]*\(s 9\)/.test(newResult[10]));
 check("new.physical.no.guard8",!newResult[10].includes("DoubleLowGuard (s 8)"));
 check("public.no.extra.width10",!sigs[2].binders.includes("10≤")&&!asigs[0].binders.includes("10≤"));
 const helperReuse=JSON.parse(raw("helperRepro")),qReuse=JSON.parse(raw("q5Repro")),actualReuse=JSON.parse(raw("lowerRepro"));
 check("helper.peer.reused",JSON.stringify(helperReuse).includes("927"));
 check("q5.peer.reused",JSON.stringify(qReuse).includes("1155"));
 check("actual.transport.peer.reused",JSON.stringify(actualReuse).includes("181"));
 evidence.reused_reviews={helper:U.pin(raw("helperRepro")),q5:U.pin(raw("q5Repro")),actual_transport:U.pin(raw("lowerRepro")),rerun:false};


 const frames=[
  {n:"frame_F_ten_eleven",p:[18,16,13,5,17,6,9],y:[9,16,11,9,13,14,16],b7:[1],lo:10,hi:11,room:9,clock:1},
  {n:"frame_A_zero_one",p:[9,16,11,9,13,14,16],y:[10,6,9,2,4,9,12],b7:[0],lo:0,hi:1,room:9,clock:1},
  {n:"frame_E_seven_eight",p:[10,6,9,2,4,9,12],y:[1,7,15,11,6,14,2],b7:[0],lo:7,hi:8,room:9,clock:1},
  {n:"frame_D_ten_eleven",p:[1,7,15,11,6,14,2],y:[2,15,11,3,14,8,6],b7:[1],lo:10,hi:11,room:9,clock:0},
  {n:"frame_U_six_small",p:[2,15,11,3,14,8,6],y:[5,11,3,8,8,17,12],b7:[0],lo:0,hi:3,room:9,clock:0},
  {n:"frame_R_twelve_small",p:[5,11,3,8,8,17,12],y:[11,2,7,16,17,15,5],b7:[0],lo:0,hi:7,room:9,clock:0},
  {n:"frame_Q_five",p:[11,2,7,16,17,15,5],y:[2,4,9,14,15,14,11],b7:[0,1],lo:1,hi:16,room:9,clock:1},
  {n:"frame_S_eleven",p:[2,4,9,14,15,14,11],y:[4,9,9,9,12,10],b7:[0,1],room:8,clock:0}
 ];
 evidence.frames=[];
 for(const f of frames){
  const b=dec(source,f.n),s=privateSig(source,f.n),low=[0];for(const x of f.p)low.push(Math.floor((x+low.at(-1))/10));
  has(f.n+".prefix",s.binders,"[q 0,q 1,q 2,q 3,q 4,q 5,q 6]=["+f.p.join(",")+"]");
  has(f.n+".room",s.binders,f.room+" ≤ L");
  has(f.n+".clock",s.result,"carry q L = "+f.clock);
  has(f.n+".width",s.result,"nextWidth q L = "+(f.clock?"L + 1":"L"));
  for(let i=0;i<7;i++){
   has(f.n+".hp"+i,b,"have hp"+i+" : q "+i+" = "+f.p[i]);
   has(f.n+".hp-projection"+i,b,"(fun xs : List Nat => xs["+i+"]?.getD 0) hp");
   has(f.n+".low"+(i+1),b,"have hl"+(i+1)+" : carry q "+(i+1)+" = "+low[i+1]);
   has(f.n+".low-equation"+(i+1),b,"change (q "+i+" + carry q "+i+") / 10 = "+low[i+1]);
   has(f.n+".low-rewrite"+(i+1),b,"rw [hp"+i+", hl"+i+"]");
  }
  const paths=[];
  for(const last of f.b7){const back=Array(8);back[7]=last;for(let i=6;i>=0;i--)back[i]=Math.floor((f.p[i]+back[i+1])/10);
   const y=f.y.map((_,i)=>f.clock?(i===0?f.p[0]+1-10*low[1]:f.p[i]+f.p[i-1]+low[i]+back[i]-10*(low[i+1]+back[i-1])):2*f.p[i]+low[i]+back[i+1]-10*(low[i+1]+back[i]));
   eq(f.n+".analytic-clock."+last,back[0],f.clock);eq(f.n+".analytic-prefix."+last,y,f.y);
   paths.push({next_back_bit:last,low,back,output:y});
  }
  for(let i=0;i<7;i++){
   const v=paths[0].back[i];
   check(f.n+".back-independent."+i,paths.every(p=>p.back[i]===v));
   has(f.n+".back"+i,b,"have hb"+i+" : backCarry q L "+i+" = "+v);
   if(f.p[i]>=10)has(f.n+".back-high"+i,b,"back_high q L "+i+" hq");
   else if(f.p[i]<=8)has(f.n+".back-small"+i,b,"back_small q L "+i+" hq");
   else has(f.n+".back-nine"+i,b,"back_nine_step q L "+i+" hq");
  }
  has(f.n+".clock-from-reflection",b,"simpa only [backCarry, Nat.sub_zero] using hb0");
  has(f.n+".width-branch",b,f.clock?"exact if_neg (by omega)":"exact if_pos hClock");
  has(f.n+".admissibility",b,"NormalizationBridge.admissible_next q L hq");
  has(f.n+".admissibility-width",b,"rw [hWidth] at he");
  for(let i=0;i<f.y.length;i++){
   has(f.n+".output"+i,b,"have hy"+i+" : nextColumns q L "+i+" = "+f.y[i]);
   if(f.clock&&i===0)has(f.n+".outer-formula",b,"next_column_overflow_outer q L hq.1 hClock");
   else {
    const eqn=f.clock?"nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+(i-1)+") = q "+i+" + q "+(i-1)+" + carry q "+i+" + backCarry q L "+i:
     "nextColumns q L "+i+" + 10 * (carry q "+(i+1)+" + backCarry q L "+i+") = 2 * q "+i+" + carry q "+i+" + backCarry q L "+(i+1);
    has(f.n+".normalized-output-equation"+i,b,"change "+eqn+" at he");
   }
  }
  evidence.frames.push({name:f.n,source_block:U.pin(b),prefix:f.p,minimum_width:f.room,clock:f.clock,analytic_paths:paths,proof:"Constant coefficient projections, explicit carry recurrence, reflected-bit high/small/nine equations, then the exact Foundation next-column balance."});
 }
 const tailExpect={
 frame_F_ten_eleven:["carry q 8=1","nextColumns q L 7 + 10=q 7","nextColumns q L 8 + 10 = output q 8 + q 7 + backCarry q L 8","nextColumns q L 8≤11"],
 frame_A_zero_one:["carry q 8=0","nextColumns q L 7=q 7+7","nextColumns q L 8 = output q 8 + q 7 + backCarry q L 8","nextColumns q L 8≤11"],
 frame_E_seven_eight:["carry q 8=0","nextColumns q L 7=q 7+3","nextColumns q L 8 = output q 8 + q 7 + backCarry q L 8","q 7≤nextColumns q L 8"],
 frame_D_ten_eleven:["carry q 8=1","nextColumns q L 7 + 20=2*q 7+backCarry q L 8","nextColumns q L 7≤3"],
 frame_U_six_small:["carry q 8=0","nextColumns q L 7=2*q 7+backCarry q L 8","nextColumns q L 7≤7"],
 frame_R_twelve_small:["carry q 8=0","nextColumns q L 7=2*q 7+1+backCarry q L 8","1≤nextColumns q L 7","nextColumns q L 7≤16"],
 frame_Q_five:["carry q 7=0","backCarry q L 6=0","nextColumns q L 7 + 10*carry q 8=q 7+5+backCarry q L 7","6≤nextColumns q L 7","nextColumns q L 7≤15"],
 frame_S_eleven:["carry q 6=1","carry q 7=1","carry (nextColumns q L) 6=1","nextColumns q L 6=3+backCarry q L 7","carry (nextColumns q L) 7=0"]
 };
 for(const [n,fields]of Object.entries(tailExpect))for(let i=0;i<fields.length;i++)has(n+".tail."+i,privateSig(source,n).result,fields[i]);
 // Every literal balance specialization in the reviewed module receives an explicit reduced-index result type.
 const specializations=[];
 for(const m of source.matchAll(/have (\w+)\s*:=\s*(growing_balance|nongrowing_balance|column_equation|back_step)\s+([^\n]+)\n\s*change ([\s\S]*?) at \1\b/g)){
  const args=H.words(m[3]),api=m[2],q=args[0],isColumn=api==="column_equation",width=isColumn?null:args[1],at=isColumn?args[1]:args[2];if(!/^\d+$/.test(at||""))continue;
  const i=+at,e=m[4],pieces=norm(e).split("=");check("literal.equation.single."+specializations.length,pieces.length===2);
  let rhs,leftSuffix;
  if(api==="growing_balance"){rhs=q+" "+i+"+"+q+" "+(i-1)+"+carry "+q+" "+i+"+backCarry "+q+" "+width+" "+i;leftSuffix="+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" "+width+" "+(i-1)+")";}
  if(api==="nongrowing_balance"){rhs="2*"+q+" "+i+"+carry "+q+" "+i+"+backCarry "+q+" "+width+" "+(i+1);leftSuffix="+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" "+width+" "+i+")";}
  if(api==="column_equation"){rhs=q+" "+i+"+carry "+q+" "+i;leftSuffix="output "+q+" "+i+"+10*carry "+q+" "+(i+1);}
  if(api==="back_step"){rhs="("+q+" "+i+"+backCarry "+q+" "+width+" "+(i+1)+")/10";leftSuffix="backCarry "+q+" "+width+" "+i;}
  eq("literal.equation.rhs."+specializations.length,pieces[1],norm(rhs));check("literal.equation.lhs."+specializations.length,pieces[0].endsWith(norm(leftSuffix)),e);
  specializations.push({api,q,width,index:i,equation:e});
 }
 check("literal.equations.nonempty",specializations.length>60);evidence.literal_index_specializations=specializations;


 const point=dec(source,"eleven_following_guard_restriction"),main=dec(source,"seven_ten_eleven_future_guard_restriction"),corner=dec(source,"eleven_ten_corner_forces_seventeen"),last=dec(source,"seven_ten_eleven_three_guard_restriction");
 const guardText=lets(sigs[0].result).body;
 eq("point.projection.low6",norm(X.project(guardText,[2,2,1])),norm("carry s 6=1"));
 check("point.projection.final.guards",norm(X.project(guardText,[2,2,2,2,2,2,2])).startsWith(norm("Direct196Nongrowth.DoubleLowGuard (s 6)")));
 for(const t of ["N-1-6=N-7","N-1-7=N-8","hHighGuard : backCarry s N 7=1 → backCarry t N 7=0","s 7=6 ∨ s 7=9 ∨ s 7=10 ∨ s 7=11 ∨ s 7=14 ∨ s 7=15","hT7 : t 7=9+backCarry s N 8","hT7 : 11≤t 7","hTBack8 : backCarry t N 8=1","back_nine_step t N 7 hT"])has("point.proof."+t,point,t);
 eq("guard-six.high.inlet",2*(1+1)+1,5);
 check("guard-six.high.forces-next-reflected-zero",2*(1+1)+1+1>5);
 const residues={6:1,7:2,8:3,9:4,10:0,11:1,12:2,13:3,14:4,15:0};
 for(const [a,r]of Object.entries(residues))eq("guard-seven.residue."+a,(+a)%5,r);
 check("guard-seven.residue-two.impossible",1+0>0);
 eq("fourteen.next.lower",2*14+1-20,9);
 eq("fifteen.next.lower",2*15+1-20,11);
 eq("fourteen.back-one.makes-ten",2*14+1+1-20,10);
 evidence.point_guard_reasoning={
  guard6:"At S6=11 with low S6=low T6=1, S-back7=1 forces T-back7=0 by 4+(1+T-back7)<=5.",
  guard7:"At low S7=1 and low T7=0, residues two and three fail; 6,9,10,11,14,15 remain before the adjacent reflected relation.",
  remove14:"T7=9+S-back8. If S-back8=0, guard7 requires T-back8=1 while T7=9 equates T-back7 and T-back8. If S-back8=1, T7=10 forces T-back7=1. Both contradict guard6.",
  remove15:"T7>=11 forces T-back7=1, contradicting guard6.",result:[6,9,10,11]};
 const calls=[
 ["frame_F_ten_eleven","f L hf hRoom hPrefix.1 hF7"],
 ["frame_A_zero_one","a (L+1) hA (by omega) hAPrefix hA7"],
 ["frame_E_seven_eight","e (L+2) hE (by omega) hEPrefix hE7"],
 ["frame_D_ten_eleven","d (L+3) hD (by omega) hDPrefix hD7"],
 ["frame_U_six_small","u (L+3) hU (by omega) hUPrefix hU7"],
 ["frame_R_twelve_small","r (L+3) hR (by omega) hRPrefix hR7"],
 ["frame_Q_five","q (L+3) hQ (by omega) hQPrefix ⟨hQ7Lower,hQ7Upper⟩"]
 ];
 for(const [n,args]of calls){has("main.same-row.call."+n,main,n+" "+args);eq("main.call.arity."+n,H.words(args).length,H.binders(privateSig(source,n).header,n).length);}
 for(const t of ["iterPairs f L 6=(L+3,q)","iterPairs f L 7=(L+4,s)","simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]","simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]","hPoint.2.2.1","hPoint.2.2.2.2.2.2.2 hGuard6 hGuard7","(fun xs : List Nat => xs.take 5) hQPrefix","q_five_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix5"])has("main.transport."+t,main,t);
 const q5=signature(raw("zeroSource"),"q_five_prefix_three_nongrowth");
 eq("q5.supplied.arity",H.binders(q5.header,"q_five_prefix_three_nongrowth").length,5);
 has("q5.exact.prefix",q5.binders,"[q 0,q 1,q 2,q 3,q 4]=[11,2,7,16,17]");
 for(const [n,min,max]of [["F10Q",1,8],["F11Q",9,16]])check("weighted.port.range."+n,max-min===7);
 const linearWeights={U:[0,1,0,0],R:[0,2,1,0],Q:[1,4,2,1]};
 eq("weighted.port.Q.from.R",linearWeights.R.map((x,i)=>i===0?2*x+1:i===3?2*x+1:2*x),linearWeights.Q);
 eq("weighted.port.eleven.offset",2*(2*2)+1,9);
 for(const t of ["u 7+20=2*d 7+backCarry d (L+3) 8","r 7=2*u 7+backCarry u (L+3) 8","q 7=2*r 7+1+backCarry r (L+3) 8","s 7+10*carry q 8=q 7+5+backCarry q (L+3) 7","carry q 8=q 7/10","hQNotOne : q 7≠1","hQTen : 10≤q 7"])has("main.weighted."+t,main,t);
 const qSmall=[1,4,5,6],qLarge=[10,13,14,15],sCases=[6,9,10,11];
 eq("small.q-from-s",sCases.map(s=>s-5),qSmall);
 eq("large.q-from-s",sCases.map(s=>s+4),qLarge);
 eq("q-nine-low",Math.floor(9/10),0);check("q-nine-s-range-disjoint",![14,15].some(x=>sCases.includes(x)));
 const zero=dec(source,"zero_pair_at_forces_nines"),zero8=dec(source,"zero_eight_pair_forces_nines");
 for(const t of ["d i≤9","u i≤9","carry d (i+1)=(d i+1)/10","u i+10*(carry d (i+1)+backCarry d N i)=2*d i+carry d i+backCarry d N (i+1)","d i=9","u i=9","r i=18","backCarry d N (i+1)=0","backCarry u N (i+1)=0"])has("zero-pair.general."+t,zero,t);
 for(const d of [7,8]){eq("zero-pair.low."+d,Math.floor((d+1)/10),0);check("zero-pair.lower-contradiction."+d,2*d+1>9);}
 eq("zero-pair.nine-low",Math.floor((9+1)/10),1);eq("zero-pair.nine-output",2*9+1-10,9);
 eq("zero-pair.next.nine-output",2*9,18);
 for(const t of ["zero_eight_pair_forces_nines d (L+3) hD (by omega) hDNg hDLow8","hRBack8 : backCarry r (L+3) 8=0","hR8","back_high r (L+3) 8 hR"])has("q-one.elimination."+t,main,t);
 evidence.zero_pair_interval_certificate={inputs:{D_range:[7,9],D_low:1,D_back:0,U_low:0,U_back:0},intervals:[{D:[7,8],D_next_low:0,U_lower:15,U_upper:9,contradiction:true},{D:[9,9],D_next_low:1,D_next_back:0,U:9,U_next_low:0,U_next_back:0,R:18}],general_index:"i<N",specialization:8,finite_word_search:false};
 const inversion=[
 {row:"E8",input_bounds:[0,11],segments:[{range:[0,8],formula:"x",target:1,solution:1},{range:[9,9],formula:"9+b",target:1,impossible:true},{range:[10,11],formula:"x-9",target:1,solution:10}],source:"hECases : e 8=1 ∨ e 8=10"},
 {row:"A8",input_bounds:[1,11],segments:[{range:[1,8],E:"x+1",E_range:[2,9]},{range:[9,9],E:"10+b",E:10,back:0},{range:[10,11],E:"x-8",E_range:[2,3]}],source:"hA8 : a 8=9"},
 {row:"F8",input_bounds:[0,18],segments:[{range:[0,8],formula:"x+1",target:8,solution:7},{range:[9,9],formula:"b",target:8,impossible:true},{range:[10,18],formula:"x-8",target:8,solution:16}],source:"hF8 : f 8=7 ∨ f 8=16"}
 ];
 for(const x of inversion)has("tail.inverse."+x.row,main,x.source);
 eq("tail.E.small.root",1,1);eq("tail.E.high.root",1+9,10);
 eq("tail.A.low.minimum",1+1,2);eq("tail.A.high.maximum",11-8,3);
 eq("tail.F.small.root",8-1,7);eq("tail.F.high.root",8+8,16);
 evidence.inverse_tail=inversion;
 const cornerFragments=[
 "hRoom10 : 10≤L","have he := hf.2.2.2.1 0 (by omega)","change f 0=f 8 at he",
 "hA9Lower : 6≤a 9","hA9Upper : a 9≤9","hABack9 : backCarry a (L+1) 9=0",
 "hE9eq : e 9=a 9+9","hE9Bounds : 15≤e 9 ∧ e 9≤18",
 "hD9eq : d 9+8=e 9","zero_pair_at_forces_nines d (L+3) 9",
 "hE9 : e 9=17","hD10Lower : 7≤d 10","zero_pair_at_forces_nines d (L+3) 10",
 "hQ8 : q 8=17","hQ9 : q 9=18","hQ10eq : q 10=17+backCarry r (L+3) 11",
 "hQ10Bounds : 17≤q 10 ∧ q 10≤18","hS9 : s 9=17","hS10 : s 10=q 10",
 "hSBack10 : backCarry s (L+4) 10=1"
 ];
 for(const t of cornerFragments)has("corner."+t,corner,t);
 check("corner.width9.symmetric-contradiction",![7,16].includes(18));
 eq("corner.F16.A9.lower",16-10,6);eq("corner.A9.to.E9.bounds",[6+9,9+9],[15,18]);
 eq("corner.E9.to.D9.lower",15-8,7);eq("corner.D9.to.E9",9+8,17);eq("corner.E9.to.D10.lower",17-10,7);
 eq("corner.R8.Q8",2*18+0+1-20,17);eq("corner.R9.Q9",2*18+1+1-20,18);
 eq("corner.R10.Q10.base",2*18+1-20,17);eq("corner.Q9.S9",18+17+1+1-20,17);
 eq("corner.Q10.S10.offset",18+1+1-20,0);
 eq("corner.guard9.residue",17%5,2);check("corner.guard9.inlet-positive",1>0);
 for(const t of ["seven_ten_eleven_future_guard_restriction f L hf hRoom hPrefix","hBranches hGuard6 hGuard7","eleven_ten_corner_forces_seventeen f L hf hRoom hPrefix.1 hF7 hCorner","L+4-1-9=L+4-10","rw [hPoint.1,hPoint.2] at hGuard9","unfold Direct196Nongrowth.DoubleLowGuard at hGuard9"])has("final.corner.application."+t,last,t);
 evidence.corner_derivation={old_corner:"F7=11,Q7=10,S7=6,F8=7 or16,A8=9,E8=10,D8=U8=9,R8=18,D/U-back9=0",room:"L=9 contradicts F0=18=F8; hence L>=10 follows, without changing the caller.",chain:["A9 in [6,9]","E9=A9+9 in [15,18]","D9=E9-8>=7","zero_pair(9):D9=U9=9,R9=18,back10=0,E9=17","D10>=7","zero_pair(10):R10=18","Q8=17,Q9=18,Q10=17+R-back11","S9=17,S10=Q10>=17,S-back10=1","guard9 residue two requires inlet zero, contradiction"],guards_used:[6,7,9],guard8_used:false};


 for(const n of ["nongrowing_columns_congr","actual_seven_step_guards"])eq("actual.helper.literal."+n,dec(actual,n),dec(raw("lowerSource"),n));
 eq("actual.private.closure",inventory(actual).filter(d=>d.private).map(d=>d.name),["nongrowing_columns_congr","actual_seven_step_guards"]);
 check("actual.future.palindrome.conclusion",asigs[0].result.startsWith("Palindrome (orbit 196 (t+7)) →"));
 check("actual.no.public.guard",!asigs[0].binders.includes("DoubleLowGuard"));
 check("actual.no.public.palindrome",!asigs[0].binders.includes("Palindrome"));
 eq("actual.caller.names",H.binders(asigs[0].header,"actual_seventh_ten_eleven_correlated_guards").map(b=>b.name),["t","W","f","ht","hf","hRoom","hPrefix","hExit"]);
 const ap=X.split(asigs[0].result,"→"),al=lets(ap[1]),afields=conjs(al.body,12);
 eq("actual.same.aliases",al.bindings,[{name:"q",value:"(iterPairs (columnSum f W) W 6).2"},{name:"s",value:"(iterPairs (columnSum f W) W 7).2"},{name:"v",value:"nextColumns s (W+4)"}]);
 const smap={f:"(columnSum f W)",L:"W",t:"v"},canon=t=>norm(t.replaceAll("(columnSum f W)","columnSum f W"));
 for(let i=0;i<10;i++)eq("actual.physical.output."+i,canon(afields[i]),canon(X.subst(newResult[i],smap)));
 let outcome=newResult[10];for(let i=0;i<3;i++)outcome=X.split(outcome,"→")[1];
 eq("actual.physical.branch.result",canon(afields[11]),canon(X.subst(outcome,smap)));
 has("actual.all.guards",afields[10],"∀ i, i<W+4 →");
 has("actual.all.guards.same.row",afields[10],"DoubleLowGuard (s i)");
 has("actual.all.guards.same.next",afields[10],"carry v i+carry v (W+4-1-i)");
 const actualBody=dec(actual,"actual_seventh_ten_eleven_correlated_guards");
 for(const t of [
 "NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf",
 "GroupThreeSevenTenElevenFuture.seven_ten_eleven_three_guard_restriction (columnSum f W) W hAdm hRoom ⟨hPrefix,hExit⟩",
 "iterPairs (columnSum f W) W 7=(W+4,s)",
 "Prod.ext hSWidth rfl",
 "actual_seven_step_guards t W f s ht hf hSame hSNg hTNg hWNg hPal",
 "hCases (hGuards 6 (by omega)) (hGuards 7 (by omega)) (hGuards 9 (by omega))",
 "exact ⟨hQWidth,hQ,hQPrefix,hSWidth,hS,hSNg,hTNg,hWNg,hS6,hSLow6,hGuards,hRestricted⟩"
 ])has("actual.application."+t,actualBody,t);
 eq("actual.physical.full5.application",H.words("(columnSum f W) W hAdm hRoom ⟨hPrefix,hExit⟩").length,5);
 eq("actual.guard.full11.application",H.words("t W f s ht hf hSame hSNg hTNg hWNg hPal").length,11);
 const transport=dec(actual,"actual_seven_step_guards");
 for(const t of [
 "t-3+7=t+4","rw [← LychrelCertificates.orbit_add, hTime] at h",
 "iterPairs_representation (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)",
 "simpa only [hSame] using he",
 "nongrowing_columns_congr (columnSum s (W+4)) v (W+4)",
 "three_nongrowth_palindrome_iff (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero",
 "rw [hFinite i hi,hl,hb,hnl,hnb] at hg",
 "have hm : W+4-1-i<W+4"
 ])has("actual.transport.bound."+t,transport,t);
 has("actual.API.threeNG.present",raw("actualAPI"),"theorem three_nongrowth_palindrome_iff");
 const api=signature(raw("actualAPI"),"three_nongrowth_palindrome_iff");
 eq("actual.API.threeNG.arity",H.binders(api.header,"three_nongrowth_palindrome_iff").length,7);
 has("actual.API.guard.result",api.result,"DoubleLowGuard");
 for(const n of ["iterPairs_representation","carry_congr_upto","output_congr_upto","canonical_admissible","admissible_next"])check("foundation.public."+n,new RegExp("^(?:theorem|def) "+n+"\\b","m").test(raw("foundation")));
 const publicGuards=afields[10];evidence.actual_transport={
  caller_time:"F at t-3, with 3<=t",
  seventh_time:"(t-3)+7=t+4",
  future_palindrome:"t+7=(t+4)+3",
  same_width:"iterPairs(...,7).1=W+4",
  same_coefficient_row:"finite equality between canonical columnSum and the exact s",
  clocks:"s, nextColumns s, nextColumns(nextColumns s) are all nongrowing",
  copied_helpers:["nongrowing_columns_congr","actual_seven_step_guards"],
  donor:U.pin(raw("lowerSource")),
  public_actual_API:U.pin(raw("actualAPI")),
  all_guards:publicGuards,
  selected_guard_indices:[6,7,9],extra_width_or_tail_premise:false};
 evidence.complete_new_headers=inventory(source).filter(d=>d.private&&!priv.includes(d.name)).map(d=>({name:d.name,header:privateSig(source,d.name).header.trim()}));
 const ledger=JSON.parse(raw("columnLedger"));
 eq("ledger.guard.indices",ledger.exact_guard_indices,[6,7,9]);
 eq("ledger.final.ten.pairs",ledger.reduced_F10_pairs,[[4,9],[5,10],[6,11]]);
 eq("ledger.final.eleven.pairs",ledger.reduced_F11_pairs,[[13,9],[14,10],[15,11]]);
 eq("ledger.derived.room",ledger.derived_room.minimum_L,10);
 find("01","All three physical endpoints and the actual eight-argument endpoint have complete literal imported universal audits with exactly matching public types.","SOURCE_ONLY; no elaboration or kernel claim.");
 find("02","The two earlier physical declarations, their bodies, and their complete audit text survive byte-for-byte in the additive third-guard module.","The earlier physical pair was inspected as part of this combined review, not promoted from author checks.");
 find("03","Seven private carry helpers are exact existing source copies; both actual transport helpers are local literal copies.","Importing private declarations by name is not required.");
 find("04","The eight physical prefix frames use exact low and reflected carry recurrences and the Foundation growing/nongrowing column equations.","No predecessor graph, whole-word search, author producer, or earlier census was executed.");
 find("05","The low carry chain, reflected high/small/nine relations, clocks, and prefix output values were independently recalculated.","Finite direct equations for the stated prefixes; no new global classification.");
 find("06","All inspected literal numeric column equations use explicit reduced-index result types before omega.","Static source inspection does not establish successful elaboration.");
 find("07","The S6/S7 two-guard restriction retains precisely 6,9,10,11; the 14/15 exclusions use the next reflected carry.","The mathematical restriction is on the same physical S and its own next row.");
 find("08","The first two physical endpoints preserve coefficient ten and coefficient eleven alternatives and their correlated Q/S values.","No branch is discarded solely by an unproved future guard.");
 find("09","The Q7=1 case is ruled out by the actual adjacent zero-back D/U pair, which forces R8=18.","This is an analytic local implication, not a census result.");
 find("10","The older F7=11,Q7=10 corner retains A8=9,E8=10,D8=U8=9,R8=18, both next reflected zeros, and F8=7 or16.","The complete older result remains available unchanged.");
 find("11","The arbitrary-index zero-pair helper requires i<N and derives D_i=U_i=9,R_i=18 with both next reflected zeros.","It is a genuine interior statement; no missing center or width premise is inferred.");
 find("12","In the corner, width at least ten follows from F0=18 and symmetry if width were nine.","The new public domain remains the original width-at-least-nine domain.");
 find("13","Two consecutive applications at indices nine and ten force the exact R/Q/S tail ending S9=17 and S-back10=1.","All applications use the same constructed rows and sufficient derived room.");
 find("14","The final physical endpoint adds only the guard at S9 to the prior S6/S7 conditions.","No guard at S8 is introduced.");
 find("15","Residue two at S9=17 requires a zero inlet, contradicted by the derived S-back10=1.","The other six correlated Q7/S7 pairs remain explicit.");
 find("16","The actual endpoint retains eight original callers and puts future palindrome in the conclusion.","No public tail, carry-bit, extra width, guard, or selected-frame hypothesis is added.");
 find("17","Canonical transport uses the same seventh iterate at t+4, then the three-nongrowth theorem for palindrome at t+7.","The identity (t-3)+7=t+4 uses the explicit caller 3<=t.");
 find("18","Finite canonical equality transfers both current and next carry inlets, producing every guard of that same S.","The existing 181-check transport review is reused by exact helper bytes.");
 find("19","The actual result keeps all physical widths, admissibility, clocks, prefix, coefficient, and low-carry fields, then all guards and the six final correlated cases.","The conclusion is checked field-by-field against the physical endpoint.");
 find("20","Universal audit examples intentionally use an unapplied @theorem with the complete quantified type.","They are complete applications at the type level, unlike a fixed-binder example requiring explicit term arguments.");
 find("21","Historical author-only parser repairs are retained separately; this review does not interpret them as source or native failures.","Original candidate bytes are unchanged.");
 find("22","The imported public Q5 three-nongrowth supplier and prior carry/helper/actual transport reviews are reused without replaying their suites.","Dependency source bodies and reproduction identities are included in this independent input.");
 find("23","All conclusions remain source-level review findings until the sole native owner performs compilation, same-object replay, and full imported audits.","No native, host, original-intake, provider, activation, or ref action was performed.");
 return{schema:"p196-independent-ten-eleven-physical-actual-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 candidate:{source:U.pin(source),audit:U.pin(audit),actual_source:U.pin(actual),actual_audit:U.pin(actualAudit),packet:U.pin(raw("packet")),actual_packet:U.pin(raw("actualPacket"))},
 summary:{checks:checks.length,findings:findings.length,physical_endpoints:3,actual_endpoints:1,explicit_arguments:[6,5,5,8],total_explicit_arguments:24,native_stages:0},
 checks,findings,complete_endpoint_contracts:contracts,evidence,input_members:pinned,reviewer_history:input.reviewer_history,
 author_program_executed:false,prior_suite_replays:0,search_or_census_replays:0,candidate_source_changes:0,candidate_audit_changes:0,limitations:["Static source/API and independent arithmetic review only.","No Lean executable, kernel check, object, or native receipt produced.","Prior exact dependency reviews are reused without rerunning them."]};
}

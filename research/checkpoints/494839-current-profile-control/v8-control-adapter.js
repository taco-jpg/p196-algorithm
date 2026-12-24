'use strict';
// Offline adapter: retained input strings are read-only; writes are result-only.
function hashFunctions(){

function utf8Bytes(s) {
  const a=[];for(const ch of String(s)){const c=ch.codePointAt(0);
    if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));
    else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
    else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
  }return new Uint8Array(a);
}
function utf8String(b) {
  let s="";for(let i=0;i<b.length;){const a=b[i++];let c=a;
    if(a>=240)c=((a&7)<<18)|((b[i++]&63)<<12)|((b[i++]&63)<<6)|(b[i++]&63);
    else if(a>=224)c=((a&15)<<12)|((b[i++]&63)<<6)|(b[i++]&63);
    else if(a>=192)c=((a&31)<<6)|(b[i++]&63);
    s+=String.fromCodePoint(c);
  }return s;
}
function bytesOf(v){return typeof v==="string"?utf8Bytes(v):new Uint8Array(v);}
function joinedBytes(parts){const n=parts.reduce((s,b)=>s+b.length,0),out=new Uint8Array(n);let p=0;for(const b of parts){out.set(b,p);p+=b.length;}return out;}
function paddedWords(value){
  const b=bytesOf(value),n=((b.length+9+63)>>6)<<6,out=new Uint8Array(n);out.set(b);out[b.length]=128;
  const bits=b.length*8,hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(let k=0;k<4;k++){out[n-8+k]=(hi>>>(24-8*k))&255;out[n-4+k]=(lo>>>(24-8*k))&255;}
  const w=new Uint32Array(n/4);for(let i=0;i<w.length;i++)w[i]=((out[4*i]<<24)|(out[4*i+1]<<16)|(out[4*i+2]<<8)|out[4*i+3])>>>0;return w;
}
function hexWords(h){return Array.from(h,x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(value){
  const words=paddedWords(value),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<words.length;off+=16){
    for(let i=0;i<16;i++)w[i]=words[off+i];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let [a,b,c,d,e]=h;
    for(let i=0;i<80;i++){
      const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d);
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const tmp=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=tmp;
    }h[0]=(h[0]+a)>>>0;h[1]=(h[1]+b)>>>0;h[2]=(h[2]+c)>>>0;h[3]=(h[3]+d)>>>0;h[4]=(h[4]+e)>>>0;
  }return hexWords(h);
}
function sha256(value){
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],words=paddedWords(value),w=new Uint32Array(64);
  const rr=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<words.length;off+=16){
    for(let i=0;i<16;i++)w[i]=words[off+i];
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}
    let [a,b,c,d,e,f,g,hh]=h;
    for(let i=0;i<64;i++){const t1=(hh+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;const t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&b)^(a&c)^(b&c)))>>>0;hh=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
    [a,b,c,d,e,f,g,hh].forEach((v,i)=>h[i]=(h[i]+v)>>>0);
  }return hexWords(h);
}
function gitBlob(text){const b=utf8Bytes(text);return sha1(joinedBytes([utf8Bytes("blob "+b.length+"\0"),b]));}

return {sha1,sha256,gitBlob,utf8Bytes,utf8String,joinedBytes,bytesOf};
}

function runInReadOnlyV8(bundle) {
  const H=hashFunctions();
  const files={...bundle.files},outputs={};
  function normalize(p){
    const parts=[];
    for(const q of p.split("/")){if(q===""||q===".")continue;if(q==="..")parts.pop();else parts.push(q);}
    return "/"+parts.join("/");
  }
  const paths={
    resolve(...args){let p="/";for(const q of args)p=q.startsWith("/")?q:p+"/"+q;return normalize(p);},
    join(...args){return normalize(args.join("/"));},
    dirname(p){const a=normalize(p).split("/");a.pop();return a.join("/")||"/";}
  };
  function bufferOf(v){
    const b=H.bytesOf(v);b.toString=function(encoding){if(encoding && encoding!=="utf8")throw Error("Unsupported encoding "+encoding);return H.utf8String(this);};return b;
  }
  const buffers={from:bufferOf,concat:parts=>bufferOf(H.joinedBytes(parts))};
  const crypto={
    createHash(algorithm){
      const parts=[];return{
        update(x){parts.push(H.bytesOf(x));return this;},
        digest(format){if(format!=="hex")throw Error("Unsupported digest");return H[algorithm](H.joinedBytes(parts));}
      };
    }
  };
  const outputRoot="/repo/research/checkpoints/494839-current-profile-control/results/";
  const fs={
    readFileSync(p,encoding){
      const n=normalize(p);if(!(n in files))throw Error("Missing read-only file "+n);
      return encoding?files[n]:bufferOf(files[n]);
    },
    writeFileSync(p,content){
      const n=normalize(p);if(!n.startsWith(outputRoot))throw Error("Forbidden input write "+n);
      outputs[n]=typeof content==="string"?content:H.utf8String(content);
    },
    mkdirSync(p){const n=normalize(p);if(n!==outputRoot.slice(0,-1)&&!n.startsWith(outputRoot))throw Error("Forbidden mkdir "+n);}
  };
  const cache={};
  function requireAt(name,parent){
    if(name==="fs")return fs;if(name==="path")return paths;if(name==="crypto")return crypto;
    const p=name.startsWith("/")?normalize(name):normalize(paths.dirname(parent)+"/"+name);
    if(cache[p])return cache[p].exports;
    if(!(p in files))throw Error("Missing module "+p);
    const module={exports:{}};cache[p]=module;
    const req=n=>requireAt(n,p);req.main=null;
    new Function("require","module","exports","__dirname","__filename","Buffer",
      files[p].replace(/^#![^\n]*\n/,""))(req,module,module.exports,paths.dirname(p),p,buffers);
    return module.exports;
  }
  const module=requireAt("/repo/research/checkpoints/494839-current-profile-control/control.js","/");
  const before=JSON.stringify(files),receipt=module.run();
  if(JSON.stringify(files)!==before)throw Error("Virtual input changed");
  return {receipt,outputs,unchangedInputStrings:true};
}

if(typeof module!=='undefined')module.exports={runInReadOnlyV8,hashFunctions};

/* Exact-byte recovery helpers. Pako 2.1.0 primary source: https://raw.githubusercontent.com/nodeca/pako/3c06216518c259b569a5168dee867e6dabbe5160/dist/pako_inflate.min.js */
(function () {
const sha256 = (function sha256(data) {
  const K = new Uint32Array([
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,
    0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,
    0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,
    0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,
    0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,
    0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,
    0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,
    0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,
    0xc67178f2
  ]);
  const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]);
  const padded=new Uint8Array(Math.ceil((data.length+9)/64)*64);padded.set(data);padded[data.length]=128;
  const view=new DataView(padded.buffer);view.setUint32(padded.length-8,Math.floor(data.length/536870912),false);view.setUint32(padded.length-4,(data.length*8)>>>0,false);
  const rot=(x,n)=>(x>>>n)|(x<<(32-n)),w=new Uint32Array(64);
  for(let off=0;off<padded.length;off+=64){
    for(let i=0;i<16;i++)w[i]=view.getUint32(off+4*i,false);
    for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((rot(x,7)^rot(x,18)^(x>>>3))+w[i-16]+(rot(y,17)^rot(y,19)^(y>>>10))+w[i-7])>>>0;}
    let[a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++){
      const t1=(z+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
      const t2=((rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return [...h].map(x=>x.toString(16).padStart(8,"0")).join("");
});
const decodeBase64 = (function decodeBase64(s){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const clean=s.replace(/\s/g,"");
 if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(clean))throw Error("Invalid base64");
 const padding=clean.endsWith("==")?2:clean.endsWith("=")?1:0;
 const out=new Uint8Array(clean.length/4*3-padding);let oi=0;
 for(let i=0;i<clean.length;i+=4){const a=alphabet.indexOf(clean[i]),b=alphabet.indexOf(clean[i+1]),c=clean[i+2]==="="?0:alphabet.indexOf(clean[i+2]),d=clean[i+3]==="="?0:alphabet.indexOf(clean[i+3]);const w=(a<<18)|(b<<12)|(c<<6)|d;if(oi<out.length)out[oi++]=(w>>>16)&255;if(oi<out.length)out[oi++]=(w>>>8)&255;if(oi<out.length)out[oi++]=w&255;}return out;
});
const encodeBase64 = (function base64Encode(data){
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",parts=[];let s="";
 for(let i=0;i<data.length;i+=3){const hasB=i+1<data.length,hasC=i+2<data.length,w=(data[i]<<16)|((hasB?data[i+1]:0)<<8)|(hasC?data[i+2]:0);s+=abc[(w>>>18)&63]+abc[(w>>>12)&63]+(hasB?abc[(w>>>6)&63]:"=")+(hasC?abc[w&63]:"=");if(s.length>=32768){parts.push(s);s="";}}
 if(s)parts.push(s);return parts.join("");
});
const decodeUtf8 = (function utf8Decode(data){
 const out=[];for(let i=0;i<data.length;){const a=data[i++];let cp,n,min;
 if(a<128){out.push(String.fromCharCode(a));continue;}
 if(a>=194&&a<=223){cp=a&31;n=1;min=128;}
 else if(a>=224&&a<=239){cp=a&15;n=2;min=2048;}
 else if(a>=240&&a<=244){cp=a&7;n=3;min=65536;}
 else throw Error("Invalid UTF-8 lead");
 if(i+n>data.length)throw Error("Truncated UTF-8");
 for(let k=0;k<n;k++){const b=data[i++];if((b&192)!==128)throw Error("Invalid UTF-8 continuation");cp=(cp<<6)|(b&63);}
 if(cp<min||cp>1114111||(cp>=55296&&cp<=57343))throw Error("Invalid UTF-8 scalar");
 if(cp<=65535)out.push(String.fromCharCode(cp));else{cp-=65536;out.push(String.fromCharCode(55296+(cp>>>10),56320+(cp&1023)));}
 }return out.join("");
});
const readTar = (function tarRead(raw,decodeUtf8){
 const entries={},records=[];let offset=0,localPax={},globalPax={},longName=null,terminated=false;
 const str=(a,start,n)=>{let end=start;while(end<start+n&&a[end]!==0)end++;return decodeUtf8(a.subarray(start,end));};
 const oct=(a,start,n)=>{const s=str(a,start,n).trim();if(!s)return 0;if(!/^[0-7]+$/.test(s))throw Error("Invalid tar octal");const x=parseInt(s,8);if(!Number.isSafeInteger(x)||x<0)throw Error("Oversized tar integer");return x;};
 function pax(body){const p={};let at=0;while(at<body.length){let space=at;while(space<body.length&&body[space]!==32)space++;if(space===body.length)throw Error("Bad PAX length");const nstr=decodeUtf8(body.subarray(at,space));if(!/^[1-9][0-9]*$/.test(nstr))throw Error("Bad PAX length digits");const n=Number(nstr);if(!Number.isSafeInteger(n)||n<=space-at+2||at+n>body.length||body[at+n-1]!==10)throw Error("Bad PAX record");const field=decodeUtf8(body.subarray(space+1,at+n-1)),eq=field.indexOf("=");if(eq<1)throw Error("Bad PAX key");p[field.slice(0,eq)]=field.slice(eq+1);at+=n;}return p;}
 while(offset+512<=raw.length){
  const header=raw.subarray(offset,offset+512);
  if(header.every(x=>x===0)){if(offset+1024>raw.length||!raw.subarray(offset,offset+1024).every(x=>x===0))throw Error("Missing second tar zero block");if(!raw.subarray(offset).every(x=>x===0))throw Error("Nonzero data after tar terminator");terminated=true;break;}
  const checksum=oct(header,148,8);let sum=0;for(let i=0;i<512;i++)sum+=i>=148&&i<156?32:header[i];if(sum!==checksum)throw Error("Tar header checksum mismatch");
  const physicalSize=oct(header,124,12),type=header[156]===0?"0":String.fromCharCode(header[156]);
  const begin=offset+512,end=begin+physicalSize;if(end>raw.length)throw Error("Truncated tar body");
  const body=raw.subarray(begin,end);offset=begin+Math.ceil(physicalSize/512)*512;
  if(offset>raw.length)throw Error("Truncated tar padding");
  if(type==="x"){localPax={...localPax,...pax(body)};continue;}
  if(type==="g"){globalPax={...globalPax,...pax(body)};continue;}
  if(type==="L"){longName=str(body,0,body.length).replace(/\n$/,"");continue;}
  if(type!=="0")throw Error("Unexpected tar type "+type);
  const p={...globalPax,...localPax};localPax={};const prefix=str(header,345,155),normal=(prefix?prefix+"/":"")+str(header,0,100),name=p.path??longName??normal;longName=null;
  if(!name||name.startsWith("/")||name.includes("\\")||name.includes("\0")||name.split("/").some(x=>x===".."||x==="."||x===""))throw Error("Unsafe tar member name");
  if(Object.prototype.hasOwnProperty.call(entries,name))throw Error("Duplicate tar member "+name);
  if(p.size!==undefined&&Number(p.size)!==physicalSize)throw Error("PAX size/header mismatch");
  entries[name]=body;records.push({name,bytes:body.length,type,pax:p});
 }
 if(!terminated||Object.keys(localPax).length||longName!==null)throw Error("Incomplete tar stream");
 return {entries,records,tar_bytes:raw.length};
});
return {sha256, decodeBase64, encodeBase64, decodeUtf8, readTar};
})()

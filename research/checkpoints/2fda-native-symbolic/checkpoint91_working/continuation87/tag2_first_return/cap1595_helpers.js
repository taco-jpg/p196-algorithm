{
  "schema": "p196-tag2-first-return-independent-text-data-helpers-v1",
  "status": "INDEPENDENT_CHECKS_ONLY_NO_LEAN_OR_NATIVE",
  "helper_factory": "function History01InnerHelpers(F) {\n  const utf8 = eval(\"(\"+F.DataUtf8Function+\")\");\n  const utf8decode = eval(\"(\"+F.DataUtf8DecodeFunction+\")\");\n  const base64decode = eval(\"(\"+F.DataBase64DecodeFunction+\")\");\n  const inflate = eval(\"(\"+F.DataInflateZlibFunction+\")\");\n  const sha256 = eval(\"(\"+F.DataSha256BytesFastFunction+\")\");\n  function sha1(a) {\n    const n=a.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(a);b[n]=128;\n    const bit=n*8;for(let i=0;i<8;i++)b[size-1-i]=Math.floor(bit/2**(i*8))&255;\n    let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;\n    const w=new Int32Array(80),rol=(x,k)=>(x<<k)|(x>>>(32-k));\n    for(let p=0;p<size;p+=64){for(let j=0;j<16;j++)w[j]=(b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);\n      let a0=h0,b0=h1,c0=h2,d0=h3,e0=h4;\n      for(let j=0;j<80;j++){const f=j<20?((b0&c0)|(~b0&d0)):j<40?(b0^c0^d0):j<60?((b0&c0)|(b0&d0)|(c0&d0)):(b0^c0^d0);const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a0,5)+f+e0+k+w[j])|0;e0=d0;d0=c0;c0=rol(b0,30);b0=a0;a0=t;}\n      h0=(h0+a0)|0;h1=(h1+b0)|0;h2=(h2+c0)|0;h3=(h3+d0)|0;h4=(h4+e0)|0;\n    }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");\n  }\n  function git(a){const hdr=utf8(\"blob \"+a.length+\"\\0\"),b=new Uint8Array(hdr.length+a.length);b.set(hdr);b.set(a,hdr.length);return sha1(b);}\n  function pin(body){const a=typeof body===\"string\"?utf8(body):body;return {blob:git(a),sha256:sha256(a),bytes:a.length};}\n  function stable(x){if(Array.isArray(x))return \"[\"+x.map(stable).join(\",\")+\"]\";if(x&&typeof x===\"object\")return \"{\"+Object.keys(x).sort().map(k=>JSON.stringify(k)+\":\"+stable(x[k])).join(\",\")+\"}\";return JSON.stringify(x);}\n  function equal(a,b){return stable(a)===stable(b);}\n  function assert(checks,id,passed,detail={}){checks.push({id,passed:!!passed,...detail});if(!passed)throw Error(\"A0 review failed: \"+id+\" \"+JSON.stringify(detail));}\n  function matchPin(checks,id,body,p){const got=pin(body);for(const k of [\"blob\",\"sha256\",\"bytes\"])assert(checks,id+\".\"+k,got[k]===p[k],{expected:p[k],actual:got[k]});return got;}\n  function decode(rec){if(rec.encoding!==\"zlib+base64\")throw Error(\"encoding\");const a=inflate(base64decode(rec.data),rec.bytes);const body=utf8decode(a);if(utf8(body).length!==a.length||sha256(utf8(body))!==sha256(a))throw Error(\"UTF-8 roundtrip\");return {body,pin:pin(a)};}\n  return {utf8,utf8decode,base64decode,inflate,sha256,sha1,git,pin,stable,equal,assert,matchPin,decode};\n}",
  "codec_functions": {
    "DataUtf8Function": "function(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<128?1:c<2048?2:c<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=55296&&c<=57343)c=65533;if(c<128)a[i++]=c;else if(c<2048){a[i++]=192|(c>>>6);a[i++]=128|(c&63);}else if(c<65536){a[i++]=224|(c>>>12);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}else{a[i++]=240|(c>>>18);a[i++]=128|((c>>>12)&63);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}}return a;}",
    "DataUtf8DecodeFunction": "function(a){let s=\"\";for(let i=0;i<a.length;){let b=a[i++],cp;if(b<128)cp=b;else if(b<224){cp=((b&31)<<6)|(a[i++]&63);}else if(b<240){cp=((b&15)<<12)|((a[i++]&63)<<6)|(a[i++]&63);}else{cp=((b&7)<<18)|((a[i++]&63)<<12)|((a[i++]&63)<<6)|(a[i++]&63);}s+=String.fromCodePoint(cp);}return s;}",
    "DataBase64DecodeFunction": "function(s){const tab=\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\";s=s.replace(/\\s/g,\"\");if(!/^[A-Za-z0-9+/]*={0,2}$/.test(s)||s.length%4)throw Error(\"base64\");const a=[];let acc=0,n=0;for(const c of s){if(c===\"=\")break;acc=(acc<<6)|tab.indexOf(c);n+=6;if(n>=8){n-=8;a.push((acc>>>n)&255);}}return Uint8Array.from(a);}",
    "DataInflateZlibFunction": "function(a,expected){if(a.length<6||(a[0]&15)!==8||((a[0]*256+a[1])%31)||a[1]&32)throw Error(\"zlib header\");let bp=16,op=0;const out=new Uint8Array(expected);function bits(n){let v=0;for(let i=0;i<n;i++){if(bp>=8*(a.length-4))throw Error(\"read overflow\");v|=((a[bp>>3]>>(bp&7))&1)<<i;bp++;}return v;}function ht(lengths){const counts=new Array(16).fill(0),next=new Array(16).fill(0),maps=Array.from({length:16},()=>new Map());for(const l of lengths){if(l<0||l>15)throw Error(\"length\");counts[l]++;}let c=0;counts[0]=0;for(let l=1;l<=15;l++){c=(c+counts[l-1])<<1;next[l]=c;}for(let sym=0;sym<lengths.length;sym++){const l=lengths[sym];if(!l)continue;let x=next[l]++,rev=0;for(let j=0;j<l;j++)rev=(rev<<1)|((x>>j)&1);maps[l].set(rev,sym);}return maps;}function sym(h){let v=0;for(let l=1;l<=15;l++){v|=bits(1)<<(l-1);if(h[l].has(v))return h[l].get(v);}throw Error(\"huffman\");}function put(b){if(op>=expected)throw Error(\"output overflow\");out[op++]=b;}const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];let final=0;while(!final){final=bits(1);const typ=bits(2);if(typ===0){bp=(bp+7)&~7;const n=bits(16),nn=bits(16);if((n^nn)!==65535)throw Error(\"stored size\");for(let i=0;i<n;i++)put(bits(8));continue;}let h,d;if(typ===1){h=ht(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));d=ht(new Array(32).fill(5));}else if(typ===2){const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=new Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=bits(3);const ch=ht(cl),ls=[];while(ls.length<nl+nd){const v=sym(ch);if(v<16)ls.push(v);else{let count,val=0;if(v===16){if(!ls.length)throw Error(\"repeat\");count=bits(2)+3;val=ls[ls.length-1];}else if(v===17)count=bits(3)+3;else if(v===18)count=bits(7)+11;else throw Error(\"repeat symbol\");while(count--)ls.push(val);if(ls.length>nl+nd)throw Error(\"repeat overflow\");}}h=ht(ls.slice(0,nl));d=ht(ls.slice(nl));}else throw Error(\"reserved\");while(true){const v=sym(h);if(v<256)put(v);else if(v===256)break;else{const j=v-257;if(j<0||j>=lb.length)throw Error(\"length symbol\");const n=lb[j]+bits(le[j]),di=sym(d);if(di>=db.length)throw Error(\"distance symbol\");const dist=db[di]+bits(de[di]);if(dist>op)throw Error(\"distance\");for(let i=0;i<n;i++)put(out[op-dist]);}}}if(op!==expected||Math.ceil(bp/8)!==a.length-4)throw Error(\"size/trailing\");let s1=1,s2=0;for(let i=0;i<out.length;i++){s1=(s1+out[i])%65521;s2=(s2+s1)%65521;}const ad=((a[a.length-4]<<24)|(a[a.length-3]<<16)|(a[a.length-2]<<8)|a[a.length-1])>>>0;if((((s2<<16)|s1)>>>0)!==ad)throw Error(\"adler\");return out;}",
    "DataSha256BytesFunction": "function sha256(s){const a=Array.from(s),n=a.length;const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\");}",
    "DataSha256BytesFastFunction": "function sha256(s){const n=s.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(s);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(8*i))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(8*i))&255;const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\");}",
    "DataSha1BytesFunction": "function(bytes){\n const n=bytes.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(bytes);a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(i*8))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(i*8))&255;\n let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,k)=>(x<<k)|(x>>>(32-k));\n for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let i=0;i<16;i++)w[i]=((a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;let[h0,h1,h2,h3,h4]=H;for(let i=0;i<80;i++){let f,k;if(i<20){f=(h1&h2)|(~h1&h3);k=0x5a827999;}else if(i<40){f=h1^h2^h3;k=0x6ed9eba1;}else if(i<60){f=(h1&h2)|(h1&h3)|(h2&h3);k=0x8f1bbcdc;}else{f=h1^h2^h3;k=0xca62c1d6;}const t=(rol(h0,5)+f+h4+k+w[i])>>>0;h4=h3;h3=h2;h2=rol(h1,30)>>>0;h1=h0;h0=t;}H=H.map((x,i)=>(x+[h0,h1,h2,h3,h4][i])>>>0);}\n return H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\");\n}",
    "Gate10GitTextPinFunction": "function(raw){const F=k=>Function(\"return (\"+load(k)+\")\")(),utf8=F(\"DataUtf8Function\"),b=utf8(raw),h=utf8(\"blob \"+b.length+\"\\0\"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F(\"DataSha1BytesFunction\")(all),sha256:F(\"DataSha256BytesFastFunction\")(b),bytes:b.length,mode:292};}",
    "DataBase64EncodeFunction": "function(a){const tab=\"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/\",parts=[];let s=\"\";for(let i=0;i<a.length;i+=3){const x=(a[i]<<16)|((a[i+1]||0)<<8)|(a[i+2]||0);s+=tab[(x>>>18)&63]+tab[(x>>>12)&63]+(i+1<a.length?tab[(x>>>6)&63]:\"=\")+(i+2<a.length?tab[x&63]:\"=\");if(s.length>=8192){parts.push(s);s=\"\";}}parts.push(s);return parts.join(\"\");}",
    "DataZlibStoredEncodeFunction": "function(a){const n=a.length,k=Math.max(1,Math.ceil(n/65535)),out=new Uint8Array(2+n+5*k+4);out[0]=120;out[1]=1;let p=2,s1=1,s2=0;for(let j=0;j<k;j++){const start=j*65535,len=Math.min(65535,n-start);out[p++]=j===k-1?1:0;out[p++]=len&255;out[p++]=len>>>8;out[p++]=(~len)&255;out[p++]=((~len)>>>8)&255;out.set(a.slice(start,start+len),p);p+=len;}for(const b of a){s1=(s1+b)%65521;s2=(s2+s1)%65521;}const sum=((s2<<16)|s1)>>>0;out[p++]=sum>>>24;out[p++]=(sum>>>16)&255;out[p++]=(sum>>>8)&255;out[p++]=sum&255;if(p!==out.length)throw Error(\"length\");return out;}"
  },
  "codec_authority": {
    "blob": "c730c21af7cff9de7ddbd667d6105909d6e1e3d0",
    "sha256": "61f7d7ab76d8f29177d16451b1520c34011e98013debde6fbe7c5d70a397cec3",
    "bytes": 11407
  },
  "inputs": {
    "current_artifacts": [
      {
        "name": "Intake",
        "pin": {
          "blob": "aadd1275fc8fe7af99f4262ecdec2e70470d923c",
          "sha256": "5b9af33c5e5b0919a878b8ec9328fb53b5508888d6c17386f38a8583fe2de2d1",
          "bytes": 9775
        }
      },
      {
        "name": "APIs",
        "pin": {
          "blob": "8600a0cc7921ef61e6c4b5e7cb174e406e26fe3c",
          "sha256": "9c9ede8b1c250c389df2df03ff6399f37c131b4abbb0eaa39d8f8fdbcfff626b",
          "bytes": 604356
        }
      },
      {
        "name": "AuthorAudit",
        "pin": {
          "blob": "6889d7c35dad3fcaf0a530a71fb1f5969a14880f",
          "sha256": "228b547ebb3c60d53660d25ebf9c2bdccdcae3e909acc372f0e9dc5b45acbec4",
          "bytes": 502713
        }
      },
      {
        "name": "AuthorHelpers",
        "pin": {
          "blob": "f7a48f6d9fbf1dd9793dc4bad9dd663e549fc06a",
          "sha256": "b53fb518c75a0878fcb4dcbad06980f0bad9f6197110b3e5d65a875af7c169ee",
          "bytes": 49985
        }
      },
      {
        "name": "LastPairsSource",
        "pin": {
          "blob": "f09e60b5dad8e049050bbaba8845453a9c633521",
          "sha256": "51351e7ea7e254df6cd8a50819824b9eb018b17b92511227f692a5a923ccf536",
          "bytes": 7804
        }
      },
      {
        "name": "FiniteSource",
        "pin": {
          "blob": "8b35a76512f787dac07c81119f9f93fa5b1d8d69",
          "sha256": "4f6ee126ec2d74a5909ae01f7f18fbe6bf31bbe8c969aebb3b9d2e55fb9ceed5",
          "bytes": 131276
        }
      },
      {
        "name": "CatalogueSource",
        "pin": {
          "blob": "24f86e7cccbe0dfa6aae55514456ae1977ec7afe",
          "sha256": "a3c5d2457966003c3122f8b946fb73dd185824dee34f5b90f3906589e390c105",
          "bytes": 10522
        }
      },
      {
        "name": "ActualSource",
        "pin": {
          "blob": "3d760f033cb37ba40e2e3b51c4d2b32b3de20824",
          "sha256": "a20b4f61050a1e8f92f650c8469873dc0fcde6b07687fdf4fe55c4c0fba9bb81",
          "bytes": 39794
        }
      }
    ],
    "required_source_bodies": [
      {
        "blob": "25d5d5e79611d8c976c4ed6429c1de966c419e00",
        "sha256": "caa2ea87484531df722221af59812923f635f0a7cb82fc82110015df5c84e5ea",
        "bytes": 20849
      },
      {
        "blob": "0e6940925d04ed18948f7160d24cac93754ea4ca",
        "sha256": "f60800f98e4a61bcae518796be93d9b3c0ddd39626f1bd9d1d9acd751efdd352",
        "bytes": 25357
      },
      {
        "blob": "1d45a5238c7ba3237eb0077967f964efa7058f69",
        "sha256": "3623b348ed4e8a10e696aef76c3cdcd04c326f49614389903c68f67694ed229a",
        "bytes": 26283
      },
      {
        "blob": "c071cc078e51681b6acb0570912591eabf139469",
        "sha256": "d7efe43f97395a366c0607c665dd2274ec9af0dd29ac020b21b4e1e826a2cf97",
        "bytes": 16120
      },
      {
        "blob": "52908eec23fb8458c7b9a78ecfea63e6efa2f3d2",
        "sha256": "3c2233905dd244d216c3d0db8dd5a998515e62112e2d3a8f21c20f587a9fc7b2",
        "bytes": 11409
      },
      {
        "blob": "cf70665f767df1773d8a44469924d3dfe3f4e2c8",
        "sha256": "5126bcbd26c44bf3849f487fe31df8469b6d34de939740313377fb87fc94b527",
        "bytes": 16559
      },
      {
        "blob": "3d760f033cb37ba40e2e3b51c4d2b32b3de20824",
        "sha256": "a20b4f61050a1e8f92f650c8469873dc0fcde6b07687fdf4fe55c4c0fba9bb81",
        "bytes": 39794
      },
      {
        "blob": "24f86e7cccbe0dfa6aae55514456ae1977ec7afe",
        "sha256": "a3c5d2457966003c3122f8b946fb73dd185824dee34f5b90f3906589e390c105",
        "bytes": 10522
      },
      {
        "blob": "8b35a76512f787dac07c81119f9f93fa5b1d8d69",
        "sha256": "4f6ee126ec2d74a5909ae01f7f18fbe6bf31bbe8c969aebb3b9d2e55fb9ceed5",
        "bytes": 131276
      },
      {
        "blob": "89b7a058fe37ead5a25ef9b955d0065a8392ba04",
        "sha256": "cde85acca064b5caa4df853fb24d4ddc1eb949402135fbf2e6ae4abac36ca28b",
        "bytes": 37361
      },
      {
        "blob": "645821939f4502caa3e745eae9023e9305ac4385",
        "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
        "bytes": 84595
      },
      {
        "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
        "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
        "bytes": 2962
      },
      {
        "blob": "80b9b97ad6e4765f86c5d5605f2adf9e52fcf658",
        "sha256": "c33b447963864ff95b13bdf42e2812eb9f5f19c975781b3b04b3a89718a9e965",
        "bytes": 11887
      },
      {
        "blob": "bc7571da754d90707b47cf2fe33ec03d75b0b1a0",
        "sha256": "91dc215beb95e1286bb40df131740dd7188dd9983759953449626535393283b6",
        "bytes": 17952
      },
      {
        "blob": "6be19c3b3a51486ec261df70861b2d44c02fb98b",
        "sha256": "c414485968092d05559f6ffd8496c1045a4dbabbac4d0f568a09bd840444b755",
        "bytes": 8182
      },
      {
        "blob": "f3003463f6f1cea60df0c438329863ed4b27c051",
        "sha256": "a2505370fa6f3c3de995f649b5b21163127f12efcddc2bdecd67186bf45dcfc8",
        "bytes": 41391
      },
      {
        "blob": "d4d532009f9ccfc6a48dc00c82c849af3c785738",
        "sha256": "6b89da1b1249f3d2badb1dbdcba58205742d31960e997aeff43d736958f3fe7d",
        "bytes": 51728
      },
      {
        "blob": "d1824c8682be9075000c360139e6a9971283a911",
        "sha256": "f2a6ce377e2458317cf84d2ab663224ff81977641c98d0f3307a7df63a46dee0",
        "bytes": 149111
      },
      {
        "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
        "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
        "bytes": 76077
      },
      {
        "blob": "03c042ec9561f78b7723307ddc27fc807fbc695f",
        "sha256": "6231e432611366cef5594ef73c1108374586c1bee1ad293a99bfd70340f28b0d",
        "bytes": 24807
      },
      {
        "blob": "71c6e999e146ea7cd778e33a8cfa60a9e27a065f",
        "sha256": "da1aa60443740381ea5b78a3a6e10419c7681b917c394a537b6e1da26fdd9f82",
        "bytes": 17075
      },
      {
        "blob": "0055bb49db8436ecab50b9efe6825439a12dcb39",
        "sha256": "5e41d042f3e0679d099a9e787fb395c017fba892d272d509471bb410bc0c496c",
        "bytes": 11576
      },
      {
        "blob": "f09e60b5dad8e049050bbaba8845453a9c633521",
        "sha256": "51351e7ea7e254df6cd8a50819824b9eb018b17b92511227f692a5a923ccf536",
        "bytes": 7804
      },
      {
        "blob": "c0b5043a1d1a264b0a295c36546b3297b1d5503f",
        "sha256": "e37b2800f02a16076ef14ac8ee13cfec6b21133246808bf21bb6ae3925990a9c",
        "bytes": 12610
      },
      {
        "blob": "1c64584375664f4e71a712521c0a3a875d93feb0",
        "sha256": "8b6ce880206499266a0738ebf6eaa1370d1b822ed84f9b05ba23bae2c882cc78",
        "bytes": 15480
      },
      {
        "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
        "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "bytes": 218799
      },
      {
        "blob": "184ab69243849aff1ccc1cf83d5f2e69abb19f5d",
        "sha256": "8bcda9bd08518591b79c05323dac515eed865c9fded8334851c2eedf855d8271",
        "bytes": 5027
      },
      {
        "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
        "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
        "bytes": 12661
      },
      {
        "blob": "0d9ed78cb9e12252b4e6564e61e362d4a36b5f81",
        "sha256": "67810ebba4444aaa82bfe4824fe761ab39bcbecc2586c7f31cfe045c99810ea8",
        "bytes": 7688
      },
      {
        "blob": "81b4aa1677282a13aea40acec8a3209b0664ba31",
        "sha256": "b999af4fce6bebefbc517522d2d6489c43b74626fef3ba6bdb388e6e39a83453",
        "bytes": 8542
      },
      {
        "blob": "ad2f0d745b82ac796e7008894254f753ee396817",
        "sha256": "2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9",
        "bytes": 7753
      },
      {
        "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
        "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
        "bytes": 6941
      }
    ],
    "old_pair": {
      "blob": "0055bb49db8436ecab50b9efe6825439a12dcb39",
      "sha256": "5e41d042f3e0679d099a9e787fb395c017fba892d272d509471bb410bc0c496c",
      "bytes": 11576
    },
    "old_small_finite": {
      "blob": "d1824c8682be9075000c360139e6a9971283a911",
      "sha256": "f2a6ce377e2458317cf84d2ab663224ff81977641c98d0f3307a7df63a46dee0",
      "bytes": 149111
    },
    "old_base_finite": {
      "blob": "645821939f4502caa3e745eae9023e9305ac4385",
      "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
      "bytes": 84595
    },
    "old_pair_API_package": {
      "blob": "674d87f51fad82f546425f4ac9a1d77143175464",
      "sha256": "31edf0118451899cc24ebfa144de8ce99b38cae0d835525629fa2fee296965fc",
      "bytes": 139101
    },
    "accepted_metadata": {
      "blob": "41f486571bc01162ae0bc91e044fa1387282fc97",
      "sha256": "ebbac0d3a4f7542abb37248d28531f1dc67a7edbf0adc148624bc6f4d6507338",
      "bytes": 300724
    },
    "prior_authorities": [
      {
        "name": "Cap1471_SmallPairs_ReturnFinite",
        "pin": {
          "blob": "5a6bac966f05360d73da17115b6319c69ae84261",
          "sha256": "6c7a033b989975e0f1d1de26d8751e1a9ef215a7aa39c271380532668d6390f7",
          "bytes": 6776
        }
      },
      {
        "name": "Root881_SmallReturnActual_Catalogue",
        "pin": {
          "blob": "0d2bc81870958a72340c0fbd78b072d95051e209",
          "sha256": "b71178f7324b756232fff153f225cd0a80fe6b1b13e2190209c13e806d98d923",
          "bytes": 4664,
          "mode": 292
        }
      },
      {
        "name": "Cap873_SixHeadActual",
        "pin": {
          "blob": "8295b556114704ea86da980ccdad935aafc629ad",
          "sha256": "94dc5594630d8ec83fb5bec086e0105bbd0d08fc343e3de910cb76359ed981c7",
          "bytes": 7774,
          "mode": 292
        }
      },
      {
        "name": "Cap1014_FourteenFinite_Interface",
        "pin": {
          "blob": "c049022c72d709c30ec1d13b3e1e236f0fcb0843",
          "sha256": "4ad1f69ba9485f287924a61af4f0751eb32ff158205c3b294be9b5507b04597f",
          "bytes": 10265
        }
      },
      {
        "name": "Root_Catalogue_Count_Correction",
        "pin": {
          "blob": "08e9685f546f5b3016dd3144ec5911264102a650",
          "sha256": "9a0eae8f7541852fbebf9ec6af3725ed0c4c0554169f4b24cbe1d33493b3278a",
          "bytes": 3180,
          "mode": 292
        }
      }
    ]
  },
  "functions": {
    "source_parser": "function gapOneParser(texts,old,base){\n const declarations=s=>{\n  const starts=[...s.matchAll(/^(?:(?:private|protected)\\s+)?(?:theorem|def|abbrev|instance|structure)\\b[^\\n]*/gm)];\n  const commands=[...s.matchAll(/^(namespace|end)\\s+([A-Za-z0-9_.]+)\\s*$/gm)];\n  return starts.map((m,i)=>{\n   const stack=[];for(const c of commands){if(c.index>=m.index)break;if(c[1]===\"namespace\")stack.push(c[2]);else{if(!stack.length||stack[stack.length-1]!==c[2])throw Error(\"namespace mismatch \"+c[0]);stack.pop();}}\n   const q=m[0].match(/^(?:(?:private|protected)\\s+)?(theorem|def|abbrev|instance|structure)\\s+([A-Za-z][A-Za-z0-9_']*)/);\n   if(!q)throw Error(\"unnamed declaration \"+m[0]);\n   const end=i+1<starts.length?starts[i+1].index:s.length,raw=s.slice(m.index,end);\n   return{kind:q[1],name:q[2],namespace:stack.join(\".\"),scope:stack.slice(1).join(\".\"),start:m.index,end,text:raw,clean:raw.split(/\\n(?:\\/--|\\/-!|#print|end |namespace )/)[0].trim()};\n  });\n };\n const literal=s=>{\n  const t=s.match(/\\d+|\\[|\\]|⟨|⟩|,/g)||[];\n  if(t.join(\"\")!==s.replace(/\\s/g,\"\"))throw Error(\"nonliteral \"+s.slice(0,80));\n  let i=0;const read=()=>{const a=t[i++];if(/^\\d+$/.test(a||\"\"))return Number(a);const z=a===\"[\"?\"]\":a===\"⟨\"?\"⟩\":null;if(!z)throw Error(\"token \"+a);const r=[];if(t[i]===z){i++;return r;}while(true){r.push(read());const c=t[i++];if(c===z)return r;if(c!==\",\")throw Error(\"separator \"+c);}};const r=read();if(i!==t.length)throw Error(\"literal suffix\");return r;\n };\n const clauses=s=>[...s.matchAll(/(?:^|\\n)\\s*\\|\\s*([^=\\n]+?)\\s*=>\\s*([\\s\\S]*?)(?=\\n\\s*\\||$)/g)].map(m=>({key:m[1].replace(/\\s/g,\"\"),value:m[2].trim()}));\n const ds=texts.map(declarations),one=(i,scope,name)=>{const r=ds[i].filter(x=>x.scope===scope&&x.name===name);if(r.length!==1)throw Error(\"declaration \"+i+\"/\"+scope+\"/\"+name);return r[0];};\n const maps=(i,scope,name)=>Object.fromEntries(clauses(one(i,scope,name).clean).map(x=>[x.key,literal(x.value)]));\n const pairs={heads:maps(0,\"\",\"targetHead\"),seconds:maps(0,\"\",\"targetSecond\"),choices:maps(0,\"\",\"choices\")};\n const extra=maps(1,\"Extended\",\"extra\"),extraInitial=maps(1,\"Extended\",\"extraInitial\"),levels={};\n const lc=clauses(one(1,\"Extended\",\"level\").clean);\n for(const c of lc){if(c.key===\"k,0\"){if(c.value!==\"[start k]\")throw Error(\"initial\");continue;}if(c.key===\"_,_\"){if(c.value!==\"[]\")throw Error(\"default\");continue;}if(!/^[0-3],[1-3]$/.test(c.key)||levels[c.key])throw Error(\"level key \"+c.key);levels[c.key]=literal(c.value);}\n const rows={},initial={};for(let k=0;k<4;k++){rows[k]=extra[k].concat(old.older[9],old.baseSpec[5]);initial[k]=extraInitial[k].concat(old.initial[9],old.baseInitial[5]);}\n const certs=[],baseCerts=[];\n for(const d of ds[1].filter(x=>x.scope===\"Extended\"&&/^row_/.test(x.name))){\n  const m=d.clean.match(/^private theorem row_(\\d+)_(\\d+)_(step|return)_(\\d+)\\s*:\\s*Certificate\\s+\\(rows\\s+(\\d+)\\)\\s+(\\d+)\\s+(\\d+)\\s+([\\s\\S]+?)\\s+(\\(level\\s+\\d+\\s+\\d+\\)|\\[\\])\\s*:=\\s*by\\s+decide \\+kernel$/);\n  if(!m)throw Error(\"new certificate \"+d.name);\n  certs.push({name:d.name,k:+m[1],n:+m[2],type:m[3],idx:+m[4],K:+m[5],column:+m[6],wanted:+m[7],state:literal(m[8]),next:m[9]===\"[]\"?null:m[9].match(/\\d+/g).map(Number),start:d.start,end:d.end});\n }\n for(const d of ds[1].filter(x=>x.scope===\"BaseOther\"&&/^row_/.test(x.name))){\n  const m=d.clean.match(/^private theorem row_(\\d+)_(\\d+)_(\\d+)\\s*:\\s*Certificate\\s+\\(spec\\s+(\\d+)\\)\\s+(\\d+)\\s+(\\d+)\\s+([\\s\\S]+?)\\s+\\(level\\s+(\\d+)\\s+(\\d+)\\)\\s*:=\\s*by\\s+decide \\+kernel$/);\n  if(!m)throw Error(\"base certificate \"+d.name);\n  baseCerts.push({name:d.name,j:+m[1],n:+m[2],idx:+m[3],J:+m[4],column:+m[5],wanted:+m[6],state:literal(m[7]),next:[+m[8],+m[9]]});\n }\n return{declarations:ds,pairs,extra,extraInitial,rows,initial,levels,levelClauseCount:lc.length,certs,baseCerts,base};\n}",
    "old_source_parser": "function smallSourceParser(pairText,finiteText,baseText){\n const declarations=text=>{\n  const starts=[...text.matchAll(/^(?:(?:private|protected)\\s+)?(?:theorem|def|abbrev|instance|structure)\\b[^\\n]*/gm)];\n  return starts.map((m,i)=>{const raw=text.slice(m.index,i+1<starts.length?starts[i+1].index:text.length);const n=m[0].match(/^(?:(?:private|protected)\\s+)?(theorem|def|abbrev|instance|structure)\\s+([A-Za-z][A-Za-z0-9_']*)/);\n   return{kind:n?n[1]:\"instance\",name:n?n[2]:\"instance@\"+m.index,start:m.index,end:i+1<starts.length?starts[i+1].index:text.length,text:raw,clean:raw.split(/\\n(?:\\/--|\\/-!|#print|end )/)[0].trim()};});\n };\n const literal=s=>{\n  const t=s.match(/\\d+|\\[|\\]|⟨|⟩|,/g)||[];if(t.join(\"\")!==s.replace(/\\s/g,\"\"))throw Error(\"nonliteral: \"+s.slice(0,80));\n  let i=0;const read=()=>{const a=t[i++];if(/^\\d+$/.test(a||\"\"))return Number(a);const close=a===\"[\"?\"]\":a===\"⟨\"?\"⟩\":null;if(!close)throw Error(\"literal token \"+a);const out=[];if(t[i]===close){i++;return out;}while(true){out.push(read());const z=t[i++];if(z===close)return out;if(z!==\",\")throw Error(\"literal separator \"+z);}};const out=read();if(i!==t.length)throw Error(\"literal suffix\");return out;\n };\n const clauses=text=>[...text.matchAll(/(?:^|\\n)\\s*\\|\\s*([^=\\n]+?)\\s*=>\\s*([\\s\\S]*?)(?=\\n\\s*\\||$)/g)].map(m=>({key:m[1].replace(/\\s/g,\"\"),value:m[2].trim()}));\n const PD=declarations(pairText),FD=declarations(finiteText),BD=declarations(baseText),by=(ds,n)=>{const a=ds.filter(x=>x.name===n);if(a.length!==1)throw Error(\"declaration \"+n+\" count \"+a.length);return a[0];};\n const matchMap=(ds,n)=>Object.fromEntries(clauses(by(ds,n).clean).map(x=>[x.key,literal(x.value)]));\n const pairs={heads:matchMap(PD,\"targetHead\"),seconds:matchMap(PD,\"targetSecond\"),choices:matchMap(PD,\"choices\")};\n const older=matchMap(FD,\"older\"),initial=matchMap(FD,\"olderInitial\"),heads=matchMap(FD,\"oldestHead\"),seconds=matchMap(FD,\"oldestSecond\");\n const baseSpec=matchMap(BD,\"spec\"),baseInitial=matchMap(BD,\"initial\");\n const lc=clauses(by(FD,\"level\").clean),levels={};\n for(const c of lc){if(c.key===\"j,k,0\"){if(c.value!==\"[start j k]\")throw Error(\"level initial\");continue;}if(c.key===\"_,_,_\"){if(c.value!==\"[]\")throw Error(\"level default\");continue;}if(!/^(1|5),\\d+,[1-5]$/.test(c.key)||levels[c.key])throw Error(\"level clause \"+c.key);levels[c.key]=literal(c.value);}\n const certs=[];\n for(const d of FD.filter(x=>/^row_/.test(x.name))){\n  const m=d.clean.match(/^private theorem row_(\\d+)_(\\d+)_(\\d+)_(step|return)_(\\d+)\\s*:\\s*FilteredCertificate\\s+(\\d+)\\s+(\\d+)\\s+(\\d+)\\s+(\\d+)\\s+([\\s\\S]+?)\\s+(\\(level\\s+\\d+\\s+\\d+\\s+\\d+\\)|\\[\\])\\s*:=\\s*by\\s+decide \\+kernel$/);\n  if(!m)throw Error(\"certificate parse \"+d.name);\n  const [j,k,n,idx,J,K,column,wanted]=[m[1],m[2],m[3],m[5],m[6],m[7],m[8],m[9]].map(Number);\n  const next=m[11]===\"[]\"?null:m[11].match(/\\d+/g).map(Number);\n  certs.push({name:d.name,j,k,n,type:m[4],idx,J,K,column,wanted,state:literal(m[10]),next,start:d.start,end:d.end});\n }\n return{pairs,older,initial,heads,seconds,baseSpec,baseInitial,levels,levelClauseCount:lc.length,certs,pairDeclarations:PD,finiteDeclarations:FD};\n}",
    "old_base_parser": "function parseFiniteSource(source){\n const ws=s=>s.replace(/\\s/g,\"\");\n function literal(txt){\n   let p=0;function skip(){while(/\\s/.test(txt[p]||\"\")&&p<txt.length)p++;}\n   function value(){skip();const ch=txt[p];if(ch===\"[\"||ch===\"⟨\"){const end=ch===\"[\"?\"]\":\"⟩\";p++;const out=[];skip();if(txt[p]===end){p++;return out;}for(;;){out.push(value());skip();if(txt[p]===end){p++;return out;}if(txt[p++]!==\",\")throw Error(\"literal comma \"+p+\" in \"+txt.slice(0,100));}}const m=/^\\d+/.exec(txt.slice(p));if(!m)throw Error(\"literal token \"+p+\" in \"+txt.slice(0,100));p+=m[0].length;return Number(m[0]);}\n   const v=value();skip();if(p!==txt.length)throw Error(\"literal tail \"+txt.slice(p));return v;\n }\n const specText=source.slice(source.indexOf(\"def spec\"),source.indexOf(\"def initial\"));\n const initialText=source.slice(source.indexOf(\"def initial\"),source.indexOf(\"def level\"));\n const levelText=source.slice(source.indexOf(\"def level\"),source.indexOf(\"private theorem\"));\n function alternatives(text){return [...text.matchAll(/^\\s*\\|\\s*([^=\\n]+)=>\\s*([\\s\\S]*?)(?=^\\s*\\||$(?![\\s\\S]))/gm)].map(m=>({lhs:ws(m[1]),rhs:m[2].trim()}));}\n const sc=alternatives(specText),ic=alternatives(initialText),lc=alternatives(levelText);\n if(sc.length!==7||ic.length!==7)throw Error(\"selector case counts\");\n const spec=[],initial=[],levels=Array.from({length:6},()=>Array.from({length:7},()=>[]));\n for(let j=0;j<6;j++){if(sc[j].lhs!==String(j)||ic[j].lhs!==String(j))throw Error(\"case order\");spec[j]=literal(sc[j].rhs);initial[j]=literal(ic[j].rhs);levels[j][0]=[initial[j]];}\n if(sc[6].lhs!==\"_\"||sc[6].rhs!==\"[]\"||ic[6].lhs!==\"_\"||ic[6].rhs!==\"[]\")throw Error(\"fallback\");\n if(lc[0].lhs!==\"j,0\"||ws(lc[0].rhs)!==\"[initialj]\"||lc.at(-1).lhs!==\"_,_\"||lc.at(-1).rhs!==\"[]\")throw Error(\"level skeleton\");\n const seen=new Set();for(const cl of lc.slice(1,-1)){const ij=cl.lhs.match(/^([0-5]),([1-6])$/);if(!ij||seen.has(cl.lhs))throw Error(\"level alt \"+cl.lhs);seen.add(cl.lhs);levels[+ij[1]][+ij[2]]=literal(cl.rhs);}\n const starts=[...source.matchAll(/^(?:(?:private )?theorem|def) [A-Za-z_][A-Za-z_0-9]*/gm)];\n const declarations=starts.map((m,i)=>({name:m[0].split(\" \").at(-1),kind:m[0].includes(\"theorem\")?\"theorem\":\"def\",private:m[0].startsWith(\"private \"),start:m.index,body:source.slice(m.index,starts[i+1]?.index??source.indexOf(\"#print\",m.index)).trim()}));\n const rows=declarations.filter(d=>/^row_/.test(d.name)).map(d=>{\n const m=d.body.match(/^private theorem row_(\\d+)_(\\d+)_(\\d+) :\\s*Certificate \\(spec (\\d+)\\) (\\d+) (\\d+) (\\[[\\s\\S]*?\\]) (\\(level (\\d+) (\\d+)\\)|\\[\\]) := by\\s*decide \\+kernel$/);\n if(!m)throw Error(\"row grammar \"+d.name);\n return {...d,j:+m[1],n:+m[2],ordinal:+m[3],spec:+m[4],column:+m[5],wanted:+m[6],state:literal(m[7]),target:m[8]===\"[]\"?null:[+m[9],+m[10]]};\n });\n return {spec,initial,levels,explicitLevelClauses:lc.slice(1,-1).map(x=>x.lhs),declarations,rows,coverage:{specClauses:sc.length,initialClauses:ic.length,levelClauses:lc.length}};\n}",
    "binding": "function gapBindingAudit(H,bodies,intake,P,A,mdRaw,p,oldPairPackage){\n const md=JSON.parse(mdRaw); const checks=[],ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence});\n const p3=x=>({blob:x.blob,sha256:x.sha256,bytes:x.bytes}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const clean=s=>s.split(/\\n(?:\\/--|\\/-!|#print|end |namespace )/)[0].trim();\n const imports=s=>[...s.matchAll(/^import\\s+(.+)$/gm)].map(x=>x[1].trim()),prints=s=>[...s.matchAll(/^#print axioms\\s+(.+)$/gm)].map(x=>x[1].trim());\n const allApis=[...P.defining_apis],apiIds=new Set(allApis.map(x=>x.source.blob+\":\"+x.span.start));\n for(const x of oldPairPackage.api_bindings)if(!apiIds.has(x.source.blob+\":\"+x.span.start)){allApis.push({...x,supplemental_prior_exact_binding:true});apiIds.add(x.source.blob+\":\"+x.span.start);}\n const seen=new Set(),bindingRecords=[];\n for(const x of allApis){\n  const s=bodies[x.source.blob];\n  if(!seen.has(x.source.blob)){ck(\"api.full_source.\"+x.source.blob,typeof s===\"string\"&&eq(H.pin(s),p3(x.source)),{source:p3(x.source),cached_full_source:true});seen.add(x.source.blob);}\n  const t=x.span.text;\n  ck(\"api.exact_span.\"+x.source.blob+\".\"+x.name,typeof s===\"string\"&&s.slice(x.span.start,x.span.end)===t&&eq(H.pin(t),p3(x.pin)),{name:x.name,source:p3(x.source),span:p3(x.pin),start:x.span.start,end:x.span.end,supplemental:!!x.supplemental_prior_exact_binding});\n  bindingRecords.push({name:x.name,source:p3(x.source),span:p3(x.pin),start:x.span.start,end:x.span.end,supplemental:!!x.supplemental_prior_exact_binding});\n }\n let sourceBytes=0,endpointCount=0;\n for(let i=0;i<intake.modules.length;i++){\n  const x=intake.modules[i],s=bodies[x.source.blob],decl=p.declarations[i],auth=P.candidate_declarations[i];\n  ck(\"candidate.source.\"+x.module,eq(H.pin(s),p3(x.source))&&eq(x.source,auth.source),p3(x.source));\n  ck(\"candidate.imports_prints.\"+x.module,eq(imports(s),x.imports)&&eq(prints(s),x.prints),{imports:imports(s),prints:prints(s)});\n  ck(\"candidate.options_holes.\"+x.module,eq([...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),[\"autoImplicit false\",\"Elab.async false\",\"maxRecDepth 100000\",\"maxHeartbeats 4000000\"])&&!/\\b(?:sorry|admit|native_decide|unsafe)\\b|^axiom\\s/m.test(s),{strict_options_retained:true});\n  ck(\"candidate.complete_inventory.\"+x.module,decl.length===auth.declarations.length&&eq(decl.map(d=>[d.name,d.scope]),auth.declarations.map(d=>[d.name,d.namespace_scope||\"\"])),{declarations:decl.length});\n  for(const d of auth.declarations){\n   const own=decl.find(q=>q.name===d.name&&q.scope===(d.namespace_scope||\"\"));\n   ck(\"candidate.declaration.\"+x.module+\".\"+(d.namespace_scope?d.namespace_scope+\".\":\"\")+d.name,!!own&&own.start===d.span.start&&s.slice(d.span.start,d.span.end)===d.span.text&&clean(d.span.text)===own.clean&&eq(H.pin(d.span.text),p3(d.pin)),{source:x.source.blob,start:d.span.start,end:d.span.end,span:p3(d.pin)});\n  }\n  sourceBytes+=H.pin(s).bytes;endpointCount+=prints(s).length;\n }\n ck(\"aggregate.counts\",sourceBytes===189396&&endpointCount===8&&p.declarations.flat().length===336,{sourceBytes,endpointCount,declarations:p.declarations.flat().length});\n const copied=[];\n for(const [kind,list,index] of [[\"finite\",A.exact_copied_finite_declarations,1],[\"pair\",A.exact_pair_copied_declarations,0],[\"actual\",A.exact_main_copied_declarations,3]]){\n  for(const x of list){\n   const original=bodies[x.source.blob],t=x.complete_declaration||x.text,current=p.declarations[index].filter(d=>d.name===x.name);\n   const present=original&&original.includes(t),same=current.filter(d=>d.clean===clean(t));\n   ck(\"attributed_copy.\"+kind+\".\"+x.name,!!present&&same.length===1&&(!x.span||original.slice(x.span.start,x.span.end)===x.span.text),{original_source:p3(x.source),current_span:H.pin(same[0]?.clean||\"\"),original_span:H.pin(clean(t))});\n   copied.push({kind,name:x.name,source:p3(x.source),span:H.pin(clean(t)),current_scope:same[0]?.scope});\n  }\n }\n for(const x of A.local_case_derivatives){\n  const name=x.declaration.replace(/^small_case_/,\"first_case_\"),old=bodies[\"f3003463f6f1cea60df0c438329863ed4b27c051\"],now=bodies[intake.modules[3].source.blob];\n  ck(\"actual.case_derivative.\"+name,old.includes(x.before)&&now.includes(x.after)&&p.declarations[3].find(d=>d.name===name)?.clean===clean(x.after),{before:H.pin(x.before),after:H.pin(x.after),full_changed_body_independently_read:true});\n }\n const cl=A.full_import_closure,map=Object.fromEntries(cl.records.map(x=>[x.module,x]));\n ck(\"closure.metadata_authority\",eq(H.pin(mdRaw),p3(cl.accepted_authority))&&eq(cl.accepted_authority,intake.closure.accepted_authority),{authority:p3(cl.accepted_authority),raw_authority_hash_checked_separately:true});\n let accepted=0,pending=0;\n for(const r of cl.records){\n  if(r.status===\"ACCEPTED_METADATA_REUSED_NO_BINARY_READ\"){\n   accepted++;const m=md.modules[r.module];const pin=m&&{blob:m.source_blob||m.source_record?.blob,sha256:m.source_sha256||m.source_record?.sha256,bytes:m.source_bytes||m.source_record?.bytes};\n   ck(\"closure.accepted.\"+r.module,!!m&&eq(p3(r.source),pin)&&eq(r.imports,m.imports),{source:p3(r.source),imports:r.imports,old_binary_read:false});\n  }else{\n   pending++;const s=bodies[r.source.blob];\n   ck(\"closure.pending_current.\"+r.module,r.status===\"SOURCE_ONLY_STRICT_PENDING\"&&typeof s===\"string\"&&eq(H.pin(s),p3(r.source))&&eq(imports(s),r.imports)&&!md.modules[r.module],{source:p3(r.source),imports:r.imports,strict_status_preserved:true});\n  }\n }\n const visited=new Set(),active=new Set(),edges=[],std=[];\n const visit=n=>{if(active.has(n)||!map[n])throw Error(\"missing/cyclic \"+n);if(visited.has(n))return;active.add(n);for(const im of map[n].imports){if(im===\"Std\"||im.startsWith(\"Std.\"))std.push([n,im]);else{edges.push([n,im]);visit(im);}}active.delete(n);visited.add(n);};\n for(const n of cl.roots)visit(n);\n ck(\"closure.exact_nodes\",eq([...visited].sort(),Object.keys(map).sort())&&cl.records.length===162&&accepted===137&&pending===25,{modules:visited.size,accepted,pending});\n ck(\"closure.project_edges\",eq(edges.map(JSON.stringify).sort(),cl.project_edges.map(JSON.stringify).sort())&&edges.length===273,{count:edges.length});\n ck(\"closure.std_edges\",eq(std.map(JSON.stringify).sort(),cl.std_edges.map(JSON.stringify).sort())&&std.length===6,{count:std.length});\n const ord=cl.topological_order,pos=Object.fromEntries(ord.map((n,i)=>[n,i]));\n ck(\"closure.topological_order\",new Set(ord).size===162&&eq([...ord].sort(),Object.keys(map).sort())&&edges.every(([a,b])=>pos[b]<pos[a]),{modules:ord.length});\n ck(\"closure.current_clock\",map[\"P196.Actual196AZeroEarlierClock\"].source.blob===\"25d5d5e79611d8c976c4ed6429c1de966c419e00\",p3(map[\"P196.Actual196AZeroEarlierClock\"].source));\n ck(\"prior.dependency_pending_label_historical\",intake.pending_dependency_packages.qualification.includes(\"strict pending\"),{old_intake_review_pending_labels_historical:true,current_independent_small_pairs_finite_authority:\"Cap1471\"});\n return{checks,defining_apis:bindingRecords,copied_declarations:copied,closure:cl,source_bytes:sourceBytes,endpoints:endpointCount,complete_source_count:seen.size,api_count:allApis.length};\n}",
    "scalar": "function gapPairAudit(p){\n const checks=[],cases=[],ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n let assignments=0,matches=0;\n for(let n=0;n<4;n++){\n  const found=[],A=p.pairs.heads[n],B=p.pairs.seconds[n],choices=p.pairs.choices[n];\n  for(let a=0;a<19;a++)for(let b=0;b<19;b++)for(let r=0;r<2;r++)for(let s=0;s<2;s++){\n   assignments++;const c=Math.floor(a/10),d=Math.floor((b+c)/10),g=Math.floor((a+r)/10);\n   const fit=a>0&&r===Math.floor((b+s)/10)&&(g===0?A+10*c===2*a+r&&B+10*(d+r)===2*b+c+s:A+10*c===a+1&&B+10*(d+1)===a+b+c+r);\n   const direct=a>0&&r===Math.floor((b+s)/10)&&(g===0?A===a%10+(a+r)%10&&B===(b+c)%10+(b+s)%10:A===a%10+1&&B===(b+c)%10+(a+r)%10);\n   if(fit!==direct)throw Error(\"scalar engine disagreement \"+[n,a,b,r,s]);\n   if(fit){found.push({a,b,r,s,g});matches++;}\n  }\n  const actual=[...new Set(found.map(x=>JSON.stringify([x.g,[x.a,x.b]])))].sort(),expected=choices.map(JSON.stringify).sort();\n  ck(\"pair.\"+n+\".all_assignments\",found.every(x=>choices.some(c=>eq(c,[x.g,[x.a,x.b]])))&&eq(actual,expected),{target:[A,B],assignments:1444,antecedents:found.length,choices,independent_mod_digit_agreement:true});\n  const d=p.declarations[0].find(x=>x.name===\"checked_\"+n),expectedBody=`private theorem checked_${n} :\\n    ∀ a b : Fin 19, ∀ r s : Fin 2,\\n      PairFits (targetHead ${n}) (targetSecond ${n}) a.val b.val r.val s.val →\\n      (⟨(a.val+r.val)/10,[a.val,b.val]⟩ : Spec) ∈ choices ${n} := by\\n  decide +kernel`;\n  ck(\"pair.\"+n+\".kernel_literal_domain\",d.clean===expectedBody,{closed_domain:\"Fin19,Fin19,Fin2,Fin2\",source_declaration:d.name});\n  cases.push({n,target:[A,B],choices,found});\n }\n ck(\"pair.all_domains\",assignments===5776&&matches===11,{assignments,antecedents:matches});\n const successorChoices=(target)=>{const n=[0,1,2,3].find(n=>eq([p.pairs.heads[n],p.pairs.seconds[n]],target));if(n===undefined)return null;return p.pairs.choices[n];};\n const branch=(target,trail=[])=>{\n  const next=successorChoices(target);if(!next)return[trail];\n  return next.flatMap(spec=>branch(spec[1],[spec,...trail]));\n };\n const histories=branch([11,5]),normalized=histories.map(JSON.stringify).sort(),declared=[0,1,2,3].map(k=>JSON.stringify(p.extra[k])).sort();\n ck(\"catalogue.all_four_paths\",eq(normalized,declared),{histories:histories.length,nodes:8,internal_nodes:4,edges:7,leaf_depths:histories.map(x=>x.length)});\n for(let k=0;k<4;k++){\n  const h=p.extra[k],init=h.map((r,i)=>{const a=r[1][0],y=i+1<h.length?h[i+1][1][0]:11;return[r[0]===1?a:0,Math.floor(a/10),r[0]===1?1:Math.max(0,y+10*Math.floor(a/10)-2*a)];});\n  ck(\"catalogue.\"+k+\".initial_cells\",eq(init,p.extraInitial[k]),{initial:init});\n  ck(\"catalogue.\"+k+\".canonical_offsets\",h.length===([0,1].includes(k)?2:4)&&h.every((r,i)=>r[0]=== (i===0?1:0)),{relative_times:h.map((r,i)=>-(h.length-i)),relative_widths:h.map((r,i)=>i===0?-1:0),last_target_age:103,oldest_age:103-h.length});\n }\n return{checks,cases,assignments,matches,histories};\n}",
    "finite": "function gapFiniteAudit(p,old,base,literalEngine,balanceEngine){\n const checks=[],records=[],ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence});\n const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),set=xs=>[...new Set(xs.map(JSON.stringify))].sort(),canon=xs=>xs.map(x=>JSON.stringify([x.a,x.y,x.state])).sort();\n const level=(k,n)=>n===0?[p.initial[k]]:p.levels[k+\",\"+n]||[];\n const by={},stats={certificates:0,oldest_inputs:0,direct_nodes:0,balance_nodes:0,direct_bit_choices:0,balance_binary_pairs:0,max_direct_nodes:0,max_row_count:0,max_frontier:0};\n for(const c of p.certs){\n  const rs=p.rows[c.k],from=level(c.k,c.n),next=c.type===\"step\"?level(c.k,c.n+1):[];\n  ck(c.name+\".source_literal\",c.K===c.k&&c.column===c.n+1&&c.wanted===(c.type===\"step\"?9:16)&&eq(c.state,from[c.idx])&&eq(c.next,c.type===\"step\"?[c.k,c.n+1]:null),{k:c.k,n:c.n,index:c.idx,column:c.column,wanted:c.wanted});\n  ck(c.name+\".bounded_shape\",c.state.length===rs.length&&c.state.every(x=>x.length===3&&x[0]>=0&&x[0]<=18&&[0,1].includes(x[1])&&[0,1].includes(x[2]))&&rs.every(x=>[0,1].includes(x[0])&&x[1].length>=1&&x[1].every(a=>a>=0&&a<=18)),{rows:rs.length});\n  const d=literalEngine(rs,c.state,c.column),b=balanceEngine(rs,c.state,c.column),chosen=d.outputs.filter(x=>x.y===c.wanted),expected=new Set(next.map(JSON.stringify));\n  ck(c.name+\".two_independent_engines\",eq(canon(d.outputs),canon(b.outputs)),{direct_outputs:d.outputs.length,balance_outputs:b.outputs.length});\n  ck(c.name+\".exhaustive_certificate\",chosen.every(x=>expected.has(JSON.stringify(x.state))),{oldest_inputs:19,actual_matching_outputs:chosen.length,claimed_next:next.length});\n  by[c.name]=chosen;\n  records.push({...c,matched:chosen,stats_direct:d.stats,stats_balance:b.stats});\n  stats.certificates++;stats.oldest_inputs+=19;stats.direct_nodes+=d.stats.nodes;stats.balance_nodes+=b.stats.nodes;stats.direct_bit_choices+=d.stats.bitChoices;stats.balance_binary_pairs+=b.stats.binaryPairs;stats.max_direct_nodes=Math.max(stats.max_direct_nodes,d.stats.nodes);stats.max_row_count=Math.max(stats.max_row_count,rs.length);\n }\n const summaries=[];\n for(let k=0;k<4;k++){\n  const sizes=[];\n  for(let n=0;n<4;n++){\n   const lev=level(k,n);sizes.push(lev.length);\n   ck(`level.${k}.${n}.shape`,set(lev).length===lev.length&&lev.every(x=>x.length===p.rows[k].length),{states:lev.length,rows:p.rows[k].length});\n   if(n<3){\n    const outs=lev.flatMap((s,idx)=>{const name=`row_${k}_${n}_step_${idx}`;if(!by[name])throw Error(\"missing \"+name);return by[name].map(x=>x.state);});\n    ck(`level.${k}.${n+1}.exact_frontier`,eq(set(outs),set(level(k,n+1))),{from:lev.length,outputs:set(outs).length,claimed:level(k,n+1).length});\n   }\n  }\n  const returns=level(k,3).flatMap((s,idx)=>{const name=`row_${k}_3_return_${idx}`;if(!by[name])throw Error(\"missing \"+name);return by[name];});\n  ck(`level.${k}.return16_empty`,returns.length===0,{third_nine_states:level(k,3).length,returns:returns.length});\n  stats.max_frontier=Math.max(stats.max_frontier,...sizes);\n  const headInitial=p.rows[k].map((r,i)=>{const a=r[1][0],y=i+1<p.rows[k].length?p.rows[k][i+1][1][0]:16;return[r[0]===1?a:0,Math.floor(a/10),r[0]===1?1:Math.max(0,y+10*Math.floor(a/10)-2*a)];});\n  ck(`case.${k}.actual_initial_ports`,eq(headInitial,p.initial[k]),{rows:p.rows[k].length});\n  ck(`case.${k}.old_rows_exact`,eq(p.rows[k].slice(p.extra[k].length),old.older[9].concat(old.baseSpec[5])),{retained_old_rows:old.older[9].length+old.baseSpec[5].length});\n  summaries.push({k,rows:p.rows[k].length,levels:sizes,return16:returns.length});\n }\n for(const c of p.baseCerts){\n  ck(\"reusedBase.\"+c.name,c.j===c.J&&c.column===c.n+1&&c.wanted===9&&eq(c.state,base.levels[c.j][c.n][c.idx])&&eq(c.next,[c.j,c.n+1]),{j:c.j,n:c.n,index:c.idx,authority:\"Root881 exact copied declaration; old frontier source retained\"});\n }\n ck(\"counts.new_certificates\",p.certs.length===72&&stats.oldest_inputs===1368,{certificates:p.certs.length,oldest_inputs:stats.oldest_inputs});\n return{checks,records,summaries,resources:stats};\n}",
    "proof_coverage": "function gapProofCoverage(p,old,base,H,api){\n const checks=[],ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const ds=p.declarations[1],decl=(scope,name)=>{const r=ds.filter(x=>x.scope===scope&&x.name===name);if(r.length!==1)throw Error(\"missing \"+scope+\".\"+name);return r[0].clean;};\n const originalStep=decl(\"Original\",\"step_three\"),expectedOriginal=[];\n for(const j of [1,5])for(let k=0;k<13;k++)for(let n=0;n<3;n++){\n  const name=`level_${j}_${k}_${n}_step`,s=decl(\"Original\",name);\n  expectedOriginal.push(name);\n  const lev=n===0?[old.initial[k].concat(old.baseInitial[j])]:old.levels[[j,k,n].join(\",\")]||[];\n  const refs=[...s.matchAll(/exact (row_[A-Za-z0-9_]+)/g)].map(x=>x[1]);\n  const expected=lev.map((_,i)=>`row_${j}_${k}_${n}_step_${i}`);\n  ck(\"Original.group.\"+name,eq(refs,expected)&&(lev.length>0||s.includes(\"List.not_mem_nil hs\")),{states:lev.length,exact_references:refs});\n }\n ck(\"Original.total_dispatch\",eq([...originalStep.matchAll(/exact (level_[A-Za-z0-9_]+) s hs/g)].map(x=>x[1]),expectedOriginal),{cases:78});\n for(const j of [1,5])for(let k=0;k<13;k++)ck(`Original.empty_${j}_${k}`,((old.levels[[j,k,3].join(\",\")]||[]).length===0)===(j!==5||k!==9),{states:(old.levels[[j,k,3].join(\",\")]||[]).length});\n ck(\"Original.survivor_proof\",decl(\"Original\",\"three_nines_forces_last_leaf\").includes(\"rw [empty_third j k hj hk hnot] at hbad\")&&decl(\"Original\",\"empty_third\").includes(\"exact False.elim (hnot ⟨rfl,rfl⟩)\"),{same_f_and_W3_path:true,survivor:[5,9]});\n const expectedBase=[];\n for(const j of [2,3,4])for(let n=0;n<3;n++){\n  const name=`level_${j}_${n}_certificate`,s=decl(\"BaseOther\",name),lev=base.levels[j][n];\n  expectedBase.push(name);\n  const refs=[...s.matchAll(/exact (row_[A-Za-z0-9_]+)/g)].map(x=>x[1]),want=lev.map((_,i)=>`row_${j}_${n}_${i}`);\n  ck(\"BaseOther.group.\"+name,eq(refs,want),{states:lev.length,exact_references:refs});\n }\n ck(\"BaseOther.total_dispatch\",eq([...decl(\"BaseOther\",\"step_three\").matchAll(/exact (level_[A-Za-z0-9_]+) s hs/g)].map(x=>x[1]),expectedBase),{cases:9});\n ck(\"BaseOther.terminal_zero\",[2,3,4].every(j=>base.levels[j][3].length===0),{cases:[2,3,4]});\n const lev=(k,n)=>n===0?[p.initial[k]]:p.levels[k+\",\"+n]||[],expectedStep=[],expectedReturn=[];\n for(let k=0;k<4;k++){\n  for(let n=0;n<3;n++){\n   const name=`level_${k}_${n}_step`,s=decl(\"Extended\",name),refs=[...s.matchAll(/exact (row_[A-Za-z0-9_]+)/g)].map(x=>x[1]),want=lev(k,n).map((_,i)=>`row_${k}_${n}_step_${i}`);\n   ck(\"Extended.group.\"+name,eq(refs,want)&&(want.length>0||s.includes(\"change s∈[] at hs\")&&s.includes(\"List.not_mem_nil hs\")),{states:lev(k,n).length,exact_references:refs});expectedStep.push(name);\n  }\n  const name=`level_${k}_3_return`,s=decl(\"Extended\",name),refs=[...s.matchAll(/exact (row_[A-Za-z0-9_]+)/g)].map(x=>x[1]),want=lev(k,3).map((_,i)=>`row_${k}_3_return_${i}`);\n  ck(\"Extended.group.\"+name,eq(refs,want)&&(want.length>0||s.includes(\"change s∈[] at hs\")&&s.includes(\"List.not_mem_nil hs\")),{states:lev(k,3).length,exact_references:refs});expectedReturn.push(name);\n }\n ck(\"Extended.total_dispatch\",eq([...decl(\"Extended\",\"step_three\").matchAll(/exact (level_[A-Za-z0-9_]+) s hs/g)].map(x=>x[1]),expectedStep),{cases:12});\n ck(\"Extended.return_dispatch\",eq([...decl(\"Extended\",\"return_four\").matchAll(/exact (level_[A-Za-z0-9_]+) s hs/g)].map(x=>x[1]),expectedReturn),{cases:4});\n const no=decl(\"Extended\",\"no_third_nine_return\");\n ck(\"Extended.same_path_induction\",no.includes(\"hmem : ∀ i,i≤3 → f i∈level k i\")&&no.includes(\"(return_four k (f 3) hk (hmem 3 (Nat.le_refl 3))) htail\")&&no.includes(\"exact List.not_mem_nil hbad\"),{initial:\"f 0\",steps:\"f i → f (i+1)\",return:\"f 3 → f 4\"});\n const m=p.declarations[3],get=n=>m.find(x=>x.name===n).clean,oldActual=api.defining_apis.find(x=>x.name===\"actual_A0_tag_two_gap_one\").span.text;\n ck(\"Actual.reused_A0_public_prefix\",get(\"actual_A0_tag_zero\").split(\"∃ e f g h\")[1].split(\"∃ e1 e2\")[0]===oldActual.split(\"∃ e f g h\")[1].split(\"∃ j : Nat\")[0],{all_original_four_canonical_rows_carries_prefixes_full_links_retained:true});\n ck(\"Actual.six_cases_exhaustive\",(get(\"joined_tag_two_no_first\").match(/rcases hcases with hc \\| hc \\| hc \\| hc \\| hc \\| hc/g)||[]).length===1&&get(\"joined_tag_two_no_first\").includes(\"joined_tag_two_case_zero_impossible\")&&[1,2,3,4,5].every(k=>get(\"joined_tag_two_no_first\").includes(`exact first_case_${k} L`)),{cases:[0,1,2,3,4,5]});\n const expectedSpecs={1:1,2:2,3:3,4:4,5:5};\n for(const [name,k] of Object.entries(expectedSpecs)){\n  const s=get(\"first_case_\"+name);\n  ck(\"Actual.case_\"+name+\".physical_binding\",s.includes(`PhysicalChain (Actual196AZeroTagTwoFourteenClock.spec ${k})`)&&s.includes(`Actual196AZeroTagTwoFourteenClock.initial ${k}`)&&s.includes(\"let qs : List Row :=\")&&s.includes(\"have hwidth : ∀ a,a∈qs → 7≤a.width\"),{spec:k,initial:k,same_row_list:\"qs\"});\n }\n for(let t=129;t<=132;t++){\n  ck(\"Actual.age_boundary.\"+t,t-4>=125&&t-4-13>=112&&t-4-13-9>=103&&t-4-13-9-3>=100&&t-4-13-9-4>=99,{original:t,joined:t-4,e13:t-17,leaf9:t-26,last_pair_target:t-29,oldest:t-30});\n }\n for(let L=13;L<=16;L++){\n  ck(\"Actual.width_boundary.\"+L,L-5>=7&&4<L-5,{joined_width:L,min_base_width:L-5,largest_scan_column:4});\n }\n return{checks,covered_declarations:p.declarations.map(x=>x.map(d=>({name:d.name,scope:d.scope,hash:H.pin(d.clean)})))};\n}",
    "artifact": "function gapArtifactAudit(H,intake,P,A,parsed,finite,rawArtifacts,prior){\n const checks=[],ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence}),p3=x=>({blob:x.blob,sha256:x.sha256,bytes:x.bytes}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n for(const x of rawArtifacts)ck(\"artifact.\"+x.name,eq(H.pin(x.body),p3(x.pin)),p3(x.pin));\n for(const x of prior)ck(\"reused_review.\"+x.name,eq(H.pin(x.body),p3(x.pin)),{pin:p3(x.pin),scope:\"Exact earlier independent authority; no repeated old finite or binary evaluation\"});\n ck(\"intake.api_pointer\",eq(p3(intake.API_package),rawArtifacts.find(x=>x.name===\"APIs\").pin),p3(intake.API_package));\n ck(\"intake.audit_pointer\",eq(p3(intake.author_audit),rawArtifacts.find(x=>x.name===\"AuthorAudit\").pin),p3(intake.author_audit));\n ck(\"intake.helpers_pointer\",eq(p3(intake.data_helpers),rawArtifacts.find(x=>x.name===\"AuthorHelpers\").pin),p3(intake.data_helpers));\n ck(\"api.inventory_counts\",P.defining_apis.length===112&&P.counts.defining_apis===112&&P.counts.candidate_declarations===parsed.declarations.flat().length,{decls:parsed.declarations.flat().length,APIs:112});\n const allRefs=[...P.sources.map(x=>x.source),...P.defining_apis.map(x=>x.source),...P.candidate_declarations.flatMap(x=>x.declarations.map(y=>y.pin))];\n ck(\"metadata.optional_mode\",allRefs.every(x=>x.mode===undefined||x.mode===292),{mode:\"0444 when declared; content pins checked independently\"});\n ck(\"new.extra_literal_identity\",eq(A.extra_specs.map(v=>v.map(r=>[r.grow,r.prefix])),[0,1,2,3].map(k=>parsed.extra[k]))&&eq(A.extra_initials,[0,1,2,3].map(k=>parsed.extraInitial[k])),{cases:4});\n for(const c of A.new_finite_cases){\n  const k=c.k,lev=n=>n===0?[parsed.initial[k]]:parsed.levels[k+\",\"+n]||[];\n  ck(\"author.new_case.\"+k,eq(c.specs.map(x=>[x.grow,x.prefix]),parsed.rows[k])&&eq(c.initial,parsed.initial[k])&&eq(c.levels,[0,1,2,3].map(lev))&&c.returns.length===0,{rows:parsed.rows[k].length,levels:[0,1,2,3].map(n=>lev(n).length)});\n }\n ck(\"new.counts\",intake.actual_scope.new_closed_finite_certificates===72&&finite.resources.certificates===72&&intake.actual_scope.new_closed_pair_certificates===4&&intake.actual_scope.reused_finite_declarations===207,{newFinite:72,newPairs:4,reusedDeclarations:207});\n ck(\"author.data_agrees\",eq(A.author_audit.new_finite.results.map(x=>({k:x.case,rows:x.row_count,levels:x.level_sizes,return16:x.return_count})),finite.summaries),{independent_result:finite.summaries});\n const source=rawArtifacts.find(x=>x.name===\"FiniteSource\").body;\n ck(\"finite.exact_concatenation_definitions\",source.includes(\"def rows (k : Nat) : List Spec :=\\n  extra k++Actual196AZeroTagTwoSmallReturnFinite.rows 5 9\")&&source.includes(\"def start (k : Nat) : List Cell :=\\n  extraInitial k++Actual196AZeroTagTwoSmallReturnFinite.start 5 9\"),{old_case:5,old_leaf:9});\n for(const label of [\"LastPairsSource\",\"FiniteSource\",\"CatalogueSource\",\"ActualSource\"]){\n  const text=rawArtifacts.find(x=>x.name===label).body;\n  ck(\"source.quantified_binder_scan.\"+label,!/∀[^\\n]*→[^\\n]*,[ \\t]*\\n/.test(text),{pattern:\"terminal comma following arrow before next-line proposition\"});\n }\n ck(\"result.scope\",intake.new_result.not_claimed.includes(\"No exclusion of tag0 gaps1/2/3.\")&&intake.actual_scope.original_min_age===129&&intake.actual_scope.joined_min_age===125&&intake.actual_scope.post_return_columns===\"UNRESTRICTED\",{original_age:129,joined_age:125,retained_tag0:[1,2,3]});\n return{checks,prior_authorities:prior.map(x=>({name:x.name,pin:p3(x.pin)}))};\n}",
    "API_completeness": "function gapAPIBodyAudit(bodies,P,A,I,oldPairPackage){\n const checks=[],ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clean=s=>s.split(/\\n(?:\\/--|\\/-!|#print|end |namespace )/)[0].trim();\n const all=[...P.defining_apis],seen=new Set(all.map(x=>x.source.blob+\":\"+x.span.start));\n for(const x of oldPairPackage.api_bindings)if(!seen.has(x.source.blob+\":\"+x.span.start)){all.push(x);seen.add(x.source.blob+\":\"+x.span.start);}\n for(const x of all){\n  const from=bodies[x.source.blob].slice(x.span.start),markers=[...from.matchAll(/^(?:(?:@\\[[^\\n]*\\]\\s*)?(?:private|protected)\\s+)?(?:theorem|lemma|def|abbrev|structure|instance|inductive|opaque|axiom)\\b[^\\n]*/gm)].filter(m=>m.index>0);\n  const body=from.slice(0,markers[0]?.index??from.length);\n  ck(\"complete_api_body.\"+x.source.blob+\".\"+x.name,clean(body)===clean(x.span.text),{start:x.span.start,independent_complete_declaration_characters:clean(body).length});\n }\n const normalized=xs=>xs.map(x=>({module:x.module,source:x.source,imports:x.imports,prints:x.prints}));\n ck(\"author.sources\",eq(normalized(A.sources),normalized(I.modules)),{modules:4});\n ck(\"author.audit_sources\",eq(normalized(A.author_audit.sources),normalized(I.modules)),{modules:4});\n ck(\"API.sources\",eq(normalized(P.sources),normalized(I.modules)),{modules:4});\n return{checks};\n}",
    "literal_engine": "function literalEvaluator(spec,state,column){\n const stats={nodes:0,bitChoices:0,stepSuccesses:0,leaves:0,maxDepth:0,perInput:[]};\n function walk(k,a,cells){\n  stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,k);\n  if(k===spec.length&&k===state.length){stats.leaves++;return [[a,cells]];}\n  if(k>=spec.length||k>=state.length)return [];\n  const [g,prefix]=spec[k],[prev,low,high]=state[k],out=[];\n  for(const b of [0,1]){\n   stats.bitChoices++;\n   if(column<prefix.length&&a!==prefix[column])continue;\n   const x=g===1?prev:a;\n   if(high!==Math.floor((x+b)/10))continue;\n   if(!(g===0||b===Math.floor(a/10)||b===Math.floor((a+1)/10)))continue;\n   const y=(a+low)%10+(x+b)%10;if(y>18)continue;\n   stats.stepSuccesses++;\n   const next=[g===1?a:0,Math.floor((a+low)/10),b];\n   out.push(...walk(k+1,y,[...cells,next]));\n  }return out;\n }\n const outputs=[];\n for(let a=0;a<19;a++){const n=stats.nodes,b=stats.bitChoices,l=stats.leaves;for(const [y,s] of walk(0,a,[]))outputs.push({a,y,state:s});stats.perInput.push({a,nodes:stats.nodes-n,choices:stats.bitChoices-b,leaves:stats.leaves-l});}\n return {outputs,stats};\n}",
    "balance_engine": "function equationEvaluator(spec,state,column){\n const outputs=[],stats={nodes:0,binaryPairs:0,validEdges:0,leaves:0};\n for(let a=0;a<=18;a++){\n  let paths=[{a,y:a,state:[]}];\n  for(let k=0;k<spec.length;k++){\n   const next=[],[grow,prefix]=spec[k],[previous,incomingLow,incomingHigh]=state[k]||[];\n   for(const path of paths){\n    stats.nodes++;const x=path.y;\n    if(x<0||x>18||column<prefix.length&&x!==prefix[column])continue;\n    for(let outgoingLow=0;outgoingLow<=1;outgoingLow++)for(let outgoingHigh=0;outgoingHigh<=1;outgoingHigh++){\n     stats.binaryPairs++;\n     const lowDigit=x+incomingLow-10*outgoingLow;\n     const highDigit=(grow===1?previous:x)+outgoingHigh-10*incomingHigh;\n     if(lowDigit<0||lowDigit>9||highDigit<0||highDigit>9)continue;\n     if(grow!==0){\n      const q0=x-10*outgoingHigh,q1=x+1-10*outgoingHigh;\n      if(!(0<=q0&&q0<=9)&&!(0<=q1&&q1<=9))continue;\n     }\n     stats.validEdges++;\n     next.push({a,y:lowDigit+highDigit,state:path.state.concat([[grow===1?x:0,outgoingLow,outgoingHigh]])});\n    }\n   }\n   paths=next;\n  }\n  if(state.length===spec.length){stats.leaves+=paths.length;outputs.push(...paths);}\n }\n return {outputs,stats};\n}"
  },
  "manual_dispositions": [
    {
      "id": "pair_domains",
      "passed": true,
      "disposition": "The four PairFits certificates quantify every Fin19/Fin19/Fin2/Fin2 assignment. Positive outer coefficient, reflected carry equation, growth split are retained.",
      "evidence": [
        "LastPairs.source_pair_mem",
        "LastPairs.checked_0..3"
      ]
    },
    {
      "id": "pair_digit_balance",
      "passed": true,
      "disposition": "Independent digit/modulus equations agree with PairFits on all 5,776 assignments. Exactly 11 antecedents produce the seven declared source choices.",
      "evidence": [
        "ScalarAudit"
      ]
    },
    {
      "id": "pair_physical_ports",
      "passed": true,
      "disposition": "The actual_ports 和 zero_emissions helpers are exact attributed copies from reviewed SmallPairs. Admissible symmetry supplies the reflected ports; carry_bounded supplies both Fin2 inputs.",
      "evidence": [
        "LastPairs.actual_ports",
        "LastPairs.zero_emissions"
      ]
    },
    {
      "id": "pair_actual_width",
      "passed": true,
      "disposition": "actual_pair_before uses the canonical ordinary predecessor from previous_columns. K + carry = L, every column link, predecessor canonical digits remain in its conclusion.",
      "evidence": [
        "LastPairs.actual_pair_before"
      ]
    },
    {
      "id": "pair_late_width",
      "passed": true,
      "disposition": "canonical_late_width is called at t 和 t−1 with t≥100. The existing numeric width theorem guarantees 28≤K at predecessor age≥99.",
      "evidence": [
        "SmallPairs.canonical_late_width",
        "LastPairs.actual_pair_before"
      ]
    },
    {
      "id": "catalogue_selection",
      "passed": true,
      "disposition": "The four catalogue paths exhaust choices behind [11,5]. The length-2 alternatives start [14,7] or [14,16]; length-4 alternatives start [10,7] or [10,16].",
      "evidence": [
        "Catalogue.actual_eleven_five_before_four"
      ]
    },
    {
      "id": "catalogue_times",
      "passed": true,
      "disposition": "CanonicalRows retains oldest-first times t−length through t−1. At input age103, the four-row path reaches age99 without applying an earlier-age W3 premise.",
      "evidence": [
        "Catalogue.actual_eleven_five_before_four",
        "SmallReturnCatalogue.CanonicalRows"
      ]
    },
    {
      "id": "catalogue_links",
      "passed": true,
      "disposition": "Every new row uses the actual chosen predecessor, its canonical width, true growth, full nextColumns equality. No independently chosen prefix replaces a selected row.",
      "evidence": [
        "Catalogue.actual_eleven_five_before_four"
      ]
    },
    {
      "id": "catalogue_initials",
      "passed": true,
      "disposition": "The source's extraInitial values match the actual initialCell formula on every path. The low/high carry fields are determined by the neighboring actual heads.",
      "evidence": [
        "Catalogue.actual_eleven_five_before_four",
        "ScalarAudit"
      ]
    },
    {
      "id": "chain_length",
      "passed": true,
      "disposition": "physical_chain_length follows the exact PhysicalChain recursion. Empty/mismatched lists are excluded; the cons case applies the induction hypothesis to the same tail.",
      "evidence": [
        "Catalogue.physical_chain_length"
      ]
    },
    {
      "id": "interface_semantics",
      "passed": true,
      "disposition": "Next quantifies a bounded oldest input, then the complete follow recursion. Physical_follow embeds the same actual folded coefficients, using true growth/incoming/reflected carry fields.",
      "evidence": [
        "Physical.physical_follow",
        "Interface.Next",
        "Interface.follow"
      ]
    },
    {
      "id": "reused_finite_scope",
      "passed": true,
      "disposition": "The 207 copied finite declarations, including 119 closed certificates, are byte-bound to the independently reviewed originals. Their earlier complete evaluation is reused explicitly.",
      "evidence": [
        "BindingAudit.attributed_copy",
        "Cap1471",
        "Cap1014",
        "Root881"
      ]
    },
    {
      "id": "old_filter_preservation",
      "passed": true,
      "disposition": "The first appended old catalogue retains Allowed for the same oldest canonical coefficient. Original.three_nines_forces_last_leaf receives this exact NextW3 path.",
      "evidence": [
        "Actual.physical_no_first_extended"
      ]
    },
    {
      "id": "old_survivor",
      "passed": true,
      "disposition": "The first three nines force j=5,k=9. The source's dispatch covers all 26 old j/k cases; every other level3 is empty in the exact earlier tables.",
      "evidence": [
        "Finite.Original.three_nines_forces_last_leaf",
        "ProofCoverageAudit"
      ]
    },
    {
      "id": "other_cases",
      "passed": true,
      "disposition": "The original j=2/3/4 physical cases already have empty third-nines frontiers. Their new wrapper uses the exact existing spec, initial, level definitions.",
      "evidence": [
        "Finite.BaseOther.no_three_nines",
        "Actual.physical_no_first_other"
      ]
    },
    {
      "id": "new_finite_models",
      "passed": true,
      "disposition": "All 72 new closed certificates were independently evaluated by a direct digit/carry recursion 和 a separate linear-balance evaluator. They agree on full output multisets for all 1,368 oldest inputs.",
      "evidence": [
        "FiniteAudit"
      ]
    },
    {
      "id": "new_frontier_binding",
      "passed": true,
      "disposition": "Every literal input state is an exact member of its prior source level. The claimed next levels equal the complete computed frontiers, with no duplicate states.",
      "evidence": [
        "FiniteAudit",
        "ProofCoverageAudit"
      ]
    },
    {
      "id": "new_terminal_result",
      "passed": true,
      "disposition": "The two 24-row cases have levels 1,1,16,16 with zero return16. The two 26-row cases have levels 1,1,0,0; all four conditional endpoints are supported.",
      "evidence": [
        "Finite.Extended.no_third_nine_return"
      ]
    },
    {
      "id": "unrestricted_tail",
      "passed": true,
      "disposition": "The conditional finite result scans columns1…4 only. No claim about later columns, centres, arbitrary recurrence, or canonical reachability follows from finite paths alone.",
      "evidence": [
        "Finite.Extended.no_third_nine_return"
      ]
    },
    {
      "id": "append_witness_identity",
      "passed": true,
      "disposition": "physical_no_first_extended appends the old rows to the same qs. chainInput equality joins the actual canonical e to the exact physical tail; no witness or carry is reselected.",
      "evidence": [
        "Actual.physical_no_first_extended"
      ]
    },
    {
      "id": "oldest_row_identity",
      "passed": true,
      "disposition": "After k=9, physical_chain_length fixes the old prefix length9. CanonicalRows yields the actual eold at t−9 with u.coefficients=columnSum eold u.width.",
      "evidence": [
        "Actual.physical_no_first_extended"
      ]
    },
    {
      "id": "oldest_prefix_transport",
      "passed": true,
      "disposition": "The first compatible old row is exactly grow1,[11,5]. Its PrefixOK facts at columns0/1 transfer through hcoeff to the same eold before invoking the new catalogue.",
      "evidence": [
        "Actual.physical_no_first_extended"
      ]
    },
    {
      "id": "second_append",
      "passed": true,
      "disposition": "The second append uses the new genuine vs ending at that same u.coefficients. The actual initial vectors, every forward column link, full row widths survive concatenation.",
      "evidence": [
        "Actual.physical_no_first_extended"
      ]
    },
    {
      "id": "physical_scan_width",
      "passed": true,
      "disposition": "Every scanned index is at most4. Base rows have width≥7, newly selected rows width≥28; each application of physical_follow stays strictly inside its actual width.",
      "evidence": [
        "Actual.physical_no_first_other",
        "Actual.physical_no_first_extended"
      ]
    },
    {
      "id": "five_case_rows",
      "passed": true,
      "disposition": "first_case_1…5 preserve the original explicit rows, growth flags, widths, heads, tail chain, initial cells. Only the requested three-nines/return condition replaces the earlier gap2/3 condition.",
      "evidence": [
        "Actual.first_case_1..5",
        "BindingAudit.actual.case_derivative"
      ]
    },
    {
      "id": "six_cases_complete",
      "passed": true,
      "disposition": "The actual r11 EleventhPorts split is exhaustive into six cases. Cases1/5 use genuine e13 at t−13; cases2/3/4 use the existing empty third-nines rows.",
      "evidence": [
        "Actual.joined_tag_two_no_first"
      ]
    },
    {
      "id": "case_zero_same_digits",
      "passed": true,
      "disposition": "Case0 is discharged by the previously reviewed SixHeadActual endpoint using the SAME e11 canonical witness at t−11. Its canonical_unique transport remains the exact prior proof.",
      "evidence": [
        "Actual.joined_tag_two_no_first",
        "Cap873"
      ]
    },
    {
      "id": "joined_age",
      "passed": true,
      "disposition": "JoinedNine age125 supplies e13 age112, old leaf9 age103, final selector target age100, oldest canonical row age99. All truncated Nat subtraction transports are supported by these bounds.",
      "evidence": [
        "Actual.joined_tag_two_no_first",
        "ProofCoverageAudit"
      ]
    },
    {
      "id": "A0_final_scope",
      "passed": true,
      "disposition": "At original age129, the existing gap-one result supplies the same four predecessor rows plus JoinedNine age125. Tag2 forces m=1, so return m+3 becomes column4; the new contradiction leaves tag0 with the original m≤3.",
      "evidence": [
        "Actual.actual_A0_tag_zero"
      ]
    },
    {
      "id": "strict_boundary",
      "passed": true,
      "disposition": "This review establishes source/API/mathematical consistency only. Closed certificate evaluation here is independent JavaScript arithmetic, not Lean execution. All four candidates and their pending prerequisites still require strict compilation, replay, imported axiom audit.",
      "evidence": [
        "Scope"
      ]
    }
  ],
  "run": "function runGapReview(bundle,bodies){\n const H=eval(\"(\"+bundle.helper_factory+\")\")(bundle.codec_functions),f=bundle.functions,E=n=>eval(\"(\"+f[n]+\")\");\n const by=n=>bodies[bundle.inputs.current_artifacts.find(x=>x.name===n).pin.blob],I=JSON.parse(by(\"Intake\")),P=JSON.parse(by(\"APIs\")),A=JSON.parse(by(\"AuthorAudit\"));\n const old=E(\"old_source_parser\")(bodies[bundle.inputs.old_pair.blob],bodies[bundle.inputs.old_small_finite.blob],bodies[bundle.inputs.old_base_finite.blob]);\n const base=E(\"old_base_parser\")(bodies[bundle.inputs.old_base_finite.blob]);\n const parsed=E(\"source_parser\")([\"LastPairsSource\",\"FiniteSource\",\"CatalogueSource\",\"ActualSource\"].map(by),old,base);\n const oldPackage=JSON.parse(bodies[bundle.inputs.old_pair_API_package.blob]),mdRaw=bodies[bundle.inputs.accepted_metadata.blob];\n const binding=E(\"binding\")(H,bodies,I,P,A,mdRaw,parsed,oldPackage);\n const scalar=E(\"scalar\")(parsed);\n const finite=E(\"finite\")(parsed,old,base,E(\"literal_engine\"),E(\"balance_engine\"));\n const proof=E(\"proof_coverage\")(parsed,old,base,H,P);\n const raw=bundle.inputs.current_artifacts.map(x=>({name:x.name,pin:x.pin,body:bodies[x.pin.blob]}));\n const prior=bundle.inputs.prior_authorities.map(x=>({...x,body:bodies[x.pin.blob]}));\n const artifact=E(\"artifact\")(H,I,P,A,parsed,finite,raw,prior);\n const apiBodies=E(\"API_completeness\")(bodies,P,A,I,oldPackage);\n const checks=[binding,finite,scalar,proof,artifact,apiBodies].flatMap(x=>x.checks);\n return{data_checks:checks.length,all_pass:checks.every(x=>x.passed),failures:checks.filter(x=>!x.passed),finite:finite.summaries,resources:finite.resources,scalar:{assignments:scalar.assignments,matches:scalar.matches},manual_dispositions:bundle.manual_dispositions};\n}",
  "run_contract": "Supply exact UTF8 source/metadata/review text keyed by immutable Git blob ID. The runner performs text, hash, bounded integer checks only; it does not invoke Lean, a native process, project code, a workflow, an author helper, or an accepted object. Manual dispositions are the recorded independent source review, not generated proof claims.",
  "expected": {
    "data_checks": 1565,
    "manual_dispositions": 30,
    "total": 1595,
    "finite_certificates": 72,
    "pair_assignments": 5776
  }
}

{
  "schema": "p196-cap-independent-tag0-gap2-review-helpers-v1",
  "status": "PURE_V8_TEXT_AND_FINITE_DATA_REPRODUCTION_NO_LEAN",
  "repository": "taco-jpg/p196-algorithm",
  "helpers_factory": "function History01InnerHelpers(F) {\n  const utf8 = eval(\"(\"+F.DataUtf8Function+\")\");\n  const utf8decode = eval(\"(\"+F.DataUtf8DecodeFunction+\")\");\n  const base64decode = eval(\"(\"+F.DataBase64DecodeFunction+\")\");\n  const inflate = eval(\"(\"+F.DataInflateZlibFunction+\")\");\n  const sha256 = eval(\"(\"+F.DataSha256BytesFastFunction+\")\");\n  function sha1(a) {\n    const n=a.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(a);b[n]=128;\n    const bit=n*8;for(let i=0;i<8;i++)b[size-1-i]=Math.floor(bit/2**(i*8))&255;\n    let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;\n    const w=new Int32Array(80),rol=(x,k)=>(x<<k)|(x>>>(32-k));\n    for(let p=0;p<size;p+=64){for(let j=0;j<16;j++)w[j]=(b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);\n      let a0=h0,b0=h1,c0=h2,d0=h3,e0=h4;\n      for(let j=0;j<80;j++){const f=j<20?((b0&c0)|(~b0&d0)):j<40?(b0^c0^d0):j<60?((b0&c0)|(b0&d0)|(c0&d0)):(b0^c0^d0);const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a0,5)+f+e0+k+w[j])|0;e0=d0;d0=c0;c0=rol(b0,30);b0=a0;a0=t;}\n      h0=(h0+a0)|0;h1=(h1+b0)|0;h2=(h2+c0)|0;h3=(h3+d0)|0;h4=(h4+e0)|0;\n    }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");\n  }\n  function git(a){const hdr=utf8(\"blob \"+a.length+\"\\0\"),b=new Uint8Array(hdr.length+a.length);b.set(hdr);b.set(a,hdr.length);return sha1(b);}\n  function pin(body){const a=typeof body===\"string\"?utf8(body):body;return {blob:git(a),sha256:sha256(a),bytes:a.length};}\n  function stable(x){if(Array.isArray(x))return \"[\"+x.map(stable).join(\",\")+\"]\";if(x&&typeof x===\"object\")return \"{\"+Object.keys(x).sort().map(k=>JSON.stringify(k)+\":\"+stable(x[k])).join(\",\")+\"}\";return JSON.stringify(x);}\n  function equal(a,b){return stable(a)===stable(b);}\n  function assert(checks,id,passed,detail={}){checks.push({id,passed:!!passed,...detail});if(!passed)throw Error(\"A0 review failed: \"+id+\" \"+JSON.stringify(detail));}\n  function matchPin(checks,id,body,p){const got=pin(body);for(const k of [\"blob\",\"sha256\",\"bytes\"])assert(checks,id+\".\"+k,got[k]===p[k],{expected:p[k],actual:got[k]});return got;}\n  function decode(rec){if(rec.encoding!==\"zlib+base64\")throw Error(\"encoding\");const a=inflate(base64decode(rec.data),rec.bytes);const body=utf8decode(a);if(utf8(body).length!==a.length||sha256(utf8(body))!==sha256(a))throw Error(\"UTF-8 roundtrip\");return {body,pin:pin(a)};}\n  return {utf8,utf8decode,base64decode,inflate,sha256,sha1,git,pin,stable,equal,assert,matchPin,decode};\n}",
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
    "artifacts": {
      "Intake": {
        "blob": "c6c4cb4fc090ae3a2c8838ad835a7506a529f24d",
        "sha256": "fd7b9ca30b0d2fa737420632e698043467efbf8a6f6ebfa84f791c53c055fd60",
        "bytes": 7431
      },
      "APIs": {
        "blob": "ec0ae8a42ac6016ed05c04a3c86a047f317e5bfd",
        "sha256": "7debab3f854964a4c4e0bd155ef51ae2d4f37d8e2a5ec3142ca411831d82cd60",
        "bytes": 623131
      },
      "AuthorAudit": {
        "blob": "13ba15c608153b08bafd464972418c2b89ef58de",
        "sha256": "0e91d1c96aa3cee56e48158c6122aa13ac35eaa77a9c344cc32ebae819aa2295",
        "bytes": 104398
      },
      "AuthorHelpers": {
        "blob": "a2410460ecf21091fd692c8939270fd107072b07",
        "sha256": "6322428b5c605c413ed947260e476382d9d8e5b10300e36ac2ee4ad83a5d4142",
        "bytes": 56937
      },
      "Rebase": {
        "blob": "04e07257eae2054ba5ab1c420bc91951f31812c7",
        "sha256": "72aee0ca80e65f1a75fb1e3d7a042013b571c4f11806e1a2380514f9a6219af1",
        "bytes": 50897
      },
      "RebaseDelta": {
        "blob": "3eaf95af6fe5001f6365198085b18990a49bd859",
        "sha256": "727472887a86d5c0d3b3645d0b1ff61e686be78614fcfba991684c285e9a762c",
        "bytes": 6765
      },
      "SharedDelta": {
        "blob": "c0ddcf00fe4b119400d9f11a4e98b5c57e06aa9d",
        "sha256": "e639c99e8316269f19389f523b65459119317010ad1c6ba020e78f771667827e",
        "bytes": 3731
      },
      "TenAliasReview": {
        "blob": "3a1ca9898544867eaf4e8580e0e967d3fc374bef",
        "sha256": "535b0d0f964f8561d321472a516c5cabfb6c8dd1d59d0c6c94c232e1ce3ed988",
        "bytes": 2879
      },
      "TenOriginalReview": {
        "blob": "1ee47e50d216748ad13fdec0593dada642c50828",
        "sha256": "0ea2c848ed20ff9bb36a51498b7a1bf69327910dde065472c9d828baa30101a9",
        "bytes": 14278
      },
      "SharedSelectorReview": {
        "blob": "c78ebea4266860ca4b16867e8b646799f05e7937",
        "sha256": "fff765a58935fd385ca69b415e98cefe4ced07caad2395dc7f638f3a8ff18011",
        "bytes": 2593
      },
      "SmallReturnReview": {
        "blob": "0d2bc81870958a72340c0fbd78b072d95051e209",
        "sha256": "b71178f7324b756232fff153f225cd0a80fe6b1b13e2190209c13e806d98d923",
        "bytes": 4664
      },
      "SmallPairsFiniteReview": {
        "blob": "5a6bac966f05360d73da17115b6319c69ae84261",
        "sha256": "6c7a033b989975e0f1d1de26d8751e1a9ef215a7aa39c271380532668d6390f7",
        "bytes": 6776
      },
      "PriorMetadataCorrection": {
        "blob": "08e9685f546f5b3016dd3144ec5911264102a650",
        "sha256": "9a0eae8f7541852fbebf9ec6af3725ed0c4c0554169f4b24cbe1d33493b3278a",
        "bytes": 3180
      }
    },
    "required_source_bodies": [
      {
        "blob": "25d5d5e79611d8c976c4ed6429c1de966c419e00",
        "sha256": "caa2ea87484531df722221af59812923f635f0a7cb82fc82110015df5c84e5ea",
        "bytes": 20849
      },
      {
        "blob": "1d45a5238c7ba3237eb0077967f964efa7058f69",
        "sha256": "3623b348ed4e8a10e696aef76c3cdcd04c326f49614389903c68f67694ed229a",
        "bytes": 26283
      },
      {
        "blob": "0e6940925d04ed18948f7160d24cac93754ea4ca",
        "sha256": "f60800f98e4a61bcae518796be93d9b3c0ddd39626f1bd9d1d9acd751efdd352",
        "bytes": 25357
      },
      {
        "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
        "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
        "bytes": 76077
      },
      {
        "blob": "3871135752a222c3af3f37d6d9c398691140b1a7",
        "sha256": "48b660da0fa1e1ce6499a5f9a22cb6429d4a380f9228e85276f33fa335647ad5",
        "bytes": 28239
      },
      {
        "blob": "ef81f79cfe4bda407cbedbe0c9f5bd5b5317ecd6",
        "sha256": "2f901d941f132b7c70a8da705de33d308e1aedf7516f3c11650923af5bd6c746",
        "bytes": 3546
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
        "blob": "645821939f4502caa3e745eae9023e9305ac4385",
        "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
        "bytes": 84595
      },
      {
        "blob": "6be19c3b3a51486ec261df70861b2d44c02fb98b",
        "sha256": "c414485968092d05559f6ffd8496c1045a4dbabbac4d0f568a09bd840444b755",
        "bytes": 8182
      },
      {
        "blob": "cf70665f767df1773d8a44469924d3dfe3f4e2c8",
        "sha256": "5126bcbd26c44bf3849f487fe31df8469b6d34de939740313377fb87fc94b527",
        "bytes": 16559
      },
      {
        "blob": "71c6e999e146ea7cd778e33a8cfa60a9e27a065f",
        "sha256": "da1aa60443740381ea5b78a3a6e10419c7681b917c394a537b6e1da26fdd9f82",
        "bytes": 17075
      },
      {
        "blob": "c0b5043a1d1a264b0a295c36546b3297b1d5503f",
        "sha256": "e37b2800f02a16076ef14ac8ee13cfec6b21133246808bf21bb6ae3925990a9c",
        "bytes": 12610
      },
      {
        "blob": "89b7a058fe37ead5a25ef9b955d0065a8392ba04",
        "sha256": "cde85acca064b5caa4df853fb24d4ddc1eb949402135fbf2e6ae4abac36ca28b",
        "bytes": 37361
      },
      {
        "blob": "d1824c8682be9075000c360139e6a9971283a911",
        "sha256": "f2a6ce377e2458317cf84d2ab663224ff81977641c98d0f3307a7df63a46dee0",
        "bytes": 149111
      },
      {
        "blob": "0055bb49db8436ecab50b9efe6825439a12dcb39",
        "sha256": "5e41d042f3e0679d099a9e787fb395c017fba892d272d509471bb410bc0c496c",
        "bytes": 11576
      },
      {
        "blob": "d4d532009f9ccfc6a48dc00c82c849af3c785738",
        "sha256": "6b89da1b1249f3d2badb1dbdcba58205742d31960e997aeff43d736958f3fe7d",
        "bytes": 51728
      },
      {
        "blob": "bc7571da754d90707b47cf2fe33ec03d75b0b1a0",
        "sha256": "91dc215beb95e1286bb40df131740dd7188dd9983759953449626535393283b6",
        "bytes": 17952
      },
      {
        "blob": "f3003463f6f1cea60df0c438329863ed4b27c051",
        "sha256": "a2505370fa6f3c3de995f649b5b21163127f12efcddc2bdecd67186bf45dcfc8",
        "bytes": 41391
      },
      {
        "blob": "ddf13a4f42a4fbe269638055952ec0677ca5b395",
        "sha256": "2807ccba222bf28375aa6cc2f757bf7ffaaf88f91536310a36425c6652892f45",
        "bytes": 6126
      },
      {
        "blob": "0319c6a2579a52b65da7c5e1f15f580d20ae9d36",
        "sha256": "878871c8dbd1e3c1478414c5b030f226b39ab0c2df925143e87ff9906d8e087a",
        "bytes": 7085
      },
      {
        "blob": "281eac065ceefe769e5dc4fc87dde42fffe61ef6",
        "sha256": "3e8f522432db8d71f3014293b3271b38f0de887ac3d0834196750db6c296ce36",
        "bytes": 26153
      },
      {
        "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
        "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "bytes": 218799
      },
      {
        "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
        "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
        "bytes": 6941
      },
      {
        "blob": "03c042ec9561f78b7723307ddc27fc807fbc695f",
        "sha256": "6231e432611366cef5594ef73c1108374586c1bee1ad293a99bfd70340f28b0d",
        "bytes": 24807
      }
    ],
    "accepted_metadata": {
      "blob": "41f486571bc01162ae0bc91e044fa1387282fc97",
      "sha256": "ebbac0d3a4f7542abb37248d28531f1dc67a7edbf0adc148624bc6f4d6507338",
      "bytes": 300724,
      "mode": 292
    }
  },
  "functions": {
    "source_parser": "function tagZeroGap2Parser(source,actual,ten){\n const declarations=s=>{\n  const ms=[...s.matchAll(/^(?:(?:private|protected)\\s+)?(?:theorem|def|abbrev|structure|instance)\\s+([A-Za-z][A-Za-z0-9_']*)[^\\n]*/gm)];\n  return ms.map((m,i)=>{const tail=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length),body=tail.split(/\\n(?:\\/--|\\/-!|#print|end |namespace )/)[0].trim();return{name:m[1],start:m.index,end:m.index+body.length,body,header:body.split(\":=\")[0].trim()};});\n };\n const literal=s=>{const tokens=s.match(/\\d+|⟨|⟩|\\[|\\]|,/g)||[];if(tokens.join(\"\")!==s.replace(/\\s/g,\"\"))throw Error(\"nonliteral \"+s.slice(0,60));let p=0;const read=()=>{const q=tokens[p++];if(/^\\d+$/.test(q??\"\"))return +q;const end=q===\"[\"?\"]\":q===\"⟨\"?\"⟩\":null;if(!end)throw Error(\"literal token\");const out=[];if(tokens[p]===end){p++;return out;}while(true){out.push(read());const c=tokens[p++];if(c===end)break;if(c!==\",\")throw Error(\"literal separator\");}return out;};const out=read();if(p!==tokens.length)throw Error(\"trailing literal\");return out;};\n const flatten=f=>{if(f.length!==4||f[3].length!==2||f[3][0].length!==8||f[3][1].length!==14)throw Error(\"Frame shape\");const out=f.flat(Infinity);if(out.length!==25||out.some(x=>!Number.isInteger(x)||x<0))throw Error(\"Frame values\");return out;};\n const ds=declarations(source),as=declarations(actual),ts=declarations(ten),find=(xs,n)=>{const f=xs.filter(x=>x.name===n);if(f.length!==1)throw Error(\"declaration \"+n);return f[0];};\n const after=literal(find(ds,\"afterReturn\").body.split(\":=\")[1].trim()).map(flatten);\n const levels={};const level=find(ts,\"level\").body;\n for(const m of level.matchAll(/\\|\\s*(\\d+|_)\\s*=>\\s*([\\s\\S]*?)(?=\\n\\s*\\||$)/g))levels[m[1]]=literal(m[2].trim()).map(flatten);\n const certs=[];\n for(const d of ds.filter(x=>/^(return|stop)_\\d+$/.test(x.name))){\n  let m=d.body.match(/^private theorem (return_\\d+)\\s*:\\s*Certificate 5 16 \\(([\\s\\S]*?)\\) afterReturn := by\\s+decide \\+kernel$/);\n  if(m){certs.push({name:d.name,type:\"return\",column:5,wanted:16,state:flatten(literal(m[2])),next:after,body:d.body});continue;}\n  m=d.body.match(/^private theorem (stop_\\d+)\\s*:\\s*∀ wanted : Fin 19, Certificate 6 wanted.val \\(([\\s\\S]*?)\\) \\[\\] := by\\s+decide \\+kernel$/);\n  if(!m)throw Error(\"certificate parse \"+d.name);\n  certs.push({name:d.name,type:\"stop\",column:6,wanted:null,state:flatten(literal(m[2])),next:[],body:d.body});\n }\n return{declarations:ds,actualDeclarations:as,tenDeclarations:ts,afterReturn:after,levels,certificates:certs};\n}",
    "direct_engine": "function tag0DirectStep(s,i,a,bits,wanted){\n const [br,bx,byy,bz,bw,bu,z4,z3,z2,z1]=bits,q=n=>Math.floor(n/10),m=n=>n%10;\n const x=m(a+s[1])+m(s[0]+br);\n if(s[2]!==q(s[0]+br)||(br!==q(a)&&br!==q(a+1))||x>18)return null;\n const y=m(x+s[4])+m(x+bx),z=m(y+s[7])+m(y+byy),w=m(z+s[9])+m(z+bz);\n if(s[5]!==q(x+bx)||s[8]!==q(y+byy)||s[10]!==q(z+bz)||y>18||z>18||w>18)return null;\n if(i===1&&(x!==2||y!==4||z!==9))return null;\n if(i===2&&(x!==8||y!==17||z!==15))return null;\n const u=m(w+s[12])+m(s[11]+bw),v4=m(u+s[15])+m(s[14]+bu);\n const v3=m(v4+s[17])+m(v4+z4),v2=m(v3+s[19])+m(v3+z3),v1=m(v2+s[21])+m(v2+z2),p=m(v1+s[23])+m(v1+z1);\n if(s[13]!==q(s[11]+bw)||(bw!==q(w)&&bw!==q(w+1))||s[16]!==q(s[14]+bu)||(bu!==q(u)&&bu!==q(u+1))||u>18||v4>18||s[18]!==q(v4+z4)||s[20]!==q(v3+z3)||s[22]!==q(v2+z2)||s[24]!==q(v1+z1)||(wanted!==null&&p!==wanted))return null;\n return{output:p,next:[a,q(a+s[1]),br,0,q(x+s[4]),bx,0,q(y+s[7]),byy,q(z+s[9]),bz,w,q(w+s[12]),bw,u,q(u+s[15]),bu,q(v4+s[17]),z4,q(v3+s[19]),z3,q(v2+s[21]),z2,q(v1+s[23]),z1]};\n}",
    "balance_engine": "function tag0BalanceStep(s,i,a,bits,wanted){\n const rows=[[1,s[0],s[1],s[2]],[0,s[3],s[4],s[5]],[0,s[6],s[7],s[8]],[0,0,s[9],s[10]],[1,s[11],s[12],s[13]],[1,s[14],s[15],s[16]],[0,0,s[17],s[18]],[0,0,s[19],s[20]],[0,0,s[21],s[22]],[0,0,s[23],s[24]]];\n const next=[];let input=a;\n for(let j=0;j<10;j++){\n  const [growth,previous,low,high]=rows[j],bit=bits[j];\n  if(input<0||input>18)return null;\n  if(i===1&&j>=1&&j<=3&&input!==[2,4,9][j-1])return null;\n  if(i===2&&j>=1&&j<=3&&input!==[8,17,15][j-1])return null;\n  let carry=null,left=null;for(let c=0;c<=1;c++){const d=input+low-10*c;if(d>=0&&d<=9){if(carry!==null)throw Error(\"nonunique carry\");carry=c;left=d;}}\n  if(carry===null)return null;\n  const right=(growth?previous:input)+bit-10*high;\n  if(right<0||right>9)return null;\n  if(growth){const r0=input-10*bit,r1=input+1-10*bit;if(!((r0>=0&&r0<=9)||(r1>=0&&r1<=9)))return null;}\n  next.push([growth?input:0,carry,bit]);input=left+right;\n }\n if(wanted!==null&&input!==wanted)return null;\n return{output:input,next:[...next[0],...next[1],...next[2],...next[3].slice(1),...next[4],...next[5],...next[6].slice(1),...next[7].slice(1),...next[8].slice(1),...next[9].slice(1)]};\n}",
    "finite_verifier": "function tag0FiniteAudit(P,direct,balance){\n const checks=[],ck=(id,passed,evidence)=>checks.push({id,passed:!!passed,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n ck(\"seven_new_closed_certificates\",P.certificates.length===7,{count:P.certificates.length});\n ck(\"return_dispatch_complete\",eq(P.certificates.filter(x=>x.type===\"return\").map(x=>x.state),P.levels[4]),{states:5});\n ck(\"stop_dispatch_complete\",eq(P.certificates.filter(x=>x.type===\"stop\").map(x=>x.state),P.afterReturn),{states:2});\n const tables=[];let assignments=0,comparisonFailures=0;const allReturn=[];\n for(const c of P.certificates){\n  const outputs=[],differences=[];let count=0;\n  for(let a=0;a<19;a++)for(let mask=0;mask<1024;mask++){\n   const bits=Array.from({length:10},(_,j)=>(mask>>j)&1),d=direct(c.state,c.column,a,bits,c.wanted),b=balance(c.state,c.column,a,bits,c.wanted);\n   count++;assignments++;if(!eq(d,b)){comparisonFailures++;if(differences.length<4)differences.push({a,bits,d,b});}\n   if(d)outputs.push({input:a,bits,output:d.output,next:d.next});\n  }\n  ck(\"independent_direct_balance.\"+c.name,differences.length===0,{assignments:count,differences});\n  ck(\"finite_input_domain.\"+c.name,count===19456,{inputs:19,binary_ports:10,assignments:count});\n  ck(\"complete_certificate.\"+c.name,outputs.every(x=>c.next.some(y=>eq(x.next,y))),{outputs:outputs.length,allowed_states:c.next.length});\n  if(c.type===\"stop\")for(let wanted=0;wanted<19;wanted++)ck(\"unrestricted_output.\"+c.name+\".\"+wanted,outputs.filter(x=>x.output===wanted).length===0,{wanted});\n  if(c.type===\"return\")for(const o of outputs)if(!allReturn.some(y=>eq(y,o.next)))allReturn.push(o.next);\n  tables.push({name:c.name,column:c.column,wanted:c.wanted,input_frame:c.state,outputs,assignments:count});\n }\n const key=x=>JSON.stringify(x);ck(\"exact_surviving_return_frames\",eq(allReturn.map(key).sort(),P.afterReturn.map(key).sort()),{frames:allReturn});\n ck(\"136192_new_candidates\",assignments===136192,{assignments});\n ck(\"all_independent_engine_comparisons\",comparisonFailures===0,{comparisonFailures});\n return{checks,tables,counts:{new_certificates:7,wanted_frame_contexts:43,input_vectors:assignments,binary_ports:10,return_frame_count:allReturn.length,free_column_frame_count:0},scope:\"Only seven new certificates; old prefix census reused by exact source authority. No Lean execution.\"};\n}",
    "binding_verifier": "function tag0BindingAudit(I,A,R,D,S,B,P,metadata,H,root17,root292,tenReview){\n const checks=[],ck=(id,passed,evidence)=>checks.push({id,passed:!!passed,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),pinEq=(a,b)=>eq(pin(a),pin(b));\n const get=p=>{const raw=B[p.blob];if(typeof raw!==\"string\")throw Error(\"missing body \"+p.blob);return raw;};\n const imports=raw=>[...raw.matchAll(/^import\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n const prints=raw=>[...raw.matchAll(/^#print axioms\\s+(.+)$/gm)].map(x=>x[1].trim());\n const clean=s=>s.replace(/\\/-[\\s\\S]*?-\\//g,\"\").replace(/--[^\\n]*/g,\"\").trim();\n for(const x of A.full_sources){ck(\"historical_full_source.\"+x.key,pinEq(H.pin(x.raw),x.pin),x.pin);ck(\"full_source_cache.\"+x.key,get(x.pin)===x.raw,{blob:x.pin.blob});}\n for(const x of R.replacement_source_bodies){ck(\"current_full_source.\"+x.new_key,pinEq(H.pin(x.raw),x.current_pin),x.current_pin);ck(\"current_body_cache.\"+x.new_key,get(x.current_pin)===x.raw,{blob:x.current_pin.blob});}\n ck(\"base_intake_API\",pinEq(H.pin(JSON.stringify(I,null,2)+\"\\n\"),R.prior_intake)||pinEq(R.prior_intake,D.original_intake),{prior:R.prior_intake});\n ck(\"current_two_sources\",R.sources.length===2&&R.total_source_bytes===9672,{sources:R.sources.map(x=>x.source),bytes:R.total_source_bytes});\n ck(\"finite_source_unchanged\",pinEq(R.sources[0].source,I.sources[0].source),{source:R.sources[0].source});\n for(const x of R.sources){const raw=get(x.source);ck(\"current_source_pin.\"+x.module,pinEq(H.pin(raw),x.source),x.source);ck(\"current_imports.\"+x.module,eq(imports(raw),x.imports),{actual:imports(raw)});ck(\"current_prints.\"+x.module,eq(prints(raw),x.prints),{actual:prints(raw)});ck(\"source_policy.\"+x.module,!/^(?:axiom|opaque|unsafe)\\b/m.test(clean(raw))&&!/\\b(?:sorry|admit|native_decide)\\b/.test(clean(raw)),{});}\n const old=get(D.baseline),now=get(D.current),before=D.old_complete_declaration,after=D.new_complete_declaration,k=D.character_offset;\n ck(\"actual_delta_pins\",pinEq(D.baseline,I.sources[1].source)&&pinEq(D.current,R.sources[1].source),{baseline:D.baseline,current:D.current});\n ck(\"actual_delta_anchor\",old.slice(k,k+before.length)===before&&old.indexOf(before)===old.lastIndexOf(before),{offset:k});\n ck(\"actual_forward_reconstruction\",old.slice(0,k)+after+old.slice(k+before.length)===now,{old_length:old.length,new_length:now.length});\n ck(\"actual_reverse_reconstruction\",now.slice(0,k)+before+now.slice(k+after.length)===old,{offset:k});\n ck(\"actual_minus959_UTF8\",H.pin(now).bytes-H.pin(old).bytes===-959,{delta:H.pin(now).bytes-H.pin(old).bytes});\n const oldDs=A.candidate_declarations.filter(x=>x.module===I.sources[1].module);\n for(const x of oldDs){const d=P.actualDeclarations.find(y=>y.name===x.name);ck(\"unchanged_actual_header.\"+x.name,d.header===x.complete_body.split(\":=\")[0].trim(),{});if(x.name!==\"joined_tag_zero_no_second_gap\")ck(\"unchanged_actual_proof.\"+x.name,d.body===x.complete_body.trim(),{});}\n for(const re of [/^import .*$/gm,/^set_option .*$/gm,/^#print axioms .*$/gm])ck(\"unchanged_actual_commands.\"+re.source,eq(old.match(re),now.match(re)),{lines:now.match(re)});\n const base=get(S.baseline),shared=get(S.current),p=S.original_character_offset;\n ck(\"shared_source_forward\",base.slice(0,p)+S.insertion+base.slice(p)===shared,{bytes:S.added_utf8_bytes});\n ck(\"shared_source_reverse\",shared.slice(0,p)+shared.slice(p+S.insertion.length)===base,{offset:p});\n ck(\"shared_source_pin_binding\",pinEq(S.current,R.current_shared_selector)&&pinEq(S.baseline,I.current_dependencies.ten_clock_source),{current:S.current});\n ck(\"root17_exact_source\",pinEq(root17.current,S.baseline)&&root17.findings.length===0&&root17.counts.total===17,{status:root17.status});\n ck(\"root292_exact_source\",pinEq(root292.source,S.current)&&root292.findings.length===0&&root292.counts.total===292,{status:root292.status});\n ck(\"root1084_exact_original\",pinEq(tenReview.current_source,S.original_reviewed_source)&&tenReview.findings.remaining.length===0,{status:tenReview.status});\n const currentApis=[];\n for(const x of [...A.defining_apis,R.added_defining_api]){\n  const currentSource=x.source.blob===S.baseline.blob?S.current:x.source,raw=get(currentSource),off=raw.indexOf(x.complete_body);\n  ck(\"api_unique.\"+x.namespace+\".\"+x.name,off>=0&&raw.indexOf(x.complete_body,off+1)<0,{source:currentSource,offset:off});\n  ck(\"api_body_pin.\"+x.namespace+\".\"+x.name,pinEq(H.pin(x.complete_body),x.span_pin),x.span_pin);\n  const tail=raw.slice(Math.max(0,off)),marks=[...tail.matchAll(/^(?:(?:@\\[[^\\n]*\\]\\s*)?(?:private|protected)\\s+)?(?:theorem|lemma|def|abbrev|structure|instance|inductive|opaque|axiom)\\b[^\\n]*/gm)].filter(y=>y.index>0);\n  const body=tail.slice(0,marks[0]?.index??tail.length).split(/\\n(?:#print|end |namespace )/)[0];\n  ck(\"api_complete.\"+x.namespace+\".\"+x.name,clean(body)===clean(x.complete_body),{characters:x.complete_body.length});\n  currentApis.push({...x,source:currentSource,historical_source:x.source,offset:off});\n }\n ck(\"current49_complete_apis\",currentApis.length===49,{count:currentApis.length});\n const cds=A.candidate_declarations.map(x=>x.name===\"joined_tag_zero_no_second_gap\"?R.replaced_candidate_declaration:{...x,source:x.module===I.sources[1].module?R.sources[1].source:x.source});\n for(const x of cds){const ds=x.module===I.sources[0].module?P.declarations:P.actualDeclarations,d=ds.find(y=>y.name===x.name);ck(\"candidate_complete.\"+x.module+\".\"+x.name,!!d&&d.body===x.complete_body.trim(),{source:x.source});ck(\"candidate_body_pin.\"+x.name,pinEq(H.pin(x.complete_body),x.span_pin),x.span_pin);}\n ck(\"fourteen_declarations\",P.declarations.length===11&&P.actualDeclarations.length===3&&cds.length===14,{finite:11,actual:3});\n const records=A.closure.records.map(x=>{const r=R.closure_replacements.find(y=>y.before.module===x.module);if(r){ck(\"exact_closure_old.\"+x.module,eq(r.before,x),{old:x.source,current:r.after.source});return r.after;}return x;});\n ck(\"only_two_closure_replacements\",R.closure_replacements.length===2,{modules:R.closure_replacements.map(x=>x.before.module)});\n const byModule=Object.fromEntries(records.map(x=>[x.module,x])),order=A.closure.topological_order,index=Object.fromEntries(order.map((x,i)=>[x,i]));\n ck(\"unique_closure_nodes\",Object.keys(byModule).length===157&&records.length===157,{count:records.length});\n ck(\"topological_exact_nodes\",new Set(order).size===157&&eq([...order].sort(),Object.keys(byModule).sort()),{count:order.length});\n const project=[],std=[];let accepted=0,pending=0;\n for(const x of records){\n  if(x.status===\"ACCEPTED_METADATA_REUSED_NO_BINARY_READ\"){\n   accepted++;const m=metadata.modules[x.module];\n   ck(\"accepted_source.\"+x.module,!!m&&x.source.blob===(m.source_blob??m.source_record?.blob)&&x.source.sha256===(m.source_sha256??m.source_record?.sha256)&&x.source.bytes===(m.source_bytes??m.source_record?.bytes),{source:x.source});\n   ck(\"accepted_imports.\"+x.module,!!m&&eq(x.imports,m.imports),{imports:x.imports});\n  }else{\n   pending++;ck(\"pending_status.\"+x.module,x.status===\"SOURCE_ONLY_STRICT_PENDING\",{status:x.status});\n   const raw=get(x.source);ck(\"pending_source.\"+x.module,pinEq(H.pin(raw),x.source),x.source);ck(\"pending_imports.\"+x.module,eq(imports(raw),x.imports),{imports:x.imports});\n  }\n  for(const d of x.imports){if(d===\"Std\")std.push([x.module,d]);else{project.push([x.module,d]);ck(\"closed_ordered_edge.\"+x.module+\"->\"+d,!!byModule[d]&&index[d]<index[x.module],{});}}\n }\n const sort=xs=>xs.map(x=>JSON.stringify(x)).sort();\n ck(\"project_edge_map\",eq(sort(project),sort(A.closure.project_edges))&&project.length===262,{edges:project.length});\n ck(\"Std_edge_map\",eq(sort(std),sort(A.closure.std_edges))&&std.length===6,{edges:std.length});\n ck(\"historical139_accepted137_pending20\",accepted===137&&pending===20,{accepted,pending,total:records.length,accepted_authority:A.closure.accepted_authority});\n const seen=new Set(),visit=n=>{if(seen.has(n))return;seen.add(n);for(const d of byModule[n].imports)if(d!==\"Std\")visit(d);};for(const r of A.closure.roots)visit(r);\n ck(\"minimal_reachable_closure\",seen.size===records.length&&records.every(x=>seen.has(x.module)),{reachable:seen.size});\n ck(\"currentEarlierClock_pending\",byModule[\"P196.Actual196AZeroEarlierClock\"].source.blob===\"25d5d5e79611d8c976c4ed6429c1de966c419e00\"&&byModule[\"P196.Actual196AZeroEarlierClock\"].status===\"SOURCE_ONLY_STRICT_PENDING\",{source:byModule[\"P196.Actual196AZeroEarlierClock\"].source});\n return{checks,current_apis:currentApis,current_candidates:cds,current_closure:{...A.closure,records,counts:{nodes:records.length,accepted_metadata:accepted,pending_source:pending,project_edges:project.length,std_edges:std.length}},qualifications:[\"Original48 API span identities preserved;20 TenClock spans rebound unchanged to current387113, plus the full shared selector.\",\"Original0319 consumer is historical; only the same-witness joined proof is replaced in currentddf13.\",\"Root17 and Root292 are reused exact source authorities; old28 finite certificates are not recomputed.\"]};\n}",
    "proof_coverage": "function tag0ProofCoverage(P,oldP,A,R,B,H,finiteAudit){\n const checks=[],ck=(id,passed,evidence)=>checks.push({id,passed:!!passed,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\\s/g,\"\");\n const currentTen=B[R.current_shared_selector.blob];\n ck(\"original_Ten_source_pin\",H.pin(B[\"03c042ec9561f78b7723307ddc27fc807fbc695f\"]).sha256===\"6231e432611366cef5594ef73c1108374586c1bee1ad293a99bfd70340f28b0d\",{blob:\"03c042ec9561f78b7723307ddc27fc807fbc695f\"});\n for(const d of oldP.tenDeclarations)ck(\"original_Ten_declaration_verbatim.\"+d.name,currentTen.includes(d.body),{body:H.pin(d.body)});\n ck(\"old28_certificates_verbatim\",oldP.tenDeclarations.filter(d=>/^row_|^return_row_/.test(d.name)).length===28,{reuse:\"Orbit1084; no old finite evaluation\"});\n ck(\"old_complete_frontier_literals\",eq(oldP.levels,P.levels),{old_level_sizes:Object.keys(oldP.levels).filter(x=>x!==\"_\").map(x=>oldP.levels[x].length)});\n const find=(ds,n)=>ds.find(d=>d.name===n)?.body??\"\";\n const rc=find(P.declarations,\"return_certificate\"),sc=find(P.declarations,\"stop_certificate\");\n ck(\"return_dispatch_names\",eq([...rc.matchAll(/exact (return_\\d+)/g)].map(x=>x[1]),[\"return_0\",\"return_1\",\"return_2\",\"return_3\",\"return_4\"]),{source:\"return_certificate\"});\n ck(\"return_dispatch_five_cases\",rc.includes(\"rcases hs with rfl | rfl | rfl | rfl | rfl\")&&rc.includes(\"s ∈ level 4\"),{cases:5});\n ck(\"stop_dispatch_names\",eq([...sc.matchAll(/exact (stop_\\d+) wanted/g)].map(x=>x[1]),[\"stop_0\",\"stop_1\"]),{source:\"stop_certificate\"});\n ck(\"stop_dispatch_two_cases\",sc.includes(\"rcases hs with rfl | rfl\")&&sc.includes(\"s ∈ afterReturn\")&&sc.includes(\"(wanted : Fin 19)\"),{cases:2});\n const main=find(P.declarations,\"no_sixth_step\");\n const required=[\n \"(wanted : Fin 19) (f : Nat → Frame)\",\n \"(h0 : f 0 = initial)\",\n \"(hnext : ∀ n, n < 4 → Next (n+1) 9 (f n) (f (n+1)))\",\n \"(hreturn : Next 5 16 (f 4) (f 5))\",\n \"(hfree : Next 6 wanted.val (f 5) (f 6))\",\n \"have hmem : ∀ n, n ≤ 4 → f n ∈ level n\",\n \"ten_next_mem n (by omega) (f n) (f (n+1))\",\n \"return_certificate (f 4) (hmem 4 (by decide))\",\n \"stop_certificate (f 5) hr wanted\",\n \"exact List.not_mem_nil hbad\"\n ];\n for(let i=0;i<required.length;i++)ck(\"finite_induction_clause.\"+i,compact(main).includes(compact(required[i])),{clause:required[i]});\n const row=find(P.actualDeclarations,\"ten_rows_no_second_gap\");\n const rowClauses=[\n \"(h : TenRows L p v1 v2 v3 v4 u w z y x r) (hL : 10 ≤ L)\",\n \"have hp6 : p 6 ≤ 18\",\n \"columnSum (output v1) L 6 = p 6\",\n \"[nextColumns,h.nine.base.c1,if_pos]\",\n \"h.nine.base.v1p 6 (by omega)\",\n \"columnSum_bounded (output v1) L\",\n \"(fun i _hi => output_bounded v1 i) 6 (by omega)\",\n \"let wanted : Fin 19 := ⟨p 6,by omega⟩\",\n \"physicalFrame L (n+1) v1 v2 v3 v4 u w z y x r\",\n \"ten_physical_next wanted.val L 6\"\n ];\n for(let i=0;i<rowClauses.length;i++)ck(\"physical_free_column.\"+i,compact(row).includes(compact(rowClauses[i])),{clause:rowClauses[i]});\n const join=find(P.actualDeclarations,\"joined_tag_zero_no_second_gap\");\n const joinClauses=[\n \"(hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0 d e1 e2 e3 e4 e5 e6 e7 e8 e9)\",\n \"obtain ⟨e10,_he10,hten⟩\",\n \"joined_tag_zero_ten_rows t L d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead\",\n \"(columnSum e10 (L-3)) hten (by omega) hnines htail\"\n ];\n for(let i=0;i<joinClauses.length;i++)ck(\"same_witness_join.\"+i,compact(join).includes(compact(joinClauses[i])),{clause:joinClauses[i]});\n const final=find(P.actualDeclarations,\"actual_A0_gap_one_or_three\"),old=A.defining_apis.find(x=>x.name===\"actual_A0_tag_two_gap_one\").complete_body;\n const oldHeader=compact(old.split(\":=\")[0]).replace(\"actual_A0_tag_two_gap_one\",\"actual_A0_gap_one_or_three\").replace(/∧m≤3$/,\"∧(m=1∨m=3)\");\n ck(\"full_inherited_public_statement\",compact(final.split(\":=\")[0])===oldHeader,{change:\"Only final gap conclusion m<=3 becomes m=1 or m=3; all original witnesses and tag alternative exact.\"});\n const finalClauses=[\n \"Actual196AZeroTagTwoSmallReturnActual.actual_A0_tag_two_gap_one t L m d ht hm hwide hcan hp\",\n \"have hmne : m ≠ 2\",\n \"rcases htags with hz | htwo\",\n \"simpa only [heq,Nat.reduceAdd] using hreturn\",\n \"joined_tag_zero_no_second_gap (t-4) (L-2)\",\n \"(fun i hi hi4 => (hrun i hi (by omega)).1) hr\",\n \"have hm13 : m = 1 ∨ m = 3 := by omega\",\n \"j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,hm13\"\n ];\n for(let i=0;i<finalClauses.length;i++)ck(\"actual_same_witness_consumer.\"+i,compact(final).includes(compact(finalClauses[i])),{clause:finalClauses[i]});\n ck(\"free_output_exhausted_by_direct_models\",finiteAudit.tables.filter(x=>x.column===6).every(x=>x.outputs.length===0),{values:\"every0..18; no prescribed postreturn coefficient\"});\n return{checks,old_certificate_reuse:{declarations:53,closed_certificates:28,source:\"03c042ec9561f78b7723307ddc27fc807fbc695f\"},source_scope:{tag0_gap2_excluded:true,actual_original_min_age:126,output:\"same canonical four rows and nine joined witnesses, (j=0 or (j=2 and m=1)), m=1 or3\",tag2_gap1_package_imported:false}};\n}",
    "artifact_verifier": "function tag0ArtifactAudit(raws,pins,H,metadataRaw,metadataPin,sourceBodies,currentClosure,finiteAudit,authorAudit,currentAPIs){\n const checks=[],ck=(id,passed,evidence)=>checks.push({id,passed:!!passed,evidence}),p3=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n for(const [key,s] of Object.entries(raws)){ck(\"artifact_identity.\"+key,eq(H.pin(s),p3(pins[key])),pins[key]);ck(\"artifact_JSON.\"+key,typeof JSON.parse(s)===\"object\",{bytes:pins[key].bytes});}\n ck(\"accepted139_authority_identity\",eq(H.pin(metadataRaw),p3(metadataPin)),metadataPin);\n const A=JSON.parse(raws.APIs),R=JSON.parse(raws.Rebase),I=JSON.parse(raws.Intake);\n ck(\"intake_API_identity\",eq(p3(I.api_package),p3(pins.APIs)),{pin:pins.APIs});\n ck(\"intake_audit_identity\",eq(p3(I.full_audit),p3(pins.AuthorAudit)),{pin:pins.AuthorAudit});\n ck(\"intake_author_helper_identity\",eq(p3(I.pure_data_helpers),p3(pins.AuthorHelpers)),{pin:pins.AuthorHelpers});\n ck(\"rebase_old_intake_identity\",eq(p3(R.prior_intake),p3(pins.Intake)),{pin:pins.Intake});\n ck(\"rebase_old_API_identity\",eq(p3(R.prior_api),p3(pins.APIs)),{pin:pins.APIs});\n ck(\"rebase_old_audit_identity\",eq(p3(R.prior_audit),p3(pins.AuthorAudit)),{pin:pins.AuthorAudit});\n ck(\"rebase_delta_identity\",eq(p3(R.delta),p3(pins.RebaseDelta)),{pin:pins.RebaseDelta});\n const root881=JSON.parse(raws.SmallReturnReview),by=Object.fromEntries(currentClosure.records.map(x=>[x.module,x]));\n for(const x of root881.sources)ck(\"Root881_same_source.\"+x.module,eq(p3(x.source),p3(by[x.module].source)),{source:by[x.module].source});\n const cap1471=JSON.parse(raws.SmallPairsFiniteReview);\n ck(\"Cap1471_no_findings\",cap1471.findings.source.length===0,{status:cap1471.status});\n ck(\"Root881_no_findings\",root881.findings.Lean_source.length===0,{status:root881.status});\n const f=finiteAudit.tables,ret=f.filter(x=>x.column===5).flatMap(x=>x.outputs);\n ck(\"author_two_return_witnesses_exact\",eq(ret,authorAudit.search.allEdges[0].edges.map(x=>({input:x.input,bits:x.bits,output:x.output,next:x.next}))),{edges:ret});\n ck(\"author_unrestricted_column_empty\",f.filter(x=>x.column===6).every(x=>x.outputs.length===0)&&authorAudit.search.allEdges[1].edges.length===0,{outputs:0});\n const correction=JSON.parse(raws.PriorMetadataCorrection),cp=pins.PriorMetadataCorrection;\n ck(\"Root881_prior_metadata_correction\",eq(p3(root881.findings.metadata[0].correction),p3(cp)),{correction:cp});\n ck(\"Cap1471_prior_metadata_correction\",eq(p3(cap1471.findings.metadata_qualification.correction),p3(cp)),{correction:cp});\n ck(\"prior_catalogue24edges25vertices\",correction.current_counts.selector_edges===24&&correction.current_counts.prefix_vertices===25,{counts:correction.current_counts});\n const apiPins=new Set(currentAPIs.map(x=>x.source.blob));\n ck(\"six_complete_defining_source_bodies\",apiPins.size===6,{source_blobs:[...apiPins]});\n ck(\"current_source_bytes9672\",R.total_source_bytes===9672&&R.sources.reduce((n,x)=>n+H.pin(sourceBodies[x.source.blob]).bytes,0)===9672,{finite:3546,actual:6126});\n ck(\"eight_complete_current_bodies\",new Set([...apiPins,...R.sources.map(x=>x.source.blob)]).size===8,{defining:6,candidate:2});\n return{checks};\n}"
  },
  "run": "function reproduceTagZeroGapTwo(bundle,artifactRaws,sourceBodies,acceptedMetadataRaw){\n const H=eval(\"(\"+bundle.helpers_factory+\")\")(bundle.codec_functions),f={};for(const[k,v]of Object.entries(bundle.functions))f[k]=eval(\"(\"+v+\")\");\n const I=JSON.parse(artifactRaws.Intake),A=JSON.parse(artifactRaws.APIs),R=JSON.parse(artifactRaws.Rebase),D=JSON.parse(artifactRaws.RebaseDelta),S=JSON.parse(artifactRaws.SharedDelta),md=JSON.parse(acceptedMetadataRaw);\n const P=f.source_parser(sourceBodies[R.sources[0].source.blob],sourceBodies[R.sources[1].source.blob],sourceBodies[R.current_shared_selector.blob]);\n const oldP=f.source_parser(sourceBodies[R.sources[0].source.blob],sourceBodies[R.sources[1].source.blob],sourceBodies[S.original_reviewed_source.blob]);\n const binding=f.binding_verifier(I,A,R,D,S,sourceBodies,P,md,H,JSON.parse(artifactRaws.TenAliasReview),JSON.parse(artifactRaws.SharedSelectorReview),JSON.parse(artifactRaws.TenOriginalReview));\n const finite=f.finite_verifier(P,f.direct_engine,f.balance_engine);\n const proof=f.proof_coverage(P,oldP,A,R,sourceBodies,H,finite);\n const artifacts=f.artifact_verifier(artifactRaws,bundle.inputs.artifacts,H,acceptedMetadataRaw,bundle.inputs.accepted_metadata,sourceBodies,binding.current_closure,finite,JSON.parse(artifactRaws.AuthorAudit),binding.current_apis);\n const checks=[...binding.checks,...finite.checks,...proof.checks,...artifacts.checks];\n return{checks,failures:checks.filter(x=>!x.passed),counts:{binding:binding.checks.length,finite:finite.checks.length,proof:proof.checks.length,artifact:artifacts.checks.length,data:checks.length,manual:bundle.manual_dispositions.length,total:checks.length+bundle.manual_dispositions.length},finite_evidence:finite.tables,resource_scope:finite.counts,current_closure:binding.current_closure,current_apis:binding.current_apis,current_candidates:binding.current_candidates,manual_dispositions:bundle.manual_dispositions};\n}",
  "run_contract": "Provide exact raw JSON text by artifact key, exact Lean source text by blob, and the exact139 metadata text. Only this independent review code is evaluated; no author or project helper, compiler, binary object, workflow or native process is invoked.",
  "manual_dispositions": [
    {
      "name": "Current exact source scope",
      "passed": true,
      "disposition": "Both new sources were read completely. Current ddf13 replaces only the duplicated joined proof of0319; all three public headers, two other proofs, imports, options, prints, and finiteef81 are unchanged."
    },
    {
      "name": "Inherited finite authority",
      "passed": true,
      "disposition": "Every one of53 original TenClock declarations, including28 old closed certificates and complete frontier literals, is verbatim in current387113. Orbit1084, Root17 and Root292 are reused within their exact scope; old finite data are not recomputed."
    },
    {
      "name": "Certificate domain",
      "passed": true,
      "disposition": "Next quantifies the oldest Fin19 input and ten Fin2 reverse ports. Certificate covers exactly that complete domain through Guard, upperStep and lower step. Inactive branches are True, while every successful transition must belong to its declared frontier."
    },
    {
      "name": "New literal coverage",
      "passed": true,
      "disposition": "The five return certificate inputs are exactly all five level4 frames, and the two universal stop inputs are exactly afterReturn. The dispatchers enumerate every branch once and preserve the requested output parameter."
    },
    {
      "name": "Independent finite models",
      "passed": true,
      "disposition": "A direct flat-frame digit/carry evaluator and a separate ten-row linear digit-balance evaluator agree on all136192 new input vectors. Exactly the two declared return frames survive, with complete input/port witnesses retained."
    },
    {
      "name": "Unrestricted following column",
      "passed": true,
      "disposition": "Both afterReturn frames have no next transition for any output0..18. The two universally quantified Fin19 stop certificates impose no selected postreturn digit or additional prefix assumption."
    },
    {
      "name": "Finite induction",
      "passed": true,
      "disposition": "no_sixth_step keeps the same function f, proves its first four states lie in the inherited levels, applies the new return certificate at column5, and obtains membership in the empty frontier at column6."
    },
    {
      "name": "Actual coefficient bound",
      "passed": true,
      "disposition": "The same retained nonoverflow v1→p link identifies p6 with columnSum(output v1)L6. output_bounded and columnSum_bounded establish p6<=18 without an additional hypothesis on the target row."
    },
    {
      "name": "Physical index boundary",
      "passed": true,
      "disposition": "The physical theorem requires L>=10, so every scanned column1..6 is strictly below the oldest widthL-3. The joined theorem's L>=11 implies this bound and the shared selector's L>=8; no centre or late-width condition is introduced."
    },
    {
      "name": "Same canonical predecessor",
      "passed": true,
      "disposition": "The rebased consumer applies Root292's shared selector to its supplied JoinedNine witness. The same e9 selects the same e10, and every TenRows row is the columnSum of that retained canonical witness."
    },
    {
      "name": "Width and time transport",
      "passed": true,
      "disposition": "The shared selector explicitly returns e10 canonical at t-10 and widthL-3, with all forward column identities. The consumer uses precisely those rows and ports; no scalar-completed or independently selected substitute enters the proof."
    },
    {
      "name": "Original A0 witness preservation",
      "passed": true,
      "disposition": "The complete old Root881 A0 statement is preserved except its final m<=3 conclusion becomes m=1 or m=3. All four canonical rows, four carries, prefixes, complete ordinary edges, and nine joined witnesses remain exact."
    },
    {
      "name": "Gap2 specialization",
      "passed": true,
      "disposition": "Under m=2, the original width2*m+9<=L gives joined widthL-2>=11. The inherited return is at column5 and the run provides columns1..4. The original age126 gives a valid joined age at least122."
    },
    {
      "name": "Remaining tag alternative",
      "passed": true,
      "disposition": "The final result retains j=0 or(j=2 and m=1). This package does not import the newer tag2-gap1 exclusion. It proves m=1 or3 under its own age126 hypotheses; it does not alone prove tag0 for the gap1 case."
    },
    {
      "name": "Source and API compatibility",
      "passed": true,
      "disposition": "All49 current complete defining API spans are exact in six full defining source bodies. The source applications, conjunction projections, Fin bounds, natural-subtraction indices and List.not_mem_nil application match those contracts."
    },
    {
      "name": "Current closure and history",
      "passed": true,
      "disposition": "The157-node closure is exact and topological under the declared historical139 metadata authority:137 accepted identities and20 source-only pending identities. Current EarlierClock25d5 is explicit. Old intake/consumer/alias versions and the earlier24-edge catalogue correction remain historical."
    },
    {
      "name": "Finite resource scope",
      "passed": true,
      "disposition": "Seven new closed certificate theorems cover43 wanted/frame contexts. The independent data comparison coalesces the universal output parameter and checks136192 distinct input vectors. No Lean execution or performance claim is inferred from these data checks."
    },
    {
      "name": "Conclusion boundary",
      "passed": true,
      "disposition": "No source finding or edit is required. The exact current sources are ready for a separately authorized strict batch subject to all pending prerequisites. Compilation, replay, imported axioms and admission remain pending; no unconditional decimal196 conclusion follows."
    }
  ],
  "harness_corrections": [
    {
      "check": "root1084_exact_original",
      "original_assumption": "findings is an array",
      "actual_schema": "findings has resolved and remaining arrays",
      "correction": "require findings.remaining.length===0; preserve the resolved redundant-tactic history",
      "source_change": false
    },
    {
      "check": "accepted_source.P196.Actual196AZeroNineRun",
      "original_assumption": "every accepted source blob is top-level source_blob",
      "actual_schema": "the exact NineRun admission uses source_record.blob",
      "correction": "read the explicit top-level or source_record identity and require all three content fields exactly",
      "source_change": false
    },
    {
      "check": "prior Cap1471 and Root881 findings schemas",
      "original_assumption": "findings is an array",
      "actual_schema": "source or Lean_source arrays plus explicit historical metadata qualification",
      "correction": "require empty source findings arrays; retain corrected24edges/25vertices metadata qualification",
      "source_change": false
    }
  ],
  "expected": {
    "binding": 833,
    "finite": 65,
    "proof": 94,
    "artifact": 47,
    "manual": 18,
    "data": 1039,
    "total": 1057
  },
  "qualifications": [
    "All28 original TenClock certificate declarations are verified unchanged and reused from Orbit1084, Root17 and Root292.",
    "Current49 defining API bodies and all20 pending source bodies are hash-bound; no accepted object decoding.",
    "The four newer tag2-gap1 source modules are not imports of this source package."
  ]
}

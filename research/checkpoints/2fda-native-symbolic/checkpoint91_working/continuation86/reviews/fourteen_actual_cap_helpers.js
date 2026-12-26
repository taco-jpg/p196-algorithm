{
  "schema": "p196.independent-fourteen-actual.helpers.v1",
  "scope": "Data/source bindings and scalar boundary checks only; not a Lean invocation.",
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
  "source_verifier": "function verifyActualSource(d,H) {\n const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});\n const eq=(a,b)=>H.equal(a,b),pin=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});\n const src=d.source,p=d.pkg;\n ck(\"source_identity\",eq(H.pin(src),pin(p.source)),pin(p.source));\n ck(\"package_identity\",eq(H.pin(d.packageBody),d.packagePin),d.packagePin);\n const inv=[...src.matchAll(/^(private )?(theorem|def|structure) ([A-Za-z0-9_]+)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3],start:m.index}));\n ck(\"complete_declarations\",eq(inv.map(x=>x.name),p.candidate_declarations.map(x=>x.name))&&inv.length===21,{count:inv.length});\n ck(\"declaration_types\",inv.filter(x=>x.kind===\"theorem\").length===16&&inv.filter(x=>x.kind===\"def\").length===3&&inv.filter(x=>x.kind===\"structure\").length===2,{theorems:16,definitions:3,structures:2});\n ck(\"two_public_endpoints\",eq(inv.filter(x=>!x.private).map(x=>x.name),[\"joined_tag_two_no_fourth\",\"actual_A0_tagged_gap_three\"]),p.endpoints);\n ck(\"two_exact_prints\",eq([...src.matchAll(/^#print axioms (\\S+)/gm)].map(m=>m[1]),[\"joined_tag_two_no_fourth\",\"actual_A0_tagged_gap_three\"]),null);\n ck(\"strict_options\",eq([...src.matchAll(/^set_option ([^\\n]+)/gm)].map(m=>m[1]),[\"autoImplicit false\",\"Elab.async false\",\"maxRecDepth 100000\",\"maxHeartbeats 4000000\"]),null);\n ck(\"no_escape_or_invalid_binder\",!/\\b(sorry|admit|unsafe|native_decide|run_tac)\\b/.test(src)&&!/^\\s*axiom\\s/m.test(src)&&!/\\(h\\w*\\s*:\\s*∀[^\\n]*→[^\\n]*,\\s*\\n/.test(src),null);\n for(const a of p.candidate_declarations)ck(\"declaration:\"+a.name,src.slice(a.span.start,a.span.end)===a.span.text&&eq(H.pin(a.span.text),pin(a.pin)),{start:a.span.start,end:a.span.end,pin:pin(a.pin)});\n ck(\"API_count\",p.defining_apis.length===37,{count:p.defining_apis.length});\n for(const a of p.defining_apis) {\n  const b=d.bodies[a.source.blob];\n  ck(\"API_source:\"+a.name,typeof b===\"string\"&&eq(H.pin(b),pin(a.source)),pin(a.source));\n  ck(\"API_span:\"+a.name,typeof b===\"string\"&&b.slice(a.span.start,a.span.end)===a.span.text&&eq(H.pin(a.span.text),pin(a.pin)),{source:a.source.blob,pin:pin(a.pin)});\n }\n for(const a of d.supplementaryAPIs) {\n  const b=d.bodies[a.source.blob];ck(\"supplementary_API:\"+a.name,typeof b===\"string\"&&eq(H.pin(b),pin(a.source))&&b.slice(a.span.start,a.span.end)===a.span.text&&eq(H.pin(a.span.text),pin(a.pin)),{source:a.source.blob,pin:pin(a.pin)});\n }\n const oh=p.defining_apis.find(a=>a.name===\"actual_A0_tagged_earlier\").span.text.split(\":= by\")[0].trim();\n const nh=p.candidate_declarations.find(a=>a.name===\"actual_A0_tagged_gap_three\").span.text.split(\":= by\")[0].trim();\n const transformed=oh.replace(\"actual_A0_tagged_earlier\",\"actual_A0_tagged_gap_three\").replace(\"113 ≤ t\",\"117 ≤ t\").replace(\"        JoinedNine\",\"        Actual196AZeroTaggedClock.JoinedNine\").replace(\"m≤4\",\"m≤3\");\n ck(\"all_public_witness_fields_retained\",transformed===nh,{only_statement_changes:[\"name\",\"age113_to117\",\"qualified_JoinedNine\",\"tag2_m4_to_m3\"]});\n ck(\"same_chosen_oldest_rows\",src.includes(\"actual_tag_two_two_before (t-9) (L-3) e9\")&&src.includes(\"actual_deep (t-11) L e11\")&&src.includes(\"actual_three_eleven_before (t-2) (L-4) f\"),null);\n return{checks,declarations:inv};\n}",
  "closure_verifier": "function verifyActualClosure(d,H) {\n const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});\n const eq=(a,b)=>H.equal(a,b),pin=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});\n const imports=s=>[...s.matchAll(/^import\\s+(\\S+)/gm)].map(m=>m[1]),p=d.pkg,md=d.metadata,bodies=d.bodies;\n ck(\"metadata_identity\",eq(H.pin(d.metadataBody),pin(p.closure.accepted_authority))&&Object.keys(md.modules).length===139,pin(p.closure.accepted_authority));\n const records=p.closure.records,by=Object.fromEntries(records.map(r=>[r.module,r]));\n ck(\"closure_nodes_unique\",records.length===149&&Object.keys(by).length===149,{nodes:records.length});\n ck(\"candidate_root\",p.closure.root===p.module&&by[p.module]?.source.blob===p.source.blob,p.closure.root);\n const aa=records.filter(r=>r.status===\"ACCEPTED_METADATA_REUSED_NO_BINARY_READ\"),pp=records.filter(r=>r.status===\"SOURCE_ONLY_STRICT_PENDING\");\n ck(\"accepted_pending_partition\",aa.length===137&&pp.length===12,{accepted:aa.length,pending:pp.length});\n for(const r of aa) {const a=md.modules[r.module];ck(\"accepted_record:\"+r.module,!!a&&r.source.blob===(a.source_blob??a.source_record?.blob)&&r.source.sha256===a.source_sha256&&r.source.bytes===a.source_bytes&&eq(r.imports,a.imports),{source:r.source,imports:r.imports});}\n for(const r of pp) {const b=bodies[r.source.blob];ck(\"pending_source:\"+r.module,typeof b===\"string\"&&eq(H.pin(b),pin(r.source)),pin(r.source));ck(\"pending_imports:\"+r.module,typeof b===\"string\"&&eq(imports(b),r.imports),r.imports);}\n const project=[],std=[];for(const r of records)for(const i of r.imports)(i===\"Std\"?std:project).push([r.module,i]);\n const sorted=a=>a.map(x=>JSON.stringify(x)).sort();\n ck(\"complete_project_edges\",eq(sorted(project),sorted(p.closure.project_edges))&&project.length===247,{edges:project.length});\n ck(\"complete_Std_edges\",eq(sorted(std),sorted(p.closure.std_edges))&&std.length===6,{edges:std.length});\n for(const [a,b]of project)ck(\"closed_edge:\"+a+\"->\"+b,!!by[a]&&!!by[b],null);\n const active=new Set(),done=new Set(),cycles=[];function walk(n){if(active.has(n)){cycles.push(n);return;}if(done.has(n))return;active.add(n);for(const i of by[n].imports)if(i!==\"Std\"&&by[i])walk(i);active.delete(n);done.add(n);}walk(p.module);\n ck(\"exact_acyclic_transitive_closure\",cycles.length===0&&done.size===149,{visited:done.size,cycles});\n ck(\"no_failed_Predecessor_Onset_dependency\",!records.some(r=>/Actual196OverflowPredecessor|TwelveOnset/.test(r.module)),null);\n ck(\"SixClock_comment_only_successor\",d.sixOld.replace(\", not native_decide\",\"\")===d.sixCurrent&&d.sixOld.split(\", not native_decide\").length===2,{old:H.pin(d.sixOld),current:H.pin(d.sixCurrent),deleted_bytes:19});\n for(const [key,e]of Object.entries(d.reviewBindings))ck(\"review_authority:\"+key,eq(H.pin(e.body),e.pin),e.pin);\n for(const n of d.namespaceBindings)ck(\"namespace_resolution:\"+n.name,typeof bodies[n.blob]===\"string\"&&new RegExp(\"^namespace \"+n.name.replaceAll(\".\",\"\\\\.\")+\"\\\\b\",\"m\").test(bodies[n.blob]),{blob:n.blob});\n return{checks};\n}",
  "case_verifier": "function verifyActualCases(d,H) {\n const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});\n const eq=(a,b)=>H.equal(a,b),p=d.pkg,given=d.finiteData;\n const tailNames=[\"x\",\"y\",\"z\",\"w\",\"u\",\"v4\",\"v3\",\"v2\",\"v1\"],tailOffsets=[3,2,2,2,1,0,0,0,0];\n const options=[[7,3,10,2],[16,3,10,2],[16,12,10,2],[7,8,15,11],[16,8,15,11],[16,17,15,11]],branches=[];\n for(let j=0;j<6;j++) {\n  const [u,v,z,a]=options[j],long=u===7;\n  const lead=long?[[1,[12]],[0,[3,11]],[0,[7,3]]]:[[1,[16,10]],[0,[7,8]]];\n  const spec=lead.concat([[1,[14,u,v]],[0,[5,12,z]],[1,[11,5,a]],[0,[2,7,7]],[0,[4,14,15]],[1,[9]],[1,[10]],[0,[1]],[0,[2]],[0,[4]],[0,[8]]]);\n  const heads=spec.map(r=>r[1][0]),growth=spec.map(r=>r[0]);\n  const initial=spec.map(([g,pr],i)=>{const h=pr[0],y=heads[i+1]??16;return[g===1?h:0,Math.floor(h/10),g===1?1:Math.max(0,y+10*Math.floor(h/10)-2*h)];});\n  const offsets=growth.map((_,i)=>growth.slice(i).reduce((a,b)=>a+b,0));\n  const names=(long?[\"r14\",\"r13\",\"r12\"]:[\"r13\",\"r12\"]).concat([\"r11\",\"r10\"],tailNames);\n  const expectedOffsets=(long?[5,4,4]:[5,4]).concat([4,3],tailOffsets);\n  ck(\"literal_spec:\"+j,eq(spec,given.spec[j]),{spec});\n  ck(\"derived_initial:\"+j,eq(initial,given.initial[j]),{initial});\n  ck(\"width_growth_equations:\"+j,eq(offsets,expectedOffsets)&&offsets[0]===5,{names,offsets,growth});\n  const decl=p.candidate_declarations.find(a=>a.name===\"case_\"+j).span.text;\n  const fits=[...decl.matchAll(/fit_(one|two|three)\\s+\\(L-(\\d+)\\)\\s+([01])\\s+(\\d+)(?:\\s+(\\d+))?(?:\\s+(\\d+))?\\s+(r\\d+)/g)].map(m=>({kind:m[1],offset:+m[2],grow:+m[3],prefix:m.slice(4,7).filter(x=>x!==undefined).map(Number),name:m[7]}));\n  const nr=spec.length-9;\n  ck(\"case_physical_prefix:\"+j,eq(fits.map(f=>[f.grow,f.prefix]),spec.slice(0,nr))&&eq(fits.map(f=>f.name),names.slice(0,nr))&&eq(fits.map(f=>f.offset),offsets.slice(0,nr)),fits);\n  ck(\"case_same_tail:\"+j,decl.includes(\"tail_chain L \"+a+\" p v1 v2 v3 v4 u w z y x hb hx\")&&decl.includes(\"physical_no_seventh \"+j+\" (by decide)\")&&decl.includes(\"spec \"+j)&&decl.includes(\"initial \"+j),null);\n  const desc=p.case_bindings.find(v=>v.case===j&&v.check===\"chronological_length\");\n  ck(\"author_case_table:\"+j,desc?.length===spec.length&&eq(desc.heads,heads)&&eq(desc.growth,growth)&&eq(desc.initial,initial),null);\n  const sup=p.width_time_supplement.find(s=>s.cases.includes(j)),times=names.map((_,i)=>spec.length-i+4);\n  ck(\"chronological_time_table:\"+j,eq(sup.names,names)&&eq(sup.growth,growth)&&eq(sup.rows.map(r=>r.width_subtraction),offsets)&&eq(sup.rows.map(r=>r.original_time_subtraction),times),{rows:sup.rows});\n  branches.push({case:j,source_branch:[14,u,v],spec,initial,names,width_offsets:offsets,time_offsets:times});\n }\n return{checks,branches};\n}",
  "authority_verifier": "function verifyActualAuthorities(d,H){\n const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,detail}),p=x=>({blob:x.blob,sha256:x.sha256,bytes:x.bytes}),eq=H.equal;\n ck(\"intake_identity\",eq(H.pin(d.intakeBody),d.intakePin),d.intakePin);\n const bindings={source:\"Actual\",package:\"ActualPackage\",physical_current_source:\"Physical\",physical_current_package:\"PhysicalPackage\",physical_original_package:\"PhysicalOriginalPackage\",physical_scope_delta:\"PhysicalDelta\",finite_source:\"Finite\",interface:\"Interface\"};\n for(const [field,key]of Object.entries(bindings))ck(\"intake_binding:\"+field,eq(p(d.intake[field]),d.artifactPins[key]),d.artifactPins[key]);\n ck(\"intake_actual_counts\",d.intake.counts.source_declarations===21&&d.intake.counts.endpoints===2&&d.intake.counts.defining_apis===37&&d.intake.counts.modules===149&&d.intake.counts.accepted===137&&d.intake.counts.pending===12&&d.intake.counts.project_edges===247&&d.intake.counts.std_edges===6,d.intake.counts);\n ck(\"reviewed_current_Physical\",d.reviewBindings.Physical.body.includes(d.artifactPins.Physical.blob)&&d.reviewBindings.Physical.body.includes(\"PASS_SOURCE_ONLY_STRICT_PENDING\"),d.reviewBindings.Physical.pin);\n ck(\"reviewed_exact_Finite\",d.reviewBindings.Finite.body.includes(d.artifactPins.Finite.blob)&&d.reviewBindings.Finite.body.includes(d.artifactPins.Interface.blob),d.reviewBindings.Finite.pin);\n ck(\"reviewed_current_Tagged\",d.reviewBindings.Tagged.body.includes(\"b02950c60768499bdf311a9736e05249bce23aa8\"),d.reviewBindings.Tagged.pin);\n ck(\"reviewed_current_selectors\",d.reviewBindings.Selectors.body.includes(\"71c6e999e146ea7cd778e33a8cfa60a9e27a065f\")&&d.reviewBindings.Selectors.body.includes(\"c0b5043a1d1a264b0a295c36546b3297b1d5503f\"),d.reviewBindings.Selectors.pin);\n const nine=d.metadata.modules[\"P196.Actual196AZeroNineRun\"];\n ck(\"NineRun_nested_original_authority\",eq(H.pin(d.bodies[nine.source_record.blob]),p(nine.source_record))&&nine.source_record.sha256===nine.source_sha256&&nine.source_record.bytes===nine.source_bytes&&nine.original_run===51918389482&&nine.original_attempt===1,{source_record:nine.source_record,root_admission:nine.root_admission});\n const timing=[];\n for(let t=117;t<=130;t++){\n  const pt=t-4,x=pt-9,e11=pt-11,s=e11-2,g=s-1;\n  const ok=pt>=113&&x>=102&&e11>=102&&s>=100&&g>=99;\n  timing.push({t,p_time:pt,ninth_time:x,eleventh_time:e11,W3_row_time:s,growth_row_time:g,pass:ok});\n }\n ck(\"earliest_time_boundaries\",timing.every(x=>x.pass),timing);\n const widths=[];\n for(let L=17;L<=32;L++){const pL=L-2;const oldest=pL-5;widths.push({original_width:L,p_width:pL,oldest_width:oldest,pass:pL>=13&&oldest>=8});}\n ck(\"m4_original_width_boundaries\",widths.every(x=>x.pass),widths);\n ck(\"helper_interior_bound\",Array.from({length:8},(_,i)=>i).filter(i=>i>0).every(i=>i<8),{physical_indices:[1,2,3,4,5,6,7],minimum_row_width:8});\n return{checks,timing,widths};\n}",
  "input_pins": {
    "Actual": {
      "blob": "774b425a8a7386b6d66b77882c952c5a2248cfcd",
      "sha256": "28c8daaaf544cb35364ff9ebf64e05bf1ba9b27f12bba98f48c6b2f89dcb7221",
      "bytes": 36994
    },
    "ActualPackage": {
      "blob": "d76f1aaf6a519a26deab3c96a0fa84eb1d905925",
      "sha256": "05714196ab74c4caa3e0cca01007a1145c59d8db292a84d0590288efc4a209bd",
      "bytes": 331085
    },
    "Physical": {
      "blob": "80b9b97ad6e4765f86c5d5605f2adf9e52fcf658",
      "sha256": "c33b447963864ff95b13bdf42e2812eb9f5f19c975781b3b04b3a89718a9e965",
      "bytes": 11887
    },
    "PhysicalPackage": {
      "blob": "4b540be8ced1542b9983745e193c98eeaf5368d8",
      "sha256": "fdb0e3c5d55ce45ed51a2cccf2ab7d601cb3e2476b3c10524f70a7477379c7e3",
      "bytes": 22468
    },
    "PhysicalOriginalPackage": {
      "blob": "2ae04070748cca6041cb2ed62a0c9389c02264bb",
      "sha256": "57e769077cca6a0a6f541f1e4f0b6368dfffdb876554a184cb3bcefc83d383fb",
      "bytes": 58759
    },
    "PhysicalDelta": {
      "blob": "e93815c4af83a0bcf6e6c846674b5137ce9af251",
      "sha256": "c9430e89a9659d7cf84efe707c60076b208691bd6dc54a3b33c1d73ee8a29a78",
      "bytes": 1132
    },
    "Finite": {
      "blob": "645821939f4502caa3e745eae9023e9305ac4385",
      "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
      "bytes": 84595
    },
    "Interface": {
      "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
      "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
      "bytes": 2962
    },
    "intake": {
      "blob": "cd6ae73e644fefff31531a3aa1357bb4a410561f",
      "sha256": "eeda72e1c72e0b19baab0de990ee5f31a4d712f3b53a3f8157deb76db71e7d08",
      "bytes": 2483
    },
    "accepted_metadata": {
      "blob": "41f486571bc01162ae0bc91e044fa1387282fc97",
      "sha256": "ebbac0d3a4f7542abb37248d28531f1dc67a7edbf0adc148624bc6f4d6507338",
      "bytes": 300724
    },
    "source_bodies": [
      {
        "blob": "80b9b97ad6e4765f86c5d5605f2adf9e52fcf658",
        "sha256": "c33b447963864ff95b13bdf42e2812eb9f5f19c975781b3b04b3a89718a9e965",
        "bytes": 11887
      },
      {
        "blob": "17686916b5f314b80eb5810c707af64db439b071",
        "sha256": "d80fb8350ba54beea0a06ecfbe0e7f89f1cd07ea85b0fe6ee543e85f843d7bea",
        "bytes": 11932
      },
      {
        "blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
        "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
        "bytes": 218799
      },
      {
        "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
        "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
        "bytes": 2962
      },
      {
        "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
        "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
        "bytes": 76077
      },
      {
        "blob": "774b425a8a7386b6d66b77882c952c5a2248cfcd",
        "sha256": "28c8daaaf544cb35364ff9ebf64e05bf1ba9b27f12bba98f48c6b2f89dcb7221",
        "bytes": 36994
      },
      {
        "blob": "a9d1be1ef396c1e21d4086bfcc88f46ef8b13289",
        "sha256": "cd502c806ec85533be7c24711dd166d25a4655d22506d56b8fb118492c7ed255",
        "bytes": 1492
      },
      {
        "blob": "1d45a5238c7ba3237eb0077967f964efa7058f69",
        "sha256": "3623b348ed4e8a10e696aef76c3cdcd04c326f49614389903c68f67694ed229a",
        "bytes": 26283
      },
      {
        "blob": "03c042ec9561f78b7723307ddc27fc807fbc695f",
        "sha256": "6231e432611366cef5594ef73c1108374586c1bee1ad293a99bfd70340f28b0d",
        "bytes": 24807
      },
      {
        "blob": "645821939f4502caa3e745eae9023e9305ac4385",
        "sha256": "ff3d0827b6e0811e4692b3f50c9ebc51f98f3f156e6fe2016ca8d2f3ab9a87d5",
        "bytes": 84595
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
        "blob": "6be19c3b3a51486ec261df70861b2d44c02fb98b",
        "sha256": "c414485968092d05559f6ffd8496c1045a4dbabbac4d0f568a09bd840444b755",
        "bytes": 8182
      },
      {
        "blob": "0e6940925d04ed18948f7160d24cac93754ea4ca",
        "sha256": "f60800f98e4a61bcae518796be93d9b3c0ddd39626f1bd9d1d9acd751efdd352",
        "bytes": 25357
      },
      {
        "blob": "5fa60564258fa55a3b2ea8eb86889030fef6625e",
        "sha256": "632783142b85e7526f25d42a16a0321c29f198f4ac7bf7a4c63cbdbf8225faad",
        "bytes": 20367
      },
      {
        "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647",
        "sha256": "12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5",
        "bytes": 12661
      },
      {
        "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b",
        "sha256": "277ae593045686ad29a01f10736e467911c521d7a5b4be7d9e6f7fa8e12d42d8",
        "bytes": 6941
      },
      {
        "blob": "1dfdfe59a3cb64be0b90cd1dfea9efe8f5aa4b26",
        "sha256": "1325ca987388d86b8d2fd8fb463d54eaaa7916961586f4d36926dbf6d8de86d9",
        "bytes": 32759
      }
    ],
    "reviews": {
      "Physical": {
        "blob": "89705e095869c1766d74c1db10e8c4d2cb84aa95",
        "sha256": "ffede6e3083f36e1bc08a88509546c7b97bb46ba7543deb1023dd77d3428d868",
        "bytes": 11779
      },
      "Finite": {
        "blob": "c049022c72d709c30ec1d13b3e1e236f0fcb0843",
        "sha256": "4ad1f69ba9485f287924a61af4f0751eb32ff158205c3b294be9b5507b04597f",
        "bytes": 10265
      },
      "Selectors": {
        "blob": "0d634912487c48fb0dc273be1aa52a1fa8f61bea",
        "sha256": "20d9c004530fc7752314ac8798cd0ab7cc79a73268462848a88d809adb092f11",
        "bytes": 7246
      },
      "Tagged": {
        "blob": "b9176887254dd67058d81cb47450589505914533",
        "sha256": "00ba336610e30c32053834bab3b1f5abed90991c9d3c2ea480f966ef4c56e7c5",
        "bytes": 12829
      }
    }
  },
  "supplementary_APIs": [
    {
      "name": "SixWitness",
      "source": {
        "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
        "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
        "bytes": 76077
      },
      "span": {
        "start": 61491,
        "end": 62854,
        "text": "def SixWitness (t L : Nat) (d e1 e2 e3 e4 e5 e6 : Nat → Nat) : Prop :=\n    Canonical (orbit 196 (t - 1)) e1 L ∧\n    Canonical (orbit 196 (t - 2)) e2 L ∧\n    Canonical (orbit 196 (t - 3)) e3 L ∧\n    Canonical (orbit 196 (t - 4)) e4 L ∧\n    Canonical (orbit 196 (t - 5)) e5 (L - 1) ∧\n    Canonical (orbit 196 (t - 6)) e6 (L - 2) ∧\n    DecimalDigits.carry (columnSum e1 L) L = 0 ∧\n    DecimalDigits.carry (columnSum e2 L) L = 0 ∧\n    DecimalDigits.carry (columnSum e3 L) L = 0 ∧\n    DecimalDigits.carry (columnSum e4 L) L = 0 ∧\n    DecimalDigits.carry (columnSum e5 (L - 1)) (L - 1) = 1 ∧\n    DecimalDigits.carry (columnSum e6 (L - 2)) (L - 2) = 1 ∧\n    StagePrefix 1 (columnSum e1 L) ∧\n    StagePrefix 2 (columnSum e2 L) ∧\n    StagePrefix 3 (columnSum e3 L) ∧\n    StagePrefix 4 (columnSum e4 L) ∧\n    StagePrefix 5 (columnSum e5 (L - 1)) ∧\n    StagePrefix 6 (columnSum e6 (L - 2)) ∧\n    (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧\n    (∀ i, i < L → nextColumns (columnSum e2 L) L i = columnSum e1 L i) ∧\n    (∀ i, i < L → nextColumns (columnSum e3 L) L i = columnSum e2 L i) ∧\n    (∀ i, i < L → nextColumns (columnSum e4 L) L i = columnSum e3 L i) ∧\n    (∀ i, i < L →\n      nextColumns (columnSum e5 (L - 1)) (L - 1) i = columnSum e4 L i) ∧\n    (∀ i, i < L - 1 →\n      nextColumns (columnSum e6 (L - 2)) (L - 2) i = columnSum e5 (L - 1) i)\n\n"
      },
      "pin": {
        "blob": "4f93cefd0b01b43d9f1c96187f59937a1f16011a",
        "sha256": "8290aae8b7abdb2ad6ed4f67582771d31c672181b0f60607b61d4639b7ec92db",
        "bytes": 1435
      }
    },
    {
      "name": "ThreeWitness",
      "source": {
        "blob": "b02950c60768499bdf311a9736e05249bce23aa8",
        "sha256": "69064f89170502a0e8a856fbeceab4c0fe7af315f10c6290622436bd6ea0ae4f",
        "bytes": 76077
      },
      "span": {
        "start": 62854,
        "end": 64193,
        "text": "def ThreeWitness (t L j : Nat) (d e1 e2 e3 : Nat → Nat) : Prop :=\n  j ≤ 2 ∧\n    Canonical (orbit 196 (t - 1)) e1 L ∧\n    Canonical (orbit 196 (t - 2)) e2 (L - eighthGrowth j) ∧\n    Canonical (orbit 196 (t - 3)) e3\n      (L - eighthGrowth j - ninthGrowth j) ∧\n    DecimalDigits.carry (columnSum e1 L) L = 0 ∧\n    SeventhPorts (columnSum e1 L) L ∧\n    columnSum e1 L 1 = seventhSecond j ∧\n    DecimalDigits.carry (columnSum e2 (L - eighthGrowth j))\n      (L - eighthGrowth j) = eighthGrowth j ∧\n    EighthPrefix j (columnSum e2 (L - eighthGrowth j)) ∧\n    DecimalDigits.carry\n      (columnSum e3 (L - eighthGrowth j - ninthGrowth j))\n      (L - eighthGrowth j - ninthGrowth j) = ninthGrowth j ∧\n    NinthPrefix j (columnSum e3 (L - eighthGrowth j - ninthGrowth j)) ∧\n    (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧\n    (∀ i, i < L →\n      nextColumns (columnSum e2 (L - eighthGrowth j))\n        (L - eighthGrowth j) i = columnSum e1 L i) ∧\n    (∀ i, i < L - eighthGrowth j →\n      nextColumns (columnSum e3 (L - eighthGrowth j - ninthGrowth j))\n        (L - eighthGrowth j - ninthGrowth j) i =\n          columnSum e2 (L - eighthGrowth j) i)\n\n/-- The oldest row of SixWitness is literally the input of\nThreeWitness. This conjunction does not introduce a second choice of\ncanonical digits for that intermediate row. -/\n"
      },
      "pin": {
        "blob": "06f67fc2641e60927385da841d214eec216879e2",
        "sha256": "edd2e4ef11fe7535e0cde66fdb04b7ad96024609c6f3164f10b5460e5637da7c",
        "bytes": 1381
      }
    },
    {
      "name": "Spec",
      "source": {
        "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
        "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
        "bytes": 2962
      },
      "span": {
        "start": 526,
        "end": 604,
        "text": "structure Spec where\n  grow : Nat\n  prefix : List Nat\n  deriving DecidableEq\n\n"
      },
      "pin": {
        "blob": "33afe0f98b5303e3db50a323cc6ae34c17a48048",
        "sha256": "ac2b0bafad0a0a30523ff881c62bf1f4f6eb8308a65c20564d133c83a485b807",
        "bytes": 78
      }
    },
    {
      "name": "Cell",
      "source": {
        "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
        "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
        "bytes": 2962
      },
      "span": {
        "start": 443,
        "end": 526,
        "text": "structure Cell where\n  prev : Nat\n  low : Nat\n  high : Nat\n  deriving DecidableEq\n\n"
      },
      "pin": {
        "blob": "e5c8b803870eb13a0aca92ab81d79a3111c867d8",
        "sha256": "1115b6f32f36d76f7f9ce3ed6af57b4b6ebaaa1efcecd488303133c345f0323b",
        "bytes": 83
      }
    },
    {
      "name": "PrefixOK",
      "source": {
        "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2",
        "sha256": "6b5f75f2dbcdd0fab3bec1fee53cbd55cf598839a49356a9daa2303ac18a69f2",
        "bytes": 2962
      },
      "span": {
        "start": 604,
        "end": 827,
        "text": "def PrefixOK (r : Spec) (i a : Nat) : Prop :=\n  match r.prefix[i]? with\n  | none => True\n  | some b => a = b\n\ninstance (r : Spec) (i a : Nat) : Decidable (PrefixOK r i a) := by\n  unfold PrefixOK\n  split <;> infer_instance\n\n"
      },
      "pin": {
        "blob": "b58b6596a5b55120e642e2c9d3cbc8eac8bd9a2b",
        "sha256": "73b51c5dd93f3db598abbc398faa24d2c4f00d26c466273f38626eb447269d54",
        "bytes": 223
      }
    }
  ],
  "namespace_bindings": [
    {
      "name": "Lychrel196",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "DecimalDigits",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "FoldedDecimal",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "DecimalWidthGrowth",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "OverflowCarryNormalization",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "NormalizationBridge",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "CarryHistory",
      "blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    },
    {
      "name": "SevenColumnProjection",
      "blob": "bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647"
    },
    {
      "name": "Direct196Overflow",
      "blob": "0627fd8413ed702cf77112898a4be969d1be6e7b"
    },
    {
      "name": "Actual196AZeroEarlierInverse",
      "blob": "0e6940925d04ed18948f7160d24cac93754ea4ca"
    },
    {
      "name": "Actual196AZeroTagTwoPredecessor",
      "blob": "6be19c3b3a51486ec261df70861b2d44c02fb98b"
    },
    {
      "name": "Actual196AZeroTagTwoEarlierGrowth",
      "blob": "cf70665f767df1773d8a44469924d3dfe3f4e2c8"
    },
    {
      "name": "Actual196FourteenBackwardSelector",
      "blob": "71c6e999e146ea7cd778e33a8cfa60a9e27a065f"
    },
    {
      "name": "Actual196ThreeElevenPredecessor",
      "blob": "c0b5043a1d1a264b0a295c36546b3297b1d5503f"
    },
    {
      "name": "Actual196AZeroTagTwoFourteenClock",
      "blob": "95464999de9c09a6cefc622ef8ba66bad60ccae2"
    },
    {
      "name": "Actual196AZeroTagTwoFourteenPhysical",
      "blob": "80b9b97ad6e4765f86c5d5605f2adf9e52fcf658"
    }
  ],
  "run_contract": "Supply exact named bodies and parsed package/metadata/finite spec+initial data as data. Evaluate four verifier functions with the reviewed H object; concatenate checks in source,closure,case,authority order. All data are source text or metadata; do not decode accepted binaries.",
  "expected_check_count": 608,
  "expected_all_pass": true,
  "finite_literal_inputs": {
    "spec": [
      [
        [
          1,
          [
            12
          ]
        ],
        [
          0,
          [
            3,
            11
          ]
        ],
        [
          0,
          [
            7,
            3
          ]
        ],
        [
          1,
          [
            14,
            7,
            3
          ]
        ],
        [
          0,
          [
            5,
            12,
            10
          ]
        ],
        [
          1,
          [
            11,
            5,
            2
          ]
        ],
        [
          0,
          [
            2,
            7,
            7
          ]
        ],
        [
          0,
          [
            4,
            14,
            15
          ]
        ],
        [
          1,
          [
            9
          ]
        ],
        [
          1,
          [
            10
          ]
        ],
        [
          0,
          [
            1
          ]
        ],
        [
          0,
          [
            2
          ]
        ],
        [
          0,
          [
            4
          ]
        ],
        [
          0,
          [
            8
          ]
        ]
      ],
      [
        [
          1,
          [
            16,
            10
          ]
        ],
        [
          0,
          [
            7,
            8
          ]
        ],
        [
          1,
          [
            14,
            16,
            3
          ]
        ],
        [
          0,
          [
            5,
            12,
            10
          ]
        ],
        [
          1,
          [
            11,
            5,
            2
          ]
        ],
        [
          0,
          [
            2,
            7,
            7
          ]
        ],
        [
          0,
          [
            4,
            14,
            15
          ]
        ],
        [
          1,
          [
            9
          ]
        ],
        [
          1,
          [
            10
          ]
        ],
        [
          0,
          [
            1
          ]
        ],
        [
          0,
          [
            2
          ]
        ],
        [
          0,
          [
            4
          ]
        ],
        [
          0,
          [
            8
          ]
        ]
      ],
      [
        [
          1,
          [
            16,
            10
          ]
        ],
        [
          0,
          [
            7,
            8
          ]
        ],
        [
          1,
          [
            14,
            16,
            12
          ]
        ],
        [
          0,
          [
            5,
            12,
            10
          ]
        ],
        [
          1,
          [
            11,
            5,
            2
          ]
        ],
        [
          0,
          [
            2,
            7,
            7
          ]
        ],
        [
          0,
          [
            4,
            14,
            15
          ]
        ],
        [
          1,
          [
            9
          ]
        ],
        [
          1,
          [
            10
          ]
        ],
        [
          0,
          [
            1
          ]
        ],
        [
          0,
          [
            2
          ]
        ],
        [
          0,
          [
            4
          ]
        ],
        [
          0,
          [
            8
          ]
        ]
      ],
      [
        [
          1,
          [
            12
          ]
        ],
        [
          0,
          [
            3,
            11
          ]
        ],
        [
          0,
          [
            7,
            3
          ]
        ],
        [
          1,
          [
            14,
            7,
            8
          ]
        ],
        [
          0,
          [
            5,
            12,
            15
          ]
        ],
        [
          1,
          [
            11,
            5,
            11
          ]
        ],
        [
          0,
          [
            2,
            7,
            7
          ]
        ],
        [
          0,
          [
            4,
            14,
            15
          ]
        ],
        [
          1,
          [
            9
          ]
        ],
        [
          1,
          [
            10
          ]
        ],
        [
          0,
          [
            1
          ]
        ],
        [
          0,
          [
            2
          ]
        ],
        [
          0,
          [
            4
          ]
        ],
        [
          0,
          [
            8
          ]
        ]
      ],
      [
        [
          1,
          [
            16,
            10
          ]
        ],
        [
          0,
          [
            7,
            8
          ]
        ],
        [
          1,
          [
            14,
            16,
            8
          ]
        ],
        [
          0,
          [
            5,
            12,
            15
          ]
        ],
        [
          1,
          [
            11,
            5,
            11
          ]
        ],
        [
          0,
          [
            2,
            7,
            7
          ]
        ],
        [
          0,
          [
            4,
            14,
            15
          ]
        ],
        [
          1,
          [
            9
          ]
        ],
        [
          1,
          [
            10
          ]
        ],
        [
          0,
          [
            1
          ]
        ],
        [
          0,
          [
            2
          ]
        ],
        [
          0,
          [
            4
          ]
        ],
        [
          0,
          [
            8
          ]
        ]
      ],
      [
        [
          1,
          [
            16,
            10
          ]
        ],
        [
          0,
          [
            7,
            8
          ]
        ],
        [
          1,
          [
            14,
            16,
            17
          ]
        ],
        [
          0,
          [
            5,
            12,
            15
          ]
        ],
        [
          1,
          [
            11,
            5,
            11
          ]
        ],
        [
          0,
          [
            2,
            7,
            7
          ]
        ],
        [
          0,
          [
            4,
            14,
            15
          ]
        ],
        [
          1,
          [
            9
          ]
        ],
        [
          1,
          [
            10
          ]
        ],
        [
          0,
          [
            1
          ]
        ],
        [
          0,
          [
            2
          ]
        ],
        [
          0,
          [
            4
          ]
        ],
        [
          0,
          [
            8
          ]
        ]
      ]
    ],
    "initial": [
      [
        [
          12,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          14,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          11,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          1
        ],
        [
          9,
          0,
          1
        ],
        [
          10,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ],
      [
        [
          16,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          14,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          11,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          1
        ],
        [
          9,
          0,
          1
        ],
        [
          10,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ],
      [
        [
          16,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          14,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          11,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          1
        ],
        [
          9,
          0,
          1
        ],
        [
          10,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ],
      [
        [
          12,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          14,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          11,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          1
        ],
        [
          9,
          0,
          1
        ],
        [
          10,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ],
      [
        [
          16,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          14,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          11,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          1
        ],
        [
          9,
          0,
          1
        ],
        [
          10,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ],
      [
        [
          16,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          14,
          1,
          1
        ],
        [
          0,
          0,
          1
        ],
        [
          11,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          1
        ],
        [
          9,
          0,
          1
        ],
        [
          10,
          1,
          1
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ],
        [
          0,
          0,
          0
        ]
      ]
    ],
    "authority": {
      "blob": "c049022c72d709c30ec1d13b3e1e236f0fcb0843",
      "sha256": "4ad1f69ba9485f287924a61af4f0751eb32ff158205c3b294be9b5507b04597f",
      "bytes": 10265
    },
    "qualification": "Exact parsed source-literal values reused from the completed1014 independent review. No repeated finite-frontier calculation."
  }
}

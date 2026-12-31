const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();
const PINS={
  "DIRECT_TRANSPORT": {
    "bytes": 9880,
    "sha256": "af4ddf24440043332472032c3db7263fd06834b3f1a2a4ae622b76fd0f6cd1f0",
    "git_blob": "d1e621f8e26468967dd04bb106a89d064264395f"
  },
  "OLDER_PHASE": {
    "bytes": 42625,
    "sha256": "0c77d29c92720d050d87feafac89d748be9cebeeeb9ed50e8c496a1bca7fe090",
    "git_blob": "75ed7977bdfab85596eac6eb4a307aa35d8e1158"
  },
  "CORE": {
    "bytes": 17240,
    "sha256": "f0b4e67d2068806927e6c80373c9cf085024064e5b115baeb0cb9bce7ca40cdd",
    "git_blob": "7aa8babc55711489c5c601e3e0577df55b1c5c97"
  },
  "OUTER": {
    "bytes": 27015,
    "sha256": "07a8bd95d8c797f9d4d28dfb1c50f345587121e429296b70322bb9455b288c6b",
    "git_blob": "1e2bfce392cdea0673cb878ee0134494905fd8cf"
  },
  "ENTRY": {
    "bytes": 35961,
    "sha256": "452c5e7d76a7dd7bbe2a970aa5c1b30c18aaf624c640bd5e7b4d98b9fc5d004c",
    "git_blob": "d69310daf476c952e87fba3d1a15b2b35293538a"
  },
  "GROWING": {
    "bytes": 9046,
    "sha256": "2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55",
    "git_blob": "983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"
  },
  "COUPLED": {
    "bytes": 10600,
    "sha256": "efc5e68970c07bc0e8007ac2ab6d1797ea15f4cd5784dbc1c1fec03f5b13c76c",
    "git_blob": "f8d7afec3db857d0bc5847d0442dc0990dee7288"
  },
  "UNIFORM": {
    "bytes": 10635,
    "sha256": "d09890762b511413b01a8e6ca9007e35cd6e6f11b703e80c60a75036f21776cd",
    "git_blob": "d3cfb322fc6b8c65551012d1b9de3c2967edb4eb"
  },
  "FOUNDATION": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "PHASE": {
    "bytes": 30726,
    "sha256": "bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64",
    "git_blob": "3adebf78f8b607654fe9d502e7ec8150b0519888"
  },
  "Q6": {
    "bytes": 35307,
    "sha256": "150b71891601a9355202c87353272b145ba61cbbde4ba8b209277163e8a74333",
    "git_blob": "7fee5780bb50f58dda57bd0971e0eed48f448add"
  },
  "PARENT": {
    "bytes": 30420,
    "sha256": "fd83dd80ed1a76683f7be5a55725e7ee8e68e46a5f3dbefdf16848b09f697a85",
    "git_blob": "c3ed5ef496a8cf812b993b1f091b2191160cd1c4"
  },
  "PARENT_FULL": {
    "bytes": 481470,
    "sha256": "456ca5ed5b7cbbcc8670c612b32add2eec533487b3aba7207f101661ac1bbf7c",
    "git_blob": "d997141e6e8a64578aaabf31ca5ac8cab67d0c67"
  },
  "PARENT_API": {
    "bytes": 225614,
    "sha256": "dbbb33a9656dd89039810931dfae9789f93efb9dffd5df3c0441ad0c6a94183e",
    "git_blob": "8c46150a2d70e4fcf10caabd8050ba83489cbc18"
  },
  "PARENT_RECEIPT": {
    "bytes": 12697,
    "sha256": "295302e2996399aa48fd3b46882867759ca3865ed972e629d2ce6800f55b3f08",
    "git_blob": "9824261147840fc08e4a965ab2c22e1ee8f9a34d"
  },
  "PARENT_DECISION": {
    "bytes": 4852,
    "sha256": "7d4e2d282fc98cf86df481d4692fa1675d42656546452fb6d9b0ee9c0871ca22",
    "git_blob": "6ad348931a98c38933eefa2c325c197533b3a295"
  },
  "Q15": {
    "bytes": 22042,
    "sha256": "2039549b2dfd4d3d616f0b5444bda9f7e7f613e1cd58892a53a6d60335dd66d3",
    "git_blob": "0c480673ff2a72b94b26c6878e76be1099fd617e"
  },
  "Q15_PUBLIC": {
    "bytes": 5985,
    "sha256": "e321bc8f8817e80e173e7843b96363a8a09964bfadbd3c335285e92cc02f758b",
    "git_blob": "2ac5c2560e6068d858e5b0ff68289d2667919014"
  },
  "Q15_API": {
    "bytes": 60783,
    "sha256": "5872c9fdce7eef12648c904b243e72a3b9e46443c4e3743bc0efef4303752cd1",
    "git_blob": "ee3343cb7a9ab9eac2b3309ee0e9e95b6d6f2463"
  },
  "Q15_PEER": {
    "bytes": 7953,
    "sha256": "e6d647524166f5663955b13315538f9f609f28cd2c9bc85315e81eef21dadb86",
    "git_blob": "2edd3ff55d19389dc2166417b7a0ee16867344fe"
  },
  "Q15_PEER_RECEIPT": {
    "bytes": 4040,
    "sha256": "c5e433d6b768487606a9a1f06bcaaa3e782b95971864d155a42b5c14255546a4",
    "git_blob": "28256f6067673fd4f6faf9cb8459067ff7e2f2af"
  },
  "SOURCE": {
    "bytes": 8100,
    "sha256": "35c8fa894f92ab60c9c1196a08c675e1fe2fafa65efd3a7c90be73d045f02efa",
    "git_blob": "e5673c753eb9b615195e02851e69c6ce672c24f0"
  },
  "PUBLIC": {
    "bytes": 6047,
    "sha256": "d602eca7168ff4430b5307d6e773973a12086b37fe11e9f756df7d9b0b7348b0",
    "git_blob": "948e250255874c1981872f6c86f7305fae7d60be"
  },
  "FULL": {
    "bytes": 493442,
    "sha256": "528a2e46a562ce3cefba92ef14b1714f68daf7c1a53f3bedef7725ddc2287b49",
    "git_blob": "992d40673c791f922b126984decc08f9ed5c1eab"
  },
  "API": {
    "bytes": 236318,
    "sha256": "355d3e3fcc33c9826b5d83dd45c46205738569c4036b8517fb89b39147c53b10",
    "git_blob": "4477c07ea8d2b3db2c888f000c2c0fcfe3eb2fec"
  },
  "INVERSE": {
    "bytes": 37606,
    "sha256": "955f846c95e5765e1247b5f2c4e06951d9d165132849b5969810dab067b6f2fe",
    "git_blob": "c3a4d48e69e777587ae6fd319f2200f3acef3f30"
  },
  "SUPPLY": {
    "bytes": 16883,
    "sha256": "d9afa6a4c3816edef17d8b3d1a6bb7e3a8e0132d217a6a1ac7c591a6ad91e17a",
    "git_blob": "52e9c3339d1fb48a2c1f959cc04aca4b645d9d3f"
  },
  "ARGUMENT": {
    "bytes": 3301,
    "sha256": "0962ca3e78caaedc886f73e82c5458b3c672b0b8f497504c989a404090d5ceec",
    "git_blob": "cdb79812535101aa0d112731caabe66614242620"
  },
  "TOPICS": {
    "bytes": 5381,
    "sha256": "dddf83959914980931de546faa9f9c201749ad1db97b2488aaa469ace9c76267",
    "git_blob": "c9a8d3d26ecbf656904b206652ea7d588b3ad96c"
  },
  "HISTORY": {
    "bytes": 761,
    "sha256": "9fad313e679db5f16be6378f22a2dde3994f8a51954256ca16c4877e580175a0",
    "git_blob": "17c7f4923c0f9bf62d310444df9a6c193d956e34"
  },
  "AUTHOR_COMPLETE": {
    "bytes": 1565300,
    "sha256": "4a2104e904a4f7ad84a26beea97ae50373f2ffb9c4929b531fd7bf9312e5872b",
    "git_blob": "b10fde5092ced4846b471c4b92aeda375b59311e"
  },
  "AUTHOR_RECEIPT": {
    "bytes": 12564,
    "sha256": "39e4b697824cb465469bf35d8ec2f980c8c3d254c6467b33896859ebf06312b8",
    "git_blob": "1de2268b9981340921b2f316ad2d867a869d936e"
  },
  "AUTHOR_CHECKER": {
    "bytes": 11390,
    "sha256": "9c895e74b5196eefb20e770142bd834321682966338117381701572678c328b9",
    "git_blob": "0b4c4ec5478b3b2be206f7b8b157d189f54207ef"
  },
  "AUTHOR_HELPERS": {
    "bytes": 10928,
    "sha256": "97f308d0ea703b2ab4f2aba24f3df61be9c2b17f67e817fbe0064770dead135a",
    "git_blob": "1ec2fae739b73decb109f9881a90dce657ecb645"
  },
  "AUTHOR_REPORT": {
    "bytes": 623617,
    "sha256": "b83e0a1ec7654518ec197c60a05d8bee61d8c3a6b8e6961e3a82434859b70b15",
    "git_blob": "10f9fbd8933f13fa23646e9740c178c7b0931c4b"
  },
  "AUTHOR_INPUTS": {
    "bytes": 11943,
    "sha256": "39ab9f5637d5bac2ddb44afa980dea49794cb89dd542e9cff5144dbbef7323e5",
    "git_blob": "ce7973fbf3c8060648620a7574b50d45bb91df6e"
  }
};
return function review(I){
 const checks=[];const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const [k,pin]of Object.entries(PINS))ck("identity."+k,eq(H.ident(I[k]),pin));
 const complete=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 ck("author.member_count15",complete.members.length===15);
 ck("author.receipt_complete",eq(receipt.complete,H.ident(I.AUTHOR_COMPLETE)));
 for(const m of complete.members)ck("author.member."+m.path,eq(H.ident(m.body),m.identity));
 const ds=scan(I.SOURCE),pd=scan(I.PARENT),qd=scan(I.Q15);
 const by=n=>ds.find(x=>x.name===n),par=n=>pd.find(x=>x.name===n),q=n=>qd.find(x=>x.name===n);
 const pub=A(I.PUBLIC,P),full=A(I.FULL,P),prior=A(I.PARENT_FULL,P),qpub=A(I.Q15_PUBLIC,P);
 const count=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];
 ck("public6_97_2",eq(count(pub),[6,97,2]));ck("parent324_2778_181",eq(count(prior),[324,2778,181]));
 ck("Q15supplier6_80_4",eq(count(qpub),[6,80,4]));ck("full336_2955_187",eq(count(full),[336,2955,187]));
 ck("source.all_public6",ds.length===6&&ds.every(x=>!x.private));
 ck("full.unique336",new Set(full.map(x=>x.query)).size===336);
 for(let j=0;j<prior.length;j++){
  for(const field of ["query","binders","type","proof"])ck("parent."+j+"."+field,full[j][field]===prior[j][field]);
  ck("parent."+j+".args",eq(full[j].args,prior[j].args));
 }
 for(let j=0;j<qpub.length;j++){
  const a=qpub[j],b=full[prior.length+j];
  ck("Q15supplier."+j+".query",a.query===b.query);
  ck("Q15supplier."+j+".whole_block",a.block===b.block);
  ck("Q15supplier."+j+".namespace",b.opens.includes(qd[0].namespace));
 }
 const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
 for(let j=0;j<ds.length;j++){
  const d=ds[j],a=pub[j],b=full[prior.length+qpub.length+j],meta=api.public.find(x=>x.name===d.name);
  ck("public."+d.name+".query",a.query===d.qualified);
  ck("public."+d.name+".binders",a.binders===d.binders);
  ck("public."+d.name+".args",eq(a.args,d.args));
  ck("public."+d.name+".type",norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  ck("public."+d.name+".proof",a.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  ck("public."+d.name+".namespace",a.opens.includes(d.namespace));
  ck("full."+d.name+".public_exact",a.block===b.block&&a.query===b.query);
  ck("full."+d.name+".namespace",b.opens.includes(d.namespace));
  for(const field of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])ck("api."+d.name+"."+field,!!meta&&eq(meta[field],d[field]));
 }
 ck("api.private0",api.private.length===0);
 const sourceCache={};
 for(const u of api.used_public){
  if(!sourceCache[u.input])sourceCache[u.input]=scan(I[u.input]);
  const d=sourceCache[u.input].find(x=>x.name===u.name),a=full.find(x=>x.query===u.qualified);
  ck("owner."+u.qualified+".source",eq(u.source_identity,H.ident(I[u.input])));
  ck("owner."+u.qualified+".header",!!d&&d.header===u.header);
  ck("owner."+u.qualified+".full_type",!!d&&d.type===u.type&&d.binders===u.binders&&eq(d.args,u.args));
  ck("owner."+u.qualified+".definition_or_proof",!!d&&d.body===u.body&&d.declaration===u.declaration);
  ck("owner."+u.qualified+".audit",!!a&&norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
 }
 for(const prim of api.primitive_requests){
  ck("primitive."+prim.qualified+".Foundation",eq(prim.source,H.ident(I.FOUNDATION)));
  const a=full.find(x=>x.query===prim.qualified);
  ck("primitive."+prim.qualified+".full_audit",!!a&&a.type===prim.audit.type&&a.proof===prim.audit.proof&&eq(a.args,prim.audit.args));
 }
 const carry=full.find(x=>x.query==="DecimalDigits.carry");
 ck("carry.owner_exact",norm(carry.type)==="DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
 ck("source.direct_two_imports",eq([...P.mask(I.SOURCE).matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryReversedHNineTransport","P196.Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture"]));
 ck("source.no_private_copies",api.copied_private.length===0);
 ck("source.no_unsupported_tactics",! /\b(?:by_contra|sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.SOURCE).replace(/^#print axioms .+$/gm,"")));
 ck("source.no_fixed_six_return_state",! /\b(?:SixReturnAt|six_return_reversed_h|FlatNineAt|TenCarryPhaseAt)\b/.test(by("fifteen_following_reversed_h").body));
 ck("source.no_new_scalar_classifier",! /\b(?:private def Cell|interval_cases|decide|previous_columns|canonical_step_digits)\b/.test(P.mask(I.SOURCE)));
 ck("source.no_reserved_prefix",! /\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.SOURCE)));
 ck("source.queries",eq([...I.SOURCE.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),ds.map(x=>x.name)));
 const following=q("FifteenFollowingAt"),departure=q("FifteenDepartureData"),state=par("ReversedHNineAt");
 const followFields=F(following.body).map(x=>x.text),depFields=F(departure.body).map(x=>x.text),stateFields=F(state.body).map(x=>x.text);
 ck("following.11_fields",followFields.length===11);
 ck("following.trueUVordinary1_0",followFields[8]==="carry u (s + 2) = 1"&&followFields[9]==="carry v (s + 2) = 0");
 ck("following.H1_0",followFields[4]==="carry h (s + 2) = 1"&&followFields[5]==="carry h (P - (s + 2)) = 0");
 ck("following.P0_1",followFields[6]==="carry p (s + 2) = 0"&&followFields[7]==="carry p (P - (s + 2)) = 1");
 ck("state.9_fields",stateFields.length===9);
 ck("state.actual_trueUV",stateFields[7]==="TrueUVAt W u v q i");
 ck("state.no_six_UV_formula",! /SixReturnAt/.test(state.body));
 const f=by("fifteen_following_reversed_h");
 ck("entry.keeps_following_first",F(f.type)[0].text==="FifteenFollowingAt W P q h p g u v s");
 ck("entry.keeps_old_proof",f.body.includes("refine ⟨old, ?_⟩"));
 ck("entry.trueUV_same_map_call",norm(f.body).includes("true_uv_at W u v q (s + 1) hu hv cu cv uv vq room"));
 ck("entry.room_exact",f.binders.includes("(room : s + 1 < W)"));
 ck("entry.index_before_state",f.body.indexOf("have index : s + 1 + 1 = s + 2")<f.body.indexOf("refine ⟨Or.inr h14"));
 ck("entry.H14_right_disjunct",f.body.includes("⟨Or.inr h14, p9, band, ?_, ?_, ?_, ?_, actualUV, Or.inr ?_⟩"));
 for(const lab of ["hl","hb","pl","pb"])ck("entry.exact_port."+lab,f.body.includes("simpa only [index] using "+lab));
 ck("entry.Q8_outercut",f.body.includes("Or.inl ⟨eight, by simpa only [index] using ql, qb⟩"));
 ck("entry.Q17_outercut",f.body.includes("Or.inr ⟨seventeen, by simpa only [index] using ql, qb⟩"));
 ck("departure.23_fields",depFields.length===23);
 ck("departure.next_room_field4",depFields[3]==="s + 1 < W");
 const t=by("fifteen_refinement_reversed_h"),b=t.body;
 const pat=/rcases data with\s*⟨([\s\S]*?)⟩/.exec(b),labels=pat[1].split(",").map(x=>x.trim());
 ck("departure.pattern23",labels.length===23);
 ck("departure.pattern_room4",labels[3]==="nextRoom");
 ck("departure.pattern_outcome23",labels[22]==="outcome");
 ck("composition.same_original_m_n",b.includes("obtain ⟨m, n, data⟩ := old count positive bounded walk fifteen"));
 ck("composition.entire_data_before_split",b.indexOf("refine ⟨m, n, data, ?_⟩")<b.indexOf("rcases data with"));
 ck("composition.original_low_literal",b.includes("· exact Or.inl low"));
 ck("composition.only_strict_enters",b.indexOf("⟨strict, following⟩")<b.indexOf("fifteen_following_reversed_h"));
 ck("composition.room_from_same_data",norm(b).includes("(i + 2 * count) hu hv cu cv uv vq nextRoom following"));
 ck("composition.same_before_restricted",b.includes("exact before s (by omega) last"));
 ck("composition.same_exit_call",norm(b).includes("reversed_h_to_existing_exit W P q h p g u v (i + 2 * count + 1) j ctx hu hv cu cv uv vq (by omega) room supplied.2 exited beforeNext"));
 ck("composition.whole_following_and_result",b.includes("Or.inr ⟨strict, following, supplied.2, transported.2⟩"));
 ck("composition.old_refinement_first",F(t.type)[0].text==="FifteenDepartureRefinement W P q h p g u v i j");
 const generic=by("ten_phase_fifteen_reversed_h"),gp=q("ten_phase_fifteen_departure");
 ck("generic.literal24",generic.binders===gp.binders&&eq(generic.args,gp.args)&&generic.args.length===24);
 ck("generic.whole_Q15_parent_first",norm(F(generic.type)[0].text)===norm("("+gp.type+")"));
 const endpoint=by("seventeen_fifteen_reversed_h_departures"),ep=par("seventeen_fifteen_reversed_h_transport"),qp=q("seventeen_fifteen_departure_transport");
 ck("raw17.literal_parent",endpoint.binders===ep.binders&&eq(endpoint.args,ep.args)&&endpoint.args.length===17);
 ck("raw17.same_Q15_header",endpoint.binders===qp.binders&&eq(endpoint.args,qp.args));
 ck("raw17.whole_c3ed_first",norm(F(endpoint.type)[0].text)===norm("("+ep.type+")"));
 ck("raw17.c3ed_called_once",(endpoint.body.match(/\bseventeen_fifteen_reversed_h_transport\b/g)||[]).length===1);
 ck("raw17.Q15_called_once",(endpoint.body.match(/\bseventeen_fifteen_departure_transport\b/g)||[]).length===1);
 for(const n of [ep.name,qp.name])ck("raw17.same_call."+n,norm(endpoint.body).includes(n+" "+ep.args.join(" ")));
 ck("raw17.Q15_data_retained_first",endpoint.body.includes("refine ⟨oldData, ?_⟩"));
 ck("raw17.same_k_exit_before",endpoint.body.includes("oldData k hk exited before ten"));
 ck("raw17.system_existing",endpoint.body.includes("have system := old.1.1.1"));
 ck("raw17.center_existing",endpoint.body.includes("have center := supplied.1.1"));
 ck("raw17.before_exact",endpoint.body.includes("ctx au av endU endV mapU mapV room exited supplied.1.2.2.1 supplied.2"));
 const sf=F(scan(I.ENTRY).find(x=>x.name==="EightEntrySystem").body).map(x=>x.text);
 ck("system.16_fields",sf.length===16);
 const expected=[[2,"SameGrowingCoupledContext W P q h p g"],[5,"Admissible W u"],[6,"Admissible W v"],[9,"carry u W = 0"],[10,"carry v W = 0"],[13,"(∀ i, i < W → nextColumns u W i = v i)"],[14,"(∀ i, i < W → nextColumns v W i = q i)"]];
 for(const [j,s]of expected)ck("system.actual_field."+j,norm(sf[j])===norm(s));
 ck("inverse.source_new",inv.source_creation.added_body===I.SOURCE);
 ck("inverse.public_new",inv.public_audit_creation.added_body===I.PUBLIC);
 ck("inverse.full_forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix===I.FULL);
 ck("inverse.full_backward",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length)===I.PARENT_FULL);
 ck("inverse.original_q15_public",eq(inv.full_audit.q15_original_public,H.ident(I.Q15_PUBLIC)));
 ck("inverse.Q15_six_suppliers_literal",qpub.every((a,j)=>a.block===full[prior.length+j].block));
 ck("scope.c3ed_pending_construction",api.direct_imports[0].independent_review==="ROOT_PENDING_AT_CONSTRUCTION");
 ck("scope.Q15_closed_peer",api.direct_imports[1].peer_decision==="2edd3ff55d19389dc2166417b7a0ee16867344fe");
 ck("scope.no_raw_return_claim",! /\b(?:FirstGReturn|PostReturn)\b/.test(P.mask(I.SOURCE)));
 ck("scope.no_new_exit_selection",! /Nat\.find|Classical\.choose/.test(P.mask(I.SOURCE)));
 const helpers=JSON.parse(I.AUTHOR_HELPERS),AH=Function(helpers.H)(),AE=Function(helpers.E+";return {apiDecl,publicExample,binderArgs,decl};")(),AR=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")(),AX=Function(helpers.X+";return assertionBlocks;")(),AF=Function(helpers.F+";return {rightSpineFields,proofTupleNames};")();
 const manifest=JSON.parse(I.AUTHOR_INPUTS),ai=Object.fromEntries(Object.keys(manifest.inputs).map(k=>[k,I[k]]));
 const reproduced=Function(I.AUTHOR_CHECKER+";return checkFifteenReversedHComposition;")()(AH,AE,AR,AX,AF,ai,manifest);
 ck("author.1308",reproduced.passed===1308&&reproduced.total===1308&&reproduced.failed.length===0);
 ck("author.report_byte_exact",JSON.stringify(reproduced,null,2)+"\n"===I.AUTHOR_REPORT);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.q15-companion.independent-checks.v1",status:failed.length?"CHANGES_REQUESTED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",
  summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},counts:{public:count(pub),parent:count(prior),Q15_suppliers:count(qpub),full:count(full),author_reproduced:1308,source_declarations:6,imported_source_contracts:api.used_public.length,author_members:15},
  checks,parent_c3ed_peer_status:"PENDING_AT_CONSTRUCTION; exact independent receipt not assumed",
  execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:"Source/API/actual-caller contract review only. The c3ed generic proof belongs to Root; no new parent/native admission."};
};
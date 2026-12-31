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
  "SOURCE": {
    "bytes": 16079,
    "sha256": "43fe888b7554e1ceab8570163f3ae7c55176ab03d908da6b22ba896af65d2569",
    "git_blob": "f47860f156de9cabd9bfb0f416d3dbc92e7d520d"
  },
  "PUBLIC": {
    "bytes": 6509,
    "sha256": "e5585494957a761e6a9e8507efe05b331c7cca328f35acf4efc3adde4f53fec7",
    "git_blob": "6e613e2816450cffbe54e814af34a9b80f313d76"
  },
  "FULL": {
    "bytes": 487981,
    "sha256": "b421c80825e395fb3605336cc35754934f286bca4e414c29ea07130d4974bff5",
    "git_blob": "abb346204942580c89dba6f31f1a11f300731cd5"
  },
  "API": {
    "bytes": 246102,
    "sha256": "6bc3dd675e4d2b850ab7f1a384cb5f9b1978c44d565f4ff5bb9f6f80a9eb437d",
    "git_blob": "5afbd9c43578ad58f8466ff32f5f1f4058ca7fb0"
  },
  "INVERSE": {
    "bytes": 36086,
    "sha256": "b58cbbae9a3b2c0eec7524273f708239aa80fb48ff9f7f49ffc28448d916acb7",
    "git_blob": "7aa96a3dac07d86baf9a3033e353ab8e407de0e6"
  },
  "SUPPLY": {
    "bytes": 15516,
    "sha256": "bfbd7b59c44034477bfc4e7af623ae9766523490d34592cf5e0c4c6ca8e3b9f5",
    "git_blob": "9d027cfd98534dc3d7c814751c5153e3762bf279"
  },
  "ARGUMENT": {
    "bytes": 4150,
    "sha256": "f15e6d54a324639288b88a6a2426fc630139ebcc0400bfd3e98c93c95598fef3",
    "git_blob": "d9ccef1a31f5719a7b798984e06766cbebeb395b"
  },
  "TOPICS": {
    "bytes": 6485,
    "sha256": "821a94227678fe6cda771238b66a61fbc83a6eb20f628b8d82569e03ea38fc37",
    "git_blob": "7e0d7d5998c36eb162c20c173e6c41e9cd606d5a"
  },
  "HISTORY": {
    "bytes": 4833,
    "sha256": "c7825192cd883ee8b535ffa0fa27582cdd0ab5760d02579df2f92609a775a65b",
    "git_blob": "ff74c4e7fd0359607daf28c9192a09bbde787983"
  },
  "AUTHOR_CHECKER": {
    "bytes": 12854,
    "sha256": "19eb035da11d577bcb537e37caed48ed3d536ae86f52e9353040a03e656ffae0",
    "git_blob": "f7a18de90cc9490ce503065b649875e227b3037c"
  },
  "AUTHOR_HELPERS": {
    "bytes": 10928,
    "sha256": "97f308d0ea703b2ab4f2aba24f3df61be9c2b17f67e817fbe0064770dead135a",
    "git_blob": "1ec2fae739b73decb109f9881a90dce657ecb645"
  },
  "AUTHOR_REPORT": {
    "bytes": 623798,
    "sha256": "e9d8299d57e85b496d667ebc4a16a0394f9795357faffa4011cda92952e202c8",
    "git_blob": "f87cfe36e2cf9a8074368ad593fce5624b0c9169"
  },
  "AUTHOR_INPUTS": {
    "bytes": 9401,
    "sha256": "6fa1659f1a451f789e98f1cc0ea118726007d6c506410876f4615ed9ff3985dd",
    "git_blob": "8e6335ed96f7f3f0d67d3a566a2e8cf8af24d718"
  },
  "FIRST_CHECKER": {
    "bytes": 12814,
    "sha256": "7085ce0069049bb13a067057348a3b97e46dbad412185068c91645948b15edd4",
    "git_blob": "bde40d2274928cb74a3086f80f37bb708366142e"
  },
  "FIRST_REPORT": {
    "bytes": 623887,
    "sha256": "071207bf58456eb2c0458281729383597228a49df32c24f7e0265ab22f2254e8",
    "git_blob": "cbc3b5c9bb83fa1141d6cf552c2da8c68765e1ba"
  },
  "AUTHOR_COMPLETE": {
    "bytes": 2267501,
    "sha256": "499261280c406d8236285612889c02f7cfc85e62b85281ed110db465423d63e7",
    "git_blob": "87a7be170e802c34dc12f655ceb1de11ce459528"
  },
  "AUTHOR_RECEIPT": {
    "bytes": 14435,
    "sha256": "ad05b498a47fa69d749e287b85d7501d16b1d325a1425ea3531748b995f3c36d",
    "git_blob": "00cad214b7b78e825d82b9c542f9527726b50c36"
  }
};

return function review(I){
 const checks=[];const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const[k,pin]of Object.entries(PINS))ck("identity."+k,eq(H.ident(I[k]),pin));
 const complete=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 ck("author.members17",complete.members.length===17);ck("author.complete_receipt",eq(receipt.complete,H.ident(I.AUTHOR_COMPLETE)));
 for(const m of complete.members)ck("author.member."+m.path,eq(H.ident(m.body),m.identity));
 const ds=scan(I.SOURCE),pd=scan(I.PARENT),pub=A(I.PUBLIC,P),full=A(I.FULL,P),prior=A(I.PARENT_FULL,P);
 const own=ds.filter(x=>!x.private),by=n=>ds.find(x=>x.name===n),par=n=>pd.find(x=>x.name===n);
 const count=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];
 ck("source14_public6_private8",ds.length===14&&own.length===6&&ds.filter(x=>x.private).length===8);
 ck("public6_97_3",eq(count(pub),[6,97,3]));ck("parent324_2778_181",eq(count(prior),[324,2778,181]));ck("full330_2875_184",eq(count(full),[330,2875,184]));
 ck("full.unique330",new Set(full.map(x=>x.query)).size===330);
 for(let j=0;j<prior.length;j++){for(const f of ["query","binders","type","proof"])ck("parent."+j+"."+f,full[j][f]===prior[j][f]);ck("parent."+j+".args",eq(full[j].args,prior[j].args));}
 const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE);
 for(let j=0;j<own.length;j++){
  const d=own[j],a=pub[j],b=full[prior.length+j];
  ck("public."+d.name+".query",a.query===d.qualified);ck("public."+d.name+".binders",a.binders===d.binders);ck("public."+d.name+".args",eq(a.args,d.args));
  ck("public."+d.name+".full_type",norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  ck("public."+d.name+".proof",a.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  ck("public."+d.name+".own_namespace",a.opens.includes(d.namespace));
  ck("full."+d.name+".literal_public",a.block===b.block&&a.query===b.query);ck("full."+d.name+".own_namespace",b.opens.includes(d.namespace));
 }
 for(const d of ds){const meta=[...api.public,...api.private].find(x=>x.name===d.name);for(const f of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])ck("api."+d.name+"."+f,!!meta&&eq(meta[f],d[f]));}
 const cache={};
 for(const u of api.used_public){
  if(!cache[u.input])cache[u.input]=scan(I[u.input]);
  const d=cache[u.input].find(x=>x.name===u.name),a=full.find(x=>x.query===u.qualified);
  ck("owner."+u.qualified+".identity",eq(u.source_identity,H.ident(I[u.input])));
  ck("owner."+u.qualified+".header",!!d&&d.header===u.header);
  ck("owner."+u.qualified+".complete_type",!!d&&d.type===u.type&&d.binders===u.binders&&eq(d.args,u.args));
  ck("owner."+u.qualified+".body",!!d&&d.body===u.body&&d.declaration===u.declaration);
  ck("owner."+u.qualified+".full_audit",!!a&&norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
 }
 ck("owner.count40",api.used_public.length===40);
 for(const prim of api.primitive_requests){
  ck("primitive."+prim.qualified+".Foundation",eq(prim.source,H.ident(I.FOUNDATION)));
  const a=full.find(x=>x.query===prim.qualified);
  ck("primitive."+prim.qualified+".audit",!!a&&a.type===prim.audit.type&&a.proof===prim.audit.proof&&eq(a.args,prim.audit.args));
 }
 const carry=full.find(x=>x.query==="DecimalDigits.carry");
 ck("carry.recursive_owner",norm(carry.type)==="DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
 ck("source.one_actual_import",eq([...P.mask(I.SOURCE).matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryReversedHNineTransport"]));
 ck("public.own_module_import",I.PUBLIC.startsWith("import P196.Direct196Nongrowth.TwoEntryReversedHSixExit\n"));
 ck("source.options",I.SOURCE.includes("set_option autoImplicit false\nset_option Elab.async false"));
 ck("source.no_unsupported_forms",!/\b(?:by_contra|sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.SOURCE).replace(/^#print axioms .+$/gm,"")));
 ck("source.no_reserved_prefix",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.SOURCE)));
 ck("source.no_new_exit_choice",!/\bNat\.find\b|Classical\.choose/.test(P.mask(I.SOURCE)));
 ck("source.no_return_or_actual_wrapper",!/\b(?:FirstGReturn|PostReturn|Canonical|orbit196|EightEntrySystem)\b/.test(P.mask(I.SOURCE)));
 ck("source.own_axiom_queries",eq([...I.SOURCE.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),own.map(d=>d.name)));
 ck("copies.count5",api.copied_private.length===5&&inv.private_copies.length===5);
 for(const c of api.copied_private){
  ck("copy."+c.name+".parent_identity",c.input==="PARENT"&&eq(c.owner,H.ident(I.PARENT)));
  ck("copy."+c.name+".whole_parent",by(c.name).declaration===par(c.name).declaration);
  ck("copy."+c.name+".recorded",by(c.name).declaration===c.declaration&&inv.private_copies.find(x=>x.name===c.name)?.declaration===c.declaration);
 }
 const cell=by("Cell"),gcell=by("GCell");
 ck("Cell.full8",F(cell.body).length===8);ck("GCell.full9",F(gcell.body).length===9);
 ck("Cell.actual_reflected_quotient",cell.body.includes("h = (x + bi) / 10"));
 ck("GCell.actual_reflected_quotient",gcell.body.includes("b = (x + bi) / 10"));
 ck("GCell.true_shifted_equation",gcell.body.includes("y + 10 * (lo + outer) = x + previous + l + b"));
 const upper=by("five_fourteen_growing_upper");
 ck("upper.full_true_GCell",upper.binders.includes("(qc : GCell x previous h l outer qo qb qi)"));
 ck("upper.no_added_H_bound",upper.type==="h ≤ 15");
 ck("upper.packed_phase",upper.body.includes("previous + l = 5 + 10 * outer"));
 ck("upper.reduced_equation",upper.body.includes("h + 10 * qo = x + 5 + qb"));
 ck("upper.true_quotient_high",upper.body.includes("by_cases high : 10 ≤ x")&&upper.body.includes("have qo1 : qo = 1 := by omega"));
 const hp=by("zero_one_one_one_low");
 ck("hp.exact_inlets",hp.binders.includes("(hc : Cell h p 0 1 hl hb)")&&hp.binders.includes("(pc : Cell p g 1 1 pl pb)"));
 ck("hp.upper_only_derived",hp.binders.includes("(upper : h ≤ 15)"));
 ck("hp.low_conclusion_first",F(hp.type)[0].text==="g ≤ 4");
 ck("hp.reflected_lower_bounds",hp.body.includes("have hLower : 9 ≤ h")&&hp.body.includes("have pLower : 9 ≤ p"));
 ck("hp.h9_profile",hp.type.includes("h = 9 ∧ p = 9 ∧ g = 0 ∧ hl = 0 ∧ hb = 1 ∧ pl = 1 ∧ pb = 1"));
 ck("hp.h14_profile",hp.type.includes("h = 14 ∧ p = 9 ∧ g = 0 ∧ hl = 1 ∧ hb = 1 ∧ pl = 1 ∧ pb = 1"));
 ck("hp.h15_profile",hp.type.includes("h = 15 ∧ hl = 1 ∧ pl = 1 ∧ p = 10 + hb ∧ g = 1 + 2 * hb + pb"));
 const ports=by("H6FollowingPorts"),portFields=F(ports.body).map(x=>x.text);
 ck("ports.six_top_fields",portFields.length===6);
 ck("ports.original_both_phases",portFields[0].includes("previous = 5 ∧ l = 0 ∧ outer = 0")&&portFields[0].includes("previous = 14 ∧ l = 1 ∧ outer = 1"));
 ck("ports.true_Q_bound_cuts",portFields[1].includes("(qi) ≤ 1")&&portFields[1].includes("(qb) = ((x) + (qi)) / 10"));
 ck("ports.entire_H_emission",portFields[2].includes("(p) + 10 * ((hl) + (1)) = 2 * (h) + (0) + (hb)"));
 ck("ports.entire_P_emission",portFields[3].includes("(g) + 10 * ((pl) + (1)) = 2 * (p) + (1) + (pb)"));
 ck("ports.low_at_field5",portFields[4]==="g ≤ 4");
 ck("ports.H9_Q4_Q13",ports.body.includes("((x = 4 ∧ qo = 0 ∧ qb = 0) ∨ (x = 13 ∧ qo = 1 ∧ qb = 1))"));
 ck("ports.H14_Q9_exact_zero_phase",ports.body.includes("x = 9 ∧ previous = 5 ∧ l = 0 ∧ outer = 0 ∧ qo = 0 ∧ qb = 0 ∧ qi = 0"));
 ck("ports.H14_Q18",ports.body.includes("x = 18 ∧ qo = 1 ∧ qb = 1"));
 ck("ports.H15_Q9_exact_mixed_phase",norm(ports.body).includes("h = 15 ∧ x = 9 ∧ previous = 5 ∧ l = 0 ∧ outer = 0 ∧ qo = 0 ∧ qb = 1 ∧ qi = 1 ∧ hl = 1 ∧ pl = 1 ∧ p = 10 + hb ∧ g = 1 + 2 * hb + pb"));
 const scalar=by("h6_following_ports");
 ck("scalar.all_cells_preserved",scalar.body.includes("refine ⟨phase, qc, hc, pc, ?_⟩"));
 ck("scalar.upper_from_true_Q",scalar.body.includes("five_fourteen_growing_upper x previous h l outer qo qb qi phase qc"));
 ck("scalar.exhaustive_analytic_regions",scalar.body.includes("x ≤ 8 ∨ x = 9 ∨ 10 ≤ x"));
 ck("scalar.exact_previous5_recovery",scalar.body.includes("have priorFive : l = 0 → previous = 5 ∧ outer = 0"));
 const at=by("H6FollowingAt"),af=F(at.body).map(x=>x.text);
 ck("at.seven_fields",af.length===7);
 ck("at.full_next_low",af[0]==="GrowingCoupledLowExit W P q h p g (s + 1)");
 ck("at.complete_true_UV",af[1]==="TrueUVAt W u v q (s + 1)");
 ck("at.H_inlets",af[2]==="carry h (s + 1) = 0"&&af[3]==="carry h (P - (s + 1)) = 1");
 ck("at.P_inlets",af[4]==="carry p (s + 1) = 1"&&af[5]==="carry p (P - (s + 1)) = 1");
 ck("at.actual_Q_outer_current_next",norm(af[6]).includes("(carry q (s + 1)) (carry q (W - s)) (carry q (s + 2)) (carry q (W - (s + 1))) (carry q (W - (s + 2)))"));
 ck("at.actual_H_P_outlets",norm(af[6]).includes("(carry h (s + 2)) (carry h (P - (s + 2))) (carry p (s + 2)) (carry p (P - (s + 2)))"));
 const departure=par("ReversedHDepartureAt"),df=F(departure.body).map(x=>x.text);
 ck("parent.departure9fields",df.length===9);
 ck("parent.departure_actual_Q_low",df[6]==="carry q (i + 1) = q i / 10");
 ck("parent.departure_actual_Q_back",df[7]==="carry q (W - i) = q i / 10");
 ck("parent.departure_six_H0_1_P1_1",norm(df[8]).includes("h i = 6 ∧ p i = 14 ∧ (q i = 5 ∨ q i = 14) ∧ carry h (i + 1) = 0 ∧ carry h (P - (i + 1)) = 1 ∧ carry p (i + 1) = 1 ∧ carry p (P - (i + 1)) = 1"));
 const theorem=by("h_six_departure_to_same_exit"),b=theorem.body;
 ck("step.departure_first",F(theorem.type)[0].text==="ReversedHDepartureAt W P q h p g u v s");
 ck("step.original_departure_retained",b.includes("refine ⟨departure, ?_⟩"));
 ck("step.same_current_nine",b.includes("have nine : g s = 9 := departure.1.1.1.1"));
 ck("step.same_exit_low",b.includes("have low : g j ≤ 4 := exited.1.1.1"));
 ck("step.strict_before_room",b.indexOf("have strict : s < j")<b.indexOf("have nextRoom : s + 1 < W"));
 for(const n of ["actual_growing_cell W q","actual_ng_cell P h","actual_ng_cell P p","true_uv_at W u v q"])ck("step.room_before."+n,b.indexOf("have nextRoom : s + 1 < W")<b.indexOf(n));
 ck("step.width_same_ctx",b.includes("have width := ctx.1"));
 ck("step.same_actual_maps",norm(b).includes("rcases ctx.2.2.2.2 with ⟨ah, ap, _ag, hend, pend, _gend, hp, pg, _guard⟩"));
 ck("step.H4_rejected_only_under_six",b.includes("have h4 := four.1\n    omega"));
 ck("step.two_actual_phase_modes",b.includes("rcases qModes with five | fourteen"));
 ck("step.actual_Q_map",b.includes("rw [qh (s + 1) (by omega)] at qc"));
 ck("step.true_H_inlets",b.includes("rw [hp (s + 1) (by omega), hl, hb] at hc"));
 ck("step.true_P_inlets",b.includes("rw [pg (s + 1) (by omega), pl, pb] at pc"));
 ck("step.safe_Q_index_normalization",b.includes("simp only [previous, index] at qc"));
 ck("step.safe_H_P_index_normalization",b.includes("simp only [index] at hc")&&b.includes("simp only [index] at pc"));
 ck("step.existing_before_rules_out_later_j",b.includes("(before (s + 1) (by omega) (by omega)).1.1.1"));
 ck("step.supplied_whole_exit_rewritten",b.includes("by simpa only [same] using exited"));
 ck("step.complete_UV_same_rows",b.includes("true_uv_at W u v q (s + 1) hu hv cu cv uv vq nextRoom"));
 ck("step.final_all_fields",b.includes("exact ⟨same, by simpa only [same] using exited, actualUV, hl, hb, pl, pb, ports⟩"));
 const resolved=by("ReversedHSixResolvedData"),oldExit=par("ReversedHExitData"),refine=by("reversed_h_exit_resolve_six");
 ck("resolved.original_count_bounded_walk",norm(resolved.body).startsWith("∃ count, 0 < count ∧ i + count ≤ j ∧ ReversedHWalk W P q h p g u v i count ∧ ReversedHStepData W P q h p g u v (i + count - 1) j ∧"));
 ck("resolved.original_terminal_low",resolved.body.includes("i + count = j ∧ ReversedHLowAt W P q h p g u v (i + count)"));
 ck("resolved.H4_retained",norm(resolved.body).includes("i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧ h (i + count) = 4"));
 ck("resolved.H6_same_j_next",norm(resolved.body).includes("i + count < j ∧ i + count + 1 = j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧ h (i + count) = 6 ∧ H6FollowingAt"));
 ck("refine.full_old_first",F(refine.type)[0].text==="ReversedHExitData W P q h p g u v i j");
 ck("refine.old_proof_first",refine.body.includes("refine ⟨old, ?_⟩"));
 ck("refine.existing_witness_once",refine.body.includes("rcases old with ⟨exited, before, count, positive, bounded, walk, lastStep, outcome⟩"));
 ck("refine.same_count_walk_step",refine.body.includes("refine ⟨count, positive, bounded, walk, lastStep, ?_⟩"));
 ck("refine.low_literal",refine.body.includes("· exact Or.inl low"));
 ck("refine.H4_literal",refine.body.includes("exact Or.inr (Or.inl ⟨strict, kept, four.1⟩)"));
 ck("refine.before_restricted",refine.body.includes("exact before s (by omega) last"));
 ck("refine.same_exit_and_departure_call",norm(refine.body).includes("(i + count) j ctx hu hv cu cv uv vq bounded room kept six.1 exited beforeTail"));
 ck("refine.no_witness_reselection",!/\b(?:Nat\.find|Classical\.choose|obtain)\b/.test(refine.body));
 const generic=by("reversed_h_to_existing_exit_resolve_six"),gp=par("reversed_h_to_existing_exit");
 ck("generic.literal22",generic.binders===gp.binders&&eq(generic.args,gp.args)&&generic.arity===22);
 ck("generic.complete_parent_result_first",norm(F(generic.type)[0].text)===norm("("+gp.type+")"));
 ck("generic.same_parent_called_once",(generic.body.match(/\breversed_h_to_existing_exit\b/g)||[]).length===1);
 ck("generic.parent_exact_inputs",norm(generic.body).includes("reversed_h_to_existing_exit "+gp.args.join(" ")));
 ck("generic.refines_retained_exit",norm(generic.body).includes("ctx hu hv cu cv uv vq room retained.2"));
 ck("inverse.new_source",inv.source_creation.added_body===I.SOURCE&&eq(inv.source_creation.after_identity,H.ident(I.SOURCE)));
 ck("inverse.new_public",inv.public_audit_creation.added_body===I.PUBLIC&&eq(inv.public_audit_creation.after_identity,H.ident(I.PUBLIC)));
 ck("inverse.full_forward",inv.full_audit.prefix+I.PARENT_FULL+inv.full_audit.suffix===I.FULL);
 ck("inverse.full_backward",I.FULL.slice(inv.full_audit.prefix.length,I.FULL.length-inv.full_audit.suffix.length)===I.PARENT_FULL);
 ck("inverse.parent_source",eq(inv.unchanged_parent,H.ident(I.PARENT)));
 ck("inverse.literal22",inv.generic_retention.binders===generic.binders&&inv.generic_retention.parent_type===gp.type);
 ck("scope.parent_pending",api.direct_imports[0].independent_review==="ROOT_PENDING_AT_CONSTRUCTION");
 ck("scope.no_native_readiness",api.scope.native_readiness===false);
 const helpers=JSON.parse(I.AUTHOR_HELPERS),AH=Function(helpers.H)(),AE=Function(helpers.E+";return {apiDecl,publicExample,binderArgs,decl};")(),AR=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")(),AX=Function(helpers.X+";return assertionBlocks;")(),AF=Function(helpers.F+";return {rightSpineFields,proofTupleNames};")();
 const manifest=JSON.parse(I.AUTHOR_INPUTS),ai=Object.fromEntries(Object.keys(manifest.inputs).map(k=>[k,I[k]]));
 const reproduced=Function(I.AUTHOR_CHECKER+";return checkReversedHSixExit;")()(AH,AE,AR,AX,AF,ai,manifest);
 ck("author.selected1313",reproduced.total===1313&&reproduced.passed===1313&&reproduced.failed.length===0);
 ck("author.selected_report_exact",JSON.stringify(reproduced,null,2)+"\n"===I.AUTHOR_REPORT);
 const history=JSON.parse(I.HISTORY),correction=history.checker_correction;delete history.checker_correction;
 const originalHistory=JSON.stringify(history,null,2)+"\n",oldReport=JSON.parse(I.FIRST_REPORT);
 const originalIdentity=oldReport.checks.find(x=>x.name==="input identity HISTORY").details.expected;
 ck("author.original_history_exact_reconstruction",eq(H.ident(originalHistory),originalIdentity));
 ck("author.checker_one_span",I.FIRST_CHECKER.split(correction.before).length===2&&I.FIRST_CHECKER.replace(correction.before,correction.after)===I.AUTHOR_CHECKER);
 ck("author.checker_inverse",I.AUTHOR_CHECKER.replace(correction.after,correction.before)===I.FIRST_CHECKER);
 const oldInputs={...ai,HISTORY:originalHistory},oldManifest=JSON.parse(I.AUTHOR_INPUTS);oldManifest.inputs.HISTORY.identity=originalIdentity;
 const initial=Function(I.FIRST_CHECKER+";return checkReversedHSixExit;")()(AH,AE,AR,AX,AF,oldInputs,oldManifest);
 ck("author.original1312",initial.total===1313&&initial.passed===1312&&initial.failed.length===1&&initial.failed[0].name==="H15 equation");
 ck("author.original_report_exact",JSON.stringify(initial,null,2)+"\n"===I.FIRST_REPORT);
 ck("author.observer_only",correction.source_changed===false&&correction.audit_changed===false&&correction.native_failure===false);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.390.h6-same-exit.independent-checks.v1",status:failed.length?"CHANGES_REQUESTED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},counts:{source_declarations:14,private_declarations:8,public:count(pub),parent:count(prior),full:count(full),imported_owners:40,copied_primitive_helpers:5,author_selected:1313,author_original:1312,author_members:17},checks,parent_c3ed_peer_status:"ROOT_PENDING_AT_CONSTRUCTION",scope:"Source/API/actual same-next-exit proof review. Root owns generic c3ed proof review; no native admission or whole-cone readiness.",original_history_reproduction:"Exact documentary reconstruction from current HISTORY by removing only checker_correction; its whole bytes match the original FIRST_REPORT identity. No original standalone publication is inferred.",execution:{Lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
};

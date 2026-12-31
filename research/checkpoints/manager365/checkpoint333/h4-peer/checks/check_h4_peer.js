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
  "PARENT_PEER_DECISION": {
    "bytes": 2894,
    "sha256": "a608aa9c11543dbb433080d504504fd4c222aa5f156f30bc9fcd801d95e3a2c0",
    "git_blob": "7c6434eff2959f8825f53bfeeed736d3f7fd0a16"
  },
  "PARENT_PEER_RECEIPT": {
    "bytes": 5055,
    "sha256": "8bf219233b24f13ed6bfff29057e067b65c4bed2074a1db85583e59087063ccb",
    "git_blob": "77d389f18704da653bd8328fcdee4476817b4d04"
  },
  "H6_TEMPLATE": {
    "bytes": 16079,
    "sha256": "43fe888b7554e1ceab8570163f3ae7c55176ab03d908da6b22ba896af65d2569",
    "git_blob": "f47860f156de9cabd9bfb0f416d3dbc92e7d520d"
  },
  "SOURCE": {
    "bytes": 42671,
    "sha256": "99b56054031fc03f8eea7ac755d91159160edf6f8e1894ff8e768035b3edbca8",
    "git_blob": "25df7df2652131d6b4f979d4968b2e728a221375"
  },
  "PUBLIC": {
    "bytes": 8620,
    "sha256": "ebcf310d82271e6c0ab6ea9e74a4836a64a7903a42fed0cecc616d9fab1185de",
    "git_blob": "12e3770786b2f751d3e39f80d930f9188f8c925e"
  },
  "FULL": {
    "bytes": 490092,
    "sha256": "69e55b9fec04b96f615a41b9b34d98d802847c357a991c5f7d9407a87ea41d86",
    "git_blob": "a2e5b49a4400da25f105d3d41d20a7f6937a4f00"
  },
  "API": {
    "bytes": 336466,
    "sha256": "9b63da353648a968637dedff66343e1034641a76fc5b6c7ed64d53976c3eba47",
    "git_blob": "a1926e2b9d8f2015162e722c6d7eb78f7186cf5a"
  },
  "INVERSE": {
    "bytes": 70084,
    "sha256": "84880cf4a2b4cd194415ef98d4f1212dd8a6953463057c64bef921e42a23a114",
    "git_blob": "74e735c8ed4367f4580b7d5ebc882a7c3ca9e516"
  },
  "SUPPLY": {
    "bytes": 19264,
    "sha256": "ae991fbaba2e7b21439e5261e70e93d8d5f1ffa5c0c485f5cf87c199e278ef72",
    "git_blob": "faaaba28811df2eeadb0d140dbf415fb3a7f9ccc"
  },
  "ARGUMENT": {
    "bytes": 4154,
    "sha256": "40bcd1df094ff4a287a3ce3004b1f85fc240e59bbf36a36e8533e354929b5fd1",
    "git_blob": "1ff47a47f5d4c7ff0df00d88148fbe739da55284"
  },
  "TOPICS": {
    "bytes": 9698,
    "sha256": "95bc769edf83e53e51a7c96419a671d16555586a11f713bda5a399c40e231870",
    "git_blob": "2abafe05b8fea1e2988d400162bb4783b99967b2"
  },
  "HISTORY": {
    "bytes": 2391,
    "sha256": "5bfd14483389820a34574c04d8f33df6a349261fe98d119d8900ed105925fe5c",
    "git_blob": "dbd526a0a5ef4883aee70e166e8893ec040d91ff"
  },
  "AUTHOR_COMPLETE": {
    "bytes": 1895837,
    "sha256": "8e9ae0460c06dddbbdbe60e0ffa35559e30de5b2a2d05cc93fadc2f5f45a66f7",
    "git_blob": "752955f9e5986951f0b386e812522af978b74db6"
  },
  "AUTHOR_RECEIPT": {
    "bytes": 10656,
    "sha256": "cbd4e383ad7de162a392561c132973f75e39cdc149fc88804f146c327b43ee27",
    "git_blob": "0b286500f2997e38dc2663e87340e4b7f6d1237c"
  },
  "AUTHOR_CHECKER": {
    "bytes": 18259,
    "sha256": "c4501a7accc6520bdf4123e329b29ee72bacd910aa15fb37809ebefaa49d5a9f",
    "git_blob": "a911f67fb22f388b964d72cce3775d002a5a97b2"
  },
  "AUTHOR_INPUTS": {
    "bytes": 10816,
    "sha256": "7b3a6db3fbf17b9cfbe69e1baf62952adc43e9698034bf745b32911197784edf",
    "git_blob": "3f58b2924b55e2204b56347c638a6f5da0867446"
  },
  "AUTHOR_HELPERS": {
    "bytes": 10928,
    "sha256": "97f308d0ea703b2ab4f2aba24f3df61be9c2b17f67e817fbe0064770dead135a",
    "git_blob": "1ec2fae739b73decb109f9881a90dce657ecb645"
  },
  "AUTHOR_REPORT": {
    "bytes": 743922,
    "sha256": "53a1a64da23c819c5919efb3b03ee8c352acb95d99abe682c7b9839c92e876e4",
    "git_blob": "b42fff04fba0a71eaec2dc4993d3042a1cf758b1"
  },
  "AUTHOR_DECISION": {
    "bytes": 4929,
    "sha256": "08348d825897d967668c8a7fb47dbc794da11e2fd7ba1a6dd655ec655db9e51b",
    "git_blob": "4a49a50995da64982df3f679723d3af8d555c448"
  },
  "AUTHOR_REEXECUTION": {
    "bytes": 643,
    "sha256": "37877203e400e5d6dc3c0afa52b9735b1ada51ef83ea3eb2d7e7b38292b29708",
    "git_blob": "b5f7eba0bb46b3875287e9f036ab60ff0e0ef08e"
  },
  "ROOT_PARENT_COMPLETE": {
    "bytes": 467843,
    "sha256": "c91a4642c7bfa46ed592605fdd693329f250c86827dc220e89683c9aacb0da11",
    "git_blob": "cf00be2e6cb8e220da4da0d9881a02f872cec933"
  }
};
function review(I){
 const checks=[];const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const[k,pin]of Object.entries(PINS))ck("identity."+k,eq(H.ident(I[k]),pin));
 const complete=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 ck("author.members18",complete.members.length===18);ck("author.complete_receipt",eq(receipt.complete,H.ident(I.AUTHOR_COMPLETE)));
 for(const m of complete.members)ck("author.member."+m.path,eq(H.ident(m.body),m.identity));
 const ds=scan(I.SOURCE),pd=scan(I.PARENT),pub=A(I.PUBLIC,P),full=A(I.FULL,P),prior=A(I.PARENT_FULL,P);
 const own=ds.filter(x=>!x.private),by=n=>ds.find(x=>x.name===n),par=n=>pd.find(x=>x.name===n);
 const count=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];
 ck("source34_public8_private26",ds.length===34&&own.length===8&&ds.filter(x=>x.private).length===26);
 ck("public8_119_5",eq(count(pub),[8,119,5]));ck("parent324_2778_181",eq(count(prior),[324,2778,181]));ck("full332_2897_186",eq(count(full),[332,2897,186]));
 ck("full.unique332",new Set(full.map(x=>x.query)).size===332);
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
 ck("public.own_module_import",I.PUBLIC.startsWith("import P196.Direct196Nongrowth.TwoEntryReversedHFourTransport\n"));
 ck("source.options",I.SOURCE.includes("set_option autoImplicit false\nset_option Elab.async false"));
 ck("source.no_unsupported_forms",!/\b(?:by_contra|sorry|admit|axiom|native_decide|unsafe)\b/.test(P.mask(I.SOURCE).replace(/^#print axioms .+$/gm,"")));
 ck("source.no_reserved_prefix",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.SOURCE)));
 ck("source.no_new_exit_choice",!/\bNat\.find\b|Classical\.choose/.test(P.mask(I.SOURCE)));
 ck("source.no_return_or_actual_wrapper",!/\b(?:FirstGReturn|PostReturn|Canonical|orbit196|EightEntrySystem)\b/.test(P.mask(I.SOURCE)));
 ck("source.recorded_axiom_inventory",eq([...I.SOURCE.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),api.source_query_inventory));
 ck("copies.count5",api.copied_private.length===5&&inv.private_copies.length===5);
 for(const c of api.copied_private){
  ck("copy."+c.name+".parent_identity",c.input==="PARENT"&&eq(c.owner,H.ident(I.PARENT)));
  ck("copy."+c.name+".whole_parent",by(c.name).declaration===par(c.name).declaration);
  ck("copy."+c.name+".recorded",by(c.name).declaration===c.declaration&&inv.private_copies.find(x=>x.name===c.name)?.declaration===c.declaration);
 }

 const cell=by("Cell"),gcell=by("GCell");
 ck("Cell.full8",F(cell.body).length===8);ck("GCell.full9",F(gcell.body).length===9);
 ck("Cell.both_true_carry_equations",cell.body.includes("lo = (x + l) / 10 ∧ h = (x + bi) / 10"));
 ck("GCell.both_true_carry_equations",gcell.body.includes("lo = (x + l) / 10 ∧ b = (x + bi) / 10"));
 ck("GCell.true_shifted_equation",gcell.body.includes("y + 10 * (lo + outer) = x + previous + l + b"));
 const packed=by("packed_growing");
 ck("packed.full_GCell",packed.binders.includes("(qc : GCell x previous h l outer lo b bi)"));
 ck("packed.correlated_previous_phase",packed.binders.includes("(packed : previous + l = base + 10 * outer)"));
 ck("packed.three_exact_regions",norm(packed.type)==="(x ≤ 8 ∧ lo = 0 ∧ b = 0 ∧ h = x + base) ∨ (x = 9 ∧ lo = l ∧ b = bi ∧ h + 10 * l = 9 + base + bi) ∨ (10 ≤ x ∧ lo = 1 ∧ b = 1 ∧ h + 9 = x + base)");
 ck("packed.symbolic_branches_only",packed.body.includes("by_cases small : x ≤ 8")&&packed.body.includes("by_cases nine : x = 9"));
 const scalarInputs={
  zero_zero_zero_one:["Cell h p 0 0 hl hb","Cell p g 0 1 pl pb","(domain : g = 9 ∨ g ≤ 4)"],
  zero_one_zero_one_flat:["Cell h p 0 1 hl hb","Cell p g 0 1 pl pb","(upper : h ≤ 11)"],
  zero_zero_one_one:["Cell h p 0 0 hl hb","Cell p g 1 1 pl pb","(domain : g = 9 ∨ g ≤ 4)"],
  zero_zero_one_zero:["Cell h p 0 0 hl hb","Cell p g 1 0 pl pb","(lower : 2 ≤ h)","(domain : g = 9 ∨ g ≤ 4)"],
  zero_one_one_zero:["Cell h p 0 1 hl hb","Cell p g 1 0 pl pb","(upper : h ≤ 11)","(domain : g = 9 ∨ g ≤ 4)"],
  nine_zero_back_impossible:["GCell x 9 h 1 0 qo qb qi","Cell h p 0 0 hl hb","Cell p g 0 0 pl pb"]
 };
 for(const[n,conditions]of Object.entries(scalarInputs))for(const c of conditions)ck("scalar."+n+"."+c,by(n).binders.includes(c));
 ck("first_scalar.low_range",norm(by("zero_zero_zero_one").type).includes("g ≤ 4 ∧ 5 ≤ h ∧ h ≤ 6 ∧ 10 ≤ p ∧ p ≤ 12 ∧ hl = 0 ∧ pl = 1"));
 ck("first_scalar.two_nines",norm(by("zero_zero_zero_one").type).includes("(h = 4 ∧ p = 9 ∧ hl = 0 ∧ hb = 1 ∧ pl = 0 ∧ pb = 1) ∨ (h = 7 ∧ p = 14 ∧ hl = 0 ∧ hb = 0 ∧ pl = 1 ∧ pb = 1)"));
 ck("direct_flat.exact_phase",norm(by("zero_one_zero_one_flat").type)==="h = 9 ∧ p = 9 ∧ g = 9 ∧ hl = 0 ∧ hb = 1 ∧ pl = 0 ∧ pb = 1");
 ck("long_second.low_range",norm(by("zero_zero_one_one").type).includes("g ≤ 4 ∧ 4 ≤ h ∧ h ≤ 5 ∧ 9 ≤ p ∧ p ≤ 11 ∧ hl = 0 ∧ pl = 1"));
 ck("long_second.nine_P_phase_change",norm(by("zero_zero_one_one").type).includes("g = 9 ∧ h = 7 ∧ p = 14 ∧ hl = 0 ∧ hb = 0 ∧ pl = 1 ∧ pb = 0"));
 ck("long_third.H2_candidate_retained",norm(by("zero_zero_one_zero").type).includes("(h = 2 ∧ p = 4 ∧ hl = 0 ∧ hb = 0 ∧ pl = 0 ∧ pb = 0)"));
 ck("long_third.H4_candidate_retained",norm(by("zero_zero_one_zero").type).includes("(h = 4 ∧ p = 9 ∧ hl = 0 ∧ hb = 1 ∧ pl = 1 ∧ pb = 0)"));
 ck("long_third.guard_forces_g9",norm(by("zero_zero_one_zero").type).startsWith("g = 9 ∧"));
 ck("long_third.Q9_complete_correlations",norm(by("three_growth_two").type)==="x = 9 ∧ previous = 12 ∧ l = 1 ∧ outer = 1 ∧ lo = 1 ∧ b = 0 ∧ bi = 0");
 const impossible=by("nine_zero_back_impossible");
 ck("H2_exclusion.no_guard_or_endpoint_added",impossible.arity===14&&impossible.type==="False"&&!/\b(?:domain|guard|room|upper)\b/.test(impossible.binders));
 ck("H2_exclusion.packed10",impossible.body.includes("packed_growing 10 x 9 h 1 0 qo qb qi"));
 ck("H2_exclusion.actual_H_upper",impossible.body.includes("have hUpper : h ≤ 9 := by omega"));
 ck("H2_exclusion.actual_P_upper",impossible.body.includes("have pUpper : p ≤ 9 := by omega"));
 ck("H2_exclusion.H9_and_zero_H_ports",impossible.body.includes("have h9 : h = 9")&&impossible.body.includes("have hl0 : hl = 0")&&impossible.body.includes("have hb0 : hb = 0"));
 ck("last_scalar.low_H10_retained",norm(by("zero_one_one_zero").type).includes("h = 10 ∧ p ≤ 1 ∧ 1 ≤ g ∧ g ≤ 4 ∧ hl = 1 ∧ hb = p ∧ pl = 0 ∧ g = 1 + 2 * p + pb"));
 ck("last_scalar.nine_P1_0",norm(by("zero_one_one_zero").type).includes("h = 9 ∧ p = 9 ∧ g = 9 ∧ hl = 0 ∧ hb = 1 ∧ pl = 1 ∧ pb = 0"));
 ck("last_Q9_18_full_boundary",norm(by("one_growth_ten").type)==="(x = 9 ∧ previous = 1 ∧ l = 0 ∧ outer = 0 ∧ lo = 0 ∧ b = 0 ∧ bi = 0) ∨ (x = 18 ∧ lo = 1 ∧ b = 1)");
 const cf=F(by("H4CellsAt").body).map(x=>x.text);
 ck("H4CellsAt.six_fields",cf.length===6);
 ck("H4CellsAt.positive_room_trueUV",eq(cf.slice(0,3),["0 < i","i < W","TrueUVAt W u v q i"]));
 ck("H4CellsAt.true_growing_outer",cf[3].includes("carry q (W - (i - 1))")&&cf[3].includes("(q (i - 1))"));
 ck("H4CellsAt.all_Q_bounds",cf[3].split("≤").length-1===6);
 ck("H4CellsAt.both_ng_cells",cf[4].includes("(p i) + 10 *")&&cf[5].includes("(g i) + 10 *"));
 const nf=F(by("H4NineAt").body).map(x=>x.text);
 ck("H4NineAt.eleven_fields",nf.length===11);
 ck("H4NineAt.whole_band_and_cells",eq(nf.slice(0,2),["GrowingCoupledNineAt W P q h p g i","H4CellsAt W P q h p g u v i"]));
 ck("H4NineAt.two_Q_values",nf[4]==="(q i = base ∨ q i = base + 9)");
 ck("H4NineAt.true_Q_ordinary_reflected",eq(nf.slice(5,7),["carry q (i + 1) = q i / 10","carry q (W - i) = q i / 10"]));
 ck("H4NineAt.four_actual_HP_outlets",eq(nf.slice(7),["carry h (i + 1) = hl","carry h (P - (i + 1)) = hb","carry p (i + 1) = pl","carry p (P - (i + 1)) = pb"]));
 const lf=F(by("H4LowAt").body).map(x=>x.text);
 ck("H4LowAt.complete_exit_and_cells",lf.length===3&&lf[0]==="GrowingCoupledLowExit W P q h p g i"&&lf[1]==="H4CellsAt W P q h p g u v i");
 for(const k of [1,2,4])ck("H4LowAt.kind"+k,lf[2].includes("kind = "+k+" ∧"));
 ck("H4LowAt.no_kind3",!lf[2].includes("kind = 3"));
 ck("H4LowAt.Q9_previous13_correlation",norm(lf[2]).includes("q i = 9 → q (i - 1) = 13 ∧ carry q i = 1 ∧ carry q (W - (i - 1)) = 1 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1 ∧ carry q (W - (i + 1)) = 1"));
 ck("H4LowAt.last_H10_full_G_equation",lf[2].includes("g i = 1 + 2 * p i + carry p (P - (i + 1))"));
 ck("H4LowAt.last_Q9_previous1_correlation",norm(lf[2]).includes("q i = 9 ∧ q (i - 1) = 1 ∧ carry q i = 0 ∧ carry q (W - (i - 1)) = 0 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0 ∧ carry q (W - (i + 1)) = 0"));
 const physical=by("physical_cells"),at=by("next_at");
 ck("physical.same_ctx_width",physical.body.includes("have width := ctx.1"));
 ck("physical.actual_Q_growing",physical.body.includes("actual_growing_cell W q i aq qend positive room")&&physical.body.includes("rw [qh i (by omega)] at qc"));
 ck("physical.actual_H_map",physical.body.includes("actual_ng_cell P h i ah hend (by omega)")&&physical.body.includes("rw [hp i (by omega)] at hc"));
 ck("physical.actual_P_map",physical.body.includes("actual_ng_cell P p i ap pend (by omega)")&&physical.body.includes("rw [pg i (by omega)] at pc"));
 ck("physical.actual_UV_same_rows",physical.body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
 ck("next_at.full_original_inputs",at.binders.includes("(exited : GrowingCoupledLowExit W P q h p g j)")&&at.binders.includes("(before : ∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t)"));
 ck("next_at.strict_from_same_G9_and_low",at.body.includes("have g9 : g i = 9 := band.1.1.1")&&at.body.includes("have exitSmall : g j ≤ 4 := exited.1.1.1"));
 ck("next_at.room_before_physical",at.body.indexOf("have nextRoom : i + 1 < W")<at.body.indexOf("physical_cells W P q h p g u v (i + 1)"));
 ck("next_at.full_guard_supplier",at.body.includes("nine_band_step P g i ag gend guard (by omega) band.1.1"));
 ck("next_at.NineBandNotCoefficients",at.body.includes("have nextBand : NineBandAt P g (i + 1)")&&at.body.includes("· exact nine"));
 ck("next_at.coupled_actual_supplier",at.body.includes("nine_coupled_at P h p g (i + 1) ctx.2.2.2.2"));
 ck("next_at.growing_actual_supplier",at.body.includes("growing_nine_at W P q h p g (i + 1) ctx (by omega) nextRoom coupled"));
 ck("next_at.original_before_prevents_later_exit",at.body.includes("(before (i + 1) (by omega) (by omega)).1.1.1"));
 ck("next_at.rewrites_whole_supplied_exit",at.body.includes("⟨same, by simpa only [same] using exited⟩"));
 const stepNames=["h4_first_step","h4_direct_flat","h7_high_step","h7_low_step","h4_reversed_p_step"];
 for(const n of stepNames){
  const d=by(n);
  ck("step."+n+".same_next_at",d.body.includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq"));
  ck("step."+n+".retains_cells",d.body.includes("have retained := cells"));
  ck("step."+n+".actual_H_ports",d.body.includes("rw [hl, hb] at hc"));
  ck("step."+n+".actual_P_ports",d.body.includes("rw [pl, pb] at pc"));
  ck("step."+n+".true_shift_index",d.body.includes("have previous : i + 1 - 1 = i := by omega")&&d.body.includes("simp only [previous] at qc"));
 }
 ck("first_step.parent_H4_selector",by("h4_first_step").binders.includes("(four : h i = 4)")&&by("h4_first_step").body.includes("· have six := sixPorts.1\n    omega"));
 ck("first_step.previous3_12_phase",norm(by("h4_first_step").body).includes("(q i = 3 ∧ carry q (i + 1) = 0 ∧ carry q (W - i) = 0) ∨ (q i = 12 ∧ carry q (i + 1) = 1 ∧ carry q (W - i) = 1)"));
 ck("first_step.derived_Q_range",by("h4_first_step").body.includes("three_growth_range")&&by("h4_first_step").body.includes("ctx.2.1.2.2.1 (i + 1) nextRoom"));
 ck("direct_flat.H_bound_derived",by("h4_direct_flat").body.includes("have upper := packed_one_upper")&&by("h4_direct_flat").body.includes("zero_one_zero_one_flat"));
 ck("direct_flat.actual_band_all_ports",by("h4_direct_flat").body.includes("h9, p9, nextBand.1.1, hl0, hb1, pl0, pb1"));
 ck("high_step.low_Q_boundary",by("h7_high_step").body.includes("four_growth_low")&&by("h7_high_step").body.includes("simpa only [previous] using boundary"));
 ck("low_step.both_candidates_before_split",by("h7_low_step").body.includes("obtain ⟨g9, hpCases⟩ := zero_zero_one_zero")&&by("h7_low_step").body.includes("rcases hpCases with two | four"));
 const lowStep=by("h7_low_step").body;
 ck("low_step.strict_before_H2_split",lowStep.indexOf("obtain ⟨nextStrict, nextBand⟩ := nineAt g9")<lowStep.indexOf("rcases hpCases with two | four"));
 ck("low_step.room_before_further_cell",lowStep.indexOf("have furtherRoom : i + 1 + 1 < W")<lowStep.indexOf("have further := physical_cells"));
 ck("low_step.true_further_Q_ports",lowStep.includes("rw [q9, qout1, qback0] at fqc"));
 ck("low_step.true_further_H_ports",lowStep.includes("rw [hl0, hb0] at fhc"));
 ck("low_step.true_further_P_ports",lowStep.includes("rw [pl0, pb0] at fpc"));
 ck("low_step.exact_cell_contradiction",lowStep.includes("False.elim (nine_zero_back_impossible")&&lowStep.includes("fqc fhc fpc)"));
 ck("low_step.remaining_Q1_10_all_ports",lowStep.includes("q (i + 1) = 1 ∨ q (i + 1) = 10")&&lowStep.includes("qlValue, qbValue, hl0, hb1, pl1, pb0"));
 const last=by("h4_reversed_p_step");
 ck("last.full_low_retained",last.body.includes("lowAt g4")&&last.body.includes("simpa only [previous] using qCases"));
 ck("last.nine_true_P1_0",last.type.includes("8 9 9 0 1 1 0")&&last.body.includes("hl0, hb1, pl1, pb0"));
 ck("last.explicit_notFlat",last.type.includes("¬ FlatNineAt P h p g (i + 1)")&&last.body.includes("have ordinaryZero := flat.2.2.2.2.2.1"));
 const directDecl=scan(I.DIRECT_TRANSPORT).find(d=>d.name==="FlatNineAt");
 ck("FlatNineAt.real_P_ordinary0",F(directDecl.body)[5].text==="carry p (i + 1) = 0");
 const transport=by("H4TransportData"),tf=F(transport.body).map(x=>x.text);
 ck("transport.whole_departure_first",tf[0]==="ReversedHDepartureAt W P q h p g u v s"&&tf[1]==="h s = 4");
 for(const[k,kind]of [[1,1],[2,2],[4,4]])ck("transport.low_same_j_offset"+k,tf[2].includes("j = s + "+k+" ∧ H4LowAt W P q h p g u v (s + "+k+") "+kind));
 ck("transport.direct_s2_genuine_flat",norm(tf[2]).includes("s + 2 < j ∧ H4NineAt W P q h p g u v (s + 2) 8 9 9 0 1 0 1 ∧ FlatNineAt P h p g (s + 2)"));
 ck("transport.long_all_states",tf[2].includes("(s + 1) 4 7 14 0 0 1 1")&&tf[2].includes("(s + 2) 3 7 14 0 0 1 0")&&tf[2].includes("(s + 3) 1 4 9 0 1 1 0"));
 ck("transport.long_s4_distinct_state",norm(tf[2]).includes("s + 4 < j ∧ H4NineAt W P q h p g u v (s + 4) 8 9 9 0 1 1 0 ∧ ¬ FlatNineAt P h p g (s + 4)"));
 const th=by("h_four_departure_transport");
 ck("transport_theorem.departure_retained_twice",th.body.includes("refine ⟨departure, departure, four, ?_⟩"));
 ck("transport_theorem.actual23_inputs",th.arity===23);
 for(const k of [1,2,3])ck("transport_theorem.original_before"+k,th.body.includes("have before"+k+" : ∀ t, s + "+k+" ≤ t")&&th.body.includes("exact before t (by omega) right"));
 for(const n of stepNames)ck("transport_theorem.step_"+n,th.body.includes(n+" W P q h p g u v"));
 ck("transport_theorem.no_new_low_selection",!/\b(?:Nat\.find|Classical\.choose)\b/.test(th.body));
 const resolved=by("ReversedHFourResolvedData"),refine=by("reversed_h_exit_resolve_four");
 ck("resolved.original_count_bounded_walk",norm(resolved.body).startsWith("∃ count, 0 < count ∧ i + count ≤ j ∧ ReversedHWalk W P q h p g u v i count ∧ ReversedHStepData W P q h p g u v (i + count - 1) j ∧"));
 ck("resolved.original_terminal_low",resolved.body.includes("i + count = j ∧ ReversedHLowAt W P q h p g u v (i + count)"));
 ck("resolved.H6_literal",norm(resolved.body).includes("i + count < j ∧ ReversedHDepartureAt W P q h p g u v (i + count) ∧ h (i + count) = 6"));
 ck("resolved.H4_full_transport",norm(resolved.body).includes("h (i + count) = 4 ∧ H4TransportData W P q h p g u v (i + count) j"));
 ck("refine.full_old_first",F(refine.type)[0].text==="ReversedHExitData W P q h p g u v i j"&&refine.body.includes("refine ⟨old, ?_⟩"));
 ck("refine.existing_witness_once",refine.body.includes("rcases old with ⟨exited, before, count, positive, bounded, walk, lastStep, outcome⟩"));
 ck("refine.same_count_walk_step",refine.body.includes("refine ⟨count, positive, bounded, walk, lastStep, ?_⟩"));
 ck("refine.low_literal",refine.body.includes("· exact Or.inl low"));
 ck("refine.H6_literal",refine.body.includes("· exact Or.inr (Or.inl ⟨strict, kept, six.1⟩)"));
 ck("refine.before_restricted",refine.body.includes("exact before s (by omega) last"));
 ck("refine.same_exit_and_departure_call",norm(refine.body).includes("(i + count) j ctx hu hv cu cv uv vq bounded room kept four.1 exited beforeTail"));
 const generic=by("reversed_h_to_existing_exit_resolve_four"),gp=par("reversed_h_to_existing_exit");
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
 const template=scan(I.H6_TEMPLATE).find(x=>x.name==="reversed_h_to_existing_exit_resolve_six");
 ck("template.exact_H6_source",eq(inv.generic_template.source,H.ident(I.H6_TEMPLATE)));
 ck("template.before_literal",inv.generic_template.before===template.declaration);
 ck("template.after_literal",inv.generic_template.after===generic.declaration);
 let forward=inv.generic_template.before;for(const[a,b]of inv.generic_template.replacements)forward=forward.replaceAll(a,b);
 let backward=inv.generic_template.after;for(const[a,b]of [...inv.generic_template.replacements].reverse())backward=backward.replaceAll(b,a);
 ck("template.exact_forward",forward===generic.declaration);ck("template.exact_inverse",backward===template.declaration);
 ck("template.no_H6_classifier_import",!I.SOURCE.includes("import P196.Direct196Nongrowth.TwoEntryReversedHSixExit"));
 const parentDecision=JSON.parse(I.PARENT_PEER_DECISION),parentReceipt=JSON.parse(I.PARENT_PEER_RECEIPT),parentComplete=JSON.parse(I.ROOT_PARENT_COMPLETE);
 ck("parent_peer.exact_decision_pin",H.ident(I.PARENT_PEER_DECISION).git_blob==="7c6434eff2959f8825f53bfeeed736d3f7fd0a16");
 ck("parent_peer.exact_complete_pin",H.ident(I.ROOT_PARENT_COMPLETE).git_blob==="cf00be2e6cb8e220da4da0d9881a02f872cec933");
 ck("parent_peer.exact_receipt_pin",H.ident(I.PARENT_PEER_RECEIPT).git_blob==="77d389f18704da653bd8328fcdee4476817b4d04");
 for(const m of parentComplete.members)ck("parent_peer.member."+m.path,eq(H.ident(m.body),m.identity));
 ck("parent_peer.closed_additive_binding",api.direct_imports[0].independent_decision===H.ident(I.PARENT_PEER_DECISION).git_blob&&api.direct_imports[0].independent_complete===H.ident(I.ROOT_PARENT_COMPLETE).git_blob&&api.direct_imports[0].independent_receipt===H.ident(I.PARENT_PEER_RECEIPT).git_blob);
 ck("scope.no_native_readiness",api.scope.native_readiness===false);
 const history=JSON.parse(I.HISTORY),supply=JSON.parse(I.SUPPLY);
 ck("history.three_proposal_corrections",history.proposal_corrections.length===3);
 ck("history.body_count_observation_185_186",history.inventory_observation.initial_full_body_count===185&&history.inventory_observation.corrected_full_body_count===186&&history.inventory_observation.classification==="UNPUBLISHED_OBSERVER_COUNT_ONLY");
 ck("history.source_unchanged",history.post_publication_source_changes===0&&eq(history.selected,H.ident(I.SOURCE)));
 ck("history.no_observed_native",Object.values(history.execution).every(x=>x===0));
 ck("supply.exact_low_offsets",eq(supply.scope.low_offsets,[1,2,4]));
 ck("supply.direct_and_distinct_offsets",supply.scope.direct_return_offset===2&&supply.scope.reversed_P_return_offset===4&&supply.scope.reversed_P_not_FlatNineAt===true);
 ck("supply.no_global_bound_or_Actual_wrapper",supply.scope.no_uniform_bound===true&&supply.scope.no_Actual_wrapper===true&&supply.scope.no_raw17_wrapper===true);
 const helpers=JSON.parse(I.AUTHOR_HELPERS),AH=Function(helpers.H)(),AE=Function(helpers.E+";return {apiDecl,publicExample,binderArgs,decl};")(),AR=Function(helpers.R+";return {topBoundary,maskLeanPreservingLength};")(),AX=Function(helpers.X+";return assertionBlocks;")(),AF=Function(helpers.F+";return {rightSpineFields,proofTupleNames};")();
 const manifest=JSON.parse(I.AUTHOR_INPUTS),ai=Object.fromEntries(Object.keys(manifest.inputs).map(k=>[k,I[k]]));
 const reproduced=Function(I.AUTHOR_CHECKER+";return checkReversedHFour;")()(AH,AE,AR,AX,AF,ai,manifest);
 ck("author.first_completed1594",reproduced.total===1594&&reproduced.passed===1594&&reproduced.failed.length===0);
 ck("author.selected_report_exact",JSON.stringify(reproduced,null,2)+"\n"===I.AUTHOR_REPORT);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.390.h4-transport.independent-checks.v1",status:failed.length?"CHANGES_REQUESTED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},counts:{source_declarations:34,private_declarations:26,public:count(pub),parent:count(prior),full:count(full),imported_owners:40,copied_primitive_helpers:5,author_first_completed:1594,author_members:18,parent_peer_members:parentComplete.members.length},checks,parent_c3ed_peer:{decision:H.ident(I.PARENT_PEER_DECISION),complete:H.ident(I.ROOT_PARENT_COMPLETE),receipt:H.ident(I.PARENT_PEER_RECEIPT)},scope:"Independent H4 source/API/physical-cell and same-exit review. This is not Lean elaboration, native admission, a global walk bound or whole-word realization.",execution:{Lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}

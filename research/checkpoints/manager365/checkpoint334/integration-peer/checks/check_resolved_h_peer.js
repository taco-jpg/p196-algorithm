const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();
const PINS={
  "SOURCE": {
    "bytes": 11278,
    "sha256": "40e61cedf119ab6770937bc6302264775472f2d06ebfedf6d86a429e2a2c1a47",
    "git_blob": "829d8a07b26fc59b32ad74b4d96f22fa209a16d0"
  },
  "PUBLIC": {
    "bytes": 7704,
    "sha256": "b183160446e514d125b09fdaddbd7b5a526eed04e9eac76eb70715b7c198c2f6",
    "git_blob": "7bee476ef72bf22b35551ac9529a058d41098f0d"
  },
  "FULL": {
    "bytes": 516275,
    "sha256": "421b83cff0402787a3de87097f50a08905d23680c07f72960ea390a1d9c4e676",
    "git_blob": "2f004cc440f0f45cbda32a31da7067adf1cbf611"
  },
  "API": {
    "bytes": 163121,
    "sha256": "928e866b91e3ab0f69eecaa57f5da400da2fe79ba369b70c0cb884850ca84d09",
    "git_blob": "63729066c46c52d618c2e9b19c6ca422a2ed55bd"
  },
  "INVERSE": {
    "bytes": 13873,
    "sha256": "ab71831ff8be89194caefd72ad9e55334a530c10a246e543e2ca4f958584755b",
    "git_blob": "6d88b40691b10d9925b27a5b683fb8da8ff3e535"
  },
  "SUPPLY": {
    "bytes": 7172,
    "sha256": "cace53c0fbd691ed4d8d2878abd36726bdc09b594a8e6056f9d936ac66ef9cc6",
    "git_blob": "58ee43b8cc32fa839d85e9d010638ddc0f2feb4d"
  },
  "ARGUMENT": {
    "bytes": 3436,
    "sha256": "2b625199cd9836fd763da9434edd9a54f8bb5807e1f23d0a70a9beeb935334f4",
    "git_blob": "db19ee03f857444ca8b04edf6f9bf3e75980ee1c"
  },
  "TOPICS": {
    "bytes": 4052,
    "sha256": "735dad41823920002a7606e8f6d32245ad0a04ff00d8c3477d72d38416d5e04c",
    "git_blob": "182b47687854a5aac3362398e1b8e0986e2294ef"
  },
  "H6": {
    "bytes": 16079,
    "sha256": "43fe888b7554e1ceab8570163f3ae7c55176ab03d908da6b22ba896af65d2569",
    "git_blob": "f47860f156de9cabd9bfb0f416d3dbc92e7d520d"
  },
  "H4": {
    "bytes": 42671,
    "sha256": "99b56054031fc03f8eea7ac755d91159160edf6f8e1894ff8e768035b3edbca8",
    "git_blob": "25df7df2652131d6b4f979d4968b2e728a221375"
  },
  "Q15": {
    "bytes": 8100,
    "sha256": "35c8fa894f92ab60c9c1196a08c675e1fe2fafa65efd3a7c90be73d045f02efa",
    "git_blob": "e5673c753eb9b615195e02851e69c6ce672c24f0"
  },
  "REVERSED_H": {
    "bytes": 30420,
    "sha256": "fd83dd80ed1a76683f7be5a55725e7ee8e68e46a5f3dbefdf16848b09f697a85",
    "git_blob": "c3ed5ef496a8cf812b993b1f091b2191160cd1c4"
  },
  "BASE_FULL": {
    "bytes": 493442,
    "sha256": "528a2e46a562ce3cefba92ef14b1714f68daf7c1a53f3bedef7725ddc2287b49",
    "git_blob": "992d40673c791f922b126984decc08f9ed5c1eab"
  },
  "H6_PUBLIC": {
    "bytes": 6509,
    "sha256": "e5585494957a761e6a9e8507efe05b331c7cca328f35acf4efc3adde4f53fec7",
    "git_blob": "6e613e2816450cffbe54e814af34a9b80f313d76"
  },
  "H4_PUBLIC": {
    "bytes": 8620,
    "sha256": "ebcf310d82271e6c0ab6ea9e74a4836a64a7903a42fed0cecc616d9fab1185de",
    "git_blob": "12e3770786b2f751d3e39f80d930f9188f8c925e"
  },
  "CORE_SELECTION": {
    "bytes": 11581,
    "sha256": "3ee1d30d896416c46e617ea793c88e33f96eb2e8dcaaeaa2e14a590d2f96879c",
    "git_blob": "139652b7ea2eac7ce4b4b85d0da01912146ec1bb"
  },
  "OWNER_e5673c753eb9b615195e02851e69c6ce672c24f0": {
    "bytes": 8100,
    "sha256": "35c8fa894f92ab60c9c1196a08c675e1fe2fafa65efd3a7c90be73d045f02efa",
    "git_blob": "e5673c753eb9b615195e02851e69c6ce672c24f0"
  },
  "OWNER_3adebf78f8b607654fe9d502e7ec8150b0519888": {
    "bytes": 30726,
    "sha256": "bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64",
    "git_blob": "3adebf78f8b607654fe9d502e7ec8150b0519888"
  },
  "OWNER_75ed7977bdfab85596eac6eb4a307aa35d8e1158": {
    "bytes": 42625,
    "sha256": "0c77d29c92720d050d87feafac89d748be9cebeeeb9ed50e8c496a1bca7fe090",
    "git_blob": "75ed7977bdfab85596eac6eb4a307aa35d8e1158"
  },
  "OWNER_983beb610cb2cf73967c15a1d8b698d3b0b2e9ed": {
    "bytes": 9046,
    "sha256": "2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55",
    "git_blob": "983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"
  },
  "OWNER_1e2bfce392cdea0673cb878ee0134494905fd8cf": {
    "bytes": 27015,
    "sha256": "07a8bd95d8c797f9d4d28dfb1c50f345587121e429296b70322bb9455b288c6b",
    "git_blob": "1e2bfce392cdea0673cb878ee0134494905fd8cf"
  },
  "OWNER_7fee5780bb50f58dda57bd0971e0eed48f448add": {
    "bytes": 35307,
    "sha256": "150b71891601a9355202c87353272b145ba61cbbde4ba8b209277163e8a74333",
    "git_blob": "7fee5780bb50f58dda57bd0971e0eed48f448add"
  },
  "OWNER_d3cfb322fc6b8c65551012d1b9de3c2967edb4eb": {
    "bytes": 10635,
    "sha256": "d09890762b511413b01a8e6ca9007e35cd6e6f11b703e80c60a75036f21776cd",
    "git_blob": "d3cfb322fc6b8c65551012d1b9de3c2967edb4eb"
  },
  "OWNER_c3ed5ef496a8cf812b993b1f091b2191160cd1c4": {
    "bytes": 30420,
    "sha256": "fd83dd80ed1a76683f7be5a55725e7ee8e68e46a5f3dbefdf16848b09f697a85",
    "git_blob": "c3ed5ef496a8cf812b993b1f091b2191160cd1c4"
  },
  "OWNER_0c480673ff2a72b94b26c6878e76be1099fd617e": {
    "bytes": 22042,
    "sha256": "2039549b2dfd4d3d616f0b5444bda9f7e7f613e1cd58892a53a6d60335dd66d3",
    "git_blob": "0c480673ff2a72b94b26c6878e76be1099fd617e"
  },
  "OWNER_f47860f156de9cabd9bfb0f416d3dbc92e7d520d": {
    "bytes": 16079,
    "sha256": "43fe888b7554e1ceab8570163f3ae7c55176ab03d908da6b22ba896af65d2569",
    "git_blob": "f47860f156de9cabd9bfb0f416d3dbc92e7d520d"
  },
  "OWNER_25df7df2652131d6b4f979d4968b2e728a221375": {
    "bytes": 42671,
    "sha256": "99b56054031fc03f8eea7ac755d91159160edf6f8e1894ff8e768035b3edbca8",
    "git_blob": "25df7df2652131d6b4f979d4968b2e728a221375"
  },
  "OWNER_bd8543d56f389711d2fdc088fa1da4b67f37bb42": {
    "bytes": 23386,
    "sha256": "ce38bd15c94a34783dde31cb1f359a00384740bf6905712495a6734262dd29d4",
    "git_blob": "bd8543d56f389711d2fdc088fa1da4b67f37bb42"
  },
  "OWNER_995ccf9e431e69c3830f879e34c765003d219c65": {
    "bytes": 43789,
    "sha256": "30ab196524bec7562cecb9cf6f19eef49b345f17201cdf5a2c2666d521076ccc",
    "git_blob": "995ccf9e431e69c3830f879e34c765003d219c65"
  },
  "OWNER_d69310daf476c952e87fba3d1a15b2b35293538a": {
    "bytes": 35961,
    "sha256": "452c5e7d76a7dd7bbe2a970aa5c1b30c18aaf624c640bd5e7b4d98b9fc5d004c",
    "git_blob": "d69310daf476c952e87fba3d1a15b2b35293538a"
  },
  "FOUNDATION": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "AUTHOR_RECEIPT": {
    "bytes": 5496,
    "sha256": "f18257d17b1965668e7956f292daf3779917104bc578d50952e4ce99241206e8",
    "git_blob": "aa10fedfd2a3b5166dc3b833dfbf49859b936e1c"
  },
  "H4_PEER_DECISION": {
    "bytes": 6670,
    "sha256": "283a9fc829a2306261d610e7fb6e420f302ab2e919e1afd3a4fbeae2b805cf09",
    "git_blob": "d41e5fa55b231df9a9acc6e5d7553f82ee977f76"
  },
  "H4_PEER_RECEIPT": {
    "bytes": 6411,
    "sha256": "f87e7eb6669c05f10392c3c37b0783a9fa27d83e057a6ec642fd28c8b689feae",
    "git_blob": "5abb774bf2101a4059144202a53e3a8b790ea8f8"
  },
  "H6_PEER_DECISION": {
    "bytes": 7303,
    "sha256": "94d72ae3a4b7a84f2554bb1ae4490d2539d86eafa60c87b8228035635570110d",
    "git_blob": "b2c642f2f4faaa732e5273878d08ffc6ac6427d1"
  },
  "H6_PEER_RECEIPT": {
    "bytes": 6429,
    "sha256": "fb400d3199c211122299e2358a572e8c1d55c7b4250b4a3ecc920b1785fd82cf",
    "git_blob": "0d254beea851af9593fc82c81f7244776bc5bb89"
  },
  "Q15_PEER_DECISION": {
    "bytes": 6281,
    "sha256": "dcd4ee72aa62aaa7ace136a8317eefa2638d1125e50bdcb38e3835fc57e8c1b8",
    "git_blob": "628fbb011b5cdd563807d62e857858cba808ca5e"
  },
  "Q15_PEER_RECEIPT": {
    "bytes": 6098,
    "sha256": "fcd5eb7367006f038b4a7ebf70bb897dba8b0a9dfeed8e9760a3873039d26e35",
    "git_blob": "7267326d7d802ec11d984ce19b6691e9eb75c0f0"
  },
  "AUTHOR_COMPLETE": {
    "bytes": 961621,
    "sha256": "55ef581032a469587d7079f73226ee8a39d139000b4a7d975b2e338d5992d1ed",
    "git_blob": "42d335e05249f4df0a1e59695a3c5b5eb972711e"
  },
  "AUTHOR_CHECKER": {
    "bytes": 16830,
    "sha256": "1b9630af4f61234a297f2779adfc45e31c5d49d6264521987c87a24975a2703b",
    "git_blob": "eed6a5d79b781afe6210a172cc5e512c669d364e"
  },
  "AUTHOR_REPORT": {
    "bytes": 158433,
    "sha256": "3fdb033cd628237a3511f01a497d54ef1b9dbf43475368a0439307ebf5d48725",
    "git_blob": "9f98b76758cc20bc2feb63967dabda4979b83d49"
  },
  "AUTHOR_INPUTS": {
    "bytes": 8558,
    "sha256": "885682f106b0e64550f80027c4bb54958640861fe67222e1d6039b6061183f0f",
    "git_blob": "f05a1a17c4b9c3ce18e083c23616872fed06756d"
  },
  "DEPENDENCIES": {
    "bytes": 941,
    "sha256": "256e1b0630b9d5e1dc7b9653b59eeb5fcd691f2a0a5c24eda9c9d02101bb60ed",
    "git_blob": "b5433e7cd85f30b53f109707046435ffc583438c"
  },
  "HISTORY": {
    "bytes": 714,
    "sha256": "1bfa38968bfb1e57c2d503946e59802200aa51b6b4ae258d7744f74d09f5a49e",
    "git_blob": "5c30ec50e27dcde74b3f4da5ec324425a406d660"
  },
  "AUTHOR_DECISION": {
    "bytes": 5103,
    "sha256": "51581a25caf0a28020ebc7ead3977759f06f3388f82b06c6b727a3224f91b92c",
    "git_blob": "a2f75e1ef20cedb464d1c4040d78e0976158bce2"
  },
  "INDIRECT_CARRY_OWNER": {
    "bytes": 17240,
    "sha256": "f0b4e67d2068806927e6c80373c9cf085024064e5b115baeb0cb9bce7ca40cdd",
    "git_blob": "7aa8babc55711489c5c601e3e0577df55b1c5c97"
  }
};
function review(I){
 const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 const selectedFoundation=(s,name)=>{
  const z=P.mask(s),marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];
  const hits=marks.map((m,i)=>({m,i})).filter(x=>x.m[3]===name);if(hits.length!==1)throw Error("ambiguous Foundation "+name);
  const {m,i}=hits[0],stack=[];
  for(const c of z.slice(0,m.index).matchAll(/^(namespace|section)(?:[ \t]+([^ \t\n]+))?[ \t]*$|^end(?:[ \t]+([^ \t\n]+))?[ \t]*$/gm)){
   if(c[1])stack.push({kind:c[1],name:c[2]||""});else{if(!stack.length)throw Error("unmatched end");const p=stack.pop();if(c[3]&&p.name!==c[3])throw Error("mismatched owner end");}
  }
  const ns=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");if(!ns)throw Error("missing namespace");
  const chunk=clean(s.slice(m.index,i+1<marks.length?marks[i+1].index:s.length));
  return scan("namespace "+ns+"\n"+chunk+"\nend "+ns+"\n")[0];
 };
 for(const[k,p]of Object.entries(PINS))ck("identity."+k,eq(H.ident(I[k]),p));
 const complete=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 ck("author.complete_receipt",eq(receipt.complete,H.ident(I.AUTHOR_COMPLETE)));ck("author.members15",complete.members.length===15);
 for(const m of complete.members)ck("author.member."+m.path,eq(H.ident(m.body),m.identity));
 const ds=scan(I.SOURCE),own=ds.filter(d=>!d.private),by=n=>ds.find(d=>d.name===n);
 const owners={H6:scan(I.H6),H4:scan(I.H4),Q15:scan(I.Q15),REVERSED_H:scan(I.REVERSED_H)};
 const od=(o,n)=>owners[o].find(d=>d.name===n);
 const pub=A(I.PUBLIC,P),full=A(I.FULL,P),base=A(I.BASE_FULL,P),six=A(I.H6_PUBLIC,P),four=A(I.H4_PUBLIC,P),prior=[...base,...six,...four];
 const count=a=>[a.length,a.reduce((n,x)=>n+x.args.length,0),a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];
 ck("declarations10_8_2",ds.length===10&&own.length===8&&ds.filter(x=>x.private).length===2);
 for(const[label,a,expected]of [["public",pub,[8,118,4]],["base",base,[336,2955,187]],["H6",six,[6,97,3]],["H4",four,[8,119,5]],["full",full,[358,3289,199]]])ck("counts."+label,eq(count(a),expected));
 ck("full.unique358",new Set(full.map(x=>x.query)).size===358);
 for(let j=0;j<prior.length;j++){for(const f of ["query","binders","type","proof","block"])ck("inherited."+j+"."+f,full[j][f]===prior[j][f]);ck("inherited."+j+".args",eq(full[j].args,prior[j].args));}
 const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
 const asserted=d=>d.kind==="def"?d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔ (":" = (")+d.body+")":d.type;
 for(let j=0;j<own.length;j++){
  const d=own[j],a=pub[j],b=full[prior.length+j];
  ck("public."+d.name+".query",a.query===d.qualified);ck("public."+d.name+".binders",a.binders===d.binders);ck("public."+d.name+".args",eq(a.args,d.args));
  ck("public."+d.name+".complete_type",norm(a.type)===norm(asserted(d)));ck("public."+d.name+".proof",a.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  ck("public."+d.name+".namespace",a.opens.includes(d.namespace));ck("full."+d.name+".literal",a.block===b.block&&a.query===b.query);ck("full."+d.name+".namespace",b.opens.includes(d.namespace));
 }
 for(const d of ds){const m=[...api.public,...api.private].find(x=>x.name===d.name);for(const f of ["qualified","namespace","kind","header","binders","type","args","arity","body","declaration"])ck("api."+d.name+"."+f,!!m&&eq(m[f],d[f]));}
 const cache={};
 for(const u of api.used_public){
  let d;if(u.input==="FOUNDATION")d=selectedFoundation(I.FOUNDATION,u.name);else{if(!cache[u.input])cache[u.input]=scan(I[u.input]);d=cache[u.input].find(x=>x.name===u.name);}
  const a=full.find(x=>x.query===u.qualified);
  ck("owner."+u.qualified+".identity",eq(u.source_identity,H.ident(I[u.input])));
  ck("owner."+u.qualified+".namespace",!!d&&d.namespace===u.namespace&&d.qualified===u.qualified);
  ck("owner."+u.qualified+".header",!!d&&d.header===u.header);
  ck("owner."+u.qualified+".complete_type",!!d&&d.type===u.type&&d.binders===u.binders&&eq(d.args,u.args));
  ck("owner."+u.qualified+".whole_body",!!d&&d.body===u.body&&d.declaration===u.declaration);
  ck("owner."+u.qualified+".audit",!!a&&norm(a.type)===norm(asserted(d)));
 }
 ck("used_owners35",api.used_public.length===35);
 for(const p of api.primitive_requests){const a=full.find(x=>x.query===p.qualified);ck("primitive."+p.qualified+".Foundation",eq(p.source,H.ident(I.FOUNDATION)));ck("primitive."+p.qualified+".body",!!a&&a.type===p.audit.type&&a.proof===p.audit.proof&&eq(a.args,p.audit.args));}
 ck("carry.actual_owner",norm(full.find(x=>x.query==="DecimalDigits.carry").type)==="DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
 const imports=[...P.mask(I.SOURCE).matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 ck("three_direct_imports",eq(imports,["P196.Direct196Nongrowth.TwoEntryReversedHFifteenComposition","P196.Direct196Nongrowth.TwoEntryReversedHSixExit","P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]));
 ck("import_metadata",eq(imports,api.direct_imports.map(x=>x.module)));for(const[j,r]of ["Q15","H6","H4"].entries())ck("import_identity."+r,eq(api.direct_imports[j].source,H.ident(I[r])));
 ck("audits.own_import",I.PUBLIC.startsWith("import P196.Direct196Nongrowth.TwoEntryResolvedHDepartures\n")&&I.FULL.includes("import P196.Direct196Nongrowth.TwoEntryResolvedHDepartures\n"));
 ck("no_unsupported_source_forms",!/\b(?:by_contra|sorry|admit|native_decide|axiom|unsafe)\b/.test(P.mask(I.SOURCE)));
 ck("no_reserved_prefix",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.SOURCE)));
 ck("no_fresh_exit_choice",!/\bNat\.find\b|Classical\.choose/.test(P.mask(I.SOURCE)));
 const center=by("supplied_exit_center_bound");
 ck("center.private_literal",center.declaration===od("REVERSED_H","supplied_exit_center_bound").declaration);
 ck("center.copy_metadata",api.copied_private.length===1&&api.copied_private[0].declaration===center.declaration&&api.copied_private[0].source===H.ident(I.REVERSED_H).git_blob);
 ck("center.core_contradiction",center.body.includes("apply Classical.byContradiction\n  intro tooLate"));
 ck("center.actual_before",center.body.includes("(before (W / 2 - 3) prior).1.1"));
 ck("center.both_parities",center.body.includes("P = 2 * (W / 2) + 1 ∨ P = 2 * (W / 2) + 2"));
 ck("center.actual_obstruction",center.body.includes("exact nine_state_not_at_center P g (W / 2) center nine"));
 const countData=by("ResolvedHCountData"),oldCount=od("H6","ReversedHSixResolvedData");
 ck("count.only_H4_addition",oldCount.body.replace("h (i + count) = 4)","h (i + count) = 4 ∧ H4TransportData W P q h p g u v (i + count) j)")===countData.body);
 ck("count.literal_binders",countData.binders===oldCount.binders&&eq(countData.args,oldCount.args));
 const resolved=by("ResolvedHExitData");
 ck("resolved.whole_H6_pair_first",norm(F(resolved.body)[0].text)===norm("("+od("H6","reversed_h_exit_resolve_six").type+")"));
 ck("resolved.new_count_second",F(resolved.body)[1].text==="ResolvedHCountData W P q h p g u v i j");
 const local=by("resolve_same_count");
 const requiredLocal=[
 ["whole_pair","refine ⟨⟨old, supplied⟩, ?_⟩"],["old_exit","have exited := old.1"],["old_before","have before := old.2.1"],
 ["same_count","rcases supplied with ⟨count, positive, bounded, walk, lastStep, outcome⟩"],
 ["same_prior_fields","refine ⟨count, positive, bounded, walk, lastStep, ?_⟩"],
 ["literal_low","· exact Or.inl low"],["literal_H6","· exact Or.inr (Or.inr six)"],
 ["only_H4","rcases four with ⟨strict, departure, h4⟩"],["before_tail","exact before s (by omega) last"],
 ["complete_H4","exact Or.inr (Or.inl ⟨strict, departure, h4, refined.2⟩)"]];
 for(const[n,s]of requiredLocal)ck("local."+n,local.body.includes(s));
 ck("local.select_once",(local.body.match(/rcases supplied with/g)||[]).length===1);
 ck("local.exact_same_H4_call",norm(local.body).includes("h_four_departure_transport W P q h p g u v (i + count) j ctx hu hv cu cv uv vq bounded room departure h4 exited beforeTail"));
 ck("local.no_second_count_supplier",!/\breversed_h_to_existing_exit\b|\breversed_h_exit_resolve_four\b|\breversed_h_exit_resolve_six\b/.test(local.body));
 const scopes=[
 ["reversed_h_exit_resolve_all","H6","reversed_h_exit_resolve_six",19],
 ["reversed_h_to_existing_exit_resolve_all","H6","reversed_h_to_existing_exit_resolve_six",22],
 ["seventeen_fifteen_resolved_h_departures","Q15","seventeen_fifteen_reversed_h_departures",17]];
 for(const[n,o,pname,size]of scopes){const d=by(n),p=od(o,pname);ck("scope."+n+".binders",d.binders===p.binders);ck("scope."+n+".arguments",eq(d.args,p.args)&&d.arity===size);ck("scope."+n+".one_parent",(d.body.match(new RegExp("\\b"+pname+"\\b","g"))||[]).length===1);ck("scope."+n+".same_args",norm(d.body).includes(pname+" "+p.args.join(" ")));if(size!==19)ck("scope."+n+".whole_parent_first",norm(F(d.type)[0].text)===norm("("+p.type+")"));}
 ck("scope19.same_pair",norm(by("reversed_h_exit_resolve_all").body).includes("ctx hu hv cu cv uv vq room supplied.1 supplied.2"));
 const generic=by("reversed_h_to_existing_exit_resolve_all");
 ck("scope22.same_pair",generic.body.includes("room retained.1.2 retained.2"));
 ck("scope22.complete_parent",generic.body.includes("exact ⟨retained, resolved.2⟩"));
 const qref=by("FifteenResolvedHRefinement"),oldRef=od("Q15","FifteenReversedHRefinement");
 ck("Q15.only_existing_exit_upgrade",oldRef.body.replace("ReversedHExitData W P q h p g u v (i + 2 * count + 1) j","ResolvedHExitData W P q h p g u v (i + 2 * count + 1) j")===qref.body);
 ck("Q15.same_quantified_binders",qref.binders===oldRef.binders&&eq(qref.args,oldRef.args));
 const qt=by("fifteen_refinement_resolve_h");
 ck("Q15.whole_parent_first",F(qt.type)[0].text==="FifteenReversedHRefinement W P q h p g u v i j"&&qt.arity===19);
 for(const[n,s]of [["old","refine ⟨old, ?_⟩"],["count","intro count positive bounded walk fifteen"],["mn_once","obtain ⟨m, n, departure, outcome⟩ := old count positive bounded walk fifteen"],["mn_retained","refine ⟨m, n, departure, ?_⟩"],["low","· exact Or.inl low"],["following","rcases continued with ⟨strict, following, state, existingExit⟩"],["whole_following","exact Or.inr ⟨strict, following, state, resolved⟩"]])ck("Q15."+n,qt.body.includes(s));
 ck("Q15.same_exit_index",norm(qt.body).includes("(i + 2 * count + 1) j ctx hu hv cu cv uv vq room existingExit"));
 const raw=by("seventeen_fifteen_resolved_h_departures");
 const reqRaw=[
 ["whole_parent","refine ⟨retained, ?_⟩"],["internal_selectors","intro seventeen fifteen"],["common","have common := retained.1.2 seventeen fifteen"],["Q15_parent","have phaseFifteen := (retained.2 seventeen fifteen).2"],["same_system","have system := old.1.1.1"],["same_exit","intro k hk exited before"],["internal_room","have room : 3 + k < W := by omega"],["Q7_15_A7_9","have original := selected.1 qFifteen aNine"],["retained_original","refine ⟨original.1, ?_⟩"],["Q6_same_count","selected.2 ten count positive bounded walk six"],["Q6_low","· exact Or.inl low"],["Q15_same_exit","have original := phaseFifteen k hk exited before ten"]];
 for(const[n,s]of reqRaw)ck("raw."+n,raw.body.includes(s));
 ck("raw.same_UV_records",norm(raw.body).includes("⟨large, width, ctx, _aa, _ar, au, av, _endA, _endR, endU, endV, _mapA, _mapR, mapU, mapV, _ports⟩"));
 const sys=api.used_public.find(x=>x.name==="EightEntrySystem"),sf=F(sys.body).map(x=>x.text);
 ck("raw.system_first_width_fields",eq(sf.slice(0,3),["8 < L","W = L + 1","SameGrowingCoupledContext W P q h p g"]));ck("raw.system16",sf.length===16);
 ck("raw.center_internal",raw.body.includes("supplied_exit_center_bound W P q h p g k ctx.1 (by omega) before"));
 ck("raw.room_before_refinement",raw.body.indexOf("have room : 3 + k < W")<raw.body.indexOf("exact reversed_h_exit_resolve_all"));
 ck("raw.no_added_caller_bound",!/\b(?:room|FirstGReturn|PostReturn|Canonical|age)\b/.test(raw.binders));
 ck("raw.Q7_original_index8",norm(raw.body).includes("u v 8 (3 + k) ctx au av endU endV mapU mapV room original.2"));
 ck("raw.Q6_original_continued_index",norm(raw.body).includes("(7 + 2 * count + 2) (3 + k) ctx au av endU endV mapU mapV room continued"));
 ck("raw.Q15_full_refinement",norm(raw.body).includes("fifteen_refinement_resolve_h W P q h p g u v 7 (3 + k) ctx au av endU endV mapU mapV room original"));
 const rd=by("SeventeenResolvedHData");
 for(const[n,s]of [["full_exit","GrowingCoupledLowExit W P q h p g (3 + k)"],["before","∀ n, n < k → GrowingCoupledNineAt"],["original_guard","q 7 = 15 → a 7 = 9"],["Q6_departure","SixDepartureData W P q h p g u v (7 + 2 * count) (3 + k)"],["Q6_immediate","(3 + k = 7 + 2 * count + 1)"],["Q6_continued","ResolvedHExitData W P q h p g u v (7 + 2 * count + 2) (3 + k)"],["Q15_ten_guard","q 7 = 10 → FifteenResolvedHRefinement"]])ck("raw_data."+n,rd.body.includes(s));
 ck("inverse.new_files_only",inv.operation==="ADD_NEW_UNCOMPILED_MODULE_AND_AUDITS"&&inv.preexisting_sources_changed.length===0&&inv.remove_to_recover_prior_state.length===3);
 for(const[j,r]of ["SOURCE","PUBLIC","FULL"].entries())ck("inverse.remove_exact."+r,eq(inv.remove_to_recover_prior_state[j].identity,H.ident(I[r])));
 for(const d of own){const m=inv.public.find(x=>x.name===d.name);ck("inverse."+d.name,!!m&&m.header===d.header&&m.body===d.body&&m.qualified===d.qualified&&eq(m.args,d.args));}
 for(const d of own.filter(x=>x.kind==="def")){const m=supply.new_predicate_fields.find(x=>x.name===d.name);ck("supply."+d.name,!!m&&m.body===d.body&&m.binders===d.binders&&m.scope_mode==="WHOLE_PREDICATE_BODY_NO_FREE_CUTS"&&m.fields.length===1&&m.fields[0].text===d.body);}
 for(const x of inv.whole_parent_retentions){const p=api.used_public.find(d=>d.name===x.parent);ck("inverse.parent."+x.consumer,p.type===x.parent_type&&by(x.consumer).binders===x.literal_binders);}
 const carryData=scan(I.INDIRECT_CARRY_OWNER).find(x=>x.name==="EightSeventeenCarryData"),carryAudit=full.find(x=>x.query===carryData.qualified);
 ck("raw.indirect_CarryData_first_System",F(carryData.body)[0].text==="EightEntrySystem L W P a r u v q h p g");
 ck("raw.indirect_CarryData_complete_audit",norm(carryAudit.type)===norm(asserted(carryData))&&carryAudit.binders===carryData.binders&&eq(carryAudit.args,carryData.args));
 ck("raw.OlderData_first_CarryData",norm(api.used_public.find(x=>x.name==="EightSeventeenOlderData").body).startsWith("(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b) ∧"));
 const selection=JSON.parse(I.CORE_SELECTION);
 for(const[k,pin]of [["u17_short","bd8543d56f389711d2fdc088fa1da4b67f37bb42"],["a6_short","995ccf9e431e69c3830f879e34c765003d219c65"]]){const e=selection.entries.find(x=>x.key===k);ck("core27."+k+".exact",e.selected.git_blob===pin&&eq(e.selected,H.ident(I["OWNER_"+pin])));ck("core27."+k+".audit_unchanged",e.audit_source_changed===false);}
 const deps=JSON.parse(I.DEPENDENCIES),h4=JSON.parse(I.H4_PEER_DECISION),h6=JSON.parse(I.H6_PEER_DECISION),q15=JSON.parse(I.Q15_PEER_DECISION);
 ck("dependency.H4_historical_pending_literal",deps.h4.independent==="390_PENDING_AT_AUTHOR_CONSTRUCTION");
 ck("dependency.H4_additive_closed",eq(h4.selected.SOURCE,H.ident(I.H4))&&h4.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 ck("dependency.H4_receipt",eq(JSON.parse(I.H4_PEER_RECEIPT).decision,H.ident(I.H4_PEER_DECISION)));
 ck("dependency.H6_exact",eq(h6.selected.source,H.ident(I.H6))&&deps.h6.peer===H.ident(I.H6_PEER_DECISION).git_blob&&deps.h6.receipt===H.ident(I.H6_PEER_RECEIPT).git_blob);
 ck("dependency.Q15_exact",eq(q15.selected.source,H.ident(I.Q15))&&deps.q15.peer===H.ident(I.Q15_PEER_DECISION).git_blob&&deps.q15.receipt===H.ident(I.Q15_PEER_RECEIPT).git_blob);
 const history=JSON.parse(I.HISTORY);ck("author_history.before_first_report",history.events.length===1&&history.events[0].stage==="prepublication owner inventory");ck("author_history.unchanged",history.source_changed===false&&history.audits_changed===false&&history.native===0);
 const manifest=JSON.parse(I.AUTHOR_INPUTS),author=Function("I","M",I.AUTHOR_CHECKER)(Object.fromEntries(Object.keys(manifest.inputs).map(k=>[k,I[k]])),manifest);
 ck("author1266_exact_count",author.total===1266&&author.passed===1266&&author.failed===0);ck("author_report_byte_exact",JSON.stringify(author,null,2)+"\n"===I.AUTHOR_REPORT);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.390.resolved-h.independent-checks.v2",status:failed.length?"CHANGES_REQUESTED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",summary:{total:checks.length,passed:checks.length-failed.length,failed:failed.length},counts:{public:count(pub),full:count(full),inherited_assertions:350,source_declarations:10,private_declarations:2,used_public_owners:35,author_members:15,author_checks:1266},checks,dependency_update:{historical_H4_marker_preserved:true,additive_H4_peer:H.ident(I.H4_PEER_DECISION)},scope:"Independent composition/source/API review; existing H4/H6/Q15 proofs are reused through their exact closed source peers. No Lean or native execution.",execution:{Lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}

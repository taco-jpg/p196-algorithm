const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();

const PINS={"SOURCE":{"bytes":10124,"sha256":"6fb2465c10c3270f37ddc8f2eadf59e41cd36fceb0832501ed1b2eda6a2bbf93","git_blob":"d0c51bdebc5af48830787af96d79e62e78e24c91"},"PREDECESSOR":{"bytes":10130,"sha256":"410e3a6b78b3062ef0ef6ddbe8c7eb538d82aa12492cc76e578c6e82f2cc10aa","git_blob":"ca1e7d02692fcf2058d935e7c5e41eb8d9ac27ee"},"PUBLIC":{"bytes":4603,"sha256":"07f3412974649c8c98a5db0845d3b9ea6c3a108b749c9a03f646cd781d6d45e8","git_blob":"8810addccc09244b7b0a2763c11962ac5aec2d3a"},"FULL":{"bytes":484420,"sha256":"a75195788cb633e25e95084f904e9c860ee1fdb624e71dd875abfb1d6dc0322d","git_blob":"46500dd76af245501f65f299e8779409e0885f42"},"API":{"bytes":96035,"sha256":"55f3bc0a7cc51700505e32f4f458be46871e3156846146abafb5c268f1017172","git_blob":"6655111be89d5ad3cf9d62bb6bde2af70b6918c3"},"INVERSE":{"bytes":22677,"sha256":"b706d5be7ff9a877b9ebcac2213a802766f55870147a92b12118adf1b90aebef","git_blob":"3cafd1a7172fc0a788105020560089e2e23b82fb"},"SUPPLY":{"bytes":1533,"sha256":"b956c5160aab5aa4b06b858c1f3f20ec4e3a69ff000f3db2e0ce2fa33aa7822a","git_blob":"fc6b8674e1f2726ab89b70e10a9db50ddb56f57b"},"RECURSOR_INVERSE":{"bytes":1376,"sha256":"0ca52d4da340ee9fe9209688f82a561edfce20f172490f37a2581c52f5d8c61b","git_blob":"2a44cd09f56f2c96300dda13cf00817ae0e581d0"},"STDLIB_EVIDENCE":{"bytes":1172,"sha256":"bcb1a6c7a3484d8fdff8b9decc87ac8f7de25a415baa0dca518ba787de510756","git_blob":"730d89cde7a11c5b807eba7d6cc462ef55004bcf"},"STDLIB_SOURCE":{"bytes":16079,"sha256":"ac00ff81d233484bc2473f3a9c639dff10a749d3cc77530c7f144e77cfe8045a","git_blob":"665d9c09b1d0c4d2dc60ea49d72ea60ebc058cde"},"PARENT_SOURCE":{"bytes":25925,"sha256":"e0b315d6b1135072312043937c465011e273a029067cef0f00523d6e916c2aa8","git_blob":"4a2a407847bfdb0de85cc6893f5e07ea151e830e"},"PARENT_PUBLIC":{"bytes":5968,"sha256":"5e62d8972e953974a6f3745626a6ce52ea0684e7bf569d3fcd254b5a411a0d66","git_blob":"c47be22fbf6b8de306cd5a4baca19f31c8faa737"},"PARENT_FULL":{"bytes":479817,"sha256":"c3d8858d725af6b5904005dc7fc04596241226212beb4a016e22e8e227918cbc","git_blob":"f8442928abec5abb8777bc1bab2df37d4e68d500"},"PARENT_API":{"bytes":86733,"sha256":"0e075bcc4561c9242e04cdc979331dd0ba1d5119d535412714afc47b291d0b2f","git_blob":"a2db3f1672606acc87525e5d32be79e7c163809f"},"PARENT_COMPLETE":{"bytes":997688,"sha256":"b577e6cc7bca403fd993da715f83c49e5a6fbac1f8753f13bcf37fbd6411e230","git_blob":"240e685c51d1d48578225732891c4b78312a2d0a"},"PARENT_PEER_DECISION":{"bytes":6032,"sha256":"51d26810723a35ee54c8c9255179e13f3d19db66b52268a21ece9c19cf96e55a","git_blob":"fd9b4722244fa3e814c1012cd51d6ffc4c7465cd"},"PARENT_PEER_RECEIPT":{"bytes":8820,"sha256":"e69c35f802bd7af02a1fd5b48a38a6bb3181ddb3c5976f3f856be2ce7351c767","git_blob":"bdd234fe157211ea2fdbe1f88418f3d9d05d9016"},"ANCESTOR_METADATA_CORRECTION":{"bytes":3160,"sha256":"2a07d3cd74320cae723b203e677dc8a2a9825db8b42eed6087452abf7a532668","git_blob":"24cf7bc63a7e2c388dbe431e3142b6cfa2db050c"},"PARENT_METADATA_ADDENDUM":{"bytes":1192,"sha256":"e7e540b945ebb939b39ebef79be89914a681521993b0435b36c16a2618098f68","git_blob":"c50a390f822a38b0d86b88b95a27f0d77efc8c1e"},"OWNER_4a2a407847bfdb0de85cc6893f5e07ea151e830e":{"bytes":25925,"sha256":"e0b315d6b1135072312043937c465011e273a029067cef0f00523d6e916c2aa8","git_blob":"4a2a407847bfdb0de85cc6893f5e07ea151e830e"},"OWNER_9ac9b3ea49969f7de5b54ee3693dfbcb3c5ef6dc":{"bytes":19823,"sha256":"128d31e5257c7895c40f4fb4ba37e6ad857d50c36f30217c071ba79b61cd8653","git_blob":"9ac9b3ea49969f7de5b54ee3693dfbcb3c5ef6dc"},"OWNER_5a31e32f4b92f21c139807a4a92b86825f16574e":{"bytes":20375,"sha256":"fefa5937326c8ffa9cc77d1d4d58b70e84c1763f1a8fce2cdca94c4f10e7e63c","git_blob":"5a31e32f4b92f21c139807a4a92b86825f16574e"},"OWNER_3adebf78f8b607654fe9d502e7ec8150b0519888":{"bytes":30726,"sha256":"bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64","git_blob":"3adebf78f8b607654fe9d502e7ec8150b0519888"},"OWNER_983beb610cb2cf73967c15a1d8b698d3b0b2e9ed":{"bytes":9046,"sha256":"2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55","git_blob":"983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"},"OWNER_f8d7afec3db857d0bc5847d0442dc0990dee7288":{"bytes":10600,"sha256":"efc5e68970c07bc0e8007ac2ab6d1797ea15f4cd5784dbc1c1fec03f5b13c76c","git_blob":"f8d7afec3db857d0bc5847d0442dc0990dee7288"},"OWNER_d1e621f8e26468967dd04bb106a89d064264395f":{"bytes":9880,"sha256":"af4ddf24440043332472032c3db7263fd06834b3f1a2a4ae622b76fd0f6cd1f0","git_blob":"d1e621f8e26468967dd04bb106a89d064264395f"},"OWNER_8a865176625283648a8a20dd2411ed77670eb0a2":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"PARENT_PEER_COMPLETE":{"bytes":377805,"sha256":"12178b458afaa1a3e08dc124103bce5087994553b34de8235ef0972a230c0a74","git_blob":"f2916c74748684e314a7df8f5ef86d3c399ac52c"},"AUTHOR_COMPLETE":{"bytes":796212,"sha256":"f9ff662d838835ffb6b6116d94d3201a2a7ac2db46415fb8a9787c5e8c6142b9","git_blob":"183b461ce69d3bbb4f092a79c5d25f53603cba35"},"AUTHOR_RECEIPT":{"bytes":6022,"sha256":"ae99778bcbaefbf93b35b1d14b5e3f0ad47b396c898dd89b6fd13e2848b179cd","git_blob":"17c5016d69306d9266606b9ec2e1c653ed00dd65"},"AUTHOR_MEMBER:source/TwoEntryTenOneVariableTransport.lean":{"bytes":10124,"sha256":"6fb2465c10c3270f37ddc8f2eadf59e41cd36fceb0832501ed1b2eda6a2bbf93","git_blob":"d0c51bdebc5af48830787af96d79e62e78e24c91"},"AUTHOR_MEMBER:audits/public.lean":{"bytes":4603,"sha256":"07f3412974649c8c98a5db0845d3b9ea6c3a108b749c9a03f646cd781d6d45e8","git_blob":"8810addccc09244b7b0a2763c11962ac5aec2d3a"},"AUTHOR_MEMBER:audits/full.lean":{"bytes":484420,"sha256":"a75195788cb633e25e95084f904e9c860ee1fdb624e71dd875abfb1d6dc0322d","git_blob":"46500dd76af245501f65f299e8779409e0885f42"},"AUTHOR_MEMBER:FULL_API.json":{"bytes":96035,"sha256":"55f3bc0a7cc51700505e32f4f458be46871e3156846146abafb5c268f1017172","git_blob":"6655111be89d5ad3cf9d62bb6bde2af70b6918c3"},"AUTHOR_MEMBER:EXACT_INVERSE.json":{"bytes":22677,"sha256":"b706d5be7ff9a877b9ebcac2213a802766f55870147a92b12118adf1b90aebef","git_blob":"3cafd1a7172fc0a788105020560089e2e23b82fb"},"AUTHOR_MEMBER:SAME_SUPPLY.json":{"bytes":1533,"sha256":"b956c5160aab5aa4b06b858c1f3f20ec4e3a69ff000f3db2e0ce2fa33aa7822a","git_blob":"fc6b8674e1f2726ab89b70e10a9db50ddb56f57b"},"AUTHOR_MEMBER:references/Init_WF_lean4_19.lean.txt":{"bytes":16079,"sha256":"ac00ff81d233484bc2473f3a9c639dff10a749d3cc77530c7f144e77cfe8045a","git_blob":"665d9c09b1d0c4d2dc60ea49d72ea60ebc058cde"},"AUTHOR_MEMBER:references/STDLIB_INTERFACE.json":{"bytes":1172,"sha256":"bcb1a6c7a3484d8fdff8b9decc87ac8f7de25a415baa0dca518ba787de510756","git_blob":"730d89cde7a11c5b807eba7d6cc462ef55004bcf"},"AUTHOR_MEMBER:history/PRIVATE_RECURSOR_AMENDMENT.json":{"bytes":1376,"sha256":"0ca52d4da340ee9fe9209688f82a561edfce20f172490f37a2581c52f5d8c61b","git_blob":"2a44cd09f56f2c96300dda13cf00817ae0e581d0"},"AUTHOR_MEMBER:MATHEMATICAL_ARGUMENT.md":{"bytes":4159,"sha256":"05a41a23a4b557a8c43df359e055516ca6e4462d4277975240ba814ca36f7950","git_blob":"485f40ec932f146d56805818c7463f96c6c248ee"},"AUTHOR_MEMBER:SOURCE_SCOPE_TOPICS.json":{"bytes":4689,"sha256":"489f40262fcc0bdcb4f4b8bf071e0b1cb2675e5eb893ed4dff0317e53bb3cf3b","git_blob":"09b91fa7d119476fbd71d0aee8a680186d2ac42b"},"AUTHOR_MEMBER:history/AUTHOR_OBSERVATIONS.json":{"bytes":1555,"sha256":"e8b45bf0162405e16df2f818a487e5aeb855b1a462629572aea84210f637762f","git_blob":"9992bb0ed4d736d73c74ca0dfad2c477e1ea2ea9"},"AUTHOR_MEMBER:checks/check_variable_v5.js":{"bytes":20121,"sha256":"c7e4ec7f49115b1612b8366d8f515e58ef2546dff1ac4401169da3f351ce0921","git_blob":"f25c91f9ddbae36288ab572a86df3d5a004d841d"},"AUTHOR_MEMBER:checks/INPUTS.json":{"bytes":4989,"sha256":"9d3caa2dce85b37140381e624a961841b0de912fc00db1a9f3b026fdc2025506","git_blob":"852507c5fcce43c076ed7e8ecf191c312a3da4b8"},"AUTHOR_MEMBER:checks/REPORT.json":{"bytes":77751,"sha256":"56b1484521552272790358f7a4e573f48bff35e43ecc3604b8dcc27e17819312","git_blob":"3a240c48b4c747cfa7c4615cc63a7965afe8da87"},"AUTHOR_MEMBER:checks/REPRODUCE.md":{"bytes":337,"sha256":"bbd67147ab348ad7f352d1534fd3ff5246236dd71cee630d54aac7a047ddc0de","git_blob":"038644349936f7d5e1eede90028fdd4da0329f33"},"AUTHOR_MEMBER:AUTHOR_DECISION.json":{"bytes":2345,"sha256":"c4f9f6697b285692a0415dbdcc2f36a6b5a56060765f050bc1184f8507938e6c","git_blob":"7a1408b46efeb8f808db9843d01e7ac266d258eb"},"AUTHOR_MEMBER:checks/SAVED_REPRODUCTION.json":{"bytes":212,"sha256":"4a4c2cacdb5cda67f1b9e0ac443c491ed6b6084a21b4778139f991bb98d20207","git_blob":"a4c9fb743bfd8e61725b7b0b868b9ea7d53d90f7"},"REVIEWER_ORIGINAL_CHECKER":{"bytes":26799,"sha256":"5a499f43da498fbc87f8826ba0e78d1514fc3936ef78c1c865720fd4202a63d5","git_blob":"2bcfde29176ee3aceebe717ede96aff12bd76927"},"REVIEWER_ORIGINAL_REPORT":{"bytes":205207,"sha256":"13bd670fdc894ca7834cc8a7ce1baed593d0292532a7cde04a4599246c1dfc79","git_blob":"c4ddc6e0a9c5caafd0b4ac9cc78c90fccfdf7047"},"REVIEWER_SELECTED_PRECHECKER":{"bytes":26783,"sha256":"83be6008447ab87b1408354befc01d1231198f44baa50c4d7a2eeca778ae5531","git_blob":"7c19f37e08c3da98d66733115911bb9b10f49996"},"REVIEWER_SELECTED_PREREPORT":{"bytes":205098,"sha256":"b8b89af0cb2a542df900f4e02d5b24c0d2ce479564dd403f6c0c2ce178a91666","git_blob":"42156f1b222d4994c1e8f47263dcffaba12df5c6"},"REVIEWER_COMPARISON_HISTORY":{"bytes":1623,"sha256":"ad9f723ff4984646552d1f6ba3a75e6589815f70863ebf4d025c3330b9f38a68","git_blob":"a95cf7bd3ccdd93555d45b890c4bc33ff6a0ff5a"},"RECURSOR_INDEPENDENT_JOIN":{"bytes":2854,"sha256":"dd0c0bb3bd61e292eb6578e02016bdfb7ecaef932f9d832dd983e208c1327632","git_blob":"1d0d25eadd847c9afd0f9c09b8f61ca8b97ace21"},"PREDECESSOR_PEER_CHECKPOINT":{"bytes":33387,"sha256":"e37bc13c80cc33022f81659dbb365a28b78d245cf4facb15c0d438c9d3408c98","git_blob":"9d82c5c62413bedee20ebf95b3995671fc41a148"},"PREDECESSOR_SCOPE_QUALIFICATION":{"bytes":1812,"sha256":"1b95a7f378e05fc25778dab6aa5562a5fe3117bae303daee118ae967765a38e0","git_blob":"47cd2724b1d05cfb58ff93f56146f1ef4ed72f2f"}};

return function check(I){
 const C=[],test=(name,pass)=>C.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return{...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 const selectedFoundation=(s,name)=>{
  const z=P.mask(s),marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];
  const hits=marks.map((m,i)=>({m,i})).filter(x=>x.m[3]===name);if(hits.length!==1)throw Error("Foundation target "+name);
  const{m,i}=hits[0],stack=[];
  for(const c of z.slice(0,m.index).matchAll(/^(namespace|section)(?:[ \t]+([^ \t\n]+))?[ \t]*$|^end(?:[ \t]+([^ \t\n]+))?[ \t]*$/gm)){
   if(c[1])stack.push({kind:c[1],name:c[2]||""});else{if(!stack.length)throw Error("unmatched end");const p=stack.pop();if(c[3]&&p.name!==c[3])throw Error("mismatched owner");}
  }
  const ns=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
  const chunk=clean(s.slice(m.index,i+1<marks.length?marks[i+1].index:s.length));return scan("namespace "+ns+"\n"+chunk+"\nend "+ns+"\n")[0];
 };
 for(const[k,id]of Object.entries(PINS))test("input."+k,eq(H.ident(I[k]),id));
 const D=scan(I.SOURCE),oldD=scan(I.PREDECESSOR),PD=scan(I.PARENT_SOURCE),api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
 const pa=A(I.PUBLIC,P),fa=A(I.FULL,P),parentA=A(I.PARENT_FULL,P),own=D.filter(d=>!d.private),get=n=>D.find(d=>d.name===n);
 test("selected.source",eq(H.ident(I.SOURCE),api.source));
 test("selected.public",eq(H.ident(I.PUBLIC),api.public_audit));test("selected.full",eq(H.ident(I.FULL),api.full_audit));
 test("source8",D.length===8&&api.declarations.length===8);test("private4",D.filter(d=>d.private).length===4);test("public4",own.length===4);
 for(let i=0;i<D.length;i++){
  const d=D[i],a=api.declarations[i];
  for(const k of["name","qualified","namespace","kind","header","binders","type","args","body","declaration","private"])test("own."+d.name+"."+k,eq(d[k],a[k]));
  test("own."+d.name+".arity",d.args.length===a.arity);test("own."+d.name+".owner",a.owner===H.ident(I.SOURCE).git_blob);
  test("own."+d.name+".offset",I.SOURCE.indexOf(d.declaration)===a.offset);
  test("own."+d.name+".identity",eq(H.ident(d.declaration),a.identity));
 }
 const bodyCount=x=>x.filter(b=>/\brfl\b/.test(b.proof)||b.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
 test("public.4_68_2",pa.length===4&&pa.reduce((n,b)=>n+b.args.length,0)===68&&bodyCount(pa)===2);
 test("full.324_2817_181",fa.length===324&&fa.reduce((n,b)=>n+b.args.length,0)===2817&&bodyCount(fa)===181);
 test("parent.320_2749_179",parentA.length===320&&parentA.reduce((n,b)=>n+b.args.length,0)===2749&&bodyCount(parentA)===179);
 for(let i=0;i<own.length;i++){
  const d=own[i],b=pa[i],f=fa[parentA.length+i];
  test("public."+d.name+".query",b.query===d.qualified);
  test("public."+d.name+".binders",b.binders===d.binders);test("public."+d.name+".arguments",eq(b.args,d.args));
  test("public."+d.name+".type",norm(b.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  test("public."+d.name+".proof",norm(b.proof)===norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  test("public."+d.name+".namespace",b.opens.includes(d.namespace));
  for(const k of["query","binders","args","type","proof","block"])test("full."+d.name+"."+k,eq(b[k],f[k]));
  test("full."+d.name+".namespace",f.opens.includes(d.namespace));
  test("source."+d.name+".query",I.SOURCE.includes("#print axioms "+d.name+"\n"));
 }
 for(let i=0;i<parentA.length;i++)for(const k of["query","binders","args","type","proof","block"])test("inherited."+i+"."+k,eq(parentA[i][k],fa[i][k]));
 test("used20",api.used_contracts.length===20);
 const sourceCache={};for(const k of Object.keys(I))if(k.startsWith("OWNER_"))sourceCache[k.slice(6)]=I[k];
 for(const a of api.used_contracts){
  const owner=sourceCache[a.owner];if(typeof owner!=="string")throw Error("Missing owner "+a.owner);
  const d=a.owner==="8a865176625283648a8a20dd2411ed77670eb0a2"?selectedFoundation(owner,a.name):scan(owner).find(x=>x.name===a.name);
  for(const k of["name","qualified","namespace","kind","header","binders","type","args","body","declaration"])test("used."+a.qualified+"."+k,eq(d[k],a[k]));
  test("used."+a.qualified+".arity",d.args.length===a.arity);test("used."+a.qualified+".identity",eq(H.ident(d.declaration),a.identity));
  test("used."+a.qualified+".offset",owner.slice(a.offset,a.offset+a.declaration.length)===a.declaration);
  const b=fa.find(b=>b.query===d.qualified);test("used."+a.qualified+".audited",!!b);if(!b)continue;
  test("used."+a.qualified+".audit_binders",norm(b.binders)===norm(d.binders));
  test("used."+a.qualified+".audit_args",eq(b.args,d.args));
  const type=d.kind==="def"?d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔ (":" = (")+d.body+")":d.type;
  test("used."+a.qualified+".audit_type",norm(b.type)===norm(type));
  const proof=d.kind==="def"?(d.type==="Prop"?"exact Iff.rfl":"exact rfl"):"exact "+d.qualified+" "+d.args.join(" ");
  test("used."+a.qualified+".audit_proof",norm(b.proof.replace(/\bexact\s+@/,"exact "))===norm(proof));
 }
 const c=api.primitive_carry,fd=sourceCache[c.source.git_blob];
 test("carry.owner",c.declared_namespace==="DecimalDigits"&&eq(H.ident(fd),c.source));
 test("carry.full_span",fd.slice(c.offset_utf16,c.end_utf16)===c.body);test("carry.span_identity",eq(H.ident(c.body),c.identity));
 const cb=fa.find(b=>b.query==="DecimalDigits.carry");
 test("carry.audit_equation",cb.type==="DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
 test("carry.no_wrong_owner",!I.FULL.includes("FoldedDecimal.carry"));
 const std=JSON.parse(I.STDLIB_EVIDENCE),amend=JSON.parse(I.RECURSOR_INVERSE);
 test("stdlib.api_exact",eq(api.stdlib,std));test("stdlib.whole_identity",eq(H.ident(I.STDLIB_SOURCE),std.whole_source_identity));
 test("stdlib.contract_span",I.STDLIB_SOURCE.slice(std.offset_utf16,std.offset_utf16+std.contract.length)===std.contract);
 test("stdlib.contract_hash",eq(H.ident(std.contract),std.contract_identity));
 test("stdlib.contract_exact",std.contract==="@[elab_as_elim] protected noncomputable def strongRecOn\n    {motive : Nat → Sort u}\n    (n : Nat)\n    (ind : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=\n  Nat.lt_wfRel.wf.fix ind n");
 const st=[];for(const m of P.mask(I.STDLIB_SOURCE).slice(0,std.offset_utf16).matchAll(/^(namespace|section)(?:[ \t]+([^ \t\n]+))?[ \t]*$|^end(?:[ \t]+([^ \t\n]+))?[ \t]*$/gm)){if(m[1])st.push({kind:m[1],name:m[2]||""});else st.pop();}
 test("stdlib.namespace",st.filter(x=>x.kind==="namespace").map(x=>x.name).join(".")==="Nat");
 test("amendment.identities",eq(amend.predecessor,H.ident(I.PREDECESSOR))&&eq(amend.selected,H.ident(I.SOURCE)));
 test("amendment.one_two_line_span",amend.spans.length===1&&amend.spans[0].before.split("\n").length===2&&amend.spans[0].after.split("\n").length===2);
 let fwd=I.PREDECESSOR,back=I.SOURCE;for(const sp of amend.spans){test("amendment.unique_before",fwd.split(sp.before).length===2);fwd=fwd.replace(sp.before,sp.after);}for(const sp of [...amend.spans].reverse()){test("amendment.unique_after",back.split(sp.after).length===2);back=back.replace(sp.after,sp.before);}
 test("amendment.exact_forward",fwd===I.SOURCE);test("amendment.exact_reverse",back===I.PREDECESSOR);
 for(let i=0;i<D.length;i++){for(const k of["name","header","binders","type","args"])test("amendment."+D[i].name+"."+k,eq(D[i][k],oldD[i][k]));if(D[i].name!=="exit_by_distance")test("amendment."+D[i].name+".whole_unchanged",D[i].declaration===oldD[i].declaration);}
 test("amendment.audits",eq(amend.public_unchanged,H.ident(I.PUBLIC))&&eq(amend.full_unchanged,H.ident(I.FULL)));
 test("inverse.source",inv.source_creation.before===""&&inv.source_creation.after===I.SOURCE&&eq(inv.source_creation.after_identity,H.ident(I.SOURCE)));
 test("inverse.public",inv.public_creation.before===""&&inv.public_creation.after===I.PUBLIC&&eq(inv.public_creation.identity,H.ident(I.PUBLIC)));
 const tail=inv.full_assembly.separator+inv.full_assembly.appended_public_without_import;
 test("inverse.full_forward",inv.full_assembly.import_prefix+I.PARENT_FULL+tail===I.FULL);
 test("inverse.full_reverse",I.FULL.slice(inv.full_assembly.import_prefix.length,-tail.length)===I.PARENT_FULL);
 test("inverse.amendment",eq(inv.private_recursor_amendment,amend));
 for(const[n,pn]of[["one_ten_to_existing_exit","one_ten_two_step"],["one_departure_to_existing_exit","one_departure_local_return"]]){
  const d=get(n),p=PD.find(x=>x.name===pn);
  test("scope."+n+".literal_binders",d.binders===p.binders);test("scope."+n+".arguments",eq(d.args,p.args));
  test("scope."+n+".whole_parent_first",norm(F(d.type)[0].text)===norm(n==="one_ten_to_existing_exit"?p.type:"("+p.type+")"));
 }
 test("scope.exact25_22",get("one_ten_to_existing_exit").args.length===25&&get("one_departure_to_existing_exit").args.length===22);
 test("scope.no_raw17",!D.some(d=>!d.private&&d.args.length===17));
 const fields=F(PD.find(d=>d.name==="OneTenTwoStepData").body),state=F(PD.find(d=>d.name==="OneTenPhaseAt").body);
 test("projection.actualConditional",fields[6].text.startsWith("(q (i + 2) = 10 →"));test("projection.gap",fields[3].text==="i + 2 ≤ j");test("projection.room",fields[4].text==="j < W");
 test("projection.actualA",state[5].text==="carry u i = a");test("projection.actualM",state[7].text==="carry u (W - i) = m");test("projection.actualN",state[8].text==="carry v (W - i) = n");
 const has=(name,label,text)=>test("proof."+name+"."+label,norm(get(name).declaration).includes(norm(text)));
 for(const[n,label,txt]of[
  ["OneTenCanonicalWalk","full_local","OneTenTwoStepData W P q h p g u v (i + 2 * t) j"],
  ["OneTenCanonicalWalk","actual_labels","(carry u (i + 2 * t)) (carry u (W - (i + 2 * t))) (carry v (W - (i + 2 * t)))"],
  ["OneTenCanonicalWalk","linked_return","t + 1 < count → OneTenReturnAt W P q h p g u v (i + 2 * (t + 1))"],
  ["OneTenExitData","original_exit","GrowingCoupledLowExit W P q h p g j"],
  ["OneTenExitData","original_before","∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s"],
  ["OneTenExitData","one_count","∃ count, 0 < count ∧ i + 2 * count ≤ j"],
  ["OneTenExitData","nonten","q (i + 2 * count) ≠ 10"],
  ["OneTenExitData","lastStep","OneTenTwoStepData W P q h p g u v (i + 2 * (count - 1)) j"],
  ["exit_by_distance","distance","∀ i a m n, i + fuel = j →"],
  ["exit_by_distance","recursor","induction fuel using Nat.strongRecOn with | ind fuel ih =>"],
  ["exit_by_distance","conditional","have returned := conditional ten"],
  ["exit_by_distance","tail_fuel","have tail := ih (j - (i + 2)) (by omega) (i + 2)"],
  ["exit_by_distance","tail_full","(carry v (W - (i + 2))) (by omega) nextStep"],
  ["exit_by_distance","count","refine ⟨exited, before, count + 1"],
  ["exit_by_distance","first_link","using (actualConditional ten).2"],
  ["exit_by_distance","positive_shift","have shifted := walk (t - 1) (by omega)"],
  ["exit_by_distance","link","have linked := shifted.2 (by omega)"],
  ["exit_by_distance","last","simpa only [lastIndex] using lastStep"],
  ["exit_by_distance","outcome","simpa only [endIndex] using outcome"],
  ["exit_by_distance","stop","refine ⟨exited, before, 1"],
  ["exit_by_distance","nonten_elim","exact False.elim (ten back.1)"],
  ["one_ten_to_existing_exit","kept_first","exact ⟨kept, exit_by_distance"],
  ["one_departure_to_existing_exit","kept_first","refine ⟨kept, ?_⟩"],
  ["one_departure_to_existing_exit","supplied_step","have step := kept.2 ten"]
 ])has(n,label,txt);
 for(const q of[1,6,9,15,18])has("OneTenExitData","departure"+q,"q (i + 2 * count) = "+q);
 for(const[n,text]of[
  ["endIndex","i + 2 + 2 * count = i + 2 * (count + 1)"],
  ["lastIndex","i + 2 + 2 * (count - 1) = i + 2 * ((count + 1) - 1)"],
  ["here","i + 2 + 2 * (t - 1) = i + 2 * t"],
  ["there","i + 2 + 2 * ((t - 1) + 1) = i + 2 * (t + 1)"]
 ])has("exit_by_distance",n,text);
 test("scope.exact_source_import",eq([...I.SOURCE.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenOneTwoStepReturn"]));
 test("scope.no_unsupported_contra",!/\bby_contra\b/.test(P.mask(I.SOURCE)));
 test("scope.no_old_recursor",!/\bstrong_induction_on\b/.test(P.mask(I.SOURCE)));
 test("scope.no_unsafe_admission",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(P.mask(I.SOURCE)));
 test("scope.no_Phase_cast",!/\bTenCarryPhaseAt\b/.test(P.mask(I.SOURCE)));
 test("scope.no_FirstGReturn_PostReturn",!/\bFirstGReturn\b|\bPostReturn\b/.test(P.mask(I.SOURCE)));
 test("scope.options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 for(const[name,s]of[["PUBLIC",I.PUBLIC],["FULL",I.FULL]])test("imports_before_examples."+name,!/^import /m.test(s.slice(s.indexOf("example"))));
 const pp=JSON.parse(I.PARENT_PEER_DECISION),pr=JSON.parse(I.PARENT_PEER_RECEIPT);
 test("parent.source_binding",pp.source.git_blob===H.ident(I.PARENT_SOURCE).git_blob);
 test("parent.full_binding",pp.full_audit.git_blob===H.ident(I.PARENT_FULL).git_blob);
 test("parent.decision_binding",pr.decision.git_blob===H.ident(I.PARENT_PEER_DECISION).git_blob);
 test("parent.api_peer",api.parent.peer_complete===pr.complete.git_blob);
 test("parent.peer_source_only",pp.decision==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED"&&pp.candidate_source_changes===0);

 const ac=JSON.parse(I.AUTHOR_COMPLETE),ar=JSON.parse(I.AUTHOR_RECEIPT);
 const member=path=>I["AUTHOR_MEMBER:"+path],ad=JSON.parse(member("AUTHOR_DECISION.json"));
 const am=JSON.parse(member("checks/INPUTS.json")),ap=JSON.parse(member("checks/REPORT.json"));
 test("author.members.count",ac.members.length===18&&ar.members.length===18);
 test("author.receipt.complete",eq(ar.complete,H.ident(I.AUTHOR_COMPLETE)));
 test("author.receipt.decision",eq(ar.decision,H.ident(member("AUTHOR_DECISION.json"))));
 test("author.complete.decision",eq(ac.decision,ar.decision));
 test("author.selected.source",eq(ac.selected.source,H.ident(I.SOURCE))&&eq(ad.selected_source,H.ident(I.SOURCE)));
 test("author.selected.public",eq(ac.selected.public,H.ident(I.PUBLIC))&&eq(ad.public,H.ident(I.PUBLIC)));
 test("author.selected.full",eq(ac.selected.full,H.ident(I.FULL))&&eq(ad.full,H.ident(I.FULL)));
 for(const m of ac.members){
  const r=ar.members.find(x=>x.path===m.path);
  test("author.member."+m.path+".body",m.body===member(m.path));
  test("author.member."+m.path+".identity",eq(H.ident(m.body),m.identity));
  test("author.member."+m.path+".receipt",!!r&&r.whole_read_exact===true&&eq(r.identity,m.identity));
 }
 for(const [role,path] of [["SOURCE","source/TwoEntryTenOneVariableTransport.lean"],["PUBLIC","audits/public.lean"],["FULL","audits/full.lean"],["API","FULL_API.json"],["INVERSE","EXACT_INVERSE.json"],["SUPPLY","SAME_SUPPLY.json"],["STDLIB_SOURCE","references/Init_WF_lean4_19.lean.txt"],["STDLIB_EVIDENCE","references/STDLIB_INTERFACE.json"],["RECURSOR_INVERSE","history/PRIVATE_RECURSOR_AMENDMENT.json"]])test("author.literal_join."+role,I[role]===member(path));
 const bodyPool={};for(const body of Object.values(I))bodyPool[H.ident(body).git_blob]=body;
 const authorInputs={};
 for(const[role,id]of Object.entries(am.records)){const b=bodyPool[id.git_blob];test("author.input."+role,typeof b==="string"&&eq(H.ident(b),id));authorInputs[role]=b;}
 test("author.input.roles",Object.keys(authorInputs).length===23);
 test("author.input.unique",new Set(Object.values(am.records).map(x=>x.git_blob)).size===22);
 test("author.complete.external_inputs",eq(ac.external_inputs,am.records));
 const reproduced=Function("I","M",member("checks/check_variable_v5.js"))(authorInputs,am);
 test("author.reproduction.byte_exact",JSON.stringify(reproduced,null,2)+"\n"===member("checks/REPORT.json"));
 test("author.reproduction.counts",reproduced.total===1041&&reproduced.passed===1041&&reproduced.failed.length===0&&reproduced.scope_topics===41);
 test("author.reproduction.saved",eq(JSON.parse(member("checks/SAVED_REPRODUCTION.json")),ac.verification));
 test("author.status",ad.status==="AUTHOR_SEALED_SOURCE_ONLY_UNCOMPILED"&&ar.status==="SOURCE_ONLY_UNCOMPILED"&&ad.native===0&&ad.lean_compiled===false&&ad.evaluated_axioms===false);
 const ah=JSON.parse(member("history/AUTHOR_OBSERVATIONS.json"));
 test("author.history.predecessor",eq(ah.source_predecessor,H.ident(I.PREDECESSOR)));
 test("author.history.selected",eq(ah.source_selected,H.ident(I.SOURCE)));
 test("author.history.amendment",ah.amendment===H.ident(I.RECURSOR_INVERSE).git_blob);
 test("author.history.preliminary",ah.predecessor_peer_checkpoint===H.ident(I.PREDECESSOR_PEER_CHECKPOINT).git_blob&&ah.predecessor_scope.includes("predecessor-only"));
 test("author.history.parent_pending",ah.construction_parent_status.includes("pending")&&ah.construction_parent_status.includes("additively"));
 test("author.history.metadata_correction",ah.root_q1_metadata_correction===H.ident(I.ANCESTOR_METADATA_CORRECTION).git_blob);
 const rr=JSON.parse(I.REVIEWER_ORIGINAL_REPORT),sr=JSON.parse(I.REVIEWER_SELECTED_PREREPORT),rh=JSON.parse(I.REVIEWER_COMPARISON_HISTORY);
 test("reviewer.original.failure_preserved",rr.total===2624&&rr.passed===2623&&rr.failed.length===1&&rr.failed[0].name==="scope.one_departure_to_existing_exit.whole_parent_first");
 test("reviewer.selected.precheck",sr.total===2624&&sr.passed===2624&&sr.failed.length===0);
 test("reviewer.observer.exact_forward",I.REVIEWER_ORIGINAL_CHECKER.split(rh.before).length===2&&I.REVIEWER_ORIGINAL_CHECKER.replace(rh.before,rh.after)===I.REVIEWER_SELECTED_PRECHECKER);
 test("reviewer.observer.exact_reverse",I.REVIEWER_SELECTED_PRECHECKER.split(rh.after).length===2&&I.REVIEWER_SELECTED_PRECHECKER.replace(rh.after,rh.before)===I.REVIEWER_ORIGINAL_CHECKER);
 test("reviewer.observer.only",rh.candidate_changed===false&&rh.scope.includes("Reviewer-only"));
 test("reviewer.observer.original_identities",eq(rh.prior_checker,H.ident(I.REVIEWER_ORIGINAL_CHECKER))&&eq(rh.prior_report,H.ident(I.REVIEWER_ORIGINAL_REPORT)));
 test("reviewer.observer.selected_identities",eq(rh.selected_checker,H.ident(I.REVIEWER_SELECTED_PRECHECKER))&&eq(rh.selected_report,H.ident(I.REVIEWER_SELECTED_PREREPORT)));
 test("final.no_native",Object.values(ac.execution).every(x=>x===0));
 return {schema:"P196_V515_UNIFORM_INDEPENDENT_CHECKS_V1",status:"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks:C,total:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),counts:{declarations:8,private_helpers:4,public:[4,68,2],full:[324,2817,181],inherited:[320,2749,179],used_contracts:20,mathematical_topics:34},author_reproduction:{inputs:23,unique_inputs:22,total:reproduced.total,passed:reproduced.passed,topics:reproduced.scope_topics,byte_exact:JSON.stringify(reproduced,null,2)+"\n"===member("checks/REPORT.json")},history:"Predecessor ca1e7d and preventive recursor amendment retained. Reviewer-only 2623/2624 composite-normalization mismatch preserved; exact first-conjunct comparison succeeds without candidate edits. Parent pending-at-construction and later ancestor owner-label correction retained additively.",execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0,Lean:0,evaluated_axioms:0},scope:"Independent source/API/identity/inverse comparison and mathematical source inspection only; no elaboration, whole-cone-readiness or native admission."};
};

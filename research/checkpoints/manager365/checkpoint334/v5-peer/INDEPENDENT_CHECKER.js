const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();

const PINS={
  "source": {
    "bytes": 25925,
    "sha256": "e0b315d6b1135072312043937c465011e273a029067cef0f00523d6e916c2aa8",
    "git_blob": "4a2a407847bfdb0de85cc6893f5e07ea151e830e"
  },
  "publicAudit": {
    "bytes": 5968,
    "sha256": "5e62d8972e953974a6f3745626a6ce52ea0684e7bf569d3fcd254b5a411a0d66",
    "git_blob": "c47be22fbf6b8de306cd5a4baca19f31c8faa737"
  },
  "fullAudit": {
    "bytes": 479817,
    "sha256": "c3d8858d725af6b5904005dc7fc04596241226212beb4a016e22e8e227918cbc",
    "git_blob": "f8442928abec5abb8777bc1bab2df37d4e68d500"
  },
  "api": {
    "bytes": 86733,
    "sha256": "0e075bcc4561c9242e04cdc979331dd0ba1d5119d535412714afc47b291d0b2f",
    "git_blob": "a2db3f1672606acc87525e5d32be79e7c163809f"
  },
  "inverse": {
    "bytes": 54173,
    "sha256": "6d9ca5d4b50af609fd9b17c7d1747404240a40fb1f443f6696a9070f24bbbade",
    "git_blob": "ca18264c8ecccc4f2e4acbd21503dac9c858eb94"
  },
  "parentSource": {
    "bytes": 19823,
    "sha256": "128d31e5257c7895c40f4fb4ba37e6ad857d50c36f30217c071ba79b61cd8653",
    "git_blob": "9ac9b3ea49969f7de5b54ee3693dfbcb3c5ef6dc"
  },
  "parentPublic": {
    "bytes": 6844,
    "sha256": "0c30f17edda37aa9ad1a92d9a8cc096a4811ccb03724af677fae31fe2a785c8d",
    "git_blob": "cdda61c39584c5837f54fd3b29837507b1df367b"
  },
  "parentFull": {
    "bytes": 473849,
    "sha256": "a81d5a06126195df20f4a3802303390ba425ec11bbc476cfd2bd3323b0a2770f",
    "git_blob": "8351bf000345674590f5bbd0eadad00b9a55ce72"
  },
  "parentAPI": {
    "bytes": 68484,
    "sha256": "c63656584dc2366c7b7b534d777922d104774d20d85c86cab297d813b2cf3328",
    "git_blob": "d233c384554066eed0f8894bbebcf17eed861c0e"
  },
  "parentComplete": {
    "bytes": 937555,
    "sha256": "faaf8665775b0691e3521020bab74bb79354141600aea98c638aa6d5068a7cd9",
    "git_blob": "4abb2661ec87ae3554b9155c8bc40445f8818523"
  },
  "uniformSource": {
    "bytes": 30726,
    "sha256": "bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64",
    "git_blob": "3adebf78f8b607654fe9d502e7ec8150b0519888"
  },
  "hash": {
    "bytes": 2743,
    "sha256": "3d4b3c2f9dcf8e39375f5f6e9fc75fe61bf18a5ad2165a69b6017a0fb1d04a70",
    "git_blob": "58836c0d968a29d2422532fc3d87d75da94588c2"
  },
  "scanner": {
    "bytes": 2683,
    "sha256": "b78d0a27ab7ad70600158ee4e354a97082ddd84514196a687be9cfe0dfe78409",
    "git_blob": "85caf0517ff51de4975e84d5772ea6df4ff6b7af"
  },
  "auditParser": {
    "bytes": 2352,
    "sha256": "8785015dfe81a0e887323550d4aa8c0f6f5286b58110016b8fe94de11bc086b4",
    "git_blob": "ee957a31dab15c6531688033c4309525b19ccf26"
  },
  "AUTHOR_COMPLETE": {
    "bytes": 997688,
    "sha256": "b577e6cc7bca403fd993da715f83c49e5a6fbac1f8753f13bcf37fbd6411e230",
    "git_blob": "240e685c51d1d48578225732891c4b78312a2d0a"
  },
  "AUTHOR_RECEIPT": {
    "bytes": 6603,
    "sha256": "597a7d9e5ce0fcfbe4521dc5b015611d10e2a0d10ae64e75a2d28b5eb83030e2",
    "git_blob": "f3bd0d991b2d44266d1a77398a702c551455e7fc"
  },
  "AUTHOR_INPUTS": {
    "bytes": 3011,
    "sha256": "b7cec0df497b2695faaa440f1f4fb4236a18051a56fe17ea473154d1d447381a",
    "git_blob": "a596ea2f7f02be71e6245990953aa863803079e3"
  },
  "AUTHOR_CHECKER": {
    "bytes": 8623,
    "sha256": "f1f7316ef8d052eeab12d68f0170b979c0dbaa3f41c3eefc481521a3e18268a4",
    "git_blob": "c584407c5718e290f2936f9a706a4c079d3df07b"
  },
  "AUTHOR_REPORT": {
    "bytes": 166923,
    "sha256": "5ae27e97f13a9551aae0813adccbbc468acacf83945191f6f8de1d5d70b36ff7",
    "git_blob": "085b9bd909552d007f1d702829737ecd041c81d9"
  },
  "SUPPLY": {
    "bytes": 76836,
    "sha256": "697bc99682fd62726032e58c728fce198c9a4c2e9c0e881c5b552e686b9fced3",
    "git_blob": "070b241af933115635a4815b9d2dedcb0825d4e1"
  },
  "ARGUMENT": {
    "bytes": 8840,
    "sha256": "4fc60947e501eccf9f3162efe07cf3d384c638a3e0f8dc316b07c92c38834c42",
    "git_blob": "082d68a6806ff1b93c6f72e1e4816620fb214a31"
  },
  "AUTHOR_HISTORY": {
    "bytes": 4537,
    "sha256": "a4e0f8e66231ae0b28832ecb4f06100e1a4164e0de0f7ed17bdd2716e81615b8",
    "git_blob": "9e74aeb636049abacbcc067261f564c3593680ce"
  },
  "GENERATOR": {
    "bytes": 913,
    "sha256": "a273ba1cce7e60abf1feea93414e2496d7321cc0fb338db61e044379c80fb3f3",
    "git_blob": "0d78cde11303d5d1f40d87e3d90cce1d0ea0f184"
  },
  "SELECTION": {
    "bytes": 3234,
    "sha256": "96c6be5f0bfbc74f9e193729cc0ec815348b9811e863d13d7d306e52d8bb5dfb",
    "git_blob": "839771f3abd97de6722f4709618ebf11a89b4b37"
  },
  "AUTHOR_DECISION": {
    "bytes": 6234,
    "sha256": "19acb943485bc44800ecd6d73a95ffc28b07e6b3a360df33dfffb3f707fad547",
    "git_blob": "e746de297edbff3349a46707e1c9c4792d86174c"
  },
  "SAVED_REPRODUCTION": {
    "bytes": 4335,
    "sha256": "64c3476285902c0d90e6358a61b2e776b25326e8de20d5f56cbbdd07985bc59f",
    "git_blob": "fd0f0610e5c289aec6f9e49a1f61a9098629b13d"
  },
  "OWNER_5a31e32f4b92f21c139807a4a92b86825f16574e": {
    "bytes": 20375,
    "sha256": "fefa5937326c8ffa9cc77d1d4d58b70e84c1763f1a8fce2cdca94c4f10e7e63c",
    "git_blob": "5a31e32f4b92f21c139807a4a92b86825f16574e"
  },
  "OWNER_d1e621f8e26468967dd04bb106a89d064264395f": {
    "bytes": 9880,
    "sha256": "af4ddf24440043332472032c3db7263fd06834b3f1a2a4ae622b76fd0f6cd1f0",
    "git_blob": "d1e621f8e26468967dd04bb106a89d064264395f"
  },
  "OWNER_f8d7afec3db857d0bc5847d0442dc0990dee7288": {
    "bytes": 10600,
    "sha256": "efc5e68970c07bc0e8007ac2ab6d1797ea15f4cd5784dbc1c1fec03f5b13c76c",
    "git_blob": "f8d7afec3db857d0bc5847d0442dc0990dee7288"
  },
  "OWNER_983beb610cb2cf73967c15a1d8b698d3b0b2e9ed": {
    "bytes": 9046,
    "sha256": "2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55",
    "git_blob": "983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"
  },
  "OWNER_d3cfb322fc6b8c65551012d1b9de3c2967edb4eb": {
    "bytes": 10635,
    "sha256": "d09890762b511413b01a8e6ca9007e35cd6e6f11b703e80c60a75036f21776cd",
    "git_blob": "d3cfb322fc6b8c65551012d1b9de3c2967edb4eb"
  },
  "OWNER_8a865176625283648a8a20dd2411ed77670eb0a2": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "PARENT_PEER_DECISION": {
    "bytes": 1913,
    "sha256": "eea1d888494102ec4ad9ad9d678f72f16944ead38be0d44dd9946aba606051fc",
    "git_blob": "1ea35bf7473b87fdf74e215acb253c6d2a133395"
  },
  "PARENT_PEER_RECEIPT": {
    "bytes": 4210,
    "sha256": "9a78a255a06ad596771be0cc0f7473021f75716ee9b675d0fdeb9b6d9b68f0af",
    "git_blob": "c1f59859c211d4c8156dcb06c0cc10416f475734"
  }
};

return function review(I){
 const checks=[],test=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g," ").replace(/\s*([(){}\[\]])\s*/g,"$1").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return{...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const[k,id]of Object.entries(PINS))test("input."+k,eq(H.ident(I[k]),id));
 const complete=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT);
 test("author.complete_receipt",eq(receipt.complete,H.ident(I.AUTHOR_COMPLETE)));
 test("author.member_count",complete.members.length===16&&receipt.literal_member_count===16);
 for(const m of complete.members){
  test("author.member.hash."+m.path,eq(H.ident(m.body),m.identity));
  const r=receipt.literal_members.find(x=>x.path===m.path);
  test("author.member.receipt."+m.path,!!r&&r.exact&&eq(r.identity,m.identity));
 }
 const D=scan(I.source),pa=A(I.publicAudit,P),fa=A(I.fullAudit,P),old=A(I.parentFull,P);
 const api=JSON.parse(I.api),inv=JSON.parse(I.inverse),sup=JSON.parse(I.SUPPLY),selection=JSON.parse(I.SELECTION);
 const own=D.filter(d=>!d.private),get=n=>D.find(d=>d.name===n);
 test("declarations21",D.length===21&&api.declarations.length===21);
 for(let i=0;i<D.length;i++){
  const d=D[i],a=api.declarations[i];
  for(const k of["name","qualified","kind","private","header","binders","args","type","body","declaration"])test("decl."+d.name+"."+k,eq(d[k],a[k]));
  test("decl."+d.name+".arity",d.args.length===a.arity);
  test("decl."+d.name+".offset",I.source.indexOf(d.declaration)===a.offset_utf16);
  test("decl."+d.name+".identity",eq(H.ident(d.declaration),a.declaration_identity));
 }
 const bodyCount=x=>x.filter(b=>/\brfl\b/.test(b.proof)||b.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
 test("public.7_108_4",pa.length===7&&pa.reduce((s,b)=>s+b.args.length,0)===108&&bodyCount(pa)===4);
 test("full.320_2749_179",fa.length===320&&fa.reduce((s,b)=>s+b.args.length,0)===2749&&bodyCount(fa)===179);
 test("parent.313_2641_175",old.length===313&&old.reduce((s,b)=>s+b.args.length,0)===2641&&bodyCount(old)===175);
 test("public.queries.unique",new Set(pa.map(b=>b.query)).size===7);
 for(let i=0;i<own.length;i++){
  const d=own[i],b=pa[i],f=fa[old.length+i];
  test("own."+d.name+".query",b.query===d.qualified);
  test("own."+d.name+".binders",norm(b.binders)===norm(d.binders));
  test("own."+d.name+".arguments",eq(b.args,d.args));
  test("own."+d.name+".type",norm(b.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  test("own."+d.name+".proof",norm(b.proof)===norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  test("own."+d.name+".open_before",b.opens.includes(d.namespace));
  for(const k of["query","binders","args","type","proof","block"])test("own.full."+d.name+"."+k,eq(b[k],f[k]));
  test("own.full."+d.name+".open_before",f.opens.includes(d.namespace));
  test("own."+d.name+".source_query",I.source.includes("#print axioms "+d.name+"\n"));
 }
 for(let i=0;i<old.length;i++)for(const k of["query","binders","args","type","proof","block"])test("inherited."+i+"."+k,eq(old[i][k],fa[i][k]));
 test("inherited.whole_forward",inv.full_assembly.import_prefix+I.parentFull+inv.full_assembly.separator+inv.full_assembly.appended_public_without_import===I.fullAudit);
 const tail=inv.full_assembly.separator+inv.full_assembly.appended_public_without_import;
 test("inherited.whole_inverse",I.fullAudit.slice(inv.full_assembly.import_prefix.length,-tail.length)===I.parentFull);
 test("source.creation_inverse",inv.source_creation.before===""&&inv.source_creation.after===I.source&&eq(inv.source_creation.identity,H.ident(I.source)));
 test("public.creation_inverse",inv.public_creation.before===""&&inv.public_creation.after===I.publicAudit&&eq(inv.public_creation.identity,H.ident(I.publicAudit)));
 test("parent.source_unchanged",eq(inv.parent_source_unchanged,H.ident(I.parentSource)));
 const parent=scan(I.parentSource),uniform=scan(I.uniformSource);
 for(const s of api.donor_spans){
  const owner=s.source.git_blob===H.ident(I.parentSource).git_blob?I.parentSource:I.uniformSource;
  const donor=(owner===I.parentSource?parent:uniform).find(d=>d.name===s.name),d=get(s.name);
  test("donor."+s.name+".owner",eq(H.ident(owner),s.source));
  test("donor."+s.name+".whole",d.declaration===donor.declaration&&d.declaration===s.declaration);
  test("donor."+s.name+".private",d.private&&donor.private);
  test("donor."+s.name+".source_span",owner.slice(s.source_offset_utf16,s.source_offset_utf16+s.declaration.length)===s.declaration);
  test("donor."+s.name+".target_span",I.source.slice(s.target_offset_utf16,s.target_offset_utf16+s.declaration.length)===s.declaration);
  test("donor."+s.name+".identity",eq(H.ident(s.declaration),s.identity));
 }
 test("donor10",api.donor_spans.length===10);test("inverse.donors",eq(inv.copied_helpers,api.donor_spans));
 for(const s of sup.exact_parent_declarations){
  const d=parent.find(x=>x.name===s.name);
  for(const k of["name","qualified","header","binders","args","type","body","declaration"])test("supplied."+s.name+"."+k,eq(d[k],s[k]));
  test("supplied."+s.name+".identity",eq(H.ident(d.declaration),s.identity));
  test("supplied."+s.name+".offset",I.parentSource.slice(s.offset_utf16,s.offset_utf16+s.declaration.length)===s.declaration);
 }
 const pc=JSON.parse(I.parentComplete),route=sup.unchanged_primitive_owner_route;
 const routeMember=(pc.members||pc.records).find(x=>x.path===route.member);
 test("primitive.route.member",!!routeMember&&routeMember.body===route.body&&eq(routeMember.identity,route.identity));
 test("primitive.route.identity",eq(H.ident(route.body),route.identity));test("primitive.route.complete",eq(H.ident(I.parentComplete),route.complete));
 const importedNames=[
  ["OWNER_d1e621f8e26468967dd04bb106a89d064264395f",["FlatNineAt"]],
  ["OWNER_f8d7afec3db857d0bc5847d0442dc0990dee7288",["SameCoupledContext","CoupledNineAt","CoupledLowExit","nine_coupled_at"]],
  ["OWNER_983beb610cb2cf73967c15a1d8b698d3b0b2e9ed",["SameGrowingCoupledContext","GrowingCoupledNineAt","GrowingCoupledLowExit","growing_nine_at"]],
  ["OWNER_d3cfb322fc6b8c65551012d1b9de3c2967edb4eb",["NineBandAt","NineLowExit","nine_band_step"]],
  ["parentSource",["ZeroOrdinaryPort","OneTenContinuationAt","OneZeroOrdinaryNextData","ten_phase_one_continuation","seventeen_fifteen_one_continuation"]],
  ["uniformSource",["TenPhaseExitData","TenPhaseMiddleAt","TenCarryPhaseAt"]],
  ["OWNER_5a31e32f4b92f21c139807a4a92b86825f16574e",["TenOneDepartureData"]]
 ];
 for(const[role,names]of importedNames){
  const ds=scan(I[role]);
  for(const name of names){
   const d=ds.find(d=>d.name===name),b=fa.find(b=>b.query===d.qualified);
   test("owner."+d.qualified+".present",!!b);if(!b)continue;
   test("owner."+d.qualified+".binders",norm(b.binders)===norm(d.binders));
   test("owner."+d.qualified+".args",eq(b.args,d.args));
   test("owner."+d.qualified+".type",norm(b.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
   test("owner."+d.qualified+".call",d.kind==="def"?norm(b.proof)==="exact Iff.rfl":norm(b.proof.replace(/\bexact\s+@/,"exact "))===norm("exact "+d.qualified+" "+d.args.join(" ")));
  }
 }
 const fd=I.OWNER_8a865176625283648a8a20dd2411ed77670eb0a2,foundation=JSON.parse(route.body).foundation_spans;
 for(const s of foundation){
  test("foundation."+s.name+".owner",eq(H.ident(fd),s.source));
  test("foundation."+s.name+".literal_span",fd.slice(s.offset_utf16,s.end_utf16)===s.body);
  test("foundation."+s.name+".span_hash",eq(H.ident(s.body),s.identity));
  const b=fa.find(b=>b.query===s.declared_namespace+"."+s.name);test("foundation."+s.name+".query",!!b);
  if(s.name==="carry"){
   test("foundation.carry.recursion_owner",b.type==="DecimalDigits.carry q = (fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
   test("foundation.carry.body_proof",b.proof==="funext n\n  cases n <;> rfl");continue;
  }
  const d=scan("namespace "+s.declared_namespace+"\n"+s.body+"\nend "+s.declared_namespace+"\n")[0];
  test("foundation."+s.name+".binders",norm(b.binders)===norm(d.binders));
  test("foundation."+s.name+".type",norm(b.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  test("foundation."+s.name+".args",eq(b.args,d.args));
 }

 const fixed={
  one_ten_phase_of_initial:["W","P","q","h","p","g","u","v","i","m","n","initial"],
  one_ten_two_step:["W","P","q","h","p","g","u","v","i","j","a","m","n","ctx","hu","hv","cu","cv","uv","vq","later","room","state","exited","before"],
  one_departure_local_return:["W","P","q","h","p","g","u","v","d","j","m","n","ctx","hu","hv","cu","cv","uv","vq","exited","before","data"]
 };
 for(const[n,args]of Object.entries(fixed))test("scope."+n+".exact_arguments",eq(get(n).args,args));
 const phase=F(get("OneTenPhaseAt").body),middle=F(get("OneTenMiddleAt").body),data=F(get("OneTenTwoStepData").body),initial=F(parent.find(d=>d.name==="OneTenContinuationAt").body),oldData=F(parent.find(d=>d.name==="OneZeroOrdinaryNextData").body);
 test("field.phase18",phase.length===18);test("field.middle8",middle.length===8);test("field.data8",data.length===8);test("field.initial17",initial.length===17);test("field.old11",oldData.length===11);
 test("projection.middle.flat",middle[3].text==="FlatNineAt P h p g i");test("projection.phase.flat",phase[3].text==="FlatNineAt P h p g i");
 test("projection.old.room",oldData[2].text==="j < W");test("projection.old.conditional",oldData[10].text.startsWith("(q (d + 2) = 10 →"));
 test("scope.initial.retained",get("one_ten_phase_of_initial").type.startsWith("OneTenContinuationAt W P q h p g u v i m n ∧"));
 test("scope.adapter.retained",get("one_departure_local_return").type.startsWith("OneZeroOrdinaryNextData W P q h p g u v d j m n ∧"));
 test("scope.data.initial",data[0].text==="OneTenPhaseAt W P q h p g u v i a m n");
 test("scope.data.exit",data[1].text==="GrowingCoupledLowExit W P q h p g j");
 test("scope.data.before",data[2].text==="(∀ s, i ≤ s → s < j → GrowingCoupledNineAt W P q h p g s)");
 const has=(n,key,s)=>test("physical."+n+"."+key,norm(get(n).declaration).includes(norm(s)));
 for(const[k,s]of[
  ["real_a","carry u i = a"],["real_m","carry u (W - i) = m"],["real_n","carry v (W - i) = n"],
  ["Vordinary0","carry v i = 0"],["V5_15","v i = 5 + 10 * n"],["U2_7_12_17","u i = 2 + 10 * m + 5 * n"],
  ["Ureflected","carry u (W - (i + 1)) = 1 - a"],["Vreflected","carry v (W - (i + 1)) = 0"]
 ])has("OneTenPhaseAt",k,s);
 for(const[k,s]of[
  ["toggle","carry u (i + 1) = 1 - a ∧ carry v (i + 1) = 0"],
  ["middle8","q i = 8 ∧ v i + n = 4"],
  ["middle8_U","u i + (m + n + 1) / 2 = 2 + 10 * (1 - a)"],
  ["middle8_M","carry u (W - (i + 1)) = (m + n) % 2"],
  ["middle8_N","carry v (W - (i + 1)) = n"],
  ["middle17","q i = 17 ∧ v i = 8 ∧ u i + m = 4 + 10 * (1 - a)"],
  ["middle17_M","carry u (W - (i + 1)) = m"],
  ["middle17_N","carry v (W - (i + 1)) + n = 1"]
 ])has("OneTenMiddleAt",k,s);
 has("OneTenReturnAt","eight_correlated","q (i - 1) = 8 ∧ OneTenPhaseAt W P q h p g u v i (1 - a) ((m + n) % 2) n");
 has("OneTenReturnAt","seventeen_correlated","q (i - 1) = 17 ∧ OneTenPhaseAt W P q h p g u v i (1 - a) m (1 - n)");
 has("one_middle_from_phase","real_U","rw [uv t tRoom, uIn, uBack] at uc");has("one_middle_from_phase","real_V","rw [vq t tRoom, vIn, vBack] at vc");
 has("one_middle_from_phase","shifted_Q","rw [qh t (by omega), previous, ten, qIn, qb] at qc");
 has("one_return_from_middle","real_U","rw [uv t tRoom, ul] at uc");has("one_return_from_middle","real_V","rw [vq t tRoom, vl] at vc");
 has("one_return_from_middle","actual_return_labels","OneTenPhaseAt W P q h p g u v t (1 - a) (carry u (W - t)) (carry v (W - t))");
 has("one_return_from_middle","bounds","carry_bounded u W hu.2.2.1 (W - t)");has("one_return_from_middle","boundsV","carry_bounded v W hv.2.2.1 (W - t)");
 has("one_ten_two_step","middleNine","have middleNine : g (i + 1) = 9 := flat.2.2.1.1");
 has("one_ten_two_step","low_same_exit","have lowExit : g j ≤ 4 := exited.1.1.1");
 has("one_ten_two_step","retain_all","refine ⟨state, exited, before, gap, room, middle, conditional, ?_⟩");
 has("one_ten_two_step","terminal","exact Or.inl ⟨same, by simpa only [same] using exited⟩");
 has("one_departure_local_return","same_J","ctx hu hv cu cv uv vq later room start exited");
 has("one_departure_local_return","same_before","exact before s (by omega) beforeJ");
 const step=get("one_ten_two_step").body;
 test("room.first_before_maps",step.indexOf("have firstRoom")<step.indexOf("one_middle_from_phase"));
 test("room.middle_before_second",step.indexOf("have middleBefore")<step.indexOf("have secondRoom")&&step.indexOf("have secondRoom")<step.indexOf("one_return_from_middle"));
 for(const q of[1,6,9,15,18])has("OneTenTwoStepData","non10_"+q,"q (i + 2) = "+q);
 test("scope.Q10_only_conclusion",!get("one_ten_two_step").binders.includes("q (i + 2) = 10"));
 test("scope.no_FirstGReturn_PostReturn",!/\bFirstGReturn\b|\bPostReturn\b/.test(P.mask(I.source)));
 test("scope.no_phase_cast",!/\bten_phase_transport\b|\bphase_uv_middle\b|\bphase_uv_return\b/.test(P.mask(I.source)));
 test("source.direct_import",eq([...I.source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation"]));
 const sourceOpens=[...I.source.matchAll(/^open (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),parentOpens=[...I.parentSource.matchAll(/^open (.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 test("source.namespace_delta",eq(sourceOpens,parentOpens.concat("Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation")));
 for(const [name,s]of[["public",I.publicAudit],["full",I.fullAudit]])test("audit."+name+".imports_before_examples",!/^import /m.test(s.slice(s.indexOf("example "))));
 test("scope.no_unsupported_contra",!/\bby_contra\b/.test(P.mask(I.source)));
 test("scope.no_unsafe_axiom",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(P.mask(I.source)));
 test("scope.no_reserved_prefix_binder",!/(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(I.source)));
 test("source.strict_options",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 test("audit.carry_actual_owner",!I.fullAudit.includes("FoldedDecimal.carry"));
 test("parent.review_pending_preserved",selection.direct_parent.independent_review==="Pending at author seal; Root owns the parent review.");
 const later=JSON.parse(I.PARENT_PEER_DECISION),laterReceipt=JSON.parse(I.PARENT_PEER_RECEIPT);
 test("parent.later.source",later.source===H.ident(I.parentSource).git_blob);
 test("parent.later.audits",later.public_audit===H.ident(I.parentPublic).git_blob&&later.full_audit===H.ident(I.parentFull).git_blob);
 test("parent.later.complete",later.author_complete===H.ident(I.parentComplete).git_blob);
 test("parent.later.status",later.decision==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED"&&later.native_admissions===0&&later.candidate_changes===0);
 test("parent.later.receipt",laterReceipt.complete.git_blob==="866cf53336a055c8bda236526b75e5bf32b2335a"&&laterReceipt.decision.git_blob===H.ident(I.PARENT_PEER_DECISION).git_blob);
 const authorReport=Function(I.AUTHOR_CHECKER)()(Object.fromEntries(Object.keys(JSON.parse(I.AUTHOR_INPUTS).records).map(k=>[k,I[k]])),JSON.parse(I.AUTHOR_INPUTS));
 test("reproduce.author2370",authorReport.total===2370&&authorReport.passed===2370&&authorReport.failed.length===0);
 test("reproduce.author_exact",JSON.stringify(authorReport,null,2)+"\n"===I.AUTHOR_REPORT);
 const generated=Function(I.GENERATOR)()(I.source,I.parentFull,I.scanner);
 test("reproduce.public_exact",generated.publicAudit===I.publicAudit);test("reproduce.full_exact",generated.fullAudit===I.fullAudit);
 return {schema:"P196_V515_LOCAL_TWO_STEP_INDEPENDENT_REVIEW_V1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),counts:{new_declarations:21,public:"7/108/4",full:"320/2749/179",inherited:"313/2641/175",initial_inputs:12,local_inputs:25,supplied_adapter_inputs:22},parent_review:"PENDING_AT_AUTHOR_SEAL preserved; later Root decision1ea35bf7473b87fdf74e215acb253c6d2a133395 added; parent proof not duplicated.",execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0},scope:"Independent exact DATA/API comparison and source inspection; no elaboration or native admission."};
};

const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();
const PINS={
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
  "source": {
    "bytes": 10754,
    "sha256": "6f043007c6ada899b88cc912cb644c27b4a9b82de2c1c438122f76b1b9b35dd4",
    "git_blob": "45a7aada810b9bd07645d967bbfbff56f4ec96a8"
  },
  "public": {
    "bytes": 4660,
    "sha256": "27ef92f89e2eb2dad17d5ac6e0a3a7025c429d699c834ecb381f8806be8e1e74",
    "git_blob": "5568bc0e56b670124dc7f44c9430700e261fe7f4"
  },
  "full": {
    "bytes": 471865,
    "sha256": "0ebb587f0bf4290fa1eda0dbdfa75ecee1aef7b07d9a1ca1aec3155fac33a57b",
    "git_blob": "67cdeb859d7982939ad549ee69b86696642239c5"
  },
  "parentSource": {
    "bytes": 16044,
    "sha256": "d6294f211e80136effb925201c414dc5b37c96ffda5f01a1bdf2cebb04928a70",
    "git_blob": "a21b445d2f477c6c1cb1427104c43940441ccd92"
  },
  "parentFull": {
    "bytes": 467131,
    "sha256": "e35e6f123ea7639f9c489d23ad9fdb243187a09b01c60343d5e007ce2e45f9fa",
    "git_blob": "4607604b08219585d5bf4b622778bfc1382c1ac5"
  },
  "api": {
    "bytes": 77415,
    "sha256": "e0592fe9cde5e022e535edd5a78aca8fb59ebc5d3642803aee88266d97b43107",
    "git_blob": "920de8df5a74ea2df3ecee7f3b95fcb606bebdc1"
  },
  "inverse": {
    "bytes": 24430,
    "sha256": "f83b0f89c346b5dae83e20045ffb09f6db3bc9b655e46fd94829d08480e80236",
    "git_blob": "708aede7f1ba6f7f06b68d769936478a4031ff77"
  },
  "supply": {
    "bytes": 10857,
    "sha256": "51e054ad8cc3e8a48876023607aaa032d08a95b45b745611462eac59abcc828d",
    "git_blob": "3a9033d248bcfa40f84a41dcd42fe65dddc46e10"
  },
  "generator": {
    "bytes": 1034,
    "sha256": "251eb2693db47ede356d38c9445185e0068e0aac975a02a32ff0cfd303e3b503",
    "git_blob": "6b9c99f87642c157688942fa68c641adcb8d9e96"
  },
  "entry": {
    "bytes": 36121,
    "sha256": "3195b335de731da2048034bbcccc5c2724e024b3a95d56e9421f99c89d926b7a",
    "git_blob": "32e190756b755826b57422246af4c528bd66edca"
  },
  "carry_data": {
    "bytes": 17240,
    "sha256": "f0b4e67d2068806927e6c80373c9cf085024064e5b115baeb0cb9bce7ca40cdd",
    "git_blob": "7aa8babc55711489c5c601e3e0577df55b1c5c97"
  },
  "older": {
    "bytes": 27015,
    "sha256": "07a8bd95d8c797f9d4d28dfb1c50f345587121e429296b70322bb9455b288c6b",
    "git_blob": "1e2bfce392cdea0673cb878ee0134494905fd8cf"
  },
  "uniform": {
    "bytes": 30726,
    "sha256": "bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64",
    "git_blob": "3adebf78f8b607654fe9d502e7ec8150b0519888"
  },
  "foundation": {
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "authorComplete": {
    "bytes": 879432,
    "sha256": "efe37687d9392ace9892b995c3e98db4b99a0276313fd17aac499bec8af260c9",
    "git_blob": "933f79dd5c932713f7344a2b01fb6f971b7da472"
  },
  "authorReceipt": {
    "bytes": 7469,
    "sha256": "4dae805dd7a15bd4d057524db22196d127096d32f3e8ee21aa16cba81b87f2cf",
    "git_blob": "96baf4278181ceef4a3000ea7f7eaa8cbca84e48"
  },
  "authorChecker": {
    "bytes": 11727,
    "sha256": "097e4cece5805c320d8e0da3a621907150a578380333d5b26ce3389551c8dd11",
    "git_blob": "e669fc6306bc4bbf398f5b2f190f6e74926e17cb"
  },
  "authorChecks": {
    "bytes": 111908,
    "sha256": "16c2a73dbcd189e52397d984b30a148dad1a2ccd0c3e9e8706c5ccfb8e23f4e7",
    "git_blob": "ee5ca100ec210214c8182876b7db7f44e9b8d3f2"
  },
  "authorArgument": {
    "bytes": 3506,
    "sha256": "456548a93eb7320e665a7f269d47d62699f0f588909f20bfcc01f979c559630b",
    "git_blob": "1cf7bd7df3af5b3626cac68e8becbf6dc84b91c2"
  },
  "dependency": {
    "bytes": 2818,
    "sha256": "ff1c23a06abcfbc8d97940a2af087b95edb783dc961078eac397fa229f38289f",
    "git_blob": "1e69886d442357d218d3fc798f6472b0114d684b"
  },
  "parentPeer": {
    "bytes": 278335,
    "sha256": "60ecf0abcabcc25d39150dcad76461b9492b8ee17362c64b1b345da90110a9ae",
    "git_blob": "d8eb4b51a82b7541b38a12ea65301aa62ac6472d"
  },
  "flat": {
    "bytes": 9880,
    "sha256": "af4ddf24440043332472032c3db7263fd06834b3f1a2a4ae622b76fd0f6cd1f0",
    "git_blob": "d1e621f8e26468967dd04bb106a89d064264395f"
  },
  "growing": {
    "bytes": 9046,
    "sha256": "2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55",
    "git_blob": "983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"
  }
};
const FOUNDATION_SPANS=[
  {
    "name": "carry",
    "offset": 18949,
    "body": "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10\n\n/-- The actual result digit in each column. -/"
  },
  {
    "name": "carry_bounded",
    "offset": 19791,
    "body": "theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 := by\n  intro i\n  induction i with\n  | zero => intro _; simp [carry]\n  | succ i ih =>\n    intro hi\n    have hc := ih (by omega)\n    have hqi := hq i (by omega)\n    simp only [carry]\n    omega"
  },
  {
    "name": "Admissible",
    "offset": 58023,
    "body": "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)\n\n/-- The two exact predecessor patterns producing a palindrome next. -/"
  },
  {
    "name": "folded_carry_transition",
    "offset": 46751,
    "body": "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by\n  constructor\n  · rfl\n  · have hind : L - i = (L - 1 - i) + 1 := by omega\n    rw [hind, carry, ← hs i hi]\n\n/-- Without overflow the emitted folded symbol is the sum of the two\ndigits calculated by the forward and backward carry states. -/"
  },
  {
    "name": "next_column_no_overflow",
    "offset": 44622,
    "body": "theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i) := by\n  have hlow := column_equation q i\n  have hhigh := column_equation q (L - 1 - i)\n  have hind : L - 1 - i + 1 = L - i := by omega\n  rw [hind, ← hs i hi] at hhigh\n  simp only [nextColumns, hc, ite_true, columnSum, reflected]\n  omega\n\n/-- Overflow shifts the reflected alignment by one column. The new\nouter pair consists of the low output digit and the appended carry 1. -/"
  }
];
return function review(I){
 const checks=[];
 const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 const text=k=>I[k].body;
 for(const [k,pin] of Object.entries(PINS)){
  ck("input."+k+".whole_identity",eq(H.ident(text(k)),pin));
 }
 const author=JSON.parse(text("authorComplete")),receipt=JSON.parse(text("authorReceipt"));
 ck("author.members.17",author.members.length===17);
 ck("author.complete.receipt",eq(receipt.complete,H.ident(text("authorComplete"))));
 for(const member of author.members){
  ck("author.member."+member.path,eq(H.ident(member.body),member.identity));
  const r=receipt.members.find(x=>x.path===member.path);
  ck("author.receipt."+member.path,!!r&&eq(r.identity,member.identity)&&r.exact===true&&r.standalone_whole_read===true);
 }
 const src=text("source"),ds=scan(src),own=ds.filter(x=>!x.private),by=n=>ds.find(x=>x.name===n);
 const pd=scan(text("parentSource")),parent=n=>pd.find(x=>x.name===n);
 const pub=A(text("public"),P),full=A(text("full"),P),prior=A(text("parentFull"),P);
 const bodies=a=>a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
 ck("own.declarations.10",ds.length===10);
 ck("own.public.5",own.length===5);
 ck("own.definitions.3",own.filter(x=>x.kind==="def").length===3);
 ck("public.count.5_68_3",pub.length===5&&pub.reduce((n,d)=>n+d.args.length,0)===68&&bodies(pub)===3);
 ck("inherited.count.308_2570_171",prior.length===308&&prior.reduce((n,d)=>n+d.args.length,0)===2570&&bodies(prior)===171);
 ck("full.count.313_2638_174",full.length===313&&full.reduce((n,d)=>n+d.args.length,0)===2638&&bodies(full)===174);
 ck("public.unique_queries",new Set(pub.map(x=>x.query)).size===5);
 ck("full.unique_queries",new Set(full.map(x=>x.query)).size===313);
 for(let j=0;j<prior.length;j++){
  for(const field of ["query","binders","type","proof"]){
   ck("inherited."+j+"."+field,full[j][field]===prior[j][field]);
  }
  ck("inherited."+j+".args",eq(full[j].args,prior[j].args));
 }
 for(let j=0;j<own.length;j++){
  const d=own[j],x=pub[j],f=full[prior.length+j];
  ck("public."+d.name+".query",x.query===d.qualified);
  ck("public."+d.name+".binders",x.binders===d.binders);
  ck("public."+d.name+".args",eq(x.args,d.args));
  ck("public."+d.name+".type",norm(x.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  ck("public."+d.name+".proof",x.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  ck("public."+d.name+".namespace",x.opens.includes(d.namespace));
  ck("full."+d.name+".public_block",f.block===x.block&&f.query===x.query);
  ck("full."+d.name+".namespace",f.opens.includes(d.namespace));
 }
 const api=JSON.parse(text("api")),inverse=JSON.parse(text("inverse"));
 for(const d of ds){
  const a=api.all_source_declarations.find(x=>x.name===d.name);
  for(const field of ["qualified","private","kind","header","binders","args","arity","type"]){
   ck("api.all."+d.name+"."+field,!!a&&eq(a[field],d[field]));
  }
  ck("api.all."+d.name+".definition_body",!!a&&(d.kind==="def"?a.definition_body===d.body:a.definition_body===null));
 }
 for(const d of own){
  const a=api.public.find(x=>x.name===d.qualified);
  ck("api.public."+d.name+".header",a?.header===d.header);
  ck("api.public."+d.name+".declaration",a?.source_declaration===d.declaration);
  ck("api.public."+d.name+".body",d.kind==="def"?a?.body===d.body:a?.body===null);
 }
 for(const join of api.parent_joins){
  const d=by(join.name),p=parent(join.parent);
  ck("parent."+join.name+".same_header",d.binders===p.binders&&eq(d.args,p.args));
  ck("parent."+join.name+".full_first",norm(F(d.type)[0].text)===norm("("+p.type+")"));
  ck("parent."+join.name+".metadata",join.binders===d.binders&&eq(join.args,d.args)&&join.parent_result===p.type&&join.result===d.type);
  ck("parent."+join.name+".call_once",(d.body.match(new RegExp("\\b"+join.parent+"\\b","g"))||[]).length===1);
  ck("parent."+join.name+".same_call",norm(d.body).includes(join.parent+" "+p.args.join(" ")));
 }
 ck("generic.24_inputs",by("ten_phase_with_nine_zero_gate").args.length===24);
 ck("history.17_inputs",by("seventeen_fifteen_nine_zero_gate").args.length===17);
 for(const name of ["Cell","actual_ng_cell"]){
  ck("private."+name+".parent_literal",by(name).declaration===parent(name).declaration);
 }
 ck("source.only_parent_import",eq([...P.mask(src).matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenNineDepartureExit"]));
 ck("source.options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 ck("source.no_unsupported_proof",! /\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(P.mask(src).replace(/^#print axioms .+$/gm,"")));
 ck("source.no_unsupported_reserved_binder",! /\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(src)));
 ck("source.no_raw_return_contract",! /\b(?:FirstGReturn|PostReturn)\b/.test(P.mask(src)));
 const sourceQueries=[...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ck("source.own_axiom_query_order",eq(sourceQueries,own.map(x=>x.name)));
 ck("public.own_import",text("public").startsWith("import P196.Direct196Nongrowth.TwoEntryTenNineZeroCarryGate\n"));
 ck("full.own_import",text("full").startsWith("import P196.Direct196Nongrowth.TwoEntryTenNineZeroCarryGate\n"));
 for(const u of api.used_imported_contracts){
  const a=full.find(x=>x.query===u.query);
  ck("api.used."+u.query+".present",!!a);
  ck("api.used."+u.query+".complete_assertion",!!a&&text("full").slice(a.offset,a.offset+u.full_assertion.length)===u.full_assertion);
  ck("api.used."+u.query+".type_args",!!a&&a.type===u.type&&a.binders===u.binders&&eq(a.args,u.args));
  ck("api.used."+u.query+".proof",a?.proof===u.proof);
 }
 const ownerSources=["parentSource","entry","carry_data","older","uniform","flat","growing"];
 let ownerChecked=0;
 for(const key of ownerSources){
  for(const d of scan(text(key)).filter(x=>!x.private)){
   const a=full.find(x=>x.query===d.qualified); if(!a)continue;
   ownerChecked++;
   ck("owner."+d.qualified+".binders",a.binders===d.binders&&eq(a.args,d.args));
   ck("owner."+d.qualified+".full_type_or_body",norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  }
 }
 const entry=scan(text("entry")).find(x=>x.name==="EightEntrySystem");
 const ef=F(entry.body).map(x=>x.text);
 const expected=[
  "8 < L","W = L + 1","SameGrowingCoupledContext W P q h p g",
  "Admissible L a","Admissible W r","Admissible W u","Admissible W v",
  "carry a L = 1","carry r W = 0","carry u W = 0","carry v W = 0",
  "(∀ i, i < W → nextColumns a L i = r i)","(∀ i, i < W → nextColumns r W i = u i)",
  "(∀ i, i < W → nextColumns u W i = v i)","(∀ i, i < W → nextColumns v W i = q i)",
  "EightEntryPorts L W P a r u v q h p g"];
 ck("system.field_arity.16",ef.length===16);
 for(let j=0;j<expected.length;j++)ck("system.field."+j,norm(ef[j])===norm(expected[j]));
 const older=scan(text("older")).find(x=>x.name==="EightSeventeenOlderData");
 const carry=scan(text("carry_data")).find(x=>x.name==="EightSeventeenCarryData");
 ck("old.1.1.carry_data",norm(F(older.body)[0].text)==="(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b)");
 ck("old.1.1.1.system",F(carry.body)[0].text==="EightEntrySystem L W P a r u v q h p g");
 const end=by("seventeen_fifteen_nine_zero_gate").body;
 ck("history.system_extraction",end.includes("have system := old.1.1.1"));
 ck("history.true_16_destructure",norm(end).includes("⟨_large, _width, _ctx, _aa, _ar, au, av, _endA, _endR, endU, endV, _mapA, _mapR, mapU, mapV, _ports⟩"));
 ck("history.same_width_maps",norm(end).includes("au av endU endV mapU mapV room supplied.2"));
 ck("history.center_before_room",end.indexOf("have center := supplied.1.1")<end.indexOf("exact ⟨supplied"));
 ck("history.old_whole_retained",end.includes("refine ⟨retained, ?_⟩")&&end.includes("exact ⟨supplied, refine_supplied_nine_zero_gate"));
 const bridge=by("refine_supplied_nine_zero_gate").body;
 ck("bridge.same_count_existing_exit",bridge.includes("old count positive bounded walk nine"));
 ck("bridge.room_before_physical_call",bridge.indexOf("have nextRoom : s + 1 < W")<bridge.indexOf("nine_uv_zero_ports W"));
 ck("bridge.old_departure_before_ports",bridge.includes("have qZero : q (s + 1) = 0 := departedAt.2.1")&&bridge.includes("have previousEight : q (s - 1) = 8 := departedAt.1.1"));
 ck("bridge.same_last_phase",bridge.includes("walk (count - 1) (by omega)")&&bridge.includes("have keptMiddle := middle"));
 ck("bridge.index_equalities",bridge.includes("i + 2 * (count - 1) = s - 2")&&bridge.includes("i + 2 * (count - 1) + 1 = s - 1"));
 ck("bridge.positive_adjacent",bridge.includes("s - 1 + 1 = s := by dsimp [s]; omega"));
 ck("bridge.original_witness_rewrite",bridge.includes("rw [m0, n0] at state keptMiddle"));
 ck("bridge.entire_previous_first",bridge.includes("⟨sameExit, departedAt, state, keptMiddle, ul, vl,"));
 const local=by("nine_uv_zero_ports").body;
 ck("physical.next_V_before_U",local.indexOf("zero_output_reflected_zero (v (s + 1))")<local.indexOf("have uc :="));
 ck("physical.next_U_uses_actual_next_V",local.includes("rw [uv (s + 1) room, vNext0, uInner0] at ucNext"));
 ck("physical.room_only_coefficient",by("nine_uv_zero_ports").binders.includes("(room : s + 1 < W)")&&!by("nine_uv_zero_ports").binders.includes("s + 2 < W"));
 ck("physical.cuts_reindexed",local.includes("rw [twice] at uNextOut0 vNextOut0 uNextInner0 vNextInner0"));
 ck("zero_helper.actual_binary_ports",by("zero_output_reflected_zero").binders.includes("(cell : Cell x 0 l 0 lo bi)"));
 ck("zero_helper.two_symbolic_cases",by("zero_output_reflected_zero").body.includes("by_cases smallLow : x + l < 10"));
 const gate=by("NineZeroCarryGateData").body;
 ck("gate.parent_first",F(gate)[0].text==="NineDepartureExitData W P q h p g s");
 ck("gate.phase_original_indices",gate.includes("TenCarryPhaseAt W P q h p g u v (s - 2) 0 0")&&gate.includes("TenPhaseMiddleAt W P q h p g u v (s - 1) 0 0"));
 ck("gate.no_Q_inner_reflected_invention",!gate.includes("carry q (W - (s + 2))"));
 const foundation=text("foundation"),fz=P.mask(foundation);
 for(const span of FOUNDATION_SPANS){
  ck("foundation."+span.name+".literal_span",foundation.slice(span.offset,span.offset+span.body.length)===span.body);
  const stack=[];for(const m of fz.slice(0,span.offset).matchAll(/^(namespace|end)(?:\s+([^\s]+))?\s*$/gm)){if(m[1]==="namespace")stack.push(m[2]);else stack.pop();}
  const owner=stack.join("."),qualified=owner+"."+span.name,fulla=full.find(x=>x.query===qualified);
  ck("foundation."+span.name+".owner",owner===(["carry","carry_bounded"].includes(span.name)?"DecimalDigits":"FoldedDecimal"));
  ck("foundation."+span.name+".query",!!fulla);
  if(span.name!=="carry"){
   const d=scan("namespace "+owner+"\n"+span.body+"\nend "+owner)[0];
   ck("foundation."+span.name+".full_binders",fulla.binders===d.binders);
   ck("foundation."+span.name+".full_type",norm(fulla.type)===norm(d.kind==="def"?qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  }else{
   ck("foundation.carry.recursion_source",clean(span.body)==="def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10");
   ck("foundation.carry.full_owner_body",norm(fulla.type)==="DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
  }
 }
 ck("inverse.new_source_literal",inverse.source.before===null&&inverse.source.added_bytes===src);
 ck("inverse.new_public_literal",inverse.public_audit.before===null&&inverse.public_audit.added_bytes===text("public"));
 let forward=text("parentFull");
 const ordered=[...inverse.full_audit.operations].sort((a,b)=>b.offset-a.offset);
 for(let j=0;j<ordered.length;j++){const op=ordered[j];ck("inverse.preimage."+j,forward.slice(op.offset,op.offset+op.old.length)===op.old);forward=forward.slice(0,op.offset)+op.new+forward.slice(op.offset+op.old.length);}
 ck("inverse.forward_bytes",forward===text("full"));
 let backward=forward;
 for(const op of [...ordered].reverse()){ck("inverse.reverse_span."+op.offset,backward.slice(op.offset,op.offset+op.new.length)===op.new);backward=backward.slice(0,op.offset)+op.old+backward.slice(op.offset+op.new.length);}
 ck("inverse.backward_bytes",backward===text("parentFull"));
 for(const [k,key] of [["source","source"],["public","public"],["full","full"]])ck("inverse.selection."+k,eq(inverse.selected[k],H.ident(text(key))));
 const gen=Function(text("generator"))()(src,text("parentFull"),text("scanner"),text("auditParser"));
 ck("generator.public_exact",gen.public===text("public"));
 ck("generator.full_exact",gen.full===text("full"));
 const authorKeys=["hash","scanner","auditParser","source","public","full","parentSource","parentFull","api","inverse","supply","generator","entry","carry_data","older","uniform","foundation"];
 const authorInputs=Object.fromEntries(authorKeys.map(k=>[k,I[k]]));
 const reproduced=Function(text("authorChecker"))()(authorInputs);
 ck("author.report_1330",reproduced.summary.passed===1330&&reproduced.summary.total===1330&&reproduced.summary.failed===0);
 ck("author.report_exact_bytes",JSON.stringify(reproduced,null,2)+"\n"===text("authorChecks"));
 const dep=JSON.parse(text("dependency")),peer=JSON.parse(text("parentPeer"));
 ck("dependency.parent_source",eq(dep.direct_import.source,H.ident(text("parentSource"))));
 ck("dependency.parent_peer",dep.direct_import.source_peer.complete===H.ident(text("parentPeer")).git_blob);
 ck("dependency.source_only",dep.no_new_provider_proof===true&&dep.no_transitive_clean_or_native_claim===true);
 ck("scope.no_exclusion",text("authorArgument").includes("does not prove that label or its full zero gate unreachable"));
 ck("scope.no_raw_return_claim",api.raw_scope.includes("no FirstGReturn/PostReturn input"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.q9-zero-gate.independent-source-checks.v1",status:failed.length?"CHANGES_REQUESTED":"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED",
   summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},counts:{source_declarations:10,public:[5,68,3],full:[313,2638,174],inherited:[308,2570,171],owner_contracts_checked:ownerChecked,author_reproduced:1330,author_members:17},
   checks,execution:{lean:0,native:0,provider:0,host:0,ref:0,enumeration:0},scope:"Text, exact source/API/body/inverse/custody checks. No Lean elaboration, axiom-output verification, actual196 exclusion or complete-cone readiness is inferred."};
};
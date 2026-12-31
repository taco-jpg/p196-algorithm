const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const EXPECTED={"SOURCE":{"bytes":17616,"sha256":"0b98b3a225fdd0352361153c0c8e4ea95ebe57d0e11eb02010efca3694438802","git_blob":"511f34168deb01e591acbc213752dc1b4ba9c41b"},"PUBLIC":{"bytes":6018,"sha256":"771c5475bedbdf6fe3c660d86eb7ed2960e9116880b3f41ad460f86d9a38d0fa","git_blob":"d4f3f735799a6d228d49ae377261a36332a32550"},"FULL":{"bytes":473091,"sha256":"80f3e547100ec0dcc0220459458998b5c2d55cd5d99ea7c62a5baa66ff11294e","git_blob":"40924d8e1f4be84b38eb3587f28a67b3c319e9e0"},"API":{"bytes":179989,"sha256":"62c251ebe6de5898d7f5f7924d1261887b73e9bfa51251bcc06f9c5d4a62cdcb","git_blob":"09ca810b110fd3ef745a4a11c8cfcc5a6f787f11"},"INVERSE":{"bytes":39311,"sha256":"6261d3812da84002a34b54b262a85da252ad3288d21e1a2cce34fca9673e2873","git_blob":"bf8e5839932cbab4698fc9c0a7a5807680b99cda"},"SUPPLY":{"bytes":6442,"sha256":"a68ccee8ce50a4b390f320bc80310b9c2dfde43c2a96e61b3dbf2340e0a16653","git_blob":"4e6053a1f7b36ba3965b87351dae23ce532fde75"},"ARGUMENT":{"bytes":5342,"sha256":"560f8179caf971210c8bfc16fac95821535ebe9c44db490646aa33063e5d6ddb","git_blob":"7e546c231e1a89ddbec52f0373e901c00c8ccde8"},"Q9":{"bytes":16044,"sha256":"d6294f211e80136effb925201c414dc5b37c96ffda5f01a1bdf2cebb04928a70","git_blob":"a21b445d2f477c6c1cb1427104c43940441ccd92"},"Q9_FULL":{"bytes":467131,"sha256":"e35e6f123ea7639f9c489d23ad9fdb243187a09b01c60343d5e007ce2e45f9fa","git_blob":"4607604b08219585d5bf4b622778bfc1382c1ac5"},"Q9_API":{"bytes":163379,"sha256":"d7a0e18270e54297a38d9ceda21eee962f29cf8483b8af7f589775159c9b1a3d","git_blob":"9d47c1c9311fb357f5391c238ca58b5e48b79dc1"},"DEP_3adebf78f8b607654fe9d502e7ec8150b0519888":{"bytes":30726,"sha256":"bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64","git_blob":"3adebf78f8b607654fe9d502e7ec8150b0519888"},"DEP_d1e621f8e26468967dd04bb106a89d064264395f":{"bytes":9880,"sha256":"af4ddf24440043332472032c3db7263fd06834b3f1a2a4ae622b76fd0f6cd1f0","git_blob":"d1e621f8e26468967dd04bb106a89d064264395f"},"DEP_75ed7977bdfab85596eac6eb4a307aa35d8e1158":{"bytes":42625,"sha256":"0c77d29c92720d050d87feafac89d748be9cebeeeb9ed50e8c496a1bca7fe090","git_blob":"75ed7977bdfab85596eac6eb4a307aa35d8e1158"},"DEP_983beb610cb2cf73967c15a1d8b698d3b0b2e9ed":{"bytes":9046,"sha256":"2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55","git_blob":"983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"},"DEP_f8d7afec3db857d0bc5847d0442dc0990dee7288":{"bytes":10600,"sha256":"efc5e68970c07bc0e8007ac2ab6d1797ea15f4cd5784dbc1c1fec03f5b13c76c","git_blob":"f8d7afec3db857d0bc5847d0442dc0990dee7288"},"DEP_d3cfb322fc6b8c65551012d1b9de3c2967edb4eb":{"bytes":10635,"sha256":"d09890762b511413b01a8e6ca9007e35cd6e6f11b703e80c60a75036f21776cd","git_blob":"d3cfb322fc6b8c65551012d1b9de3c2967edb4eb"},"DEP_1e2bfce392cdea0673cb878ee0134494905fd8cf":{"bytes":27015,"sha256":"07a8bd95d8c797f9d4d28dfb1c50f345587121e429296b70322bb9455b288c6b","git_blob":"1e2bfce392cdea0673cb878ee0134494905fd8cf"},"DEP_d69310daf476c952e87fba3d1a15b2b35293538a":{"bytes":35961,"sha256":"452c5e7d76a7dd7bbe2a970aa5c1b30c18aaf624c640bd5e7b4d98b9fc5d004c","git_blob":"d69310daf476c952e87fba3d1a15b2b35293538a"},"DEP_a21b445d2f477c6c1cb1427104c43940441ccd92":{"bytes":16044,"sha256":"d6294f211e80136effb925201c414dc5b37c96ffda5f01a1bdf2cebb04928a70","git_blob":"a21b445d2f477c6c1cb1427104c43940441ccd92"},"FOUNDATION":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"AUTHOR_COMPLETE":{"bytes":834654,"sha256":"94cfb45d9da7bf36a755ac29a922b41fc2b145f492e95dd8d235d9a4bb335e7c","git_blob":"add7c4da3eeb2c45c66060492eee0626f4680cf4"},"AUTHOR_RECEIPT":{"bytes":4548,"sha256":"b45d38a11658deeab6fa0f24bea29289fb2f6f7f73f477702642ef64d3a5c7bc","git_blob":"d5596111b967422788fe36f9e99b3ffae9714171"},"Q9_PEER":{"bytes":278335,"sha256":"60ecf0abcabcc25d39150dcad76461b9492b8ee17362c64b1b345da90110a9ae","git_blob":"d8eb4b51a82b7541b38a12ea65301aa62ac6472d"},"AUTHOR_CHECKER":{"bytes":21738,"sha256":"b741d8c994e336caa55a3ed9d00eeeb27de340cc71bb3b315bb40c2908677a08","git_blob":"382d99a4cf2ec5d77166335b737dec55424bf7cb"},"AUTHOR_REPORT":{"bytes":41819,"sha256":"ba0d48584e47f8575efbf57f727883b50090741df0e0dc610f4611721933c8b8","git_blob":"a6a4053f982e9c59ce949733975b884777b6f026"}};

const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
const clean=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
const ds=clean(I.SOURCE),parent=clean(I.Q9),own=n=>{const d=ds.find(d=>d.name===n);if(!d)throw Error("Missing selected "+n);return d;},old=n=>{const d=parent.find(d=>d.name===n);if(!d)throw Error("Missing parent "+n);return d;};
const api=JSON.parse(I.API),iv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY),carrier=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT),peer=JSON.parse(I.Q9_PEER);
const pub=A(I.PUBLIC,P),full=A(I.FULL,P),prior=A(I.Q9_FULL,P);
const counts=xs=>({contracts:xs.length,args:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(x=>/\brfl\b/.test(P.mask(x.proof))||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length});
for(const[k,id]of Object.entries(EXPECTED))ck("identity:"+k,eq(H.ident(I[k]),id));
ck("author:11records",carrier.records.length===11);
for(const m of carrier.records){
 ck("author:body:"+m.path,eq(H.ident(m.body),m.identity));
 const rc=receipt.members.find(x=>x.path===m.path);
 ck("author:receipt:"+m.path,!!rc&&eq(rc.identity,m.identity)&&rc.whole_read_rehashed===true);
}
ck("author:complete",eq(receipt.complete,H.ident(I.AUTHOR_COMPLETE)));
ck("author:selection",eq(carrier.selected,H.ident(I.SOURCE)));
ck("parent-peer:source",eq(peer.selected.source,H.ident(I.Q9)));
ck("parent-peer:audit",eq(peer.selected.full_audit,H.ident(I.Q9_FULL)));
for(const m of peer.members)ck("parent-peer:body:"+m.path,eq(H.ident(m.body),m.identity));
ck("own:inventory",eq(ds.map(d=>d.name),[...api.private,...api.public].sort((a,b)=>a.offset-b.offset).map(d=>d.name)));
ck("public:counts",eq(counts(pub),{contracts:7,args:86,bodies:4}));
ck("full:counts",eq(counts(full),{contracts:315,args:2656,bodies:175}));
ck("parent:counts",eq(counts(prior),{contracts:308,args:2570,bodies:171}));
for(const d of [...api.private,...api.public]){
 const x=own(d.name);
 for(const k of ["header","binders","type","body","declaration"])ck("own:"+d.name+":"+k,norm(x[k])===norm(d[k]));
 ck("own:"+d.name+":args",eq(x.args,d.args)&&x.arity===d.arity);
 ck("own:"+d.name+":owner",x.kind===d.kind&&x.qualified===d.qualified&&d.owner===EXPECTED.SOURCE.git_blob);
}
for(const d of api.used_public){
 const pin=d.source_identity?.git_blob??d.owner,x=clean(I["DEP_"+pin]).find(x=>x.name===d.name);
 if(!x)throw Error("Missing supplier "+d.name);
 for(const k of ["header","binders","type","body","declaration"])ck("supplier:"+d.qualified+":"+k,norm(x[k])===norm(d[k]));
 ck("supplier:"+d.qualified+":args",eq(x.args,d.args)&&x.arity===d.arity);
 const a=full.find(a=>a.query===d.qualified);ck("supplier-audit:"+d.qualified+":present",!!a);
 if(a){ck("supplier-audit:"+d.qualified+":args",eq(a.args,d.args));
 const wanted=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+x.body+")":x.type;
 ck("supplier-audit:"+d.qualified+":result",norm(a.type)===norm(wanted));}
}
for(const d of api.public){
 const x=own(d.name),a=pub.find(a=>a.query===d.qualified),b=full.find(a=>a.query===d.qualified);
 ck("public:"+d.name+":unique",pub.filter(a=>a.query===d.qualified).length===1&&full.filter(a=>a.query===d.qualified).length===1);
 ck("public:"+d.name+":binders",a.binders===x.binders&&eq(a.args,x.args));
 const wanted=x.kind==="def"?x.qualified+" "+x.args.join(" ")+" ↔ ("+x.body+")":x.type;
 ck("public:"+d.name+":full-result",norm(a.type)===norm(wanted));
 ck("public:"+d.name+":exact-call",norm(a.proof)===norm(x.kind==="def"?"exact Iff.rfl":"exact "+x.qualified+" "+x.args.join(" ")));
 ck("public:"+d.name+":full-audit",a.block===b.block);
 ck("public:"+d.name+":namespace-before",a.opens.includes(x.namespace)&&b.opens.includes(x.namespace));
 ck("public:"+d.name+":source-query",I.SOURCE.split("#print axioms "+x.qualified+"\n").length===2);
}
for(let i=0;i<prior.length;i++){
 ck("inherited:"+i+":query",full[i].query===prior[i].query);
 ck("inherited:"+i+":binders-result",full[i].binders===prior[i].binders&&full[i].type===prior[i].type);
 ck("inherited:"+i+":body-call",full[i].proof===prior[i].proof);
}
ck("queries:full-order",eq(full.map(x=>x.query),api.full_query_inventory));
ck("queries:added-order",eq(full.slice(prior.length).map(x=>x.query),api.public.map(x=>x.qualified)));
for(const d of api.copied_private){
 ck("helper:"+d.name+":selected",own(d.name).declaration===d.declaration);
 ck("helper:"+d.name+":parent",old(d.name).declaration===d.declaration);
}
ck("inverse:source",iv.source_creation.added_body===I.SOURCE&&eq(iv.source_creation.after,H.ident(I.SOURCE))&&iv.source_creation.before.bytes===0);
ck("inverse:public",iv.public_creation.added_body===I.PUBLIC&&eq(iv.public_creation.after,H.ident(I.PUBLIC))&&iv.public_creation.before.bytes===0);
ck("inverse:full-forward",I.FULL===iv.full_audit.exact_prefix+I.Q9_FULL+iv.full_audit.exact_suffix);
ck("inverse:full-backward",I.FULL.slice(iv.full_audit.exact_prefix.length,I.FULL.length-iv.full_audit.exact_suffix.length)===I.Q9_FULL);
for(const ad of [iv.middle_adaptation,iv.restriction_adaptation]){
 let f=old(ad.declaration).declaration;
 for(let i=0;i<ad.spans.length;i++){const[a,b]=ad.spans[i];ck("adaptation:"+ad.declaration+":"+i+":unique",f.split(a).length===2);f=f.replace(a,b);}
 ck("adaptation:"+ad.declaration+":forward",f===own(ad.spans[0][1]).declaration);
 let b=f;for(let i=ad.spans.length-1;i>=0;i--){const[x,y]=ad.spans[i];ck("adaptation:"+ad.declaration+":"+i+":back-unique",b.split(y).length===2);b=b.replace(y,x);}
 ck("adaptation:"+ad.declaration+":backward",b===old(ad.declaration).declaration);
}
for(const c of iv.compositions){
 const d=own(c.name),p=old(c.parent);
 ck("composition:"+c.name+":literal-inputs",d.binders===p.binders&&d.binders===c.binders);
 ck("composition:"+c.name+":parent-type",p.type===c.retained_type);
 ck("composition:"+c.name+":parent-first",norm(d.type).startsWith(norm("("+p.type+") ∧")));
 ck("composition:"+c.name+":recorded-type",d.type===c.new_type);
 ck("composition:"+c.name+":once",d.body.split(c.parent+" ").length===2);
}

const ep=own("seventeen_fifteen_eighteen_departure"),generic=own("ten_phase_to_existing_exit_with_eighteen"),restriction=own("ten_phase_eighteen_departure_to_existing_exit"),following=own("eighteen_departure_following"),middle=own("middle_eighteen_departure");
const facts=[
["raw17",ep.arity===17&&eq(ep.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"])],
["generic24",generic.arity===24],["supplied13",restriction.arity===13],
["no-raw-return-witness",!/(FirstGReturn|PostReturn)/.test(ep.binders+" "+ep.type)],
["same-guarded-arm",ep.type.includes("q 6 = 17 → a 6 = 15 →")&&ep.body.includes("intro seventeen fifteen k hk exited before ten")],
["same-old-system",ep.body.includes("have system := old.1.1.1")&&ep.body.includes("system.2.2.1")],
["internal-room",!ep.args.includes("room")&&ep.body.includes("have bound := supplied.1.1")],
["same-k-data",ep.body.includes("retained.2 seventeen fifteen k hk exited before ten")&&ep.body.includes("ctx room supplied.1.2")],
["full-q9-first",ep.body.includes("exact ⟨supplied, refined.2⟩")&&generic.body.includes("exact ⟨retained, refined.2⟩")],
["whole-exit-first",restriction.body.includes("have retained := data")&&restriction.body.includes("refine ⟨retained, ?_⟩")],
["same-last-middle",restriction.body.includes("walk (count - 1)")&&restriction.body.includes("i + 2 * (count - 1) + 1 = s - 1")],
["positive-before-map",restriction.body.indexOf("have spositive : 0 < s")<restriction.body.indexOf("have departure := middle_eighteen_departure")],
["room-before-following",restriction.body.indexOf("have interior : s < j")<restriction.body.indexOf("have following := eighteen_departure_following")],
["same-exit-not-current",restriction.body.includes("have small : g j ≤ 4 := exited.1.1.1")],
["same-before-used",restriction.body.includes("before (s + 1)")&&restriction.body.includes("have exactExit : j = s + 1")],
["no-new-exit-selection",!/(Classical\.choose|Nat\.find|choose|obtain ⟨j)/.test(restriction.body)],
["depart-hp-inlets",middle.body.includes("rw [hp s (by omega), hl, hb] at hc")&&middle.body.includes("rw [pg s (by omega), pl, pb] at pc")],
["departure-full-guard",middle.body.includes("nine_band_step P g (s - 1) ag gend guard")],
["following-full-guard",following.body.includes("nine_band_step P g s ag gend guard")],
["actual-growing-shift",own("actual_growing_eq").body.includes("L - i + 1 = L - (i - 1)")],
["following-previous",following.body.includes("s + 1 - 1 = s")&&following.body.includes("previous, q18, ql1, qb1")],
["whole-low-exit-rebuilt",following.body.includes("low_exit_coupled P h p g (s + 1)")&&following.body.includes("growing_low_exit W P q h p g (s + 1)")],
["outgoing-reindex",following.body.includes("s + 1 + 1 = s + 2")&&following.body.includes("rw [twice] at qCases hout1 hinner0 pout1 pinner1")]
];
for(const[n,v]of facts)ck("physical-scope:"+n,v);
const depart=own("EighteenDepartureAt").body,exit=own("EighteenDepartureExitData").body;
ck("departure:previous8-or17",depart.includes("q (s - 1) = 8")&&depart.includes("q (s - 1) = 17"));
ck("departure:inner-only-bound",depart.includes("carry q (W - (s + 1)) ≤ 1")&&!depart.includes("carry q (W - (s + 1)) ="));
ck("departure:17-14-9",depart.includes("h s = 17 ∧ p s = 14 ∧ g s = 9"));
ck("following:q0-or9",exit.includes("q (s + 1) = 0")&&exit.includes("q (s + 1) = 9"));
ck("following:q0-inner-bound",exit.includes("carry q (W - (s + 2)) ≤ 1"));
ck("following:q9-inner-one",exit.includes("carry q (W - (s + 2)) = 1"));
ck("following:9-9-0",exit.includes("h (s + 1) = 9 ∧ p (s + 1) = 9 ∧ g (s + 1) = 0"));
ck("following:full-low-exit",exit.includes("GrowingCoupledLowExit W P q h p g (s + 1)"));
const locals={EighteenDepartureAt:[],EighteenDepartureExitData:[],EighteenDepartureRestriction:["count"],SeventeenFifteenEighteenPhaseData:["k","n"]},allowed=new Set(["carry","Nat","Prop","EighteenDepartureAt","EighteenDepartureExitData","EighteenDepartureRestriction","GrowingCoupledNineAt","GrowingCoupledLowExit","TenPhaseWalk","TenPhaseExitData","NineDepartureRestriction"]);
for(const[name,ls]of Object.entries(locals)){
 const d=own(name),tokens=[...new Set(P.mask(d.body).match(/[A-Za-z_][A-Za-z_0-9']*/g)??[])];
 ck("bound-identifiers:"+name,tokens.every(x=>d.args.includes(x)||ls.includes(x)||allowed.has(x)));
 for(const a of d.args)ck("definition-use:"+name+":"+a,tokens.includes(a));
}
const masked=P.mask(I.SOURCE);
ck("source:strict-options",masked.includes("set_option autoImplicit false")&&masked.includes("set_option Elab.async false"));
ck("source:only-parent-import",eq(I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNineDepartureExit"]));
ck("source:no-shortcut",!/(\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bby_contra\b|#eval|\bdecide\b)/.test(masked));
ck("source:no-reserved-prefix",!/(?:\(|have |let |intro )prefix\b/.test(masked));
ck("source:core-positive-contradiction",own("eighteen_following_cells").body.includes("have xNine : x = 9 := by\n        apply Classical.byContradiction\n        intro other"));
ck("audit:carry-owner",!P.mask(I.FULL).includes("FoldedDecimal.carry")&&P.mask(I.FULL).includes("DecimalDigits.carry q = (fun n => match n with"));
ck("audit:no-by-contra",!P.mask(I.PUBLIC+"\n"+I.FULL).includes("by_contra"));
for(const p of api.primitive_requests){
 const a=full.find(a=>a.query===p.qualified);ck("primitive:"+p.qualified+":present",!!a);
 if(a){ck("primitive:"+p.qualified+":full-type",norm(a.type)===norm(p.audit.type));ck("primitive:"+p.qualified+":args",eq(a.args,p.audit.args));}
}
ck("foundation:carry-body",I.FOUNDATION.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
ck("foundation:core-contradiction",I.FOUNDATION.includes("apply Classical.byContradiction"));
ck("supply:no-extra-return",supply.raw_endpoint.raw_has_FirstGReturn_or_PostReturn_input===false&&supply.raw_endpoint.args.length===17);
ck("argument:exact-raw-scope",I.ARGUMENT.includes("It adds no raw FirstGReturn or PostReturn premise"));
ck("argument:reuse-credit",I.ARGUMENT.includes("five private physical helpers are copied literally")&&I.ARGUMENT.includes("eighteen_following_small/following_zero_exit"));
ck("argument:no-occurrence-or-constant-bound",I.ARGUMENT.includes("It does not exclude occurrence")&&I.ARGUMENT.includes("bound count by a constant"));
const author=Function("I",I.AUTHOR_CHECKER)(I),authorBody=JSON.stringify(author,null,2)+"\n";
ck("author-reproduction:330",author.passed===330&&author.total===330&&author.failed.length===0);
ck("author-reproduction:exact",authorBody===I.AUTHOR_REPORT);
return {schema:"p196.agent390.q18.independent-checks.v1",status:"DATA_SOURCE_API_ONLY_NOT_LEAN",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),public:counts(pub),full:counts(full),author_reproduced:{passed:author.passed,total:author.total,byte_exact:authorBody===I.AUTHOR_REPORT},execution:{native:0,lean:0,provider:0,host:0,ref:0,enumeration:0}};

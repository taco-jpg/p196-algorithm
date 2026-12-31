const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const EXPECTED={"SOURCE":{"bytes":13718,"sha256":"c81f12ddf735fa05c0165ff43a90aef6ea509abef0096d92381c9247eee26301","git_blob":"f8205057b1058096d119e40aa4897aa5d845818c"},"PUBLIC":{"bytes":5380,"sha256":"ba687e042f0ecb16d8bc9ee9b9a162009e856f341a20e23444b61a36e8881fd8","git_blob":"d146083b9bd6b2de398363c73e6c596d13cffa3c"},"FULL":{"bytes":467129,"sha256":"ca2f5be087a0abffc31a66f4e9b7123e69f20da720d3613b190a85e1f3cdd6b6","git_blob":"617cb490db0bec170c30abe054f2d719a6aebe0e"},"API":{"bytes":122802,"sha256":"ef09054d1a6fb02f29093edeea96a791a4e2fdbb7794630a66f149dbf1b46b3a","git_blob":"4cc9c25039e68b69f3f55a010785c1fa4d982e88"},"INVERSE":{"bytes":32877,"sha256":"9ddef2ae82f9056ffa751693818152b68432c5e73a01e7e99ca1eed7ca5b6b68","git_blob":"a70846229b27d4fe1baac7089dd92d28e51b0e87"},"SUPPLY":{"bytes":7929,"sha256":"e4c86455c0316f0bc878937f74d3577e7dd7b956234f6eb8a9a748aa238315a6","git_blob":"cb58e0697530abf97c1c89ce2bb2e5bad5c2dd94"},"ARGUMENT":{"bytes":4312,"sha256":"d6f797963821cb4a8d3660890a3f9b0056643a39e388d12be706d9a14408f6cd","git_blob":"23c608607f02d8c1824a9ad5c377cc08736c2f41"},"PARENT_FULL":{"bytes":461748,"sha256":"7355fda702fdcefce740b6fcbc2d2911e8abec99e4f94bf7adb0348cb21e9fad","git_blob":"a469dfb7d39ad74e3ae23e5e9228b979db68bb8b"},"FOUNDATION":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"UNIFORM":{"bytes":30726,"sha256":"bab092a621cffa7a0c7e2dbae27d451ae7227ad65cd4a01f1de836aa76d2af64","git_blob":"3adebf78f8b607654fe9d502e7ec8150b0519888"},"FLAT":{"bytes":9880,"sha256":"af4ddf24440043332472032c3db7263fd06834b3f1a2a4ae622b76fd0f6cd1f0","git_blob":"d1e621f8e26468967dd04bb106a89d064264395f"},"GROWING":{"bytes":9046,"sha256":"2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55","git_blob":"983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"},"COUPLED":{"bytes":10600,"sha256":"efc5e68970c07bc0e8007ac2ab6d1797ea15f4cd5784dbc1c1fec03f5b13c76c","git_blob":"f8d7afec3db857d0bc5847d0442dc0990dee7288"},"NINE":{"bytes":10635,"sha256":"d09890762b511413b01a8e6ca9007e35cd6e6f11b703e80c60a75036f21776cd","git_blob":"d3cfb322fc6b8c65551012d1b9de3c2967edb4eb"},"OLDER":{"bytes":27015,"sha256":"07a8bd95d8c797f9d4d28dfb1c50f345587121e429296b70322bb9455b288c6b","git_blob":"1e2bfce392cdea0673cb878ee0134494905fd8cf"},"SYSTEM":{"bytes":36121,"sha256":"3195b335de731da2048034bbcccc5c2724e024b3a95d56e9421f99c89d926b7a","git_blob":"32e190756b755826b57422246af4c528bd66edca"},"Q9":{"bytes":16044,"sha256":"d6294f211e80136effb925201c414dc5b37c96ffda5f01a1bdf2cebb04928a70","git_blob":"a21b445d2f477c6c1cb1427104c43940441ccd92"}};

const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
const scan=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
const ds=scan(I.SOURCE),parent=scan(I.UNIFORM),own=n=>{const d=ds.find(d=>d.name===n);if(!d)throw Error("Missing selected "+n);return d;};
const api=JSON.parse(I.API),iv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
const pub=A(I.PUBLIC,P),full=A(I.FULL,P),prior=A(I.PARENT_FULL,P);
const counts=xs=>({contracts:xs.length,args:xs.reduce((n,x)=>n+x.args.length,0),bodies:xs.filter(x=>/\brfl\b/.test(P.mask(x.proof))||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length});
for(const[k,id]of Object.entries(EXPECTED))ck("identity:"+k,eq(H.ident(I[k]),id));
ck("selected:source",eq(api.selected.source,H.ident(I.SOURCE)));
ck("selected:public",eq(api.selected.public_audit,H.ident(I.PUBLIC)));
ck("selected:full",eq(api.selected.full_audit,H.ident(I.FULL)));
ck("inventory:all13",ds.length===13&&eq(ds.map(d=>d.name),[...api.public,...api.private].sort((a,b)=>a.offset-b.offset).map(d=>d.name)));
ck("counts:public6-83-3",eq(counts(pub),{contracts:6,args:83,bodies:3}));
ck("counts:full307-2567-170",eq(counts(full),{contracts:307,args:2567,bodies:170}));
ck("counts:inherited301-2484-167",eq(counts(prior),{contracts:301,args:2484,bodies:167}));
for(const d of [...api.public,...api.private]){
 const a=own(d.name);
 for(const k of ["header","binders","type","body","declaration"])ck("own:"+d.name+":"+k,norm(a[k])===norm(d[k]));
 ck("own:"+d.name+":args",eq(a.args,d.args)&&a.arity===d.arity);
 ck("own:"+d.name+":owner",a.qualified===d.qualified&&eq(d.owner,H.ident(I.SOURCE)));
}
for(const d of api.used_public){
 const s=I[d.input],a=scan(s).find(x=>x.name===d.name);if(!a)throw Error("Missing supplier "+d.name);
 ck("supplier:"+d.qualified+":identity",eq(H.ident(s),d.owner));
 for(const k of ["header","binders","type","body","declaration"])ck("supplier:"+d.qualified+":"+k,norm(a[k])===norm(d[k]));
 ck("supplier:"+d.qualified+":args",eq(a.args,d.args));
 const z=full.find(x=>x.query===d.qualified);ck("supplier-audit:"+d.qualified+":present",!!z);
 if(z){ck("supplier-audit:"+d.qualified+":args",eq(z.args,a.args));
 ck("supplier-audit:"+d.qualified+":result",norm(z.type)===norm(a.kind==="def"?a.qualified+" "+a.args.join(" ")+" ↔ ("+a.body+")":a.type));}
}
for(const d of api.public){
 const a=pub.find(x=>x.query===d.qualified),b=full.find(x=>x.query===d.qualified),s=own(d.name);
 ck("public:"+d.name+":unique",pub.filter(x=>x.query===d.qualified).length===1&&full.filter(x=>x.query===d.qualified).length===1);
 ck("public:"+d.name+":literal-binders",a.binders===s.binders&&eq(a.args,s.args));
 ck("public:"+d.name+":full-result",norm(a.type)===norm(s.kind==="def"?s.qualified+" "+s.args.join(" ")+" ↔ ("+s.body+")":s.type));
 ck("public:"+d.name+":proof-call",norm(a.proof)===norm(s.kind==="def"?"exact Iff.rfl":"exact "+s.qualified+" "+s.args.join(" ")));
 ck("public:"+d.name+":full-byte-match",a.block===b.block);
 ck("public:"+d.name+":namespace-before",a.opens.includes(s.namespace)&&b.opens.includes(s.namespace));
 ck("public:"+d.name+":source-query",I.SOURCE.split("#print axioms "+s.qualified+"\n").length===2);
}
for(let i=0;i<prior.length;i++){
 ck("inherited:"+i+":query",full[i].query===prior[i].query);
 ck("inherited:"+i+":header",full[i].binders===prior[i].binders&&full[i].type===prior[i].type);
 ck("inherited:"+i+":body",full[i].proof===prior[i].proof);
}
ck("queries:exact-order",eq(full.map(x=>x.query),api.full_query_inventory));
ck("queries:new-order",eq(full.slice(prior.length).map(x=>x.query),api.public.map(x=>x.qualified)));
for(const d of api.copied_private){
 ck("copy:"+d.name+":selected",own(d.name).declaration===d.declaration);
 ck("copy:"+d.name+":original",scan(I.Q9).find(x=>x.name===d.name).declaration===d.declaration);
 ck("copy:"+d.name+":owner",eq(d.owner,H.ident(I.Q9)));
}
ck("inverse:source-addition",iv.source_addition.body===I.SOURCE&&iv.source_addition.before.bytes===0&&eq(iv.source_addition.after,H.ident(I.SOURCE)));
ck("inverse:public-addition",iv.public_addition.body===I.PUBLIC&&iv.public_addition.before.bytes===0&&eq(iv.public_addition.after,H.ident(I.PUBLIC)));
ck("inverse:full-forward",I.FULL===iv.full_audit.prefix+I.PARENT_FULL+iv.full_audit.suffix);
ck("inverse:full-reverse",I.FULL.slice(iv.full_audit.prefix.length,I.FULL.length-iv.full_audit.suffix.length)===I.PARENT_FULL);
for(const c of iv.compositions){
 const a=parent.find(d=>d.name===c.parent),b=own(c.selected);
 ck("composition:"+c.selected+":same-inputs",a.binders===b.binders&&a.binders===c.binders);
 ck("composition:"+c.selected+":recorded-parent",a.type===c.old_type);
 ck("composition:"+c.selected+":whole-parent-first",norm(b.type).startsWith(norm("("+a.type+") ∧")));
 ck("composition:"+c.selected+":recorded-result",b.type===c.new_type);
 ck("composition:"+c.selected+":one-call",b.body.split(c.parent+" ").length===2);
}
const endpoint=own("seventeen_fifteen_terminal_departure"),generic=own("ten_phase_to_existing_exit_with_terminal"),terminal=own("ten_phase_terminal_departure_at_existing_exit"),middle=own("middle_terminal_departure"),scalar=own("terminal_departure_cells");
ck("raw:literal17",endpoint.arity===17&&eq(endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]));
ck("generic:24",generic.arity===24);ck("supplied:13",terminal.arity===13);
ck("raw:no-extra-room",!endpoint.args.includes("room")&&endpoint.body.includes("have bound := supplied.1"));
ck("raw:same-context",endpoint.body.includes("have system := old.1.1.1")&&endpoint.body.includes("system.2.2.1"));
ck("raw:same-k",endpoint.body.includes("retained.2 seventeen fifteen k hk exited before ten")&&endpoint.body.includes("ctx room supplied.2"));
ck("raw:no-return-premise",!/(FirstGReturn|PostReturn)/.test(endpoint.binders+" "+endpoint.type));
ck("raw:conditional-existing-arm",endpoint.type.includes("q 6 = 17 → a 6 = 15 →")&&endpoint.body.includes("intro seventeen fifteen k hk exited before ten"));
ck("restriction:whole-data-first",terminal.body.includes("have retained := data")&&terminal.body.includes("refine ⟨retained, ?_⟩"));
ck("restriction:same-count",terminal.body.includes("intro count positive walk terminal")&&terminal.body.includes("walk (count - 1)"));
ck("restriction:last-middle-index",terminal.body.includes("i + 2 * (count - 1) + 1 = j - 1"));
ck("restriction:positive-before-map",terminal.body.indexOf("have jPositive : 0 < j")<terminal.body.indexOf("middle_terminal_departure W P"));
ck("restriction:no-new-selection",!/(Classical\.choose|Nat\.find|least_existing_nat)/.test(terminal.body));
ck("physical:true-shift",own("actual_growing_eq").body.includes("L - i + 1 = L - (i - 1)"));
ck("physical:room-before-map",middle.binders.includes("(room : s < W)")&&middle.body.includes("actual_growing_cell W q s aq qend positive room"));
ck("physical:same-hp-inlets",middle.body.includes("rw [hp s (by omega), hl, hb] at hc")&&middle.body.includes("rw [pg s (by omega), pl, pb] at pc"));
ck("physical:whole-middle-retained",middle.body.includes("have retained := middle")&&middle.body.includes("exact ⟨retained, positive, room, exited, phase, result⟩"));
ck("physical:supplied-low-bound",middle.body.includes("have small : g s ≤ 4 := exited.1.1.1"));
const body=own("TerminalDepartureAt").body;
const clauses=[
"TenPhaseMiddleAt W P q h p g u v (s - 1) m n",
"GrowingCoupledLowExit W P q h p g s",
"q (s - 1) = 8 ∧ carry q s = 0 ∧ carry q (W - (s - 1)) = 0",
"q (s - 1) = 17 ∧ carry q s = 1 ∧ carry q (W - (s - 1)) = 1",
"carry q (s + 1) = q s / 10","carry q (W - s) = q s / 10","carry q (W - (s + 1)) ≤ 1",
"carry h (s + 1) = 1 ∧ carry p (s + 1) = 1",
"p s + 20 = 2 * h s + carry h (P - (s + 1))",
"g s + 20 = 2 * p s + carry p (P - (s + 1))",
"h s = 15 ∧ (q s = 7 ∨ q s = 16)",
"g s = 2 * carry h (P - (s + 1)) + carry p (P - (s + 1))",
"h s = 16 ∧ (q s = 8 ∨ q s = 17)",
"p s = 12 ∧ g s = 4",
"carry h (P - (s + 1)) = 0 ∧ carry p (P - (s + 1)) = 0"
];
clauses.forEach((s,i)=>ck("terminal:correlated-field:"+i,body.includes(s)));
const scalarSpans=["have pAtLeastNine : 9 ≤ p","by_cases nine : p = 9","have pTen : 10 ≤ p","have hLower : 15 ≤ h","have hUpper : h ≤ 16","by_cases lower : x ≤ 8","by_cases nine : x = 9","have qLow : ql = x / 10","have qBack : qb = x / 10"];
scalarSpans.forEach((s,i)=>ck("scalar:symbolic-step:"+i,scalar.body.includes(s)));
const local={TerminalDepartureAt:[],TerminalDepartureRestriction:["count","m","n"],SeventeenFifteenTerminalPhaseData:["k","n"]};
const constants=new Set(["carry","Nat","Prop","TenPhaseMiddleAt","GrowingCoupledLowExit","GrowingCoupledNineAt","TenPhaseWalk","TerminalDepartureAt","TenPhaseExitData","TerminalDepartureRestriction"]);
for(const[n,ls]of Object.entries(local)){
 const d=own(n),tokens=[...new Set(P.mask(d.body).match(/[A-Za-z_][A-Za-z_0-9']*/g)??[])];
 ck("bound-identifiers:"+n,tokens.every(t=>d.args.includes(t)||ls.includes(t)||constants.has(t)));
 for(const a of d.args)ck("parameter-use:"+n+":"+a,tokens.includes(a));
}
const masked=P.mask(I.SOURCE);
ck("syntax:strict-options",masked.includes("set_option autoImplicit false")&&masked.includes("set_option Elab.async false"));
ck("syntax:no-proof-shortcuts",!/(\bsorry\b|\badmit\b|\baxiom\b|\bby_contra\b|\bdecide\b|\bnative_decide\b|#eval)/.test(masked));
ck("syntax:no-reserved-local",!/(?:have|let) (?:prefix|cases)\b/.test(masked));
ck("syntax:single-parent-import",eq(I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]));
ck("audit:carry-owner",!P.mask(I.FULL).includes("FoldedDecimal.carry")&&P.mask(I.FULL).includes("DecimalDigits.carry q ="));
ck("supply:same-selected-count",supply.selected_count_use.new_count_selection===false&&supply.selected_count_use.new_exit_selection===false);
ck("supply:raw17",supply.raw_endpoint.args.length===17&&supply.raw_endpoint.new_caller_room_or_age===false);
for(const p of api.primitive_requests){const a=full.find(x=>x.query===p.qualified);ck("primitive:"+p.name+":present",!!a);if(a){ck("primitive:"+p.name+":full-type",norm(a.type)===norm(p.audit.type));ck("primitive:"+p.name+":args",eq(a.args,p.audit.args));}}
return {schema:"p196.agent390.terminal-departure.source-checks.v1",status:"SOURCE_API_DATA_ONLY_UNCOMPILED",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),public:counts(pub),full:counts(full),execution:{lean:0,native:0,provider:0,host:0,ref:0,enumeration:0}};

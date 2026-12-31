const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();
const PINS={
  "source": {
    "bytes": 8128,
    "sha256": "cbdf97a56dc1f31e91e19b9f44cbeaa926f10b806e705ec0aace68918125c92d",
    "git_blob": "86be156cd511b00eba168620834a0a908b068779"
  },
  "public": {
    "bytes": 3972,
    "sha256": "76f2de622a5439e81b33ad347753d465f54132a68bd044e43acb123f94d8ae61",
    "git_blob": "e475310a6af3a68658bc4d5c5781cbf2320753ab"
  },
  "full": {
    "bytes": 475911,
    "sha256": "56672a0298e68184867a37df6c5f44b433059cde9191cbb4cad5e861871334fa",
    "git_blob": "2dcb35dbbbc2940799740f367953839ef298843e"
  },
  "api": {
    "bytes": 79412,
    "sha256": "872fa018d7ef8b1d032f02d2a8e6231a874f48003e85e306d7e78b1f4269f413",
    "git_blob": "5fd5c789c288627be8ce4587bbcaec1b30d95929"
  },
  "inverse": {
    "bytes": 21343,
    "sha256": "6af2502174e547b7cfb2ec87ede0af1835123bf6565437ec5d33d1c0283dee71",
    "git_blob": "affc9a44fa30e899651f6b8b03751d5c431e0dd1"
  },
  "supply": {
    "bytes": 6284,
    "sha256": "7483779619d8686684e2d1d988cfc81a05c2f661a047364128fed67639c4f9dc",
    "git_blob": "b484a654a430b6ce393d35fac191c4dcab3e392a"
  },
  "generator": {
    "bytes": 1034,
    "sha256": "cd4eb777bb7c842049774b633ba79192d0d2b4ad28442425755414bd57ad9f2d",
    "git_blob": "a0c31b740036fe44c011f575d4bdf4d4b1e0d586"
  },
  "parentSource": {
    "bytes": 10754,
    "sha256": "6f043007c6ada899b88cc912cb644c27b4a9b82de2c1c438122f76b1b9b35dd4",
    "git_blob": "45a7aada810b9bd07645d967bbfbff56f4ec96a8"
  },
  "parentPublic": {
    "bytes": 4660,
    "sha256": "27ef92f89e2eb2dad17d5ac6e0a3a7025c429d699c834ecb381f8806be8e1e74",
    "git_blob": "5568bc0e56b670124dc7f44c9430700e261fe7f4"
  },
  "parentFull": {
    "bytes": 471865,
    "sha256": "0ebb587f0bf4290fa1eda0dbdfa75ecee1aef7b07d9a1ca1aec3155fac33a57b",
    "git_blob": "67cdeb859d7982939ad549ee69b86696642239c5"
  },
  "parentGenerator": {
    "bytes": 1034,
    "sha256": "251eb2693db47ede356d38c9445185e0068e0aac975a02a32ff0cfd303e3b503",
    "git_blob": "6b9c99f87642c157688942fa68c641adcb8d9e96"
  },
  "parentAPI": {
    "bytes": 77415,
    "sha256": "e0592fe9cde5e022e535edd5a78aca8fb59ebc5d3642803aee88266d97b43107",
    "git_blob": "920de8df5a74ea2df3ecee7f3b95fcb606bebdc1"
  },
  "parentPeer": {
    "bytes": 304882,
    "sha256": "53b8615dc17821181b56af3e16a29276e80f1ad17c6bfb7d857137ca7090fb2d",
    "git_blob": "9962bd413bd7e44fa0938aa7e25e86b8db1fe117"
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
  }
};
return function check(I){
 const checks=[];const ck=(label,pass)=>checks.push({label,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const text=k=>I[k].body,clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
 for(const [key,id]of Object.entries(PINS))ck("identity."+key,eq(H.ident(text(key)),id));
 const ds=scan(text("source")),own=ds.filter(d=>!d.private),pd=scan(text("parentSource"));
 const by=n=>ds.find(d=>d.name===n),par=n=>pd.find(d=>d.name===n);
 const pub=A(text("public"),P),full=A(text("full"),P),prior=A(text("parentFull"),P);
 const bodyCount=a=>a.filter(x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length;
 const count=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),bodyCount(a)];
 ck("own.public4",own.length===4);ck("own.all9",ds.length===9);
 ck("public4_47_3",eq(count(pub),[4,47,3]));
 ck("parent313_2638_174",eq(count(prior),[313,2638,174]));
 ck("full317_2685_177",eq(count(full),[317,2685,177]));
 ck("full_unique_queries",new Set(full.map(x=>x.query)).size===317);
 for(let j=0;j<prior.length;j++){
  for(const field of ["query","binders","type","proof"])ck("parent."+j+"."+field,prior[j][field]===full[j][field]);
  ck("parent."+j+".args",eq(prior[j].args,full[j].args));
 }
 for(let j=0;j<own.length;j++){
  const d=own[j],a=pub[j],b=full[prior.length+j];
  ck("public."+d.name+".query",a.query===d.qualified);
  ck("public."+d.name+".binders",a.binders===d.binders);
  ck("public."+d.name+".args",eq(a.args,d.args));
  ck("public."+d.name+".type",norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  ck("public."+d.name+".proof",a.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
  ck("public."+d.name+".namespace",a.opens.includes(d.namespace));
  ck("full."+d.name+".public",a.block===b.block&&a.query===b.query);
  ck("full."+d.name+".namespace",b.opens.includes(d.namespace));
 }
 const api=JSON.parse(text("api")),inverse=JSON.parse(text("inverse")),supply=JSON.parse(text("supply"));
 for(const d of ds){
  const a=api.all_source_declarations.find(x=>x.name===d.name);
  for(const field of ["qualified","private","kind","header","binders","args","arity","type"])ck("api."+d.name+"."+field,!!a&&eq(a[field],d[field]));
  ck("api."+d.name+".definition",d.kind==="def"?a?.definition_body===d.body:a?.definition_body===null);
 }
 for(const d of own){
  const a=api.public.find(x=>x.name===d.qualified);
  ck("api.public."+d.name+".declaration",a?.source_declaration===d.declaration);
  ck("api.public."+d.name+".body",d.kind==="def"?a?.body===d.body:a?.body===null);
 }
 const theorem=by("seventeen_fifteen_nine_r_gate"),parent=par("seventeen_fifteen_nine_zero_gate");
 ck("history.same17",theorem.binders===parent.binders&&eq(theorem.args,parent.args)&&theorem.args.length===17);
 ck("history.whole_parent_first",norm(F(theorem.type)[0].text)===norm("("+parent.type+")"));
 ck("api.history_exact",api.parent_join.binders===theorem.binders&&api.parent_join.parent_result===parent.type&&api.parent_join.result===theorem.type);
 ck("history.parent_called_once",(theorem.body.match(/\bseventeen_fifteen_nine_zero_gate\b/g)||[]).length===1);
 ck("history.same_parent_arguments",norm(theorem.body).includes(parent.name+" "+parent.args.join(" ")));
 for(const n of ["Cell","actual_ng_cell"])ck("donor."+n+".literal",by(n).declaration===par(n).declaration);
 for(const d of api.copied_private_declarations)ck("donor."+d.name+".API",d.declaration===par(d.name).declaration&&eq(d.source,I.parentSource.identity));
 for(const u of api.used_imported_contracts){
  const a=full.find(x=>x.query===u.query);
  ck("used."+u.query+".present",!!a);
  ck("used."+u.query+".literal_span",!!a&&text("full").slice(a.offset,a.offset+u.full_assertion.length)===u.full_assertion);
  ck("used."+u.query+".type",!!a&&a.type===u.type&&a.binders===u.binders&&eq(a.args,u.args));
  ck("used."+u.query+".proof",a?.proof===u.proof);
 }
 let ownerChecked=0;
 for(const key of ["parentSource","entry","carry_data","older","uniform"]){
  for(const d of scan(text(key)).filter(d=>!d.private)){
   const a=full.find(x=>x.query===d.qualified);if(!a)continue;ownerChecked++;
   ck("owner."+d.qualified+".arguments",d.binders===a.binders&&eq(d.args,a.args));
   ck("owner."+d.qualified+".type_body",norm(a.type)===norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type));
  }
 }
 const fields=F(scan(text("entry")).find(x=>x.name==="EightEntrySystem").body).map(x=>x.text);
 ck("supply.system16",fields.length===16);
 for(const [field,expected]of [[4,"Admissible W r"],[8,"carry r W = 0"],[12,"(∀ i, i < W → nextColumns r W i = u i)"]])ck("supply.field."+field,norm(fields[field])===norm(expected));
 ck("supply.field_numbers",supply.actual_system_path.admissible_R_field===5&&supply.actual_system_path.nongrowing_R_terminal_field===9&&supply.actual_system_path.R_to_U_full_map_field===13);
 const older=scan(text("older")).find(x=>x.name==="EightSeventeenOlderData");
 const carry=scan(text("carry_data")).find(x=>x.name==="EightSeventeenCarryData");
 ck("supply.old.1.1",norm(F(older.body)[0].text)==="(EightSeventeenCarryData L W P a r u v q h p g b ∧ EightSeventeenBPorts L a b)");
 ck("supply.old.1.1.1",F(carry.body)[0].text==="EightEntrySystem L W P a r u v q h p g");
 ck("supply.same_system_extraction",theorem.body.includes("have system := old.1.1.1"));
 ck("supply.same16_pattern",norm(theorem.body).includes("⟨_large, _width, _ctx, _aa, ar, _au, _av, _endA, endR, _endU, _endV, _mapA, mapR, _mapU, _mapV, _ports⟩"));
 ck("supply.original_center_path",theorem.body.includes("have center := supplied.1.1.1"));
 ck("supply.actual_R_call",theorem.body.includes("ar endR mapR room supplied.2"));
 ck("supply.old_result_first",theorem.body.includes("refine ⟨retained, ?_⟩")&&theorem.body.includes("exact ⟨supplied,"));
 const bridge=by("refine_supplied_nine_r_gate");
 ck("bridge.same_restriction",bridge.body.includes("old count positive bounded walk nine"));
 ck("bridge.same_exit_room_before_call",bridge.body.indexOf("have nextRoom : i + 2 * count + 1 < W")<bridge.body.indexOf("actual_nine_zero_r_incoming W"));
 ck("bridge.same_count_and_gate",norm(bridge.body).includes("(i + 2 * count) hr cr ru nextRoom gate"));
 const actual=by("actual_nine_zero_r_incoming");
 const gateFields=F(par("NineZeroCarryGateData").body).map(x=>x.text);
 ck("gate.actual19",gateFields.length===19);
 ck("gate.U2_field6",gateFields[5]==="u s = 2");
 ck("gate.U0_field14",gateFields[13]==="u (s + 1) = 0");
 const pat=/rcases gate with\s*⟨([\s\S]*?)⟩/.exec(actual.body);
 const labels=pat?.[1].split(",").map(x=>x.trim());
 ck("gate.destructure19",labels?.length===19);
 ck("gate.U2_label",labels?.[5]==="u2");ck("gate.U0_label",labels?.[13]==="uNext0");
 ck("gate.kept_entire",actual.body.includes("have kept := gate")&&actual.body.includes("exact ⟨kept, profiles⟩"));
 ck("actual.first_map",actual.body.includes("actual_ng_cell W r s hr cr (by omega)")&&actual.body.includes("rw [ru s (by omega), u2] at cellX"));
 ck("actual.following_map",actual.body.includes("actual_ng_cell W r (s + 1) hr cr room")&&actual.body.includes("rw [ru (s + 1) room, uNext0] at cellY"));
 ck("actual.shared_index",actual.body.includes("have adjacent : s + 1 + 1 = s + 2 := by omega")&&actual.body.includes("rw [adjacent] at cellY"));
 ck("actual.all_same_R_ports",norm(actual.body).includes("two_r_cells (r s) (r (s + 1)) (carry r s) (carry r (W - s)) (carry r (s + 1)) (carry r (W - (s + 1))) (carry r (s + 2)) (carry r (W - (s + 2))) cellX cellY"));
 ck("actual.room_only_succ",actual.binders.includes("(room : s + 1 < W)")&&!actual.binders.includes("s + 2 < W"));
 const scalar=by("two_r_cells");
 ck("scalar.complete_two_cells",scalar.binders.includes("(cellX : Cell x 2 a b c d)")&&scalar.binders.includes("(cellY : Cell y 0 c d e f)"));
 for(const line of ["have ad : a = d := by omega","have cf : c = f := by omega","have bc : b = c := by","have ed : e = d := by","have xeq : x + d = 1 + 10 * c := by omega","have yeq : y + c = 10 * d := by omega"])ck("scalar."+line,scalar.body.includes(line));
 const profiles=[[1,0,0,0,0,0,0,0],[10,9,1,1,1,1,1,1],[0,10,1,0,0,1,1,0]],variables=["x","y","a","b","c","d","e","f"];
 const scalarExpected=profiles.map(row=>"("+variables.map((v,i)=>v+" = "+row[i]).join(" ∧ ")+")").join(" ∨ ");
 ck("scalar.three_full_profiles",norm(scalar.type)===scalarExpected);
 ck("scalar.no_case_enumerator",! /interval_cases|decide|native_decide|List\.range/.test(scalar.body));
 ck("scalar.binary_symbolic_split",scalar.body.includes("by_cases c0 : c = 0")&&scalar.body.includes("by_cases d0 : d = 0"));
 ck("supply.profiles_exact",eq(supply.profiles.retained,profiles));
 const terms=["r s","r (s + 1)","carry r s","carry r (W - s)","carry r (s + 1)","carry r (W - (s + 1))","carry r (s + 2)","carry r (W - (s + 2))"];
 const physExpected="NineZeroCarryGateData W P q h p g u v s ∧ ("+profiles.map(row=>"("+terms.map((v,i)=>v+" = "+row[i]).join(" ∧ ")+")").join(" ∨ ")+")";
 ck("physical.full_correlated_profiles",norm(by("NineZeroRIncomingData").body)===physExpected);
 ck("physical.original_gate_first",F(by("NineZeroRIncomingData").body)[0].text==="NineZeroCarryGateData W P q h p g u v s");
 const raw=P.mask(text("source"));
 ck("source.import_single_parent",eq([...raw.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenNineZeroCarryGate"]));
 ck("source.options",raw.includes("set_option autoImplicit false")&&raw.includes("set_option Elab.async false"));
 ck("source.no_unsupported_core",! /\b(?:by_contra|sorry|admit|axiom|native_decide|unsafe)\b/.test(raw.replace(/^#print axioms .+$/gm,"")));
 ck("source.no_reserved_prefix",! /\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(raw));
 ck("source.no_raw_firstreturn_postreturn",! /\b(?:FirstGReturn|PostReturn)\b/.test(raw));
 ck("source.axiom_query_order",eq([...text("source").matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),own.map(x=>x.name)));
 ck("inverse.new_source",inverse.source.before===null&&inverse.source.added_bytes===text("source"));
 ck("inverse.new_public",inverse.public_audit.before===null&&inverse.public_audit.added_bytes===text("public"));
 const apply=(body,ops,reverse=false)=>{
  const ordered=[...ops].sort((a,b)=>b.offset-a.offset);
  if(reverse)ordered.reverse();
  for(const op of ordered){const old=reverse?op.new:op.old,nw=reverse?op.old:op.new;if(body.slice(op.offset,op.offset+old.length)!==old)throw Error("Inverse preimage");body=body.slice(0,op.offset)+nw+body.slice(op.offset+old.length);}
  return body;
 };
 ck("inverse.full_forward",apply(text("parentFull"),inverse.full_audit.operations)===text("full"));
 ck("inverse.full_backward",apply(text("full"),inverse.full_audit.operations,true)===text("parentFull"));
 ck("inverse.generator_forward",apply(text("parentGenerator"),inverse.audit_generator.operations)===text("generator"));
 ck("inverse.generator_backward",apply(text("generator"),inverse.audit_generator.operations,true)===text("parentGenerator"));
 const generated=Function(text("generator"))()(text("source"),text("parentFull"),text("scanner"),text("auditParser"));
 ck("generator.public_exact",generated.public===text("public"));
 ck("generator.full_exact",generated.full===text("full"));
 ck("generator.own_namespace_before_examples",generated.public.indexOf("open "+ds[0].namespace)<generated.public.indexOf("example"));
 const peer=JSON.parse(text("parentPeer"));
 ck("parent_peer.exact_source",eq(peer.selected.source,I.parentSource.identity));
 ck("parent_peer.exact_full",eq(peer.selected.full_audit,I.parentFull.identity));
 ck("parent_peer.sourceonly",peer.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.q9-r-incoming.source-DATA-checks.v1",status:failed.length?"SOURCE_CHECKS_BLOCKED":"SOURCE_ONLY_UNCOMPILED",
  summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},
  counts:{public:count(pub),full:count(full),inherited:count(prior),source_declarations:ds.length,imported_contracts:api.used_imported_contracts.length,actual_owner_contracts:ownerChecked},
  checks,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0},scope:"Source/API/body/identity/inverse/supply comparisons only. No Lean elaboration or actual profile occurrence/exclusion."};
};
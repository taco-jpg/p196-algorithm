function reviewTenth(I){
 const {H,P}=Function("const H=Function(\"\\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\\\"0\\\")).join(\\\"\\\")}\\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}, identBytes:b=>{if(!Array.isArray(b)||b.some(x=>!Number.isInteger(x)||x<0||x>255))throw Error(\\\"Invalid byte array\\\");return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}};\\n\")();\nconst P=Function(\"\\nfunction decl(s,n){\\n const name=n.replace(/[.*+?^${}()|[\\\\]\\\\\\\\]/g,\\\"\\\\\\\\$&\\\");\\n const m=new RegExp(\\\"^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) \\\"+name+\\\"(?=[\\\\\\\\s(:{])\\\",\\\"m\\\").exec(s);\\n if(!m)return null;\\n const tail=s.slice(m.index+m[0].length);\\n const e=/\\\\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\\\\n#print |\\\\nend(?:\\\\s|$)/.exec(tail);\\n return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();\\n}\\nfunction scanLean(text){\\n let out=\\\"\\\",i=0,block=0,str=false;\\n while(i<text.length){\\n  if(block){if(text.slice(i,i+2)===\\\"/-\\\"){block++;i+=2;}else if(text.slice(i,i+2)===\\\"-/\\\"){block--;i+=2;}else{out+=text[i]===\\\"\\\\n\\\"?\\\"\\\\n\\\":\\\" \\\";i++;}continue;}\\n  if(str){if(text[i]===\\\"\\\\\\\\\\\"&&i+1<text.length){out+=\\\"  \\\";i+=2;continue;}if(text[i]==='\\\"')str=false;out+=\\\" \\\";i++;continue;}\\n  if(text.slice(i,i+2)===\\\"/-\\\"){block=1;out+=\\\"  \\\";i+=2;continue;}\\n  if(text.slice(i,i+2)===\\\"--\\\"){while(i<text.length&&text[i]!==\\\"\\\\n\\\"){out+=\\\" \\\";i++;}continue;}\\n  if(text[i]==='\\\"'){str=true;out+=\\\" \\\";i++;continue;}\\n  out+=text[i++];\\n }\\n return out;\\n}\\nfunction binderArgs(binders){\\n const s=scanLean(binders),ans=[];let i=0;\\n while(i<s.length){\\n  if(/\\\\s/.test(s[i])){i++;continue;}\\n  if(!\\\"([{\\\".includes(s[i]))throw Error(\\\"unexpected binder \\\"+s.slice(i,i+40));\\n  const start=i,stack=[s[i]];i++;let colon=-1;\\n  while(i<s.length&&stack.length){const c=s[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c)){const t=stack.pop();if(\\\"([{\\\".indexOf(t)!==\\\")]}\\\".indexOf(c))throw Error(\\\"mismatched binder\\\");}else if(c===\\\":\\\"&&stack.length===1&&colon<0)colon=i;i++;}\\n  if(stack.length)throw Error(\\\"unterminated binder\\\");\\n  if(colon<0)throw Error(\\\"binder without type\\\");\\n  ans.push(...s.slice(start+1,colon).trim().split(/\\\\s+/));\\n }\\n return ans;\\n}\\nfunction balanced(s){\\n s=scanLean(s);const stack=[];\\n for(const c of s){if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c)){if(!stack.length||\\\"([{\\\".indexOf(stack.pop())!==\\\")]}\\\".indexOf(c))return false;}}\\n return !stack.length;\\n}\\nfunction topAssign(s){\\n const t=scanLean(s),stack=[];\\n for(let i=0;i<t.length-1;i++){const c=t[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===\\\":=\\\")return i;}\\n return -1;\\n}\\nfunction examples(audit){\\n const starts=[...audit.matchAll(/^example\\\\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());\\n}\\n\\nfunction trimOwnerDecl(s,n){\\n const d=decl(s,n); if(!d)throw Error(\\\"missing declaration \\\"+n);\\n const e=d.indexOf(\\\"\\\\n\\\\n/--\\\"); return (e<0?d:d.slice(0,e)).trim();\\n}\\nfunction topColon(s){\\n const t=scanLean(s),stack=[];\\n for(let i=0;i<t.length;i++){const c=t[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c))stack.pop();else if(!stack.length&&c===\\\":\\\"&&t[i+1]!==\\\"=\\\")return i;}\\n return -1;\\n}\\nfunction apiDecl(s,n,owner,kindOverride){\\n const d=trimOwnerDecl(s,n),start=s.indexOf(d);\\n if(start<0)throw Error(\\\"nonliteral declaration \\\"+n);\\n const ns=[...s.slice(0,start).matchAll(/^namespace\\\\s+([^\\\\n]+)$/gm)].at(-1)?.[1].trim()||\\\"\\\";\\n const kind=kindOverride||(/^(?:private )?(\\\\w+)/.exec(d)?.[1]);\\n let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();\\n if(kind===\\\"structure\\\")header=d.slice(0,d.indexOf(\\\" where\\\")).trim();\\n if(n===\\\"carry\\\")header=\\\"def carry (q : Nat → Nat) : Nat → Nat\\\";\\n const rest=header.replace(new RegExp(\\\"^(?:private )?(?:def|theorem|structure)\\\\\\\\s+\\\"+n+\\\"\\\\\\\\b\\\"),\\\"\\\").trim();\\n const c=topColon(rest);if(c<0)throw Error(\\\"missing type colon \\\"+n);\\n const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);\\n const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);\\n return {name:n,qualified:ns+\\\".\\\"+n,namespace:ns,kind,header,binders,type,args,arity:args.length,\\n  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};\\n}\\nfunction publicExample(d){\\n if(d.kind===\\\"theorem\\\")return d.header.replace(new RegExp(\\\"^theorem\\\\\\\\s+\\\"+d.name+\\\"\\\\\\\\b\\\"),\\\"example\\\")+\\\" := by\\\\n  exact \\\"+d.qualified+\\\" \\\"+d.args.join(\\\" \\\");\\n const op=d.type===\\\"Prop\\\"?\\\"↔\\\":\\\"=\\\";\\n return \\\"example \\\"+d.binders+\\\" :\\\\n    \\\"+d.qualified+\\\" \\\"+d.args.join(\\\" \\\")+\\\" \\\"+op+\\\"\\\\n    (\\\"+d.body+\\\") := by\\\\n  exact \\\"+(op===\\\"↔\\\"?\\\"Iff.rfl\\\":\\\"rfl\\\");\\n}\\n\\n\\n\\nfunction combine(list){let all=[];const bods=list.map(b=>{all.push(...[...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]));return b.replace(/^import .+\\\\n/gm,\\\"\\\").replace(/^\\\\n+/,\\\"\\\")});return [...new Set(all)].map(x=>\\\"import \\\"+x).join(\\\"\\\\n\\\")+\\\"\\\\n\\\\n\\\"+bods.join(\\\"\\\\n\\\");}\\n\\nfunction assertionBlocks(s){\\n const starts=[...s.matchAll(/^example\\\\b/gm)].map(m=>m.index);\\n return starts.map((p,i)=>{\\n  let b=s.slice(p,starts[i+1]??s.length);\\n  const e=/\\\\n(?:#print\\\\b|open\\\\b|set_option\\\\b|namespace\\\\b|end\\\\b)/.exec(b);\\n  if(e)b=b.slice(0,e.index);\\n  return b.trim();\\n });\\n}\\n\\nreturn {apiDecl,publicExample,scanLean,assertionBlocks,binderArgs,topColon};\")();\n\nreturn {H,P};")();
function outerFields(s){
 const x=P.scanLean(s);let depth=0,at=0,out=[];
 for(let i=0;i<x.length;i++){
  const c=x[i];if(c==="("||c==="["||c==="{")depth++;
  if(c===")"||c==="]"||c==="}")depth--;
  if(depth===0&&c==="∧"){
   if(/^(?:∀|∃)/u.test(x.slice(at).trimStart())){out.push(x.slice(at).trim());return out;}
   out.push(x.slice(at,i).trim());at=i+1;
  }
 }
 out.push(x.slice(at).trim());return out;
}

 const rows=[],raw=k=>I[k].body,norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const short=x=>{const s=typeof x==="string"?x:JSON.stringify(x);return s.length>220?{identity:H.ident(s),kind:typeof x}:x;};
 const eq=(name,a,b)=>rows.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:short(a),expected:short(b)});
 const yes=(name,p)=>eq(name,!!p,true);
 const clean=d=>({...d,declaration:d.declaration.slice(0,P.scanLean(d.declaration).trimEnd().length).trimEnd()});
 const decl=(key,name)=>clean(P.apiDecl(raw(key),name,I[key].identity.git_blob));
 for(const [k,v]of Object.entries(I)){eq("whole input identity "+k,H.ident(v.body),v.identity);yes("whole input readback "+k,v.whole_readback);}
 const ownNames=["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","zero_growing_output","zero_growing_guard","tenth_hp","thirteen_previous_q","tenth_upstream","SeventeenHighZeroTenthData","same_seventeen_tenth_return"];
 const own=ownNames.map(n=>decl("source",n)),api=JSON.parse(raw("api")),inv=JSON.parse(raw("inverse")),supply=JSON.parse(raw("supply")),get=n=>own.find(d=>d.name===n);
 const parsedNames=[...P.scanLean(raw("source")).matchAll(/^(?:private\s+)?(?:def|theorem)\s+(\w+)/gm)].map(m=>m[1]);
 eq("all declaration names",parsedNames,ownNames);
 eq("private declaration count",[...P.scanLean(raw("source")).matchAll(/^private\s+(?:def|theorem)\s/gm)].length,10);
 eq("public names",ownNames.slice(10),["SeventeenHighZeroTenthData","same_seventeen_tenth_return"]);
 eq("single source import",[...raw("source").matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenNinthReturn"]);
 eq("source options",[...raw("source").matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 yes("no unproved or native declarations",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(P.scanLean(raw("source"))));
 yes("no warning suppression",!/set_option\s+(?:linter|warningAsError)/.test(P.scanLean(raw("source"))));
 for(const d of own){
  const a=api.own.find(x=>x.name===d.name);yes("API owns "+d.name,!!a);
  if(a)for(const k of ["kind","qualified","header","binders","args","arity","type","body","declaration"]){
   const av=k==="declaration"?a[k].slice(0,P.scanLean(a[k]).trimEnd().length).trimEnd():a[k];
   eq("own "+d.name+" "+k,typeof d[k]==="string"?norm(d[k]):d[k],typeof av==="string"?norm(av):av);
  }
 }
 const owners={};for(const key of["parentSource","firstOwner","forcedOwner","growingOwner","coupledOwner","bandOwner","entryOwner"])owners[I[key].identity.git_blob]=key;
 eq("used imported count",api.used_imported.length,13);
 for(const a of api.used_imported){
  const key=owners[a.owner.git_blob];yes("import owner "+a.name,!!key);if(!key)continue;
  const d=decl(key,a.name);
  for(const k of["qualified","header","binders","args","arity","type","body","declaration"]){
   const av=k==="declaration"?a[k].slice(0,P.scanLean(a[k]).trimEnd().length).trimEnd():a[k];
   eq("import "+a.name+" "+k,typeof d[k]==="string"?norm(d[k]):d[k],typeof av==="string"?norm(av):av);
  }
 }
 for(const n of["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell"])eq("literal existing cell helper "+n,get(n).declaration,decl("parentSource",n).declaration);
 eq("generalized guard literal proof",get("zero_growing_guard").body,decl("parentSource","zero_following_guard").body);
 yes("actual new successor inlet is parameter",get("zero_growing_guard").binders.includes("(guard : GuardedAlphabet y inlet rb)"));
 yes("prior inlet was one",decl("parentSource","zero_following_guard").binders.includes("(guard : GuardedAlphabet y 1 rb)"));
 const pub=own.slice(10),blocks=P.assertionBlocks(raw("publicAudit"));
 eq("public assertion count",blocks.length,2);
 for(let j=0;j<pub.length;j++)eq("independent explicit full public "+pub[j].name,norm(blocks[j]),norm(P.publicExample(pub[j])));
 function queries(s){return [...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);}
 function count(s){const bs=P.assertionBlocks(s);return {queries:queries(s).length,arguments:bs.reduce((v,b)=>{const t=b.slice(7,b.lastIndexOf(":= by"));return v+P.binderArgs(t.slice(0,P.topColon(t))).length;},0),bodies:bs.filter(b=>/\brfl\b/.test(b.slice(b.lastIndexOf(":= by")))||/by\s+constructor/.test(b)).length};}
 eq("public counts",count(raw("publicAudit")),{queries:2,arguments:26,bodies:1});
 eq("parent counts",count(raw("parentFull")),{queries:285,arguments:2273,bodies:156});
 eq("full counts",count(raw("fullAudit")),{queries:287,arguments:2299,bodies:157});
 eq("public ordered qualified axiom queries",queries(raw("publicAudit")),pub.map(d=>d.qualified));
 eq("full ordered inherited plus own queries",queries(raw("fullAudit")),[...queries(raw("parentFull")),...queries(raw("publicAudit"))]);
 eq("literal inherited full stream plus extension",raw("fullAudit"),inv.full_extension.prefix+raw("parentFull")+inv.full_extension.suffix);
 eq("full before identity",inv.full_extension.before_identity,I.parentFull.identity);
 eq("full after identity",inv.full_extension.after_identity,I.fullAudit.identity);
 const oldBlocks=P.assertionBlocks(raw("parentFull")),newBlocks=P.assertionBlocks(raw("fullAudit"));
 for(let j=0;j<oldBlocks.length;j++)eq("unaltered inherited assertion "+j,newBlocks[j],oldBlocks[j]);
 for(let j=0;j<2;j++)eq("appended full own assertion "+j,norm(newBlocks[285+j]),norm(blocks[j]));
 eq("source creation empty before",inv.source_creation.before,"");eq("source creation exact after",inv.source_creation.after,raw("source"));
 eq("public creation empty before",inv.public_creation.before,"");eq("public creation exact after",inv.public_creation.after,raw("publicAudit"));
 const span=inv.partial_to_selected.span;
 eq("partial exact before span",raw("partial").slice(span.offset,span.offset+span.before.length),span.before);
 const patched=raw("partial").slice(0,span.offset)+span.after+raw("partial").slice(span.offset+span.before.length);
 eq("partial forward inverse",patched,raw("source"));
 eq("partial exact reverse",raw("source").slice(0,span.offset)+span.before+raw("source").slice(span.offset+span.after.length),raw("partial"));
 eq("partial before identity",inv.partial_to_selected.before_identity,I.partial.identity);
 eq("partial selected identity",inv.partial_to_selected.after_identity,I.source.identity);
 let historical=raw("firstFull");
 for(const [j,s]of inv.first_full_to_selected.spans.entries()){eq("first draft unique span "+j,historical.split(s.before).length,2);historical=historical.replace(s.before,s.after);}
 eq("historical first-full to selected",historical,raw("source"));
 for(const [j,s]of [...inv.first_full_to_selected.spans].reverse().entries()){eq("reverse first draft unique span "+j,historical.split(s.after).length,2);historical=historical.replace(s.after,s.before);}
 eq("historical inverse reconstructed first-full",historical,raw("firstFull"));
 const theorem=get("same_seventeen_tenth_return"),parent=decl("parentSource","same_seventeen_ninth_return"),data=get("SeventeenHighZeroTenthData");
 eq("same17 ordered inputs",theorem.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);
 eq("literal original binders",theorem.binders,parent.binders);
 eq("whole original result is first",norm(theorem.type),norm("("+parent.type+") ∧ (q 8 = 9 → g 9 = 0 → SeventeenHighZeroTenthData W P r u v q h p g)"));
 const call="same_seventeen_ninth_return L W P J a r u v q h p g b c e f old";
 eq("same parent call count",theorem.body.split(call).length-1,1);
 yes("retained whole parent first",theorem.body.includes("refine ⟨retained, ?_⟩"));
 eq("supply full parent type",norm(supply.whole_parent_type),norm(parent.type));
 eq("data outer field count",outerFields(data.body).length,23);
 eq("data ordered args",data.args,["W","P","r","u","v","q","h","p","g"]);

 const fields=outerFields(data.body);
 const expected=[
 "10 < W","GuardedRColumn P g 10","carry g 10 = 0","carry g (P - 9) = 0",
 "nextColumns g P 9 = 0","carry (nextColumns g P) 10 = 0","4 ≤ h 10","h 10 ≤ 9",
 "carry h 11 = 0","carry p 11 = 1","p 10 = 2 * h 10 + carry h (P - 11)",
 "g 10 + 19 = 2 * p 10 + carry p (P - 11)",
 "(h 10 = 4 ∨ h 10 = 5 ∨ h 10 = 7 ∨ h 10 = 8 ∨ h 10 = 9)",
 "((q 10 + 4 = h 10 ∧ carry q 11 = 0 ∧ carry q (W - 10) = 0) ∨ (q 10 = h 10 + 5 ∧ carry q 11 = 1 ∧ carry q (W - 10) = 1))",
 "(q 10 = 9 → carry q (W - 11) = 1)","carry r 11 = 1","carry v 11 = 1",
 "((r 10 = 14 ∧ u 10 = 9 ∧ v 10 = 9 ∧ q 10 = 0 ∧ carry r (W - 11) = 0 ∧ carry u 11 = 0 ∧ carry u (W - 11) = 1 ∧ carry v (W - 11) = 1) ∨ (r 10 = 16 ∧ u 10 = 14 ∧ v 10 = 9 ∧ q 10 = 0 ∧ carry r (W - 11) = 1 ∧ carry u 11 = 1 ∧ carry u (W - 11) = 1 ∧ carry v (W - 11) = 1) ∨ (r 10 = 17 ∧ 1 ≤ q 10 ∧ q 10 ≤ 5) ∨ (r 10 = 18 ∧ 9 ≤ q 10 ∧ q 10 ≤ 14))",
 "(g 10 ≤ 4 ∨ g 10 = 9 ∨ (10 ≤ g 10 ∧ g 10 ≤ 13) ∨ g 10 = 18)",
 "(g 10 = 0 ↔ h 10 = 4)",
 "(g 10 = 0 → p 10 = 9 ∧ carry h (P - 11) = 1 ∧ carry p (P - 11) = 1)",
 "(10 ≤ g 10 → carry g 11 = 1 ∧ carry g (P - 10) = 1 ∧ nextColumns g P 10 = g 10 - 9)"
 ];
 for(let j=0;j<expected.length;j++)eq("ordered physical field "+(j+1),norm(fields[j]),norm(expected[j]));
 const tail="∀ returnIndex, FirstGReturn P g 8 returnIndex → FirstGReturn P g 8 returnIndex ∧ 10 ≤ returnIndex ∧ (returnIndex = 10 ↔ g 10 = 10 ∨ g 10 = 11 ∨ g 10 = 12 ∨ g 10 = 13 ∨ g 10 = 18) ∧ (returnIndex = 10 ↔ (h 10 = 7 ∧ (carry h (P - 11) = 1 ∨ carry p (P - 11) = 1)) ∨ h 10 = 8 ∨ h 10 = 9) ∧ (returnIndex ≠ 10 ↔ h 10 = 4 ∨ h 10 = 5 ∨ (h 10 = 7 ∧ carry h (P - 11) = 0 ∧ carry p (P - 11) = 0)) ∧ (returnIndex ≠ 10 → 11 ≤ returnIndex) ∧ (returnIndex = 10 → returnIndex < W)";
 eq("exact SAME supplied return tail",norm(fields[22]),norm(tail));
 for(const [key,name,n]of [["parentSource","SeventeenNinthReturnData",12],["forcedOwner","SeventeenForcedExitEightData",20],["entryOwner","EightEntrySystem",16],["bandOwner","NineLowExit",11],["coupledOwner","SameCoupledContext",9],["firstOwner","FirstGReturn",6]])eq("actual destructure arity "+name,outerFields(decl(key,name).body).length,n);
 const body=theorem.body;
 const required=[
 "intro q89 g90","zeroMode q89 g90","have qn := qNine q89",
 "have ql10 := qn.2.1","have qb9 := qn.2.2.1",
 "have room10 : 10 < W","have widthTen : W = 10 := by omega",
 "have index : W - 10 = 0 := by omega","have zero : carry r 0 = 0 := rfl","rw [index] at rb10",
 "have low8 := exited8.1.1","rw [g90, g80, gl9, gb8] at gc9",
 "(carry g 10) (carry g (P - 9)) (carry g (P - 10)) gc9",
 "change (nextColumns g P 9 + carry (nextColumns g P) 9) / 10 = 0",
 "rw [out9, outLow9] <;> decide","rw [g90, gl10, gb9] at gc10",
 "guarded_r_column P g 10 ag endG guard (by omega)","rw [outLow10] at alphabet",
 "0 (carry (nextColumns g P) (P - 10)) gc10 alphabet",
 "rw [mapH 10 (by omega), hl10, hb10] at hc10",
 "rw [mapP 10 (by omega), pl10, pb10] at pc10",
 "rw [q913, ql10, qb9] at qc10",
 "rw [mapR 10 room10, rl10, rb10] at rc10",
 "rw [mapU 10 room10, ul10, ub10] at uc10",
 "rw [mapV 10 room10, vl10, vb10] at vc10",
 "have previous := returnNine returnIndex first",
 "have alternatives := previous.2.1.mp nine",
 "have afterEight := first.1",
 "simpa only [same] using first.2.2.2.2.1",
 "first.2.2.2.2.2 10 (by omega) later",
 "have one := (gHigh high).1","immediate.trans highHP","exact lowHP.mp small",
 "have small := lowHP.mpr low",
 "refine ⟨first, lower, values, physical, delayed, ?_, ?_⟩"
 ];
 for(const s of required)yes("physical source connection "+s,body.includes(s));
 const roomAt=body.indexOf("have room10 : 10 < W");
 for(const s of["actual_growing_cell P g 10","actual_ng_cell P h 10","actual_ng_cell P p 10","actual_growing_cell W q 10","actual_ng_cell W r 10","actual_ng_cell W u 10","actual_ng_cell W v 10"])yes("intrinsic room precedes "+s,roomAt<body.indexOf(s)&&body.indexOf(s)>0);
 yes("no witness replacement",!/\bClassical\.choose\b|∃\s+(?:returnIndex|a|r|u|v|q|h|p|g|b|c|e|f)\b/.test(P.scanLean(theorem.type+" "+body+" "+data.body)));
 yes("no added Actual declaration",!ownNames.some(n=>/actual196|Actual.*return|theorem196/i.test(n)));
 const peer=JSON.parse(raw("parentPeer")),receipt=JSON.parse(raw("parentPeerReceipt"));
 eq("parent review source",peer.selected.source,I.parentSource.identity);
 eq("parent review public",peer.selected.public,I.parentPublic.identity);
 eq("parent review full",peer.selected.full,I.parentFull.identity);
 eq("parent review status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("parent review receipt decision",receipt.decision,I.parentPeer.identity);
 eq("parent review complete binding",receipt.complete,api.parent_peer.complete);
 for(const [k,v]of Object.entries(api.execution))eq("zero execution "+k,v,0);
 return {schema:"p196.manager365.tenth-return.independent-checks.v1",status:"SOURCE_TEXT_API_SCOPE_ONLY_UNCOMPILED",total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),checks:rows};
}
return reviewTenth;

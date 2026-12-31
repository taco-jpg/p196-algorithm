return function(I){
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

const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const clean=d=>d.declaration.slice(0,P.scanLean(d.declaration).trimEnd().length).trimEnd();
for(const[k,v]of Object.entries(I)){add("whole_input."+k,v.whole_readback===true);add("identity."+k,same(H.ident(v.body),v.identity));}
const api=JSON.parse(I.api.body),inv=JSON.parse(I.inverse.body),supply=JSON.parse(I.supply.body),author=JSON.parse(I.authorReport.body);
const ownNames=["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","following_hp_bounds","zero_following_guard","zero_previous_q","nine_previous_q","reflected_one_output_cap","high_following_hp","high_mode_zero_upstream","SeventeenNinthReturnData","same_seventeen_ninth_return"];
const ds=ownNames.map(n=>P.apiDecl(I.source.body,n,I.source.identity.git_blob)),D=Object.fromEntries(ds.map(d=>[d.name,d]));
const old=P.apiDecl(I.parentSource.body,"same_seventeen_forced_exit_eight",I.parentSource.identity.git_blob),forced=P.apiDecl(I.parentSource.body,"SeventeenForcedExitEightData",I.parentSource.identity.git_blob);
const data=D.SeventeenNinthReturnData,main=D.same_seventeen_ninth_return;
add("declaration_count14",(P.scanLean(I.source.body).match(/^(?:private\s+)?(?:def|theorem)\s+/gm)||[]).length===14);
add("public_only2",(P.scanLean(I.source.body).match(/^(?:def|theorem)\s+/gm)||[]).length===2);
add("module_namespace",main.namespace==="Direct196Nongrowth.TwoEntryTenSeventeenNinthReturn");
for(const d of ds){
 const a=api.own.find(x=>x.name===d.name);add("API.present."+d.name,!!a);if(!a)continue;
 for(const k of ["qualified","namespace","kind","header","binders","type","args","arity"])add("API."+d.name+"."+k,same(d[k],a[k]));
 add("API."+d.name+".whole_declaration",clean(d)===a.declaration);
 add("API."+d.name+".whole_body",norm(d.body)===norm(a.body));
 add("API."+d.name+".privacy",a.private===/^private\b/.test(d.header));
}
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
const pub=P.assertionBlocks(I.publicAudit.body),base=P.assertionBlocks(I.parentFull.body),full=P.assertionBlocks(I.fullAudit.body);
function auditCount(blocks,s){return[queries(s).length,blocks.reduce((n,b)=>{const h=b.slice(0,b.lastIndexOf(":= by"));return n+P.binderArgs(h.slice(7,P.topColon(h))).length;},0),blocks.filter(b=>/\brfl\b/.test(b.slice(b.lastIndexOf(":= by")+5))||/by\s+constructor/.test(b)).length];}
add("inventory.public2_26_1",same(auditCount(pub,I.publicAudit.body),[2,26,1]));
add("inventory.parent283_2247_155",same(auditCount(base,I.parentFull.body),[283,2247,155]));
add("inventory.full285_2273_156",same(auditCount(full,I.fullAudit.body),[285,2273,156]));
add("full.query_order",same(queries(I.fullAudit.body),queries(I.parentFull.body).concat(queries(I.publicAudit.body))));
add("full.unique285",new Set(queries(I.fullAudit.body)).size===285);
add("full.manifest_queries",same(queries(I.fullAudit.body),api.full_query_inventory));
for(let i=0;i<base.length;i++)add("parent.literal_assertion."+i,full[i]===base[i]);
for(const [i,d]of[data,main].entries()){
 add("public.exact_contract."+d.name,norm(pub[i])===norm(P.publicExample(d)));
 add("public.exact_query."+d.name,queries(I.publicAudit.body)[i]===d.qualified);
 add("public.own_namespace."+d.name,I.publicAudit.body.indexOf("open "+d.namespace)<I.publicAudit.body.indexOf(pub[i]));
 add("full.appended_literal."+d.name,full[283+i]===pub[i]);
}
add("full.whole_parent_literal",I.fullAudit.body===inv.full_audit.prefix+I.parentFull.body+inv.full_audit.suffix);
add("full.suffix_complete_public",inv.full_audit.suffix===I.publicAudit.body.replace(/^import [^\n]+\n/,""));

for(const x of api.used_imported){
 const v=Object.values(I).find(v=>same(v.identity,x.owner));add("used.owner."+x.name,!!v);if(!v)continue;
 const d=P.apiDecl(v.body,x.name,v.identity.git_blob);add("used.literal_declaration."+x.name,clean(d)===x.declaration);
 add("used.header."+x.name,d.header===x.header);add("used.complete_body."+x.name,norm(d.body)===norm(x.body));
 const qi=queries(I.fullAudit.body).indexOf(d.qualified);add("used.full_query."+x.name,qi>=0);if(qi<0)continue;
 let ed=d;
 if(d.name==="GuardedRColumn"){
  add("guarded_column.only_explicit_let_separator",d.body.startsWith("let R := nextColumns g P\n")&&full[qi].includes("let R := nextColumns g P;"));
  ed={...d,body:d.body.replace("let R := nextColumns g P\n","let R := nextColumns g P;\n")};
 }
 add("used.full_type_body."+x.name,norm(full[qi].slice(0,full[qi].lastIndexOf(":= by")))===norm(P.publicExample(ed).slice(0,P.publicExample(ed).lastIndexOf(":= by"))));
}
for(const n of["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell"]){
 const p=P.apiDecl(I.parentSource.body,n,I.parentSource.identity.git_blob);
 add("helper.literal_"+n,clean(D[n])===clean(p));
}
const ownArgs=["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"];
add("same.original17ordered_inputs",same(main.args,ownArgs)&&same(main.args,old.args));
add("same.old_is_entire_parent_conclusion",main.binders.endsWith("(old : "+old.type+")"));
add("same.retained_type_first",norm(main.type)===norm("("+old.type+") ∧ SeventeenNinthReturnData W P r u v q h p g"));
add("same.no_added_width_or_return_premise",main.binders.slice(0,main.binders.indexOf("(old :"))===old.binders.slice(0,old.binders.indexOf("(old :")));
add("same.retained_proof",main.body.includes("have retained := old")&&main.body.includes("exact ⟨retained, room9, column"));
add("data.outer12fields",outerFields(data.body).length===12);
add("old.forced20fields",outerFields(forced.body).length===20);
const ff=outerFields(forced.body),df=outerFields(data.body);
for(const [index,expected]of[
 [3,"carry r 9 = 0"],[4,"carry r (W - 9) = 1"],[5,"carry u 9 = 1"],[6,"carry u (W - 9) = 0"],[7,"carry v 9 = 0"],
 [10,"g 8 = 0"],[11,"carry h 9 = 1"],[12,"carry h (P - 9) = 0"],[13,"carry p 9 = 1"],[14,"carry p (P - 9) = 1"],
 [17,"GrowingCoupledLowExit W P q h p g 8"]
])add("supplied.forced_field"+(index+1),norm(ff[index])===norm(expected));
for(const[index,expected]of[[0,"9 < W"],[1,"GuardedRColumn P g 9"],[2,"4 ≤ h 9"],[3,"h 9 ≤ 9"],[4,"9 ≤ p 9"],[5,"carry p 10 = 1"]])add("new.field"+(index+1),norm(df[index])===norm(expected));
add("new.full_guard_retained",df[1]==="GuardedRColumn P g 9");
add("new.exact_guarded_g_alphabet",norm(df[6])===norm("(g 9 ≤ 4 ∨ g 9 = 9 ∨ (10 ≤ g 9 ∧ g 9 ≤ 13) ∨ g 9 = 18)"));
add("new.original_qzero_correlations",norm(df[7])===norm("(q 8 = 0 → (q 9 = h 9 ∧ carry q 10 = 0 ∧ carry q (W - 9) = 0) ∨ (q 9 = h 9 + 9 ∧ carry q 10 = 1 ∧ carry q (W - 9) = 1))"));
add("new.original_qnine_correlations",norm(df[8])===norm("(q 8 = 9 → q 9 = h 9 + 9 ∧ carry q 10 = 1 ∧ carry q (W - 9) = 1 ∧ q 9 ≤ 17)"));
const returnField=norm(df[11]);
add("return.same_quantified_witness",returnField.startsWith("∀ returnIndex, FirstGReturn P g 8 returnIndex → FirstGReturn P g 8 returnIndex ∧"));
for(const t of[
 "(returnIndex = 9 ↔ g 9 = 10 ∨ g 9 = 11 ∨ g 9 = 12 ∨ g 9 = 13 ∨ g 9 = 18)",
 "(returnIndex = 9 ↔ (h 9 = 6 ∧ carry p (P - 10) = 1) ∨ h 9 = 7 ∨ h 9 = 8)",
 "(returnIndex ≠ 9 ↔ g 9 ≤ 4 ∨ g 9 = 9)",
 "(returnIndex ≠ 9 → 10 ≤ returnIndex)",
 "(returnIndex = 9 → returnIndex < W)",
 "(q 8 = 9 → (returnIndex = 9 ↔ (q 9 = 15 ∧ carry p (P - 10) = 1) ∨ q 9 = 16 ∨ q 9 = 17))"
])add("return.contract."+t,returnField.includes(t));
add("old.exact_first_exit_clause_retained",norm(ff[18]).includes("k = 5"));
add("old.exact_postreturn_clause_retained",norm(ff[19]).includes("FirstGReturn P g")&&norm(ff[19]).includes("9 ≤ returnIndex"));
const zero=P.apiDecl(I.zeroOwner.body,"ZeroBackLowExit",I.zeroOwner.identity.git_blob),mixed=P.apiDecl(I.mixedOwner.body,"MixedLowExitState",I.mixedOwner.identity.git_blob),three=P.apiDecl(I.threeOwner.body,"ThreeLowExitState",I.threeOwner.identity.git_blob);
add("nonapplication.zero_Q",norm(zero.body).includes("(q i = 7 ∨ q i = 8)"));add("nonapplication.zero_reflectedP",norm(zero.body).includes("carry p (P - (i + 1)) = 0"));
add("nonapplication.mixed",norm(mixed.body).includes("q i = 7 ∧ (g i = 1 ∨ g i = 2)"));
add("nonapplication.three",norm(three.body).includes("q i = 7 ∧ g i = 3"));
add("nonapplication.suppliedQ0or9",ff[15].includes("q 8 = 0")&&ff[15].includes("q 8 = 9"));
add("nonapplication.no_false_supplier_call",!/\b(?:same_zero_back|same_mixed_low|same_three_low)\b/.test(P.scanLean(main.body)));

const physical=[
 ["system_projection","have system := inherited.1.1.1.1"],
 ["derived_room","have room9 : 9 < W := by omega"],
 ["H9","actual_ng_cell P h 9 ah endH (by omega)"],
 ["P9","actual_ng_cell P p 9 ap endP (by omega)"],
 ["R9","actual_ng_cell W r 9 ar endR room9"],
 ["U9","actual_ng_cell W u 9 au endU room9"],
 ["V9","actual_ng_cell W v 9 av endV room9"],
 ["Q9_growing","actual_growing_cell W q 9 aq endQ (by omega) room9"],
 ["G9_growing","actual_growing_cell P g 9 ag endG (by omega) (by omega)"],
 ["old_actual_g_inputs","rw [g80, gl9, gb8] at gc9"],
 ["full_guard","guarded_r_column P g 9 ag endG guard (by omega)"],
 ["output_carry_inlet","rw [outLow9] at alphabet"],
 ["same_firstness","have zero := first.2.2.2.2.2 9 (by omega) later"],
 ["actual_high_carry","have one := (gHigh high).1"],
 ["physical_iff","immediate.trans highIff"],
 ["strict_q_cap","reflected_one_output_cap (v 9) (q 9)"],
 ["zero_qnine_same_upstream","high_mode_zero_upstream (r 9) (u 9) (v 9) (q 9)"]
];
for(const[n,t]of physical)add("physical."+n,main.body.includes(t));
add("room_before_all_cells",main.body.indexOf("have room9")<main.body.indexOf("actual_ng_cell P h 9"));
add("no_widthL_or_older_column9_cell",!/\bactual_(?:ng|growing)_cell\s+(?:L|J)\s+\w+\s+9\b/.test(P.scanLean(main.body)));
add("G_equation_uses_previous_and_shift",D.actual_growing_eq.body.includes("next_column_overflow_interior")&&D.GCell.body.includes("x + previous + l + b"));
add("H_P_genuine_cell_inputs",main.body.includes("rw [mapH 9 (by omega), hl9, hb9] at hc9")&&main.body.includes("rw [mapP 9 (by omega), pl9, pb9] at pc9"));
add("high_table_four_cases",outerFields(D.high_following_hp.type).length===3);
for(const t of[
 "g 9 = 10 ∧ h 9 = 6 ∧ p 9 = 14",
 "(g 9 = 11 ∨ g 9 = 12) ∧ h 9 = 7 ∧ p 9 = 15",
 "g 9 = 13 ∧ h 9 = 7 ∧ p 9 = 16",
 "g 9 = 18 ∧ h 9 = 8 ∧ p 9 = 18",
 "carry p (P - 10) = g 9 - 11",
 "nextColumns g P 9 = g 9 - 9",
 "carry (nextColumns g P) 9 = 1"
])add("high_table.retained."+t,norm(df[9]).includes(t));
for(const t of[
 "r 9 = 13 ∧ u 9 = 7 ∧ v 9 = 16 ∧ q 9 = 13",
 "h 9 = 4 ∧ p 9 = 9",
 "carry r 10 = 1 ∧ carry r (W - 10) = 1",
 "carry u 10 = 0 ∧ carry u (W - 10) = 1",
 "carry v 10 = 1 ∧ carry v (W - 10) = 1",
 "carry h 10 = 0 ∧ carry h (P - 10) = 0 ∧ carry p (P - 10) = 1"
])add("high_zero.retained."+t,norm(df[10]).includes(t));
const sp=inv.partial_to_selected.spans;add("inverse.one_exact_insertion",sp.length===1&&sp[0].before==="");
let applied=I.partial.body;for(const x of sp){add("inverse.forward_span",applied.slice(x.offset,x.offset+x.before.length)===x.before);applied=applied.slice(0,x.offset)+x.after+applied.slice(x.offset+x.before.length);}
add("inverse.forward_selected",applied===I.source.body);
let reversed=I.source.body;for(const x of [...sp].reverse()){add("inverse.reverse_span",reversed.slice(x.offset,x.offset+x.after.length)===x.after);reversed=reversed.slice(0,x.offset)+x.before+reversed.slice(x.offset+x.after.length);}
add("inverse.reverse_partial",reversed===I.partial.body);
add("inverse.public_exact",inv.public_creation.body===I.publicAudit.body);
add("inverse.parent_source_unchanged",same(inv.unchanged_parent_source,I.parentSource.identity));
add("inverse.parent_complete_unchanged",same(inv.unchanged_parent_complete,I.parentComplete.identity));
add("supply.original_parent_type",supply.current_old_premise===old.type);
add("supply.complete_new_data",norm(supply.public_data_body)===norm(data.body));
add("supply.public_header",supply.public_header===main.header);
add("supply.no_new_premise",supply.new_caller_room_age_canonical_membership_or_return_premise===false&&supply.new_actual_wrapper===false&&supply.entire_old_first===true);
const masked=P.scanLean(I.source.body);
add("single_exact_import",same(I.source.body.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenForcedExitEight"]));
add("strict_autoImplicit",masked.includes("set_option autoImplicit false"));add("strict_async",masked.includes("set_option Elab.async false"));
add("no_placeholder_or_unsafe",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(masked));
add("no_enumeration_or_new_existential",!/\b(?:fin_cases|interval_cases)\b|∃/.test(masked));
add("no_linter_disable",!/set_option\s+linter\./.test(masked));
add("author_count711",author.counts.total===711&&author.counts.passed===711&&author.counts.failed===0);
return{schema:"p196.manager365.ninth-return-independent-checks.v1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:{source:I.source.identity,public:I.publicAudit.identity,full:I.fullAudit.identity},counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},failed:checks.filter(x=>!x.pass),checks,scope:"Independent literal contract and source-structure checks; mathematical review is separate. Not Lean parsing/elaboration or kernel checking.",execution:{native:0,lean_elaboration:0,provider:0,host:0,enumeration:0}};
};

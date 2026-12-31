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

const C=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),add=(name,pass,detail)=>C.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const clean=d=>d.declaration.slice(0,P.scanLean(d.declaration).trimEnd().length).trimEnd();
for(const[k,v]of Object.entries(I)){add("whole."+k,v.whole_readback===true);add("identity."+k,same(H.ident(v.body),v.identity));}
const A=JSON.parse(I.api.body),V=JSON.parse(I.inverse.body),S=JSON.parse(I.supply.body),AR=JSON.parse(I.author_report.body);
const names=["following_high_input","EighteenTenFollowingPorts","following_ten_ports","EighteenElevenFollowingPorts","following_eleven_ports","following_twelve_impossible","low_exit_sixth_candidates","EighteenReturnIntersectionData","eighteen_return_intersection"];
const D=Object.fromEntries(names.map(n=>[n,P.apiDecl(I.source.body,n,I.source.identity.git_blob)]));
const main=D.eighteen_return_intersection,old=P.apiDecl(I.parent_ancestral.body,"eighteen_ancestral_sixth",I.parent_ancestral.identity.git_blob);
add("own9declarations",(P.scanLean(I.source.body).match(/^(?:private\s+)?(?:def|theorem)\s+/gm)||[]).length===9);
add("own4public",(P.scanLean(I.source.body).match(/^(?:def|theorem)\s+/gm)||[]).length===4);
for(const d of Object.values(D)){
 const a=A.own.concat(A.private).find(x=>x.name===d.name);add("API.present."+d.name,!!a);if(!a)continue;
 for(const k of["qualified","namespace","kind","header","binders","args","arity","type"])add("API."+d.name+"."+k,same(d[k],a[k]));
 add("API."+d.name+".declaration",clean(d)===a.declaration);add("API."+d.name+".body",norm(d.body)===norm(a.body));
 add("API."+d.name+".owner",a.owner===I.source.identity.git_blob);add("API."+d.name+".privacy",a.private===/^private\b/.test(d.header));
}
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
const pub=P.assertionBlocks(I.public_audit.body),full=P.assertionBlocks(I.full_audit.body),rbase=P.assertionBlocks(I.parent_return_audit.body),abase=P.assertionBlocks(I.parent_ancestral_audit.body);
const header=b=>b.slice(0,b.lastIndexOf(":= by"));
function counts(bs,s){return[queries(s).length,bs.reduce((n,b)=>n+P.binderArgs(header(b).slice(7,P.topColon(header(b)))).length,0),bs.filter(b=>/\brfl\b/.test(b.slice(b.lastIndexOf(":= by")+5))||/by\s+constructor/.test(b)).length];}
add("public4_36_3",same(counts(pub,I.public_audit.body),[4,36,3]));
add("return_parent257_1994_140",same(counts(rbase,I.parent_return_audit.body),[257,1994,140]));
add("ancestral_parent34_221_23",same(counts(abase,I.parent_ancestral_audit.body),[34,221,23]));
add("full295_2251_166",same(counts(full,I.full_audit.body),[295,2251,166]));
add("unique_queries267_not295",new Set(queries(I.full_audit.body)).size===267&&A.counts.full.unique_queries===267);
add("all_queries_order",same(queries(I.full_audit.body),queries(I.parent_return_audit.body).concat(queries(I.parent_ancestral_audit.body),queries(I.public_audit.body))));
rbase.forEach((b,i)=>add("literal.return_parent."+i,b===full[i]));
abase.forEach((b,i)=>add("literal.ancestral_parent."+i,b===full[257+i]));
const ownPublic=["EighteenTenFollowingPorts","EighteenElevenFollowingPorts","EighteenReturnIntersectionData","eighteen_return_intersection"];
ownPublic.forEach((n,i)=>{
 const d=D[n];add("public.complete_contract."+n,norm(pub[i])===norm(P.publicExample(d)));
 add("public.literal_append."+n,pub[i]===full[291+i]);
 add("public.query."+n,queries(I.public_audit.body)[i]===d.qualified);
 add("public.namespace."+n,I.public_audit.body.indexOf("open "+d.namespace)<I.public_audit.body.indexOf(pub[i]));
});
const used={};
for(const a of A.used_source_declarations){
 const v=Object.values(I).find(x=>x.identity.git_blob===a.owner);add("used.owner."+a.name,!!v);if(!v)continue;
 const d=P.apiDecl(v.body,a.name,a.owner);used[a.name]=d;
 add("used.header."+a.name,d.header===a.header);add("used.complete_body."+a.name,norm(d.body)===norm(a.body));add("used.literal_decl."+a.name,clean(d)===a.declaration);
 const indices=queries(I.full_audit.body).map((q,i)=>q===d.qualified?i:-1).filter(i=>i>=0);
 add("used.full_assertion."+a.name,indices.length>0);
 for(const i of indices)add("used.complete_type_body."+a.name+"."+i,norm(header(full[i]))===norm(header(P.publicExample(d))));
}
for(const a of A.inherited_complete_contracts)add("preserved.complete_contract."+a.qualified,full.some((b,i)=>b===a.complete_example&&queries(I.full_audit.body)[i]===a.qualified));
const strip=s=>s.replace(/^import[^\n]*\n/gm,""),suffix="\n"+strip(I.parent_ancestral_audit.body)+"\n"+strip(I.public_audit.body);
add("whole_full_forward",I.full_audit.body===V.full_forward.prefix+I.parent_return_audit.body+suffix);
add("whole_full_inverse",I.full_audit.body.slice(V.full_forward.prefix.length,-suffix.length)===I.parent_return_audit.body);
add("same13_ordered_inputs",same(main.args,old.args)&&main.arity===13);
add("same13_literal_binders",main.binders===old.binders);
add("whole37_result_first",norm(main.type)===norm("("+old.type+") ∧ EighteenReturnIntersectionData L W P a r u v q h p g"));
add("one_ancestral_supplier",(main.body.match(/\beighteen_ancestral_sixth\b/g)||[]).length===1);
add("one_return_supplier",(main.body.match(/\beighteen_from_supplied\b/g)||[]).length===1);
add("ancestral_same_arguments",main.body.includes("eighteen_ancestral_sixth L W P a r u v q h p g b old"));
add("returns_same_arguments",norm(main.body).includes("eighteen_from_supplied L W P a r u v q h p g system firstExit eighteen"));
add("internal_u18",main.body.includes("have eighteen : u 5 = 18 := upstream.1"));
add("internal_context",main.body.includes("have ctx := system.2.2.1"));

const intersection=outerFields(D.EighteenReturnIntersectionData.body),ten=outerFields(D.EighteenTenFollowingPorts.body),eleven=outerFields(D.EighteenElevenFollowingPorts.body);
add("intersection9outer_fields",intersection.length===9);
add("ten21fields",ten.length===21);add("eleven9fields",eleven.length===9);
add("whole_exit_record_first",intersection[0]==="EighteenExitData W P q h p g");
add("q12_explicit_exclusion",intersection[1]==="q 6 ≠ 12");
add("higher_residual_explicit",norm(intersection[2])==="(q 6 = 10 ∨ q 6 = 11 ∨ (13 ≤ q 6 ∧ q 6 ≤ 18))");
add("ten_upstream_and_following_same",norm(intersection[3])==="(q 6 = 10 → EighteenTenUpstreamPorts L W a r u v q ∧ EighteenTenFollowingPorts W P q h p g)");
add("eleven_upstream_and_following_same",norm(intersection[4])==="(q 6 = 11 → EighteenElevenUpstreamPorts L W a r u v q ∧ EighteenElevenFollowingPorts W P q h p g)");
add("zero_full_following_nine_retained",norm(intersection[5])==="(g 5 = 0 → q 6 = 11 ∧ EighteenElevenUpstreamPorts L W a r u v q ∧ HighFollowingNine W P q h p g 5)");
add("one_two_candidates",norm(intersection[6])==="(g 5 = 1 → q 6 = 10 ∨ q 6 = 11)");
add("higher_exit_range",norm(intersection[7])==="(12 ≤ q 6 → 13 ≤ q 6 ∧ 2 ≤ g 5 ∧ g 5 ≤ 3)");
const firstClause=outerFields(used.EighteenExitData.body)[4],allReturns=norm(intersection[8]);
const cut=norm(firstClause).indexOf("k = 2 ∧"),inherited=norm(firstClause).slice(cut);
add("old_return7fields_first",allReturns.includes("("+inherited+") ∧"));
add("same_return_premises",allReturns.startsWith(norm(firstClause).slice(0,cut)+"("));
add("same_original_return_application",main.body.includes("exitData.2.2.2.2 k returnIndex positive exitAt before first"));
add("whole_inherited_return_first",main.body.includes("exact ⟨inherited, tenReturn, elevenReturn, oneReturn, zeroReturn⟩"));
for(const t of["(q 6 = 10 → returnIndex = 6)","(q 6 = 11 → 7 ≤ returnIndex)","(g 5 = 1 → (returnIndex = 6 ↔ q 6 = 10))","(g 5 = 0 → 7 ≤ returnIndex)"])add("return.new_conditional."+t,allReturns.includes(t));
const following=used.HighSixteenFollowingData.body;
add("following_exact_coordinate_let",following.startsWith("let j := i + 1;"));
const fs=outerFields(following.replace(/^let j := i \+ 1;\s*/,""));
add("following26fields",fs.length===26);
for(const[i,t]of[
 [1,"HighInputQCell W q h j"],[6,"carry h (P - (j + 1)) ≤ 1"],[7,"carry p (P - (j + 1)) ≤ 1"],
 [14,"carry g j = 0"],[15,"carry g (P - i) = 0"],[16,"carry g (j + 1) = g j / 10"],
 [17,"carry g (P - j) = (g j + carry g (P - (j + 1))) / 10"],
 [18,"nextColumns g P j + 10 * carry g (j + 1) = g j + g i + carry g (P - j)"],
 [19,"carry (nextColumns g P) j = 1"],[20,"GuardedRColumn P g j"]
])add("used_following_field"+(i+1),norm(fs[i])===t);
add("following_whole_quantified_firstness",fs[25].startsWith("∀ returnIndex, FirstGReturn"));
add("q_high_actual_recursion",used.HighInputQCell.body.includes("h j + 2 = q j")&&used.HighInputQCell.body.includes("carry q (W - j) = 1"));
for(const n of["following_ten_ports","following_twelve_impossible"]){
 const b=D[n].body;add(n+".same_admissible_G",b.includes("have coupled := ctx.2.2.2.2")&&b.includes("have ag := coupled.2.2.1"));
 add(n+".actual_reflected_G_bound",b.includes("carry_bounded g P ag.2.2.1 (P - 7) (by omega)"));
 add(n+".complete_guard_projection",b.includes("lowGuard"));
 add(n+".actual_modulo_reduction",b.includes("Nat.mod_eq_of_lt (by omega)")&&b.includes("rw [residue] at inequality"));
}
for(const t of[
 "have pExpression : p 6 = 17 + carry h (P - 7)",
 "have gExpression : g 6 = 15 + 2 * carry h (P - 7)",
 "7 + 2 * carry h (P - 7) + carry p (P - 7)",
 "have hnext : carry h (P - 7) = 1",
 "have upper : nextColumns g P 6 ≤ 8",
 "have rnext : carry (nextColumns g P) 7 = 1"
])add("ten.physical."+t,D.following_ten_ports.body.includes(t));
for(const t of[
 "g 6 = 17 + carry p (P - 7)","17 ≤ g 6","g 6 ≤ 18","carry g 6 = 0","carry g 7 = 1",
 "nextColumns g P 6 = 9 + carry p (P - 7)","carry (nextColumns g P) 7 = 1","GuardedRColumn P g 6"
])add("ten.retained."+t,norm(D.EighteenTenFollowingPorts.body).includes(t));

for(const t of[
 "g 5 = 0 ∧ p 6 = 9 ∧ g 6 = 9","g 5 = 1 ∧ p 6 = 9 ∧ g 6 = 0",
 "g 5 = 2 ∧ p 6 = 0 ∧ g 6 = 1 + carry p (P - 7)",
 "carry h (P - 6) = 1 ∧ carry h (P - 7) = 1",
 "carry p 7 = 0 ∧ carry p (P - 6) = 0","g 6 ≤ 9 ∧ carry g 7 = 0"
])add("eleven.correlated."+t,norm(D.EighteenElevenFollowingPorts.body).includes(t));
for(const t of[
 "have h10 : h 6 = 10","have pexpr : p 6 = 1 + carry h (P - 7)",
 "have g2 : g 5 = 2","have gexpr : g 6 = 3 + 2 * carry h (P - 7)",
 "have rlow : 5 ≤ nextColumns g P 6","have rhigh : nextColumns g P 6 ≤ 8"
])add("twelve.actual_contradiction."+t,D.following_twelve_impossible.body.includes(t));
const lowGuard=A.inherited_complete_contracts.find(x=>x.qualified==="Direct196Nongrowth.LowGuard");
add("LowGuard_whole_inherited_contract",!!lowGuard&&norm(lowGuard.type)==="Direct196Nongrowth.LowGuard a l h ↔ ((a = 9 ∧ 1 ≤ l + h) ∨ (a ≠ 9 ∧ 2 * (a % 10) + l + h ≤ 9))");
const post=A.inherited_complete_contracts.find(x=>x.qualified==="Direct196Nongrowth.TwoEntryActualTenContinuation.RetainedPostReturn");
add("PostReturn_complete_endpoint_and_center",!!post&&post.type.includes("r = W ∨")&&post.type.includes("EighteenNinePFamily")&&post.type.includes("AdjacentQJoin")&&post.type.includes("h (r + 1) + 10 * carry q 1 = q 0 + 1"));
add("g5_correlation_used",used.HighSixteenExitState.body.includes("g i = 2 * carry h (P - (i + 1)) + carry p (P - (i + 1))"));
add("low_exit_upper_derivation",D.low_exit_sixth_candidates.body.includes("have zero : carry h (P - 6) = 0")&&D.low_exit_sixth_candidates.body.includes("have hcap : h 6 ≤ 9"));
add("no_new_actual_wrapper",!Object.keys(D).some(n=>/^(actual_|retain_same_|enrich_same_)/.test(n)));
add("inverse_add_only",V.operation==="ADD_ONLY_NEW_MODULE"&&V.no_source_replacement===true);
add("inverse_parent_sources_exact",same(V.parent_sources_unchanged,[I.parent_ancestral.identity,I.parent_return.identity]));
add("supply_two_existing_calls",S.calls.length===2&&S.calls.every(x=>x.count===1));
add("supply_exact_raw13",S.calls[0].arguments.length===13&&same(S.calls[0].arguments,main.args));
add("full_guard_remains_inside_exit_record",intersection[0]==="EighteenExitData W P q h p g");
const masked=P.scanLean(I.source.body);
add("two_exact_imports",same(I.source.body.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenEighteenAncestralReturnCore","import P196.Direct196Nongrowth.TwoEntryTenEighteenExitReturn"]));
add("strict_options",masked.includes("set_option autoImplicit false")&&masked.includes("set_option Elab.async false"));
add("no_placeholder_or_axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(masked));
add("no_new_existential_or_enumeration",!/\b(?:fin_cases|interval_cases)\b|∃/.test(masked));
add("author481_report",AR.count===481&&AR.passed===481&&AR.failed.length===0);
return{schema:"p196.manager365.u18-intersection-independent-checks.v1",status:"SOURCE_API_SCOPE_ONLY_UNCOMPILED",selected:{source:I.source.identity,public:I.public_audit.identity,full:I.full_audit.identity},counts:{total:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass).length},failed:C.filter(x=>!x.pass),checks:C,qualification:"Independent source/type/body/custody checks; mathematical review separate. No Lean elaboration or kernel admission.",execution:{native:0,host:0,provider:0,enumeration:0}};
};

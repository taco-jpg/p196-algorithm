function reviewHigher(I){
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

 const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const raw=k=>I[k].body, id=k=>I[k].identity;
 const clean=d=>{const declaration=d.declaration.slice(0,P.scanLean(d.declaration).trimEnd().length).trimEnd();return{...d,declaration,body:d.body.slice(0,P.scanLean(d.body).trimEnd().length).trimEnd()};};
 const decl=(k,n)=>clean(P.apiDecl(raw(k),n,id(k).git_blob));
 const names=s=>[...P.scanLean(s).matchAll(/^(?:private )?(?:def|theorem|lemma|abbrev)\s+(\S+)/gm)].map(x=>x[1]);
 const queries=s=>[...P.scanLean(s).matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const counts=s=>{const bs=P.assertionBlocks(s);return[queries(s).length,bs.reduce((n,b)=>{const h=b.slice(7,b.lastIndexOf(":= by"));return n+P.binderArgs(h.slice(0,P.topColon(h))).length},0),bs.filter(b=>/\brfl\b/.test(b.slice(b.lastIndexOf(":= by")))||/by\s+constructor/.test(b.slice(b.lastIndexOf(":= by")))).length]};
 const API=JSON.parse(raw("api")),V=JSON.parse(raw("inverse")),S=JSON.parse(raw("supply"));
 for(const[k,v]of Object.entries(I)){add("Whole input "+k,v.whole_readback===true);add("Input identity "+k,eq(H.ident(v.body),v.identity));}
 add("Selected source",id("source").git_blob==="7cd640b228f51f7e6f23bd598061c3b07757b957");
 add("API source binding",eq(API.source,id("source")));
 add("API public binding",eq(API.public_audit,id("public")));
 add("API full binding",eq(API.full_audit,id("full")));
 const ownNames=["EighteenHighSixthCells","EighteenHighSixthCases","EighteenHighReturnData","eighteen_high_return"];
 const allNames=["EighteenHighSixthCells","higher_sixth_cells","EighteenHighSixthCases","higher_sixth_cases","EighteenHighReturnData","eighteen_high_return"];
 add("Six exact declarations",eq(names(raw("source")),allNames));
 add("Four exact public declarations",eq(API.own.map(d=>d.name),ownNames));
 add("Two exact private helpers",eq(API.private.map(d=>d.name),["higher_sixth_cells","higher_sixth_cases"]));
 add("One direct parent import",eq([...raw("source").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEighteenReturnIntersection"]));
 for(const k of ["source","public","full"]){
  add(k+" autoImplicit false",/^set_option autoImplicit false$/m.test(raw(k)));
  add(k+" async false",/^set_option Elab.async false$/m.test(raw(k)));
  for(const w of ["sorry","admit","native_decide","unsafe","axiom"]){add(k+" no token "+w,!new RegExp("\\b"+w+"\\b").test(P.scanLean(raw(k))));}
 }
 add("No by_contra in selected source",!/\bby_contra\b/.test(P.scanLean(raw("source"))));
 add("No Nat.find dependency",!/\bNat\.find(?:_spec|_min')?\b/.test(P.scanLean(raw("source"))));
 add("No new source axiom query",queries(raw("source")).length===0);
 add("Public count4/30/3",eq(counts(raw("public")),[4,30,3]));
 add("Full count299/2281/169",eq(counts(raw("full")),[299,2281,169]));
 add("Inherited count295/2251/166",eq(counts(raw("parent_full")),[295,2251,166]));
 add("Public qualified query order",eq(queries(raw("public")),API.own.map(d=>d.qualified)));
 add("Full inherited query order",eq(queries(raw("full")),queries(raw("parent_full")).concat(queries(raw("public")))));
 const publicBlocks=P.assertionBlocks(raw("public")),fullBlocks=P.assertionBlocks(raw("full")),parentBlocks=P.assertionBlocks(raw("parent_full"));
 const ds=allNames.map(n=>decl("source",n));
 for(const d of ds){const a=[...API.own,...API.private].find(x=>x.name===d.name);
  for(const k of ["name","qualified","namespace","kind","header","binders","args","arity","type","body","declaration","owner"])add("Own "+d.name+" "+k,eq(d[k],a[k]));
  add("Own "+d.name+" privacy",a.private===/^private /.test(d.header));
 }
 for(const [i,n]of ownNames.entries()){const d=decl("source",n);add("Public full assertion "+n,norm(P.publicExample(d))===norm(publicBlocks[i]));add("Full new assertion "+n,norm(P.publicExample(d))===norm(fullBlocks[parentBlocks.length+i]));for(const[a,j]of d.args.map((x,j)=>[x,j]))add("Public argument "+n+"["+j+"]",API.own[i].args[j]===a);}
 for(const[i,b]of parentBlocks.entries())add("Inherited full assertion "+i,norm(b)===norm(fullBlocks[i]));
 const ownerKeys={[id("parent_source").git_blob]:"parent_source",[id("following_source").git_blob]:"following_source"};
 for(const a of API.used_source_declarations){const d=decl(ownerKeys[a.owner],a.name);for(const k of ["name","qualified","namespace","kind","header","binders","args","arity","type","body","declaration","owner"])add("Imported "+a.name+" "+k,eq(d[k],a[k]));}
 for(const c of API.inherited_complete_contracts){
  const found=parentBlocks.filter(b=>norm(b)===norm(c.complete_example));
  add("Inherited full contract "+c.qualified,found.length===({"DecimalDigits.carry_bounded":2,"Direct196Nongrowth.TwoEntryGrowingCoupledNineCore.SameGrowingCoupledContext":2,"Direct196Nongrowth.TwoEntryCoupledNineBandCore.SameCoupledContext":2,"Direct196Nongrowth.TwoEntryTenEightFirstExitCore.EightEntrySystem":2,"Direct196Nongrowth.TwoEntryTenGrowingJoinCore.GrowingTenJoin":2}[c.qualified]??1));
  add("Full contract retained "+c.qualified,fullBlocks.some(b=>norm(b)===norm(c.complete_example)));
  add("Inherited contract carrier "+c.qualified,eq(c.carrier,id("parent_full")));
  add("Axiom request retained "+c.qualified,queries(raw("parent_full")).includes(c.qualified)&&queries(raw("full")).includes(c.qualified));
  const ex=c.complete_example,pre=ex.slice(7,ex.lastIndexOf(":= by")),colon=P.topColon(pre);
  add("Complete binders "+c.qualified,norm(pre.slice(0,colon))===norm(c.binders));
  add("Complete args "+c.qualified,eq(P.binderArgs(pre.slice(0,colon)),c.args));
  add("Complete type "+c.qualified,norm(pre.slice(colon+1))===norm(c.type));
  add("Complete proof "+c.qualified,norm(ex.slice(ex.lastIndexOf(":= by")+5))===norm(c.proof));
 }
 const contracts=[["growing_owner","SameGrowingCoupledContext"],["coupled_owner","SameCoupledContext"],["entry_owner","EightEntrySystem"],["first_owner","FirstGReturn"],["first_owner","GuardedRColumn"]];
 for(const[k,n]of contracts){const d=decl(k,n),c=API.inherited_complete_contracts.find(c=>c.qualified===d.qualified);
  const canonical=x=>norm(x).replace("let R := nextColumns g P ","let R := nextColumns g P; ");
  add("Defining-source full contract "+n,canonical(P.publicExample(d))===canonical(c.complete_example));
  add("Defining-source ordered args "+n,eq(d.args,c.args));
 }
 add("Canonical carry owner",API.canonical_carry_owner==="DecimalDigits.carry");
 add("Foundation exact recursive carry",raw("foundation").includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
 add("GrowingJoin inherited whole body",P.assertionBlocks(raw("growing_join_carrier")).some(b=>norm(b)===norm(API.growing_join.complete_example)));
 add("GrowingJoin source not invented",API.growing_join.standalone_defining_source_pin==="NOT_HELD_NOT_INVENTED"&&API.growing_join.new_provider_recovery===false);
 const end=decl("source","eighteen_high_return"),parent=decl("parent_source","eighteen_return_intersection");
 add("Same13 endpoint args",eq(end.args,["L","W","P","a","r","u","v","q","h","p","g","b","old"]));
 add("Parent literal binders",end.binders===parent.binders);
 add("Parent complete conclusion first",norm(outerFields(end.type)[0])===norm("("+parent.type+")"));
 add("Only added conclusion high guard",norm(outerFields(end.type)[1])==="(13 ≤ q 6 → EighteenHighReturnData W P q h p g)");
 add("Single exact original parent call",(end.body.match(/eighteen_return_intersection L W P a r u v q h p g b old/g)||[]).length===1);
 add("Same original return supplied once",(end.body.match(/oldReturns k returnIndex positive exited before first/g)||[]).length===1);
 add("Whole original return tuple",end.body.includes("⟨kTwo, firstOriginal, postOriginal, firstFive, postFive, immediate, later⟩"));
 add("Retained original five fields",end.body.includes("⟨⟨kTwo, firstOriginal, postOriginal, firstFive, postFive⟩"));
 add("No selected row or return witness",!/\b(?:choose|Classical\.choose|Classical\.epsilon)\b/.test(P.scanLean(raw("source"))));
 add("Supply exact caller args",eq(S.caller.inputs,end.args));
 add("Supply exact caller binders",S.caller.binders===end.binders);
 add("No private room parameter",eq(decl("source","higher_sixth_cells").args,["W","P","q","h","p","g","ctx","old","high"]));
 add("Actual carry bound without new room",decl("source","higher_sixth_cells").body.includes("carry_bounded g P ag.2.2.1 (P - 7) (by omega)"));
 add("Context and admissibility projections",decl("source","higher_sixth_cells").body.includes("have coupled := ctx.2.2.2.2\n  have ag := coupled.2.2.1"));

 const expectedCells=[
 "EighteenExitData W P q h p g","13 ≤ q 6","q 6 ≤ 18","h 6 + 2 = q 6","11 ≤ h 6","h 6 ≤ 16",
 "carry q 7 = 1","carry q (W - 6) = 1","carry h 7 = 1","carry h (P - 6) = 1",
 "carry h (P - 7) ≤ 1","carry p (P - 7) ≤ 1","carry g (P - 7) ≤ 1",
 "p 6 + 23 = 2 * q 6 + carry h (P - 7)","g 5 = 2 + carry p (P - 6)",
 "carry p 7 = (p 6 + 1) / 10","carry p (P - 6) = (p 6 + carry p (P - 7)) / 10",
 "g 6 + 10 * (carry p 7 + carry p (P - 6)) = 2 * p 6 + 1 + carry p (P - 7)",
 "p 6 ≤ 18","g 6 ≤ 18","carry g 6 = 0","carry g 7 = g 6 / 10",
 "carry g (P - 6) = (g 6 + carry g (P - 7)) / 10",
 "nextColumns g P 6 + 10 * carry g 7 = g 6 + g 5 + carry g (P - 6)",
 "carry (nextColumns g P) 6 = 1","GuardedRColumn P g 6"];
 const cells=outerFields(decl("source","EighteenHighSixthCells").body);
 add("Cells exact26 fields",cells.length===26);
 expectedCells.forEach((s,i)=>add("Actual cell field "+i,norm(cells[i])===norm(s)));
 const cases=outerFields(decl("source","EighteenHighSixthCases").body);
 add("Six coefficient implications",cases.length===6);
 for(const[i,q]of [13,14,15,16,17,18].entries())add("Case premise "+q,norm(cases[i]).startsWith("(q 6 = "+q+" → "));
 const essential=[
 ["13 both actual bits","10 ≤ g 6 ↔ carry h (P - 7) = 1 ∧ carry p (P - 7) = 1",0],
 ["14 exact physical successor","g 6 = 11 ∧ nextColumns g P 6 = 4",1],
 ["15 positive correlated bits","1 ≤ carry h (P - 7) + carry p (P - 7)",2],
 ["15 actual successor equation","nextColumns g P 6 = 8 + 2 * carry h (P - 7) + carry p (P - 7)",2],
 ["16 boundary reflected bit","nextColumns g P 6 = 11 + carry g (P - 7)",3],
 ["16 zero alternative","g 5 = 3 ∧ g 6 = 0 ∧ nextColumns g P 6 = 3",3],
 ["16 one alternative","g 5 = 3 ∧ g 6 = 1 ∧ nextColumns g P 6 = 4",3],
 ["17 guarded nine successor","g 6 = 6 ∧ nextColumns g P 6 = 9",4],
 ["18 both actual bits","10 ≤ g 6 ↔ carry h (P - 7) = 1 ∧ carry p (P - 7) = 1",5]];
 for(const[n,s,i]of essential)add(n,norm(cases[i]).includes(norm(s)));
 add("16 retains exactly three alternatives",(cases[3].match(/∨/g)||[]).length===2);
 const ret=outerFields(decl("source","EighteenHighReturnData").body);
 add("Return data cells cases quantified-return",ret.length===3&&norm(ret[0])==="EighteenHighSixthCells W P q h p g"&&norm(ret[1])==="EighteenHighSixthCases P q h p g");
 const r=norm(ret[2]);
 for(const s of ["∀ k returnIndex, 1 ≤ k →","GrowingCoupledLowExit W P q h p g (3 + k)","∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)","FirstGReturn P g (3 + k) returnIndex","RetainedPostReturn W P q h p g (3 + k) returnIndex","FirstGReturn P g 5 returnIndex","RetainedPostReturn W P q h p g 5 returnIndex","returnIndex = 6 ↔ 10 ≤ g 6","returnIndex ≠ 6 → 7 ≤ returnIndex","q 6 = 14 → returnIndex = 6","q 6 = 15 → returnIndex = 6","q 6 = 16 → 7 ≤ returnIndex","q 6 = 17 → 7 ≤ returnIndex"])add("Same return clause "+s,r.includes(s));

 const applySpans=(label,a,b,spans)=>{
  let x=a;for(const[i,s]of spans.entries()){add(label+" forward unique "+i,x.split(s.before).length===2);x=x.replace(s.before,s.after);}
  add(label+" forward exact",x===b);
  for(const[i,s]of [...spans].reverse().entries()){add(label+" reverse unique "+i,x.split(s.after).length===2);x=x.replace(s.after,s.before);}
  add(label+" reverse exact",x===a);
 };
 applySpans("Partial-to-selected",raw("partial"),raw("source"),V.source_from_partial.spans);
 applySpans("Two core contradiction sites",raw("precompat_source"),raw("preroom_source"),V.compatibility.spans);
 applySpans("Private room cleanup",raw("preroom_source"),raw("source"),V.private_room_cleanup.spans);
 add("Exactly7 partial spans",V.source_from_partial.spans.length===7);
 add("Exactly2 core spans",V.compatibility.spans.length===2);
 add("Exactly4 room spans",V.private_room_cleanup.spans.length===4);
 add("Public creation literal",V.public_creation.body===raw("public"));
 add("Full extension literal",V.full.prepend+raw("parent_full")+V.full.append===raw("full"));
 add("Full reverse literal",raw("full").slice(V.full.prepend.length,-V.full.append.length)===raw("parent_full"));
 for(const k of ["precompat_source","preroom_source"]){
  for(const n of allNames){const a=decl(k,n),b=decl("source",n);
   if(n!=="higher_sixth_cells")add(k+" unchanged header "+n,a.header===b.header);
   if(a.kind==="def")add(k+" unchanged whole definition "+n,a.body===b.body);
   if(ownNames.includes(n))add(k+" unchanged public audit "+n,norm(P.publicExample(a))===norm(P.publicExample(b)));
  }
  for(const re of [/^import .+$/gm,/^open .+$/gm,/^set_option .+$/gm,/^#print axioms .+$/gm])add(k+" unchanged directive "+re,eq(raw(k).match(re),raw("source").match(re)));
 }
 for(const [i,s]of V.compatibility.spans.entries()){
  add("Positive core goal "+i,["1 ≤ carry h (P - 7) + carry p (P - 7)","carry p (P - 7) = 0"][i]===s.goal);
  add("Named contradiction retained "+i,s.after.includes("apply Classical.byContradiction")&&s.after.includes(i===0?"intro low":"intro different"));
 }
 add("Foundation existing core pattern four",P.scanLean(raw("foundation")).split("apply Classical.byContradiction").length-1===4);
 add("Foundation Std only",eq([...raw("foundation").matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Std"]));
 add("External unknown-tactic evidence",/unknown tactic/.test(raw("external_log"))&&/by_contra small/.test(raw("external_source")));
 add("No external native status transferred",id("external_source").git_blob!==id("source").git_blob);
 add("Historical intersection compatibility2",(P.scanLean(raw("parent_source")).match(/\bby_contra\b/g)||[]).length===2);
 add("Historical following compatibility3",(P.scanLean(raw("following_source")).match(/\bby_contra\b/g)||[]).length===3);
 add("Parent peer remains source-only",JSON.stringify(JSON.parse(raw("parent_peer"))).includes("UNCOMPILED"));
 add("Following peer remains source-only",JSON.stringify(JSON.parse(raw("following_peer"))).includes("UNCOMPILED"));
 return{schema:"p196.manager82.higher-u18.independent-checks.v1",status:"SOURCE_API_ONLY_UNCOMPILED",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,limitations:["Scope-aware text checks and mathematical source inspection are not Lean elaboration.","Original imported snapshots retain separately managed compatibility corrections.","No original196 occurrence, mode exclusion, new return witness or native admission."],execution:{lean:0,axiom_queries:0,native:0,host:0,provider:0,enumeration:0}};
}
return reviewHigher;

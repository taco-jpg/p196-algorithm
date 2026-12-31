const {H,P}=Function("const H=Function(\"\\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\\\"0\\\")).join(\\\"\\\")}\\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}, identBytes:b=>{if(!Array.isArray(b)||b.some(x=>!Number.isInteger(x)||x<0||x>255))throw Error(\\\"Invalid byte array\\\");return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\\\"blob \\\"+b.length+\\\"\\\\0\\\").concat(b))}}};\\n\")();\nconst P=Function(\"\\nfunction decl(s,n){\\n const name=n.replace(/[.*+?^${}()|[\\\\]\\\\\\\\]/g,\\\"\\\\\\\\$&\\\");\\n const m=new RegExp(\\\"^(?:private )?(?:protected )?(?:noncomputable )?(?:def|theorem|structure|abbrev|lemma) \\\"+name+\\\"(?=[\\\\\\\\s(:{])\\\",\\\"m\\\").exec(s);\\n if(!m)return null;\\n const tail=s.slice(m.index+m[0].length);\\n const e=/\\\\n(?:private |protected |noncomputable )?(?:def|theorem|structure|abbrev|lemma) |\\\\n#print |\\\\nend(?:\\\\s|$)/.exec(tail);\\n return s.slice(m.index,e?m.index+m[0].length+e.index:s.length).trim();\\n}\\nfunction scanLean(text){\\n let out=\\\"\\\",i=0,block=0,str=false;\\n while(i<text.length){\\n  if(block){if(text.slice(i,i+2)===\\\"/-\\\"){block++;i+=2;}else if(text.slice(i,i+2)===\\\"-/\\\"){block--;i+=2;}else{out+=text[i]===\\\"\\\\n\\\"?\\\"\\\\n\\\":\\\" \\\";i++;}continue;}\\n  if(str){if(text[i]===\\\"\\\\\\\\\\\"&&i+1<text.length){out+=\\\"  \\\";i+=2;continue;}if(text[i]==='\\\"')str=false;out+=\\\" \\\";i++;continue;}\\n  if(text.slice(i,i+2)===\\\"/-\\\"){block=1;out+=\\\"  \\\";i+=2;continue;}\\n  if(text.slice(i,i+2)===\\\"--\\\"){while(i<text.length&&text[i]!==\\\"\\\\n\\\"){out+=\\\" \\\";i++;}continue;}\\n  if(text[i]==='\\\"'){str=true;out+=\\\" \\\";i++;continue;}\\n  out+=text[i++];\\n }\\n return out;\\n}\\nfunction binderArgs(binders){\\n const s=scanLean(binders),ans=[];let i=0;\\n while(i<s.length){\\n  if(/\\\\s/.test(s[i])){i++;continue;}\\n  if(!\\\"([{\\\".includes(s[i]))throw Error(\\\"unexpected binder \\\"+s.slice(i,i+40));\\n  const start=i,stack=[s[i]];i++;let colon=-1;\\n  while(i<s.length&&stack.length){const c=s[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c)){const t=stack.pop();if(\\\"([{\\\".indexOf(t)!==\\\")]}\\\".indexOf(c))throw Error(\\\"mismatched binder\\\");}else if(c===\\\":\\\"&&stack.length===1&&colon<0)colon=i;i++;}\\n  if(stack.length)throw Error(\\\"unterminated binder\\\");\\n  if(colon<0)throw Error(\\\"binder without type\\\");\\n  ans.push(...s.slice(start+1,colon).trim().split(/\\\\s+/));\\n }\\n return ans;\\n}\\nfunction balanced(s){\\n s=scanLean(s);const stack=[];\\n for(const c of s){if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c)){if(!stack.length||\\\"([{\\\".indexOf(stack.pop())!==\\\")]}\\\".indexOf(c))return false;}}\\n return !stack.length;\\n}\\nfunction topAssign(s){\\n const t=scanLean(s),stack=[];\\n for(let i=0;i<t.length-1;i++){const c=t[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c))stack.pop();else if(!stack.length&&t.slice(i,i+2)===\\\":=\\\")return i;}\\n return -1;\\n}\\nfunction examples(audit){\\n const starts=[...audit.matchAll(/^example\\\\b/gm)].map(m=>m.index);return starts.map((p,i)=>audit.slice(p,starts[i+1]??audit.length).trim());\\n}\\n\\nfunction trimOwnerDecl(s,n){\\n const d=decl(s,n); if(!d)throw Error(\\\"missing declaration \\\"+n);\\n const e=d.indexOf(\\\"\\\\n\\\\n/--\\\"); return (e<0?d:d.slice(0,e)).trim();\\n}\\nfunction topColon(s){\\n const t=scanLean(s),stack=[];\\n for(let i=0;i<t.length;i++){const c=t[i];if(\\\"([{\\\".includes(c))stack.push(c);else if(\\\")]}\\\".includes(c))stack.pop();else if(!stack.length&&c===\\\":\\\"&&t[i+1]!==\\\"=\\\")return i;}\\n return -1;\\n}\\nfunction apiDecl(s,n,owner,kindOverride){\\n const d=trimOwnerDecl(s,n),start=s.indexOf(d);\\n if(start<0)throw Error(\\\"nonliteral declaration \\\"+n);\\n const ns=[...s.slice(0,start).matchAll(/^namespace\\\\s+([^\\\\n]+)$/gm)].at(-1)?.[1].trim()||\\\"\\\";\\n const kind=kindOverride||(/^(?:private )?(\\\\w+)/.exec(d)?.[1]);\\n let p=topAssign(d),header=p<0?d:d.slice(0,p).trim();\\n if(kind===\\\"structure\\\")header=d.slice(0,d.indexOf(\\\" where\\\")).trim();\\n if(n===\\\"carry\\\")header=\\\"def carry (q : Nat → Nat) : Nat → Nat\\\";\\n const rest=header.replace(new RegExp(\\\"^(?:private )?(?:def|theorem|structure)\\\\\\\\s+\\\"+n+\\\"\\\\\\\\b\\\"),\\\"\\\").trim();\\n const c=topColon(rest);if(c<0)throw Error(\\\"missing type colon \\\"+n);\\n const binders=rest.slice(0,c).trim(),type=rest.slice(c+1).trim(),args=binderArgs(binders);\\n const opens=[...s.matchAll(/^open .+$/gm)].map(m=>m[0]);\\n return {name:n,qualified:ns+\\\".\\\"+n,namespace:ns,kind,header,binders,type,args,arity:args.length,\\n  body:p<0?null:d.slice(p+2).trim(),declaration:d,owner,offset:start,opens:[...new Set(opens)]};\\n}\\nfunction publicExample(d){\\n if(d.kind===\\\"theorem\\\")return d.header.replace(new RegExp(\\\"^theorem\\\\\\\\s+\\\"+d.name+\\\"\\\\\\\\b\\\"),\\\"example\\\")+\\\" := by\\\\n  exact \\\"+d.qualified+\\\" \\\"+d.args.join(\\\" \\\");\\n const op=d.type===\\\"Prop\\\"?\\\"↔\\\":\\\"=\\\";\\n return \\\"example \\\"+d.binders+\\\" :\\\\n    \\\"+d.qualified+\\\" \\\"+d.args.join(\\\" \\\")+\\\" \\\"+op+\\\"\\\\n    (\\\"+d.body+\\\") := by\\\\n  exact \\\"+(op===\\\"↔\\\"?\\\"Iff.rfl\\\":\\\"rfl\\\");\\n}\\n\\n\\n\\nfunction combine(list){let all=[];const bods=list.map(b=>{all.push(...[...b.matchAll(/^import (.+)$/gm)].map(m=>m[1]));return b.replace(/^import .+\\\\n/gm,\\\"\\\").replace(/^\\\\n+/,\\\"\\\")});return [...new Set(all)].map(x=>\\\"import \\\"+x).join(\\\"\\\\n\\\")+\\\"\\\\n\\\\n\\\"+bods.join(\\\"\\\\n\\\");}\\n\\nfunction assertionBlocks(s){\\n const starts=[...s.matchAll(/^example\\\\b/gm)].map(m=>m.index);\\n return starts.map((p,i)=>{\\n  let b=s.slice(p,starts[i+1]??s.length);\\n  const e=/\\\\n(?:#print\\\\b|open\\\\b|set_option\\\\b|namespace\\\\b|end\\\\b)/.exec(b);\\n  if(e)b=b.slice(0,e.index);\\n  return b.trim();\\n });\\n}\\n\\nreturn {apiDecl,publicExample,scanLean,assertionBlocks,binderArgs,topColon};\")();\n\nreturn {H,P};")();
function fields(s){const x=P.scanLean(s);let d=0,a=[],at=0;for(let i=0;i<x.length;i++){const c=x[i];if(c==="("||c==="["||c==="{")d++;if(c===")"||c==="]"||c==="}")d--;if(d===0&&c==="∧"){a.push(x.slice(at,i).trim());at=i+1;}}a.push(x.slice(at).trim());return a}

return function review(inputs){
 const checks=[],add=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const get=n=>inputs[n].body,src=get("source"),pub=get("publicAudit"),full=get("fullAudit"),base=get("parentFull"),api=JSON.parse(get("api")),inv=JSON.parse(get("inverse"));
 const decl=(name,which="source")=>P.apiDecl(get(which),name,inputs[which].identity.git_blob);
 const names=[...src.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),ds=names.map(n=>decl(n)),own=ds.filter(d=>!/^private\b/.test(d.header));
 const main=decl("same_seventeen_forced_exit_eight"),data=decl("SeventeenForcedExitEightData"),prior=decl("same_seventeen_outer_eight","parentSource");
 const clean=d=>d.declaration.slice(0,P.scanLean(d.declaration).trimEnd().length).trimEnd();
 const blocks=P.assertionBlocks(pub),oldBlocks=P.assertionBlocks(base),fullBlocks=P.assertionBlocks(full);
 const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const inventory=s=>{const bs=P.assertionBlocks(s);return [queries(s).length,bs.reduce((n,b)=>{const head=b.slice(0,b.lastIndexOf(":= by"));return n+P.binderArgs(head.slice(7,P.topColon(head))).length;},0),bs.filter(b=>{const proof=b.slice(b.lastIndexOf(":= by")+5);return /\b(?:Iff\.)?rfl\b/.test(proof)||(/constructor/.test(proof)&&/h\.carry_bounds/.test(proof));}).length];};
 for(const[n,v]of Object.entries(inputs))add("whole immutable input "+n,same(H.ident(v.body),v.identity));
 add("selected source pin",inputs.source.identity.git_blob==="3c7b891f85ea1a0c2d4547058d66c7ce246e7eeb");
 add("selected public pin",inputs.publicAudit.identity.git_blob==="30f4b5776eccb329e57c9678b9d4c87380328718");
 add("selected full pin",inputs.fullAudit.identity.git_blob==="8f36124c02244bef2a895fbf63f8237ab154880f");
 add("source-only marker",src.includes("SOURCE_ONLY_UNCOMPILED"));
 add("fixed namespace",ds.every(d=>d.namespace==="Direct196Nongrowth.TwoEntryTenSeventeenForcedExitEight"));
 add("autoImplicit false",src.includes("set_option autoImplicit false"));
 add("async false",src.includes("set_option Elab.async false"));
 add("no unchecked declaration or proof bypass",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*axiom\s/m.test(P.scanLean(src)));
 add("two exact imports",same([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenSeventeenIncomingEight","P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore"]));
 add("11 source declarations",ds.length===11);
 add("exact two public declarations",same(own.map(d=>d.name),["SeventeenForcedExitEightData","same_seventeen_forced_exit_eight"]));
 add("new data 16 binders",data.arity===16);
 add("main exact 17 binders",same(main.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]));
 add("same named parent arguments",same(main.args,prior.args));
 const oldType=main.binders.slice(main.binders.lastIndexOf("(old :")+6).trim().slice(0,-1).trim();
 add("whole prior result is sole old premise",norm(oldType)===norm(prior.type));
 add("whole prior result returned first",norm(main.type)===norm("("+prior.type+") ∧ SeventeenForcedExitEightData L W P J a r u v q h p g b c e f"));
 add("old not reselected",main.body.includes("have kept := old")&&main.body.includes("exact ⟨kept, fifteen"));
 add("no Actual wrapper or new witness",!/\bActual196|Classical\.choose|\bchoose\b|\baxiom\b/.test(P.scanLean(src)));
 for(const d of ds){
   const a=api.own.find(x=>x.name===d.name);
   add("API declaration present "+d.name,!!a);if(!a)continue;
   for(const k of ["header","binders","type"])add("API "+k+" "+d.name,norm(d[k])===norm(a[k]));
   add("API ordered binders "+d.name,same(d.args,a.args));
   add("API body handling "+d.name,d.kind==="def"?norm(d.body)===norm(a.body):a.body===null);
 }
 for(const h of api.literal_helper_reuse){
   const which=h.source.git_blob===inputs.parentSource.identity.git_blob?"parentSource":"guardedOwner";
   const a=decl(h.name),b=decl(h.name,which);
   add("literal helper copy "+h.name,clean(a)===clean(b));
   add("helper full type "+h.name,norm(a.header)===norm(b.header));
 }
 for(const a of api.imported_owners){
   const entry=Object.entries(inputs).find(([,v])=>v.identity.git_blob===a.source.git_blob);
   add("imported owner present "+a.name,!!entry);if(!entry)continue;
   const d=decl(a.name,entry[0]);
   add("imported header "+a.name,norm(d.header)===norm(a.header));
   add("imported complete type "+a.name,norm(d.type)===norm(a.type));
   add("imported audit query "+a.name,queries(full).includes(a.audit_query));
 }
 add("new 20 top-level result fields",fields(data.body).length===20);
 for(const [i,f]of fields(data.body).entries())add("data field "+(i+1)+" unchanged in metadata",norm(f)===norm(api.new_data_fields[i].text));
 add("public inventory 2/33/1",same(inventory(pub),[2,33,1]));
 add("parent inventory 281/2214/154",same(inventory(base),[281,2214,154]));
 add("full inventory 283/2247/155",same(inventory(full),[283,2247,155]));
 add("public full contracts",blocks.length===2);
 for(let i=0;i<own.length;i++){
   add("public full statement/body "+own[i].name,norm(blocks[i])===norm(P.publicExample(own[i])));
   add("public axiom query "+own[i].name,queries(pub)[i]===own[i].qualified);
 }
 add("own namespace precedes public assertion",pub.indexOf("open Direct196Nongrowth.TwoEntryTenSeventeenForcedExitEight")<pub.indexOf("example "));
 add("complete parent audit forward reconstruction",full===inv.full_audit.prepend+base+inv.full_audit.append);
 add("complete parent audit inverse reconstruction",full.slice(inv.full_audit.prepend.length,full.length-inv.full_audit.append.length)===base);
 add("public audit inverse exact",inv.public_audit.body===pub);
 add("new audit appended without import loss",inv.full_audit.append==="\n"+pub.replace(/^import [^\n]+\n/,"").replace(/^\n/,""));
 add("full assertion count exact",fullBlocks.length===oldBlocks.length+blocks.length);
 for(let i=0;i<oldBlocks.length;i++){
   add("inherited literal assertion "+i,fullBlocks[i]===oldBlocks[i]);
   add("inherited ordered query "+i,queries(full)[i]===queries(base)[i]);
 }
 for(let i=0;i<blocks.length;i++)add("new literal full assertion "+i,fullBlocks[oldBlocks.length+i]===blocks[i]);
 const historical=get("checkpoint");let replay=historical;
 for(const [i,s]of inv.checkpoint_to_source.spans.entries()){add("historical forward span unique "+i,replay.split(s.before).length===2);replay=replay.replace(s.before,s.after);}
 add("historical forward exact",replay===src);
 for(const [i,s]of inv.checkpoint_to_source.spans.slice().reverse().entries()){add("historical reverse span unique "+i,replay.split(s.after).length===2);replay=replay.replace(s.after,s.before);}
 add("historical inverse exact",replay===historical);

 const mb=norm(main.body),cell=decl("eighth_forward_cells");
 const includes=(label,text)=>add(label,mb.includes(norm(text)));
 includes("high-fifth uses same System/join/B","eight_entry_accepted_high_fifth L W P a r u v q h p g b system joined incoming");
 includes("R5=7 internally derived","have r57 : r 5 = 7 := by omega");
 includes("genuine R carry bound","have cbr := carry_bounded r W ar.2.2.1");
 includes("U5=15 internally derived","have fifteen : u 5 = 15 := by omega");
 includes("same fifteen classification","eight_entry_fifteen_open L W P a r u v q h p g systemKept fifteen");
 includes("initial P5 inlet complete premises","initial_hp_ports P h p g coupled (by omega) h0 h1 h2 h3 h4 p3 p4 g4");
 includes("P6 ordinary recurrence","change (p 5 + carry p 5) / 10 = 0");
 includes("P7 ordinary recurrence","change (p 6 + carry p 6) / 10 = 0");
 includes("Q7=18 growth inlets","rw [q718] at qc7");
 includes("H7=17 P7=14 true inlets","rw [h717, p714] at hc7");
 includes("P7→G7 uses derived ordinary inlet","rw [p714, g79, pl7] at pc7");
 includes("complete SourceGuard step","nine_band_step P g 7 ag endG guard (by omega) full7.1.1");
 includes("guard-derived G8 bound","have gUpper : g 8 ≤ 9 := by");
 const mapCalls=[
 ["A","mapped_growing_cell L W a r 8 (by omega) aa endA mapA (by omega) room"],
 ["R","mapped_flat_cell W r u 8 ar endR mapR (by omega)"],
 ["U","mapped_flat_cell W u v 8 au endU mapU (by omega)"],
 ["V","mapped_flat_cell W v q 8 av endV mapV (by omega)"],
 ["Q","mapped_growing_cell W P q h 8 (by omega) aq endQ mapQ (by omega) (by omega)"],
 ["H","mapped_flat_cell P h p 8 ah endH mapH (by omega)"],
 ["P","mapped_flat_cell P p g 8 ap endP mapP (by omega)"]];
 for(const [n,s]of mapCalls)includes("same physical cell8 "+n,s);
 const cellContracts=[
 "cellA : GCell a 9 r 0 1 al 1 ab","cellR : Cell r u 1 0 rl rb",
 "cellU : Cell u v 0 1 ul ub","cellV : Cell v q 0 0 vl vb",
 "cellQ : GCell q 18 h 1 1 ql qb qi","cellH : Cell h p 1 0 hl hb",
 "cellP : Cell p g 1 1 pl pb","guardUpper : g ≤ 9"];
 for(const s of cellContracts)add("scalar contract "+s,norm(cell.binders).includes(s));
 add("cell conclusion keeps both correlated modes",norm(cell.type).includes("a = 14 ∧ r = 4 ∧ u = 10 ∧ v = 0 ∧ q = 0")&&norm(cell.type).includes("a = 15 ∧ r = 5 ∧ u = 12 ∧ v = 4 ∧ q = 9"));
 add("cell conclusion fixes actual H/P/G",norm(cell.type).includes("h = 9 ∧ p = 9 ∧ g = 0"));
 add("cell proof retains true inlets and divisions",cell.body.includes("rcases cellQ")&&cell.body.includes("rcases cellH")&&cell.body.includes("rcases cellP")&&cell.body.includes("have hNine : h = 9"));
 includes("complete low8 survives band split","have low8 : NineLowExit P g 8 := by");
 includes("existing coupled low supplier","low_exit_coupled P h p g 8 coupled (by omega) low8");
 includes("existing growing low supplier","growing_low_exit W P q h p g 8 ctx (by omega) (by omega)");
 includes("SAME first exit lower bound","have lower := oldExitBound k positive exited before");
 includes("SAME before-run at physical8","have atEight := before 5 (by omega)");
 includes("first-exit contradiction reads G8=9","change g 8 = 9 at value");
 includes("selected k derived internally","have selected : k = 5 := by omega");
 includes("whole prior before-run retained","exact ⟨selected, by intro n hn; exact before n (by omega)⟩");
 const fs=fields(data.body);
 add("older first family fixed genuine values",norm(fs[16]).includes("b 7 = 4 ∧ b 8 = 7 ∧ c 8 = 3 ∧ e 8 = 1 ∧ f 8 = 0"));
 add("older first family A/Q tied to same B cut",norm(fs[16]).includes("a 8 = 14 + carry b (L - 9) ∧ q 8 = 9 * carry b (L - 9)"));
 add("older second family keeps actual F cut",norm(fs[16]).includes("f 8 = 4 + 9 * carry f (J - 8)"));
 add("older second family B/C correlation",norm(fs[16]).includes("carry b (L - 9) + carry c (L - 9) = 1"));
 add("complete growing low exit field",norm(fs[17])==="GrowingCoupledLowExit W P q h p g 8");
 add("universal first-exit field not existence",norm(fs[18]).startsWith("(∀ k, 1 ≤ k →"));
 add("universal return field not new selection",norm(fs[19]).startsWith("(∀ k returnIndex, 1 ≤ k →"));
 const post=decl("same_post_return","Q617EXIT_POST_OWNER").type;
 const supplied=post.replace(/\bj\b/g,"(3 + k)").replace(/\br\b/g,"returnIndex"),normalized=post.replace(/\bj\b/g,"8").replace(/\br\b/g,"returnIndex");
 add("complete original PostReturn metadata",norm(post)===norm(api.full_post_return.original_type));
 add("complete supplied PostReturn metadata",norm(supplied)===norm(api.full_post_return.supplied_type));
 add("complete normalized PostReturn metadata",norm(normalized)===norm(api.full_post_return.normalized_type));
 add("complete input PostReturn in definition and local proof",norm(src).split(norm(supplied)).length-1===2);
 add("complete output PostReturn in definition/proof/transport",norm(src).split(norm(normalized)).length-1===3);
 includes("exit index equality derives from forced k","have index : 3 + k = 8 := by omega");
 includes("same complete post equality transport","simpa only [index] using post");
 includes("existing return strict inequality","have later := samePost.1.1");
 add("original FirstGReturn strict order",norm(decl("FirstGReturn","firstReturnOwner").body).startsWith("j < r ∧ r < P ∧"));
 add("returns retain only lower bound",norm(fs[19]).endsWith("∧ 9 ≤ returnIndex)"));
 add("no exact later return claim",!/\breturnIndex\s*=\s*9\b/.test(data.body));
 add("parent source peer is source-only",/UNCOMPILED/.test(get("parentPeer")));
 add("public data has no added actual witness",!/\bCanonical|\bActual|\b∃/.test(data.header));
 const used=[];
 for(const [which,names]of[
 ["Q617EXIT_HIGH_OWNER",["eight_entry_accepted_high_fifth"]],
 ["Q617EXIT_FIFTEEN_OWNER",["EightEntrySystem","EightEntryPorts","eight_entry_fifteen_open"]],
 ["Q617EXIT_BAND_OWNER",["NineBandAt","NineLowExit","nine_band_step"]],
 ["Q617EXIT_COUPLED_OWNER",["SameCoupledContext","CoupledNineAt","CoupledLowExit","low_exit_coupled"]],
 ["Q617EXIT_GROWING_OWNER",["SameGrowingCoupledContext","GrowingCoupledNineAt","GrowingCoupledLowExit","growing_low_exit"]],
 ["Q617EXIT_POST_OWNER",["same_post_return"]],
 ["firstReturnOwner",["FirstGReturn"]],
 ["foundationOwner",["carry","next_column_overflow_interior"]]]){
   for(const n of names){const d=decl(n,which);used.push({name:n,owner:inputs[which].identity,header:d.header,type:d.type,body:d.kind==="def"?d.body:null});add("used declaration available "+which+" "+n,!!d.header);}
 }
 return {schema:"p196.manager365.forced-exit.peer-checks.v1",status:"SOURCE_API_SCOPE_INSPECTION_ONLY_UNCOMPILED",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,selected:{source:inputs.source.identity,public:inputs.publicAudit.identity,full:inputs.fullAudit.identity},counts:{public:inventory(pub),full:inventory(full)},used_contracts:used,qualification:"Deterministic text/API/body-preservation checks plus separately recorded mathematical inspection. No Lean parser, elaborator, kernel, provider or native invocation; no arithmetic enumeration."};
};

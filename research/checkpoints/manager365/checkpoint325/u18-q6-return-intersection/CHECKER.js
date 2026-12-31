
"use strict";
const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const S=Function("\"use strict\";\nfunction scan(source) {\n  const ns = (source.match(/^namespace ([A-Za-z0-9_.']+)\\s*$/m) || [])[1];\n  if (!ns) throw new Error(\"No unique module namespace\");\n  const opens = [...source.matchAll(/^open [^\\n]+/gm)].map(m=>m[0]);\n  const starts = [...source.matchAll(/^(private\\s+)?(def|theorem)\\s+([A-Za-z0-9_']+)/gm)];\n  const result = [];\n  for (let z=0;z<starts.length;z++) {\n    const m=starts[z], end0=z+1<starts.length?starts[z+1].index:source.length;\n    let end=end0;\n    const tail=source.slice(m.index,end0), stop=tail.search(/^(?:#print axioms|end [A-Za-z0-9_.']+)\\b/m);\n    if(stop>=0)end=m.index+stop;\n    const declaration=source.slice(m.index,end).trimEnd();\n    let depth=0, separator=-1;\n    for(let i=m[0].length;i<declaration.length-1;i++) {\n      const c=declaration[i];\n      if(c===\"(\"||c===\"[\"||c===\"{\")depth++;\n      if(c===\")\"||c===\"]\"||c===\"}\")depth--;\n      if(depth<0)throw new Error(\"Unbalanced header: \"+m[3]);\n      if(depth===0&&declaration.slice(i,i+2)===\":=\"){separator=i;break;}\n    }\n    if(separator<0)throw new Error(\"Missing declaration assignment: \"+m[3]);\n    const header=declaration.slice(0,separator).trimEnd();\n    if(/\\blet\\b/.test(header))throw new Error(\"Result-type let requires explicit delimiter support: \"+m[3]);\n    const body=declaration.slice(separator+2).trim();\n    let cursor=m[0].length, bindStart=cursor, bindEnd=cursor;\n    const args=[];\n    while(cursor<header.length) {\n      while(/\\s/.test(header[cursor]||\"\"))cursor++;\n      const c=header[cursor];\n      if(c!==\"(\"&&c!==\"{\"&&c!==\"[\")break;\n      const start=cursor, close=c===\"(\"?\")\":c===\"{\"?\"}\":\"]\";\n      let d=1; cursor++;\n      while(cursor<header.length&&d>0){\n        if(header[cursor]===c)d++;\n        if(header[cursor]===close)d--;\n        cursor++;\n      }\n      if(d)throw new Error(\"Unbalanced binder: \"+m[3]);\n      const inside=header.slice(start+1,cursor-1), colon=inside.indexOf(\":\");\n      if(colon<0)throw new Error(\"Unnamed or untyped public binder: \"+m[3]);\n      const names=inside.slice(0,colon).trim().split(/\\s+/);\n      if(names.some(n=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)))\n        throw new Error(\"Unsupported binder spelling: \"+m[3]);\n      args.push(...names);bindEnd=cursor;\n    }\n    while(/\\s/.test(header[cursor]||\"\"))cursor++;\n    if(header[cursor]!==\":\")throw new Error(\"Missing result-type colon: \"+m[3]);\n    const type=header.slice(cursor+1).trim();\n    result.push({name:m[3],qualified:ns+\".\"+m[3],namespace:ns,private:!!m[1],\n      kind:m[2],header,binders:header.slice(bindStart,bindEnd).trim(),args,arity:args.length,\n      type,body,declaration,opens,offset:m.index,end});\n  }\n  return result;\n}\nreturn {scan};\n")();
const P=Function("\"use strict\";\nfunction mask(s){let out=s.split(\"\"),block=0,line=false,str=false;for(let i=0;i<s.length;i++){if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}if(block){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";block++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";block--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;continue;}if(s[i]==='\"')str=false;if(s[i]!==\"\\n\")out[i]=\" \";continue;}if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";block=1;i++;}else if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}else if(s[i]==='\"'){out[i]=\" \";str=true;}}if(block||str)throw Error(\"Unclosed masked content\");return out.join(\"\");}\nfunction top(s,token){const t=mask(s);let depth=0;for(let i=0;i<=t.length-token.length;i++){if(depth===0&&t.slice(i,i+token.length)===token)return i;if(\"([{⟨\".includes(t[i]))depth++;if(\")]}⟩\".includes(t[i]))depth--;}return -1;}\nfunction blocks(s){const out=[],starts=[...s.matchAll(/^example\\b/gm)],qs=[...s.matchAll(/^#print axioms ([^\\s]+)[ \\t]*$/gm)].map(m=>m[1]);if(starts.length!==qs.length)throw Error(\"Unpaired counts\");for(let z=0;z<starts.length;z++){const off=starts[z].index,next=z+1<starts.length?starts[z+1].index:s.length;let block=s.slice(off,next);const stop=block.search(/^(?:#print axioms|open |set_option |import |end )/m);if(stop>=0)block=block.slice(0,stop);block=block.trimEnd();const sep=top(block,\":= by\");if(sep<0)throw Error(\"Missing example proof delimiter \"+qs[z]);const head=block.slice(7,sep).trim();let pos=0,end=0,args=[];while(pos<head.length){while(/\\s/.test(head[pos]||\"\"))pos++;if(!\"([{\".includes(head[pos]||\"\\0\"))break;const start=pos;let d=0;do{if(\"([{\".includes(head[pos]))d++;if(\")]}\".includes(head[pos]))d--;pos++;}while(pos<head.length&&d);if(d)throw Error(\"binder depth\");const inside=head.slice(start+1,pos-1),colon=top(inside,\":\");if(colon<0)throw Error(\"binder colon\");args.push(...inside.slice(0,colon).trim().split(/\\s+/));end=pos;}while(/\\s/.test(head[pos]||\"\"))pos++;if(head[pos]!==\":\")throw Error(\"type colon \"+qs[z]);out.push({query:qs[z],binders:head.slice(0,end),args,type:head.slice(pos+1).trim(),proof:block.slice(sep+5).trim(),block,offset:off,opens:[...s.slice(0,off).matchAll(/^open (.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/))});}return out;}\nreturn {mask,top,blocks};")();
return function check(I){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g,""),clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>S.scan(s).map(d=>({...d,body:clean(d.body),declaration:clean(d.declaration)}));
 const own=scan(I.source),A=JSON.parse(I.api),V=JSON.parse(I.inverse),pub=P.blocks(I.public_audit),full=P.blocks(I.full_audit);
 const ancestral=scan(I.parent_ancestral),returns=scan(I.parent_return),get=(a,n)=>{const d=a.find(x=>x.name===n);if(!d)throw Error(n);return d;};
 for(const [name,id]of Object.entries(I.identities))ck("identity/"+name,eq(H.ident(I[name]),id));
 ck("two exact imports",eq([...I.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryTenEighteenAncestralReturnCore","P196.Direct196Nongrowth.TwoEntryTenEighteenExitReturn"]));
 ck("nine declarations",own.length===9&&own.filter(d=>d.private).length===5);
 for(const d of own){
  const a=[...A.own,...A.private].find(x=>x.name===d.name);
  ck(d.name+"/header",a.header===d.header);ck(d.name+"/body",a.body===d.body);ck(d.name+"/args",eq(a.args,d.args));ck(d.name+"/source owner",a.owner===I.identities.source.git_blob);
 }
 function contract(d,b,label){
  ck(label+"/full binders",d.binders===b.binders);ck(label+"/ordered args",eq(d.args,b.args));
  const t=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
  ck(label+"/full type or body",norm(b.type)===norm(t));
  const p=d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ");
  ck(label+"/proof application",norm(b.proof)===norm(p));
 }
 own.filter(d=>!d.private).forEach(d=>{
  const b=pub.find(x=>x.query===d.qualified);contract(d,b,"public/"+d.name);
  ck(d.name+"/own namespace open",b.opens.includes(d.namespace));
 });
 ck("public4/36/3",pub.length===4&&pub.reduce((n,b)=>n+b.args.length,0)===36&&pub.filter(b=>b.proof==="exact Iff.rfl").length===3);
 for(const a of A.used_source_declarations){
  const source=a.owner===I.identities.parent_ancestral.git_blob?ancestral:returns;
  const d=get(source,a.name),b=full.find(x=>x.query===d.qualified);
  ck("used/"+d.name+"/header",a.header===d.header);ck("used/"+d.name+"/body",a.body===d.body);
  contract(d,b,"used/"+d.name);
 }
 for(const a of A.inherited_complete_contracts)ck("inherited complete/"+a.qualified,full.some(b=>b.query===a.qualified&&b.block===a.complete_example));
 const main=get(own,"eighteen_return_intersection"),old=get(ancestral,"eighteen_ancestral_sixth");
 ck("same13 original raw args",eq(main.args,old.args)&&main.arity===13);
 ck("same raw input binder bytes",main.binders===old.binders);
 ck("whole37 result first",norm(main.type)===norm("("+old.type+") ∧ EighteenReturnIntersectionData L W P a r u v q h p g"));
 ck("one37 call",(main.body.match(/\beighteen_ancestral_sixth\b/g)||[]).length===1);
 ck("onef14e call",(main.body.match(/\beighteen_from_supplied\b/g)||[]).length===1);
 ck("same37 supplied arguments",norm(main.body).includes(norm("eighteen_ancestral_sixth L W P a r u v q h p g b old")));
 ck("samef14e supplied arguments",norm(main.body).includes(norm("eighteen_from_supplied L W P a r u v q h p g system firstExit eighteen")));
 ck("u18 internal",main.body.includes("have eighteen : u 5 = 18 := upstream.1"));
 ck("context internal",main.body.includes("have ctx := system.2.2.1"));
 const out=get(own,"EighteenReturnIntersectionData");
 ck("entire exit record first",out.body.startsWith("EighteenExitData W P q h p g ∧"));
 ck("higher13to18 explicit",out.body.includes("(q 6 = 10 ∨ q 6 = 11 ∨ (13 ≤ q 6 ∧ q 6 ≤ 18))"));
 ck("twelve excluded explicitly",out.body.includes("q 6 ≠ 12"));
 ck("complete same supplied return call",main.body.includes("exitData.2.2.2.2 k returnIndex positive exitAt before first"));
 ck("inherited return result first",main.body.includes("exact ⟨inherited, tenReturn, elevenReturn, oneReturn, zeroReturn⟩"));
 ck("both actual return clocks retained",out.body.includes("FirstGReturn P g (3 + k) returnIndex")&&out.body.includes("FirstGReturn P g 5 returnIndex"));
 ck("both whole PostReturn records retained",out.body.includes("RetainedPostReturn W P q h p g (3 + k) returnIndex")&&out.body.includes("RetainedPostReturn W P q h p g 5 returnIndex"));
 ck("conditional ten return6",out.body.includes("(q 6 = 10 → returnIndex = 6)"));
 ck("conditional eleven delayed",out.body.includes("(q 6 = 11 → 7 ≤ returnIndex)"));
 ck("one exit iff retained",out.body.includes("(g 5 = 1 → (returnIndex = 6 ↔ q 6 = 10))"));
 ck("zero exit full following",out.body.includes("HighFollowingNine W P q h p g 5"));
 const ten=get(own,"following_ten_ports"),twelve=get(own,"following_twelve_impossible");
 for(const d of [ten,twelve]){
  ck(d.name+"/actual same g bound",d.body.includes("carry_bounded g P ag.2.2.1 (P - 7)"));
  ck(d.name+"/actual guard extraction",d.body.includes("lowGuard"));
  ck(d.name+"/exact residue argument",d.body.includes("Nat.mod_eq_of_lt"));
 }
 ck("ten actual p bit retained",get(own,"EighteenTenFollowingPorts").body.includes("g 6 = 17 + carry p (P - 7)"));
 ck("ten full guarded column",get(own,"EighteenTenFollowingPorts").body.includes("GuardedRColumn P g 6"));
 ck("eleven all three modes",get(own,"EighteenElevenFollowingPorts").body.includes("g 5 = 2 ∧ p 6 = 0 ∧ g 6 = 1 + carry p (P - 7)"));
 ck("no independent q7 premise",main.binders===old.binders&&!main.binders.includes("(q7"));
 const p1=P.blocks(I.parent_return_audit),p2=P.blocks(I.parent_ancestral_audit);
 ck("parent257/34 assertion counts",p1.length===257&&p2.length===34);
 p1.forEach((b,i)=>ck("literal f14e assertion/"+i,b.block===full[i].block&&b.query===full[i].query));
 p2.forEach((b,i)=>ck("literal37 assertion/"+i,b.block===full[257+i].block&&b.query===full[257+i].query));
 pub.forEach((b,i)=>ck("literal new assertion/"+i,b.block===full[291+i].block&&b.query===full[291+i].query));
 ck("full295/2251/166",full.length===295&&full.reduce((n,b)=>n+b.args.length,0)===2251&&full.filter(b=>/\brfl\b/.test(P.mask(b.proof))||b.proof.includes("h.width, h.columns, h.carry_bounds, h.digits")).length===166);
 ck("267 unique queries explicitly distinguished",new Set(full.map(b=>b.query)).size===267&&A.counts.full.unique_queries===267);
 const strip=s=>s.replace(/^import[^\n]*\n/gm,""),suffix="\n"+strip(I.parent_ancestral_audit)+"\n"+strip(I.public_audit);
 ck("complete audit forward",I.full_audit===V.full_forward.prefix+I.parent_return_audit+suffix);
 ck("complete audit inverse",I.full_audit.slice(V.full_forward.prefix.length,-suffix.length)===I.parent_return_audit);
 ck("declared carry owner",!I.full_audit.includes("FoldedDecimal.carry"));
 ck("imports before assertions",![...I.full_audit.matchAll(/^import /gm)].some(m=>m.index>I.full_audit.indexOf("\nexample")));
 ck("strict options",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 ck("no proof placeholder/axiom/native_decide",!/\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(P.mask(I.source)));
 ck("no new Actual endpoint",!own.some(d=>/^(?:actual_|retain_same_|enrich_same_)/.test(d.name)));
 ck("new module only",V.operation==="ADD_ONLY_NEW_MODULE"&&V.no_source_replacement===true);
 return {schema:"p196.agent295.u18-return-intersection.checks.v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_SOURCE_DATA_ONLY":"FINDINGS",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,qualification:"Text/API/custody checks only. No proof elaboration, native execution, fixture search or independent peer acceptance."};
};

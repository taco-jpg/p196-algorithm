
"use strict";
const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const S=Function("\"use strict\";\nfunction scan(source) {\n  const ns = (source.match(/^namespace ([A-Za-z0-9_.']+)\\s*$/m) || [])[1];\n  if (!ns) throw new Error(\"No unique module namespace\");\n  const opens = [...source.matchAll(/^open [^\\n]+/gm)].map(m=>m[0]);\n  const starts = [...source.matchAll(/^(private\\s+)?(def|theorem)\\s+([A-Za-z0-9_']+)/gm)];\n  const result = [];\n  for (let z=0;z<starts.length;z++) {\n    const m=starts[z], end0=z+1<starts.length?starts[z+1].index:source.length;\n    let end=end0;\n    const tail=source.slice(m.index,end0), stop=tail.search(/^(?:#print axioms|end [A-Za-z0-9_.']+)\\b/m);\n    if(stop>=0)end=m.index+stop;\n    const declaration=source.slice(m.index,end).trimEnd();\n    let depth=0, separator=-1;\n    for(let i=m[0].length;i<declaration.length-1;i++) {\n      const c=declaration[i];\n      if(c===\"(\"||c===\"[\"||c===\"{\")depth++;\n      if(c===\")\"||c===\"]\"||c===\"}\")depth--;\n      if(depth<0)throw new Error(\"Unbalanced header: \"+m[3]);\n      if(depth===0&&declaration.slice(i,i+2)===\":=\"){separator=i;break;}\n    }\n    if(separator<0)throw new Error(\"Missing declaration assignment: \"+m[3]);\n    const header=declaration.slice(0,separator).trimEnd();\n    if(/\\blet\\b/.test(header))throw new Error(\"Result-type let requires explicit delimiter support: \"+m[3]);\n    const body=declaration.slice(separator+2).trim();\n    let cursor=m[0].length, bindStart=cursor, bindEnd=cursor;\n    const args=[];\n    while(cursor<header.length) {\n      while(/\\s/.test(header[cursor]||\"\"))cursor++;\n      const c=header[cursor];\n      if(c!==\"(\"&&c!==\"{\"&&c!==\"[\")break;\n      const start=cursor, close=c===\"(\"?\")\":c===\"{\"?\"}\":\"]\";\n      let d=1; cursor++;\n      while(cursor<header.length&&d>0){\n        if(header[cursor]===c)d++;\n        if(header[cursor]===close)d--;\n        cursor++;\n      }\n      if(d)throw new Error(\"Unbalanced binder: \"+m[3]);\n      const inside=header.slice(start+1,cursor-1), colon=inside.indexOf(\":\");\n      if(colon<0)throw new Error(\"Unnamed or untyped public binder: \"+m[3]);\n      const names=inside.slice(0,colon).trim().split(/\\s+/);\n      if(names.some(n=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)))\n        throw new Error(\"Unsupported binder spelling: \"+m[3]);\n      args.push(...names);bindEnd=cursor;\n    }\n    while(/\\s/.test(header[cursor]||\"\"))cursor++;\n    if(header[cursor]!==\":\")throw new Error(\"Missing result-type colon: \"+m[3]);\n    const type=header.slice(cursor+1).trim();\n    result.push({name:m[3],qualified:ns+\".\"+m[3],namespace:ns,private:!!m[1],\n      kind:m[2],header,binders:header.slice(bindStart,bindEnd).trim(),args,arity:args.length,\n      type,body,declaration,opens,offset:m.index,end});\n  }\n  return result;\n}\nreturn {scan};\n")();
const P=Function("\"use strict\";\nfunction mask(s){let out=s.split(\"\"),block=0,line=false,str=false;for(let i=0;i<s.length;i++){if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}if(block){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";block++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";block--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;continue;}if(s[i]==='\"')str=false;if(s[i]!==\"\\n\")out[i]=\" \";continue;}if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";block=1;i++;}else if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}else if(s[i]==='\"'){out[i]=\" \";str=true;}}if(block||str)throw Error(\"Unclosed masked content\");return out.join(\"\");}\nfunction top(s,token){const t=mask(s);let depth=0;for(let i=0;i<=t.length-token.length;i++){if(depth===0&&t.slice(i,i+token.length)===token)return i;if(\"([{⟨\".includes(t[i]))depth++;if(\")]}⟩\".includes(t[i]))depth--;}return -1;}\nfunction blocks(s){const out=[],starts=[...s.matchAll(/^example\\b/gm)],qs=[...s.matchAll(/^#print axioms ([^\\s]+)[ \\t]*$/gm)].map(m=>m[1]);if(starts.length!==qs.length)throw Error(\"Unpaired counts\");for(let z=0;z<starts.length;z++){const off=starts[z].index,next=z+1<starts.length?starts[z+1].index:s.length;let block=s.slice(off,next);const stop=block.search(/^(?:#print axioms|open |set_option |import |end )/m);if(stop>=0)block=block.slice(0,stop);block=block.trimEnd();const sep=top(block,\":= by\");if(sep<0)throw Error(\"Missing example proof delimiter \"+qs[z]);const head=block.slice(7,sep).trim();let pos=0,end=0,args=[];while(pos<head.length){while(/\\s/.test(head[pos]||\"\"))pos++;if(!\"([{\".includes(head[pos]||\"\\0\"))break;const start=pos;let d=0;do{if(\"([{\".includes(head[pos]))d++;if(\")]}\".includes(head[pos]))d--;pos++;}while(pos<head.length&&d);if(d)throw Error(\"binder depth\");const inside=head.slice(start+1,pos-1),colon=top(inside,\":\");if(colon<0)throw Error(\"binder colon\");args.push(...inside.slice(0,colon).trim().split(/\\s+/));end=pos;}while(/\\s/.test(head[pos]||\"\"))pos++;if(head[pos]!==\":\")throw Error(\"type colon \"+qs[z]);out.push({query:qs[z],binders:head.slice(0,end),args,type:head.slice(pos+1).trim(),proof:block.slice(sep+5).trim(),block,offset:off,opens:[...s.slice(0,off).matchAll(/^open (.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/))});}return out;}\nreturn {mask,top,blocks};")();
function fields(input){
 const s=input.replace(/\/-[\s\S]*?-\//g," ").trim();
 if(s.startsWith("∃ ")){let depth=0,at=-1;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(s[i]===","&&depth===0){at=i;break;}}if(at<0)throw Error("existential");const names=s.slice(1,at).trim().split(/\s+/);return names.map(x=>({exists:x})).concat(fields(s.slice(at+1)));}
 let depth=0;for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(s[i]==="∧"&&depth===0)return[{field:s.slice(0,i).trim()}].concat(fields(s.slice(i+1)));}
 return [{field:s}];
}
return function review(I){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>P.mask(s).replace(/\s+/g,""),clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
 const scan=s=>S.scan(s).map(d=>({...d,body:clean(d.body),declaration:clean(d.declaration)}));
 const src=scan(I.source),parent=scan(I.parent),A=JSON.parse(I.api),V=JSON.parse(I.inverse),sup=JSON.parse(I.supply);
 const get=(ds,n)=>{const d=ds.find(x=>x.name===n);if(!d)throw Error("Missing "+n);return d;},d=n=>get(src,n);
 const pub=P.blocks(I.public_audit),full=P.blocks(I.full_audit),oldfull=P.blocks(I.parent_audit);
 for(const[name,id]of Object.entries(I.identities))ck("input/"+name,eq(H.ident(I[name]),id));
 const ac=JSON.parse(I.author_complete),ar=JSON.parse(I.author_receipt);
 ck("complete hash",eq(H.ident(I.author_complete),I.complete_identity));ck("receipt hash",eq(H.ident(I.author_receipt),I.receipt_identity));
 ck("11 author records",ac.records.length===11&&ar.member_count===11);
 for(const r of ac.records){ck("member/"+r.path,eq(H.ident(r.body),r.identity));ck("receipt/"+r.path,ar.members.some(x=>x.path===r.path&&eq(x.identity,r.identity)));}
 ck("author reproduction byte exact",I.author_reproduction===ac.records.find(r=>r.path==="CHECKS.json").body);
 const au=JSON.parse(I.author_reproduction);ck("author515",au.passed===515&&au.comparisons===515);
 const own=src.filter(x=>!x.private);
 ck("own5/45/3",own.length===5&&own.reduce((n,x)=>n+x.arity,0)===45&&own.filter(x=>x.kind==="def").length===3);
 function contract(x,b,label){
  ck(label+"/binders",x.binders===b.binders);ck(label+"/args",eq(x.args,b.args));
  const type=x.kind==="def"?x.qualified+" "+x.args.join(" ")+" ↔ ("+x.body+")":x.type;
  ck(label+"/full type",norm(type)===norm(b.type));
  const proof=x.kind==="def"?"exact Iff.rfl":"exact "+x.qualified+" "+x.args.join(" ");
  ck(label+"/application",norm(proof)===norm(b.proof));
 }
 for(const x of own){
  const a=A.own.find(y=>y.name===x.name),b=pub.find(y=>y.query===x.qualified);
  ck(x.name+"/API header",x.header===a.header);ck(x.name+"/API body",x.body===a.body);
  ck(x.name+"/API owner",a.owner===I.identities.source.git_blob);
  contract(x,b,"public/"+x.name);ck(x.name+"/namespace",b.opens.includes(x.namespace));
 }
 ck("18 supplier declarations",A.used.length===18);
 for(const a of A.used){
  const x=get(scan(I[a.input]),a.name),b=full.find(y=>y.query===a.qualified);
  ck("used/"+a.name+"/source",eq(H.ident(I[a.input]),a.source));
  ck("used/"+a.name+"/header",x.header===a.header);ck("used/"+a.name+"/body",x.body===a.body);
  ck("used/"+a.name+"/args",eq(x.args,a.args)&&x.arity===a.arity);contract(x,b,"used/"+a.name);
 }
 const op=get(parent,"TenEightExcludedExitJoinAt"),oa=get(parent,"ActualTenEightExcludedExitJoinHistory");
 const phase=d("TenEightRemainingUpstreamAt"),actual=d("ActualTenEightRemainingUpstreamHistory");
 ck("whole phase parent",phase.body==="TenEightExcludedExitJoinAt t W P w d p g ∧\n  "+op.body+" ∧\n"+V.phase_suffix);
 ck("whole Actual parent",actual.body==="ActualTenEightExcludedExitJoinHistory t P d p g ∧\n  "+oa.body+" ∧\n"+V.actual_suffix);
 ck("inverse old bodies",V.parent_phase_body===op.body&&V.parent_actual_body===oa.body);
 const of=fields(op.body),nf=fields(phase.body),af=fields(oa.body),an=fields(actual.body);
 ck("phase105to107",of.length===105&&nf.length===107);ck("Actual51to53",af.length===51&&an.length===53);
 of.forEach((x,i)=>ck("phase field/"+(i+1),eq(x,nf[i+1])));af.forEach((x,i)=>ck("Actual field/"+(i+1),eq(x,an[i+1])));
 const en=d("enrich_same_ten_eight_remaining_upstream"),ret=d("retain_same_ten_eight_remaining_upstream");
 const split=s=>s.split(",").map(x=>x.trim()),last=s=>split(s.slice(s.lastIndexOf("  exact\n    ⟨")+13).replace(/⟩\s*$/,""));
 ck("phase destructuring",eq(split(en.body.match(/rcases history with\s*⟨([\s\S]*?)⟩/)[1]),sup.phase_inputs));
 ck("Actual destructuring",eq(split(ret.body.match(/rcases selected with\s*⟨([\s\S]*?)⟩/)[1]),sup.actual_inputs));
 ck("phase constructor",eq(last(en.body),["kept",...sup.phase_inputs,"remaining"]));ck("Actual constructor",eq(last(ret.body),["parent",...sup.actual_inputs,"enrich"]));
 const oldret=get(parent,"retain_same_ten_eight_excluded_exit_join");
 ck("Original9 exact",ret.binders===oldret.binders&&eq(ret.args,oldret.args)&&ret.arity===9);
 ck("Original9 supply",sup.Original9===ret.binders&&eq(sup.Original9_args,ret.args)&&sup.actual_caller_additions.length===0);
 const donor=scan(I.helper_donor);
 for(const x of src.filter(y=>y.private)){const h=get(donor,x.name),v=V.private_donors.find(z=>z.name===x.name);
  ck("helper/"+x.name+"/literal",x.declaration===h.declaration&&x.declaration===v.literal);
  ck("helper/"+x.name+"/hash",eq(H.ident(x.declaration),v.identity));
 }
 const one=(s,w)=>(s.match(new RegExp("\\b"+w+"\\b","g"))||[]).length===1;
 ck("one548575 call",one(P.mask(I.source),"actual_two_fourteen_incoming_history"));
 ck("one shared outer supply",one(en.body,"supply_same_outer_history"));
 ck("one same C transport",one(en.body,"same_c_incoming"));
 ck("one parent endpoint",one(ret.body,"retain_same_ten_eight_excluded_exit_join"));
 ck("parent exact inputs",ret.body.includes("retain_same_ten_eight_excluded_exit_join t P d p g ht old fourth start"));
 ck("same w callback",ret.body.includes("enrich_same_ten_eight_remaining_upstream t W P w d p g (oldJoinEnrich q10)"));
 ck("same B/C transport",en.body.includes("same_c_incoming t L K H b c beforeB.2.1 beforeC")&&en.body.includes("supply_same_outer_history t L K H b c room beforeB.2.1 beforeC"));
 ck("shared scope before branches",en.body.indexOf("obtain ⟨e, I, f, J, n, supplied⟩")<en.body.indexOf("have fifteenData"));
 ck("same system",en.body.includes("have system := (eight q48).1"));
 ck("same FirstExit",en.body.includes("have firstExit := (eight q48).2.2"));
 ck("same IncomingB",en.body.includes("have incoming := (accepted q48).1"));
 ck("room internally",en.body.includes("have room : 8 < L := system.1"));
 ck("exact ql5 field",fields(get(scan(I.entry),"EightEntryPorts").body)[9].field==="carry q 5 = 0");
 ck("ql5 extraction",en.body.includes("_q4, low, _rest")&&en.body.includes("exact low"));
 ck("same zero join",en.body.includes("simpa only [ql5] using joined"));
 ck("u15 old exclusion",en.body.includes("False.elim (notEight q48 fifteen q68)"));
 const rows="(columnSum a L) (columnSum r M) (columnSum u U) (columnSum v V) (columnSum w W) (columnSum d P) p g",older=rows+" (columnSum b K) (columnSum c H) (columnSum e I) (columnSum f J)";
 for(const[name,args,tail]of[
 ["same_seventeen_outer_six","L W P J "+older,"system zeroJoin incoming incomingC physical fifteen q617"],
 ["same_seventeen_outer_seven","L W P J "+older,"sixResult"],
 ["same_seventeen_outer_eight","L W P J "+older,"sevenResult"],
 ["seventeen_older_from_original_supplied","L W P J "+older,"system zeroJoin incoming firstExit u17 incomingC physical"],
 ["eight_eighteen_upstream","L W P "+rows+" (columnSum b K)","system zeroJoin incoming u18"]]){
  ck("call/"+name+"/single",one(en.body,name));ck("call/"+name+"/ordered SAME inputs",norm(en.body).includes(norm(name+" "+args+" "+tail)));
 }
 const out=fields(d("EightRemainingUpstreamData").body);
 ck("nine complete shared output fields",out.length===9);
 ["EightEntrySystem L W P a r u v q h p g","GrowingTenJoin L 0 a r u","EightAcceptedIncoming L a b","EightFirstExitData W P u v q h p g","EightSevenSecondIncoming L b c","EightSevenOuterIncoming L J c e f"].forEach((x,i)=>ck("whole base/"+i,norm(out[i].field)===norm(x)));
 ck("whole u15 nested output",norm(out[6].field)===norm("(u 5 = 15 → q 6 = 17 ∧ ("+get(scan(I.eight),"same_seventeen_outer_eight").type+"))"));
 ck("whole u17 output",norm(out[7].field)===norm("(u 5 = 17 → EightSeventeenOlderData L W P J a r u v q h p g b c e f)"));
 ck("whole u18 output",norm(out[8].field)===norm("(u 5 = 18 → ("+get(scan(I.u18),"eight_eighteen_upstream").type+"))"));
 ck("no37dad promotion",!I.source.includes("eighteen_ancestral_sixth"));
 ck("329 inherited assertions",oldfull.length===329);
 oldfull.forEach((b,i)=>ck("old full contract/"+i,b.block===full[i].block&&b.query===full[i].query));
 const more=[0,1,2,3,4].flatMap(i=>P.blocks(I["public"+i]));ck("20 existing new supplier contracts",more.length===20);
 more.forEach((b,i)=>ck("supplier full contract/"+i,b.block===full[329+i].block&&b.query===full[329+i].query));
 pub.forEach((b,i)=>ck("own full contract/"+i,b.block===full[349+i].block&&b.query===full[349+i].query));
 ck("354 unique queries",full.length===354&&new Set(full.map(x=>x.query)).size===354);
 ck("2925 ordered inputs",full.reduce((n,x)=>n+x.args.length,0)===2925);
 ck("191 complete bodies",full.filter(b=>/\brfl\b/.test(P.mask(b.proof))||b.proof.includes("h.width, h.columns, h.carry_bounds, h.digits")).length===191);
 const strip=s=>s.replace(/^import[^\n]*\n/gm,""),suffix="\n"+[0,1,2,3,4].map(i=>strip(I["public"+i])).join("\n")+"\n"+strip(I.public_audit);
 ck("full forward inverse",I.full_audit===V.audit_recipe.prefix+I.parent_audit+suffix&&I.full_audit.slice(V.audit_recipe.prefix.length,-suffix.length)===I.parent_audit);
 ck("declared carry owner",!I.full_audit.includes("FoldedDecimal.carry"));
 ck("imports before assertions",![...I.full_audit.matchAll(/^import /gm)].some(m=>m.index>I.full_audit.indexOf("\nexample")));
 ck("strict source options",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 ck("no added axiom or unfinished proof",!/\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(P.mask(I.source)));
 ck("no independent replacement witness",!/\b(?:Classical\.choose|Nat\.find|choose)\b/.test(P.mask(I.source)));
 ck("source-only author scope",ac.execution.lean===false&&ac.execution.native===false&&ac.execution.new_admissions===0);
 return {schema:"p196.agent295.root205.checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"FINDINGS",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,qualification:"Cloud-JS identity/source/API comparisons only. Mathematical composition inspection is separately documented. No Lean or native execution."};
};

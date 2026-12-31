return function checkSixteenEight(inputs){
const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const audits=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const fields=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();
const expected={"source":{"bytes":22528,"sha256":"cbd18c383cc5d7106b33619e00e64546b536cecdeb8f236c2657f549da7f4c80","git_blob":"415e42db71dac99141e45d3bbb2c64a0eb60d336"},"public_audit":{"bytes":16759,"sha256":"847d676a852510d3adea20cf34155c2d14e516aa5ea07b469c432a82f76397c4","git_blob":"ebb63f587c37d5e94fd30ea456a0bd77aceb185b"},"full_audit":{"bytes":375887,"sha256":"2d6a22925cdb0a2dd227f9c24b50b58dcdd9c9b694e6f9e23dc47b8041b13e8f","git_blob":"957d5456be3b0e18f9bb052854f0923464d8c889"},"parent_source":{"bytes":40464,"sha256":"108c21c7c0abf7a2b584fd8f23cb53016d0486c4e32751a3cc62bcf5412ffd9d","git_blob":"f14e64269076a382069143ad619cff47b19757b9"},"parent_audit":{"bytes":359128,"sha256":"a5a6bc9cb696b811a4be53d86181f4bb6fb1a5fa411e921558b85476a797f614","git_blob":"f3469d80236d3895716896c334db7b27a90dfe45"},"zero":{"bytes":8041,"sha256":"c56bcf0f50d57aef514e84850844e1cab91d6f7b52b7fdd258be1cdf66c97aa5","git_blob":"58012d0bb5f1e7312ae8f4971d56b58965ef39c6"},"entry":{"bytes":35961,"sha256":"452c5e7d76a7dd7bbe2a970aa5c1b30c18aaf624c640bd5e7b4d98b9fc5d004c","git_blob":"d69310daf476c952e87fba3d1a15b2b35293538a"},"growing":{"bytes":9046,"sha256":"2af89a616dacb5c357e79058aece801e5df3a1a6137b0f31eb6ec349ab366c55","git_blob":"983beb610cb2cf73967c15a1d8b698d3b0b2e9ed"},"foundation":{"bytes":218799,"sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","git_blob":"8a865176625283648a8a20dd2411ed77670eb0a2"},"api":{"bytes":40096,"sha256":"feb571cf5e6fb4fc9c9adf482b8c88037b3ced5c9986d3bb77dfe5deaf49fb83","git_blob":"183861ccebcd24d661dbb09a6be203e07cecad0a"},"inverse":{"bytes":59048,"sha256":"57519a7c07a16494b1b4b0ada58458dbff53ccc0c8302ba0ff98d3e9471c0df6","git_blob":"8dacbc451e2209b4937c01a490474ec1699218af"},"supply":{"bytes":4906,"sha256":"7e06c7ac46c1b10fe61a7600b6a34959670315091c56bea5893587253ba778d8","git_blob":"0990c0e38157a743a38332b8a02785f608440999"},"observer":{"bytes":2796,"sha256":"e4c82ae06bb8372742792750081079be9822cb8869aa22f9fc0d2a79bf2e6fa6","git_blob":"1cfabd4cda598cb187cffb587bedd2c238b1b69e"}};

const checks=[];function ck(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
const parse=s=>P.scan(s).map(clean),get=(a,n)=>{const d=a.find(x=>x.name===n);if(!d)throw Error("missing "+n);return d;};
for(const[k,id]of Object.entries(expected)){const got=H.ident(inputs[k]);ck("whole input "+k,JSON.stringify(got)===JSON.stringify(id),{expected:id,actual:got});}
const own=parse(inputs.source),parent=parse(inputs.parent_source),pub=audits(inputs.public_audit,P),full=audits(inputs.full_audit,P),prior=audits(inputs.parent_audit,P);
const api=JSON.parse(inputs.api),inv=JSON.parse(inputs.inverse),supply=JSON.parse(inputs.supply),observer=JSON.parse(inputs.observer);
const ns="Direct196Nongrowth.TwoEntryTenSixteenEightReturn";
ck("own6/50/3",own.length===6&&own.reduce((s,d)=>s+d.args.length,0)===50&&own.filter(d=>d.kind==="def").length===3);
ck("public6/50",pub.length===6&&pub.reduce((s,a)=>s+a.args.length,0)===50);
ck("full263/2044",full.length===263&&full.reduce((s,a)=>s+a.args.length,0)===2044);
ck("full143 bodies",full.filter(a=>/\brfl\b/.test(a.proof)||a.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length===143);
for(let i=0;i<own.length;i++){
 const d=own[i],a=pub[i],fq=ns+"."+d.name;
 ck("exact public binders "+d.name,a.binders===d.binders&&JSON.stringify(a.args)===JSON.stringify(d.args));
 ck("exact public query "+d.name,a.query===fq);
 ck("own namespace precedes "+d.name,a.opens.includes(ns));
 ck("own API "+d.name,api.own[i].header===d.header&&JSON.stringify(api.own[i].arguments)===JSON.stringify(d.args)&&api.own[i].type===d.type);
 if(d.kind==="def"){
  ck("complete own body "+d.name,a.type===fq+" "+d.args.join(" ")+" ↔\n    ("+d.body+")"&&a.proof==="exact Iff.rfl"&&api.own[i].complete_body===d.body);
  ck("definition parameters used "+d.name,d.args.every(v=>new RegExp("\\b"+v+"\\b").test(P.mask(d.body))));
 }else{
  ck("whole theorem result "+d.name,a.type===d.type);
  ck("all theorem arguments "+d.name,a.proof==="exact "+fq+" "+d.args.join(" "));
 }
 ck("full own query unique "+d.name,full.filter(x=>x.query===fq).length===1);
 ck("full own example literal "+d.name,full.find(x=>x.query===fq).block===a.block);
}
ck("parent257 contracts",prior.length===257);
for(let i=0;i<prior.length;i++){
 ck("inherited whole block "+i,full[i].block===prior[i].block);
 ck("inherited exact axiom query "+i,full[i].query===prior[i].query);
}
const pre="import P196.Direct196Nongrowth.TwoEntryTenSixteenEightReturn\n";
ck("parent audit literal prefix",inputs.full_audit.startsWith(pre+inputs.parent_audit));
ck("inverse full forward",inv.full_audit.forward.prepend+inputs.parent_audit+inv.full_audit.forward.append===inputs.full_audit);
let restored=inputs.full_audit;
const ip=inv.full_audit.forward.prepend,ia=inv.full_audit.forward.append;
ck("inverse suffix exact",restored.endsWith(ia));
restored=restored.slice(ip.length,restored.length-ia.length);
ck("inverse full reverse",restored===inputs.parent_audit&&JSON.stringify(H.ident(restored))===JSON.stringify(inv.full_audit.before));
for(let i=0;i<inv.new_files.length;i++){const f=inv.new_files[i],want=i===0?inputs.source:inputs.public_audit;ck("exact added file "+i,f.before===null&&f.body===want&&JSON.stringify(H.ident(f.body))===JSON.stringify(f.after));}
ck("unchanged parent source inverse",JSON.stringify(inv.unchanged_parent_source)===JSON.stringify(expected.parent_source));
function tuple(s,prefix){const start=s.indexOf(prefix);if(start<0)throw Error(prefix);const a=s.indexOf("⟨",start),b=s.indexOf("⟩",a);return s.slice(a+1,b).split(",").map(x=>x.trim());}
for(const [newName,oldName,thm,inputTag,outputTag,keep,last,n]of[
 ["TenSixteenEightPhaseAt","TenEighteenExitPhaseAt","enrich_same_ten_sixteen_eight","rcases history with","exact ⟨kept","kept","sixteenEight",95],
 ["ActualTenSixteenEightHistory","ActualTenEighteenExitHistory","retain_same_ten_sixteen_eight","rcases selected with","exact ⟨parent","parent","enrich",43]]){
 const nd=get(own,newName),od=get(parent,oldName),newFields=fields(nd.body),oldFields=fields(od.body),proof=get(own,thm).body;
 ck("old field count "+oldName,oldFields.length===n);
 ck("new field count "+newName,newFields.length===n+2);
 ck("whole parent first "+newName,norm(newFields[0].text)===oldName+" "+od.args.join(" "));
 for(let i=0;i<oldFields.length;i++)ck("literal retained field "+oldName+" "+i,JSON.stringify(newFields[i+1])===JSON.stringify(oldFields[i]));
 const ins=tuple(proof,inputTag),outs=tuple(proof,outputTag);
 ck("destructure arity "+thm,ins.length===oldFields.length);
 ck("same complete constructor "+thm,JSON.stringify(outs)===JSON.stringify([keep,...ins,last]));
 ck("same existing witnesses "+thm,oldFields.every((f,i)=>f.kind!=="witness"||ins[i]===f.text));
}
const end=get(own,"retain_same_ten_sixteen_eight"),oldEnd=get(parent,"retain_same_ten_eighteen_exit");
ck("literal Original9",end.binders===oldEnd.binders&&end.args.length===9&&api.original_nine.binders===end.binders);
ck("parent called exactly once",(end.body.match(/retain_same_ten_eighteen_exit/g)||[]).length===1);
ck("same selected parent witness",end.body.includes("have selected := parent")&&end.body.includes("rcases selected with"));
ck("existing phase enrich once",end.body.includes("enrich_same_ten_sixteen_eight t W P w d p g (eighteenEnrich q10)"));
const raw=get(own,"sixteen_eight_from_supplied"),data=get(own,"SixteenEightExitData");
const routes=[
 ["whole raw result first","EightEntrySystem L W P a r u v q h p g ∧\n    EightFirstExitData W P u v q h p g ∧"],
 ["room from system","have room : 6 < W := by omega"],
 ["exact existing context","have ctx := system.2.2.1"],
 ["existing FifthCases","rcases old.2.1 with fifteenCase | sixteenCase | seventeenCase | eighteenCase"],
 ["existing u16 two modes","rcases modes with other | chosen"],
 ["retained h16 p12 g4 zero reflected ports","rcases selected with ⟨⟨h16, p12, g4, hb6, pb6⟩, exited⟩"],
 ["q ordinary bound","carry_bounded q W aq.2.2.1 5"],
 ["q reflected bound","carry_bounded q W aq.2.2.1 (W - 6)"],
 ["q reflected recurrence","folded_carry_transition q W 5"],
 ["true reflected index","have qIndex : W - 1 - 5 = W - 6 := by omega"],
 ["true ordinary q6 zero","have ql6 : carry q 6 = 0 := by omega"],
 ["true reflected q5 zero","have qb5 : carry q (W - 5) = 0 := by omega"],
 ["true h carry definition","have hStep : carry h 6 = (h 5 + carry h 5) / 10 := rfl"],
 ["true p carry definition","have pStep : carry p 6 = (p 5 + carry p 5) / 10 := rfl"],
 ["same exact zero-back state","⟨exited.1.1, Or.inr eight, ql6, qb5, hl6, hb6, pl6, pb6⟩"],
 ["unchanged generic supplier","zero_back_low_exit_following_nine W P q h p g 5 ctx room state"],
 ["whole supplied following data","state, supplied.2, sameReturn"],
 ["original k theorem","old.2.2 k positive exitAt before"],
 ["same rewritten first return","simpa only [two] using first"],
 ["old PostReturn at3+k","same_post_return W P q h p g (3 + k) returnIndex ctx first"],
 ["same PostReturn at5","same_post_return W P q h p g 5 returnIndex ctx first"]
];
for(const[name,needle]of routes)ck("raw route "+name,(raw.type+"\n"+raw.body).includes(needle));
ck("generic classifier only applied once",(raw.body.match(/zero_back_low_exit_following_nine/g)||[]).length===1);
ck("no generic classifier copied",!own.some(x=>x.name==="zero_back_low_exit_following_nine"));
ck("no g5 zero premise",!raw.binders.includes("g 5")&&!data.body.includes("g 5 = 0"));
ck("g5=4 retained",data.body.includes("g 5 = 4"));
ck("complete following predicate retained",data.body.includes("LowExitFollowingNine W P q h p g 5"));
ck("same FirstGReturn and PostReturn retained",data.body.includes("FirstGReturn P g (3 + k) returnIndex")&&data.body.includes("RetainedPostReturn W P q h p g (3 + k) returnIndex")&&data.body.includes("RetainedPostReturn W P q h p g 5 returnIndex"));
ck("no NineBandAt6",!/\bNineBandAt\s+P\s+g\s+6\b/.test(P.mask(inputs.source)));
ck("no proof holes or native controls",!/\b(sorry|admit|axiom|native_decide)\b/.test(P.mask(inputs.source)));
ck("no new decide/classifier",(P.mask(raw.body).match(/\bdecide\b/g)||[]).length===0);
ck("no reserved local prefix/cases",!/\b(?:have|let)\s+(?:prefix|cases)\b/.test(P.mask(inputs.source)));
ck("source-only marker",inputs.source.includes("SOURCE_ONLY_UNCOMPILED"));
const zero=parse(inputs.zero),entry=parse(inputs.entry),growing=parse(inputs.growing);
for(const[n,owner]of[
 ["ZeroBackLowExit",zero],["LowExitFollowingNine",zero],["zero_back_low_exit_following_nine",zero],
 ["EightEntrySystem",entry],["EightFifthCases",entry],["EightFirstExitData",entry],["SameGrowingCoupledContext",growing]]){
 const d=get(owner,n),a=full.find(a=>a.query===d.qualified);
 ck("used exact binder "+n,!!a&&norm(a.binders)===norm(d.binders));
 if(d.kind==="def"){
  const after=a.type.slice(a.type.indexOf("↔")+1).trim();
  ck("complete used body "+n,a.proof==="exact Iff.rfl"&&norm(after)===norm("("+d.body+")"));
 }else ck("complete used theorem "+n,norm(a.type)===norm(d.type)&&a.proof==="exact "+d.qualified+" "+d.args.join(" "));
}
for(const u of api.used){
 const a=full.find(a=>a.query===u.query);
 ck("full imported API "+u.query,!!a&&a.binders===u.binders&&a.type===u.type_or_complete_body&&a.proof===u.proof&&JSON.stringify(a.args)===JSON.stringify(u.arguments));
}
for(const name of["carry_bounded","folded_carry_transition"]){
 const start=inputs.foundation.search(new RegExp("^theorem "+name+"\\b","m"));if(start<0)throw Error(name);
 const rest=inputs.foundation.slice(start),next=rest.slice(1).search(/^(?:theorem|def|namespace|end|private)\b/m);
 const block=rest.slice(0,next<0?rest.length:next+1),nsp=name==="carry_bounded"?"DecimalDigits":"FoldedDecimal";
 const d=parse("namespace "+nsp+"\n"+block+"\nend "+nsp+"\n")[0],a=full.find(a=>a.query===nsp+"."+name);
 ck("Foundation owner/type "+name,norm(d.binders)===norm(a.binders)&&norm(d.type)===norm(a.type));
}
const z=get(zero,"ZeroBackLowExit"),following=get(zero,"LowExitFollowingNine");
ck("zero-back explicitly permits qi8",z.body.includes("(q i = 7 ∨ q i = 8)")&&!z.body.includes("g i = 0"));
ck("following g low phase",following.body.includes("carry g j = 0 ∧ carry g (j + 1) = 0"));
ck("same return delayed supplier",following.body.includes("∀ returnIndex, FirstGReturn P g i returnIndex → i + 2 ≤ returnIndex"));
ck("literal canonical carry owner",!/\bFoldedDecimal\.carry\b/.test(inputs.full_audit)&&inputs.full_audit.includes("#print axioms DecimalDigits.carry"));
ck("history referenced not nested",api.parent.complete==="c5a3eecfd35fe1557cad78e4e600449244c1a2c0"&&api.parent.complete_carrier_embedded===false);
ck("supply field inventory",supply.preservation.old_phase_fields===95&&supply.preservation.old_actual_fields===43);
ck("no new supplied witnesses or caller inputs",supply.preservation.new_witnesses.length===0&&supply.preservation.new_original9_inputs.length===0);
const dc=observer.draft_constructor,at=inputs.source.lastIndexOf(dc.new),unfixed=inputs.source.slice(0,at)+dc.old+inputs.source.slice(at+dc.new.length);
ck("preselection draft correction exact",inputs.source.split(dc.new).length>=2&&JSON.stringify(H.ident(unfixed))===JSON.stringify(dc.before)&&JSON.stringify(H.ident(inputs.source))===JSON.stringify(dc.after));
ck("observer is not compiler evidence",observer.classification.includes("No Lean parser/compiler"));
const failed=checks.filter(c=>!c.pass);
return {schema:"p196-u16-q8-data-check-result-v1",status:failed.length?"FAIL_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",comparisons:checks.length,passed:checks.length-failed.length,failed,checks,execution:{javascript_data_only:true,lean_parser:false,lean_elaboration:false,native:false,host:false,provider_replay:false,numeric_enumeration:false,ref_mutation:false}};
};

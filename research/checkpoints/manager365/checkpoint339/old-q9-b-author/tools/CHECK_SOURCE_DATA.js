const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();



function checkBIncoming(I,pins){
 const {H:K,P:O}=Function(I.HELPER)(),r=[];
 const ck=(id,ok,detail)=>r.push({id,pass:!!ok,...(!ok?{detail}:{} )}),eq=(id,a,b)=>ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const n=s=>O.scanLean(s).replace(/\s+/g," ").trim(),queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;};
 for(const[k,p]of Object.entries(pins))eq("input."+k,K.ident(I[k]),p);
 const a=JSON.parse(I.API),v=JSON.parse(I.INVERSE),sup=JSON.parse(I.SUPPLY),pub=A(I.PUBLIC,P),full=A(I.FULL,P),old=A(I.PARENT_FULL,P);
 const ds=[...a.public,...a.private],by=Object.fromEntries(ds.map(d=>[d.name,d])),cnt=x=>({declarations:x.length,arguments:x.reduce((z,d)=>z+d.args.length,0),bodies:x.filter(d=>/\brfl\b|\bconstructor\b/.test(d.proof)).length});
 for(const key of ["SOURCE","PUBLIC","FULL"])eq("selected."+key,K.ident(I[key]),a.selected[key.toLowerCase()]);
 eq("source.imports",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNineAIncomingGate","import P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts"]);
 eq("source.options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("source.public.names",[...I.SOURCE.matchAll(/^(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),a.public.map(x=>x.name));
 eq("source.private.names",[...I.SOURCE.matchAll(/^private (?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),a.private.map(x=>x.name));
 eq("source.public.arities",a.public.map(x=>x.arity),[6,4,13,15,14,12,17]);
 ck("source.no-placeholder-or-enumeration",!/\b(?:sorry|admit|native_decide|by_contra|interval_cases|fin_cases|decide)\b/.test(O.scanLean(I.SOURCE)));
 for(const d of ds)eq("source.whole-declaration."+d.name,O.apiDecl(I.SOURCE,d.name,d.owner),d);
 function assertion(d,list,label){
  const hits=list.filter(x=>x.query===d.qualified),want=A(O.publicExample(d)+"\n#print axioms "+d.qualified+"\n",P)[0];
  eq(label+"."+d.name+".occurrence",hits.length,1);if(hits.length!==1)return;
  eq(label+"."+d.name+".binders",n(hits[0].binders),n(d.binders));
  eq(label+"."+d.name+".full-type-body",n(hits[0].type),n(want.type));
  eq(label+"."+d.name+".proof",n(hits[0].proof),n(want.proof));
  ck(label+"."+d.name+".namespace",hits[0].opens.includes(d.namespace));
 }
 for(const d of a.public){assertion(d,pub,"public");assertion(d,full,"full");}
 for(const d of a.used_public){const copy={...d};delete copy.input;delete copy.source_identity;
  eq("owner."+d.qualified+".identity",K.ident(I[d.input]),d.source_identity);
  eq("owner."+d.qualified+".whole",O.apiDecl(I[d.input],d.name,d.owner),copy);assertion(d,full,"used");
 }
 eq("counts.public",cnt(pub),a.counts.public);eq("counts.full",cnt(full),a.counts.full);
 eq("counts.parent",cnt(old),{declarations:327,arguments:2805,bodies:185});
 eq("full.unique",new Set(queries(I.FULL)).size,334);
 eq("full.order",queries(I.FULL),[...queries(I.PARENT_FULL),...a.public.map(x=>x.qualified)]);
 eq("source.queries",queries(I.SOURCE),a.public.map(x=>x.name));
 old.forEach((x,i)=>eq("parent.literal-assertion."+i,full[i].block,x.block));
 const b=Function(I.GENERATOR+";return generateBIncomingAudits;")()(O,I.SOURCE,I.PARENT_FULL);
 eq("generator.public",b.public,I.PUBLIC);eq("generator.full",b.full,I.FULL);
 eq("inverse.source",v.source_creation.body,I.SOURCE);eq("inverse.public",v.public_creation.body,I.PUBLIC);
 eq("inverse.forward",v.full_audit.prefix+I.PARENT_FULL+v.full_audit.suffix,I.FULL);
 eq("inverse.reverse",I.FULL.slice(v.full_audit.prefix.length,-v.full_audit.suffix.length),I.PARENT_FULL);
 eq("inverse.prefix",b.prefix,v.full_audit.prefix);eq("inverse.suffix",b.suffix,v.full_audit.suffix);
 for(const d of a.copied_private){const body=d.owner===K.ident(I.ACCEPTED_OWNER).git_blob?I.ACCEPTED_OWNER:I.PARENT_SOURCE;
  eq("copy.owner."+d.name,O.apiDecl(body,d.name,"OWNER").declaration,d.declaration);
  eq("copy.new."+d.name,by[d.name].declaration,d.declaration);eq("copy.identity."+d.name,K.ident(d.declaration),d.identity);
 }
 const f=F(by.NongrowingBInverse.body,P);
 eq("inverse.full-cell-first",n(f.slice(0,8).map(x=>x.text).join(" ∧ ")),n(by.Cell.body));
 eq("inverse.parity",n(f[8].text),"bi = (y + l) % 2");
 const anchors={
  NongrowingBInverse:["lo = h ∧ x + l = (y + l) / 2 + 10 * h","y = 9 ∧ x = 9 ∧ l + h = 1 ∧ lo = l ∧ bi = h"],
  cell_inverse:["have parity : bi = (y + l) % 2 := by omega","quotient_pair_off_nine x l bi lo h xb lb bib nine low back"],
  ActualBInverseWindow:["0 < s ∧ s + 1 < L ∧ EightAcceptedIncoming L a b","(carry b s) (carry b (L - s))","(carry b (s + 1)) (carry b (L - (s + 1)))","(carry b (s + 2)) (carry b (L - (s + 2)))"],
  actual_b_inverse_window:["have mapB := incoming.2.2.1","s - 1 + 1 = s","s + 1 + 1 = s + 2","⟨positive, room, incoming,"],
  NineZeroBIncomingData:["NineZeroAIncomingData L W P a r u v q h p g s ∧"],
  nine_a_actual_b_window:["have actual := old.2.1","have room := actual.2.1","⟨old, actual_b_inverse_window"],
  refine_supplied_nine_b_gate:["old count positive bounded walk nine","⟨sameExit, nine_a_actual_b_window"],
  SeventeenFifteenNineBData:["SeventeenFifteenNineAData L W P a r u v q h p g ∧"],
  seventeen_fifteen_nine_b_gate:["refine ⟨retained, ?_⟩","allAGates.2 k hk exited before ten","have incoming : EightAcceptedIncoming L a b := old.1.1.2.2.1"]
 };
 for(const[name,spans]of Object.entries(anchors))spans.forEach((span,i)=>ck("supply."+name+"."+i,by[name].body.includes(span)));
 eq("window.six-fields",F(by.ActualBInverseWindow.body,P).length,6);
 eq("window.three-inverses",(by.ActualBInverseWindow.body.match(/\bNongrowingBInverse\b/g)||[]).length,3);
 eq("window.three-map-calls",(by.actual_b_inverse_window.body.match(/\bactual_ng_cell\b/g)||[]).length,3);
 eq("proof.only-threshold-splits",[...by.cell_inverse.body.matchAll(/by_cases (\w+) : ([^\n]+)/g)].map(x=>x[2]),["x = 9","lo = h"]);
 ck("room.no-added-local-premise",!/\((?:room|positive|width|age)\s*:/.test(by.nine_a_actual_b_window.binders));
 const raw=by.seventeen_fifteen_nine_b_gate,parent=O.apiDecl(I.PARENT_SOURCE,"seventeen_fifteen_nine_a_gate","PARENT");
 eq("raw17.binders",raw.binders,parent.binders);eq("raw17.args",raw.args,parent.args);
 eq("raw17.entire-parent-first",n(strip(F(raw.type,P)[0].text)),n(strip(parent.type)));
 eq("raw17.parent-call-once",(raw.body.match(/\bseventeen_fifteen_nine_a_gate\b/g)||[]).length,1);
 eq("restriction.old-call-once",(by.refine_supplied_nine_b_gate.body.match(/old count positive bounded walk nine/g)||[]).length,1);
 ck("raw17.no-new-premise",!/\((?:room|age|width|incoming|occurrence)\s*:/.test(raw.binders));
 const carry=a.used_public.find(d=>d.name==="EightSeventeenCarryData"),entry=a.used_public.find(d=>d.name==="EightAcceptedIncoming");
 eq("supply.existing-B-projection",n(F(carry.body,P)[2].text),"EightAcceptedIncoming L a b");
 const ef=F(entry.body,P);eq("B.admissible",n(ef[0].text),"Admissible L b");eq("B.end",n(ef[1].text),"carry b L = 0");
 eq("B.map",n(strip(ef[2].text)),"∀ i, i < L → nextColumns b L i = a i");
 eq("supply.public-contracts",sup.public_arguments,a.public.map(({name,binders,args,arity,type})=>({name,binders,args,arity,type})));
 eq("scope.no-new-input",[sup.new_caller_width_age_occurrence_premises,sup.new_words,sup.new_exit_choices],[0,0,0]);
 eq("scope.R-profiles",sup.retained.r_pairs,[[1,0],[10,9],[0,10]]);
 eq("scope.A-profiles",sup.retained.a_profiles,["OneZeroAProfile","TenNineAProfile","ZeroTenAProfile"]);
 const prim=a.primitive_carry,ca=full.find(x=>x.query==="DecimalDigits.carry");
 eq("carry.owner",K.ident(I.FOUNDATION),prim.source);
 eq("carry.literal-span",I.FOUNDATION.slice(prim.offset,prim.offset+prim.declaration.length),prim.declaration);
 eq("carry.recursion-owner-count",(ca.type.match(/\bDecimalDigits\.carry\b/g)||[]).length,2);
 ck("carry.no-false-owner",!/\bFoldedDecimal\.carry\b/.test(ca.type));
 eq("entry.current-owner",a.selected_entry_owner.git_blob,"32e190756b755826b57422246af4c528bd66edca");
 const pc=JSON.parse(I.PARENT_COMPLETE);
 for(const m of pc.records)eq("parent.custody."+m.path,K.ident(m.body),m.identity);
 const failures=r.filter(x=>!x.pass);
 return {schema:"p196.390.q9-b-incoming.author-checks.v1",status:failures.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
  selected:a.selected,checks:r.length,passed:r.length-failures.length,failed:failures.length,failures,results:r,
  counts:{public:cnt(pub),full:cnt(full),parent:cnt(old),declarations:ds.length,copied_private:a.copied_private.length,used_owner_contracts:a.used_public.length},
  input_roles:Object.keys(pins).length,source_topics:25,qualification:"Pure-JavaScript source/API/body/inverse/supply checks; no proof execution or scalar enumeration.",
  execution:{javascript_source_data:1,lean_parser:0,lean_elaboration:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkBIncoming;

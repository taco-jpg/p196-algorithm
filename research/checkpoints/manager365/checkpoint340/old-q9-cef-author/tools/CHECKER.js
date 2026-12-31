const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();



function checkCoupledCef(I,pins){
 const {H:K,P:O}=Function(I.HELPER)(),r=[];
 const ck=(id,ok,detail)=>r.push({id,pass:!!ok,...(!ok?{detail}:{} )});
 const eq=(id,a,b)=>ck(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const n=s=>O.scanLean(s).replace(/\s+/g," ").trim();
 const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;};
 for(const[k,p]of Object.entries(pins))eq("input."+k,K.ident(I[k]),p);
 const a=JSON.parse(I.API),v=JSON.parse(I.INVERSE),sup=JSON.parse(I.SUPPLY),poly=JSON.parse(I.COEFFICIENTS);
 const pub=A(I.PUBLIC,P),full=A(I.FULL,P),old=A(I.PARENT_FULL,P);
 const ds=[...a.public,...a.private],by=Object.fromEntries(ds.map(d=>[d.name,d]));
 const cnt=xs=>({declarations:xs.length,arguments:xs.reduce((z,d)=>z+d.args.length,0),bodies:xs.filter(d=>/\brfl\b|\bconstructor\b/.test(d.proof)).length});
 for(const key of ["SOURCE","PUBLIC","FULL"])eq("selected."+key,K.ident(I[key]),a.selected[key.toLowerCase()]);
 eq("source.imports",I.SOURCE.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenNineBIncomingGate","import P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor"]);
 eq("source.options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
 eq("source.public.names",[...I.SOURCE.matchAll(/^(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),a.public.map(x=>x.name));
 eq("source.private.names",[...I.SOURCE.matchAll(/^private (?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),a.private.map(x=>x.name));
 eq("source.public.arities",a.public.map(x=>x.arity),[4,6,8,17,18,16,17]);
 eq("source.declarations",ds.length,18);
 ck("source.no-placeholder-or-enumeration",!/\b(?:sorry|admit|native_decide|by_contra|interval_cases|fin_cases|decide)\b/.test(O.scanLean(I.SOURCE)));
 ck("source.no-inverse-reproof",!/^private theorem (?:cell_inverse|quotient_pair_off_nine)\b/m.test(I.SOURCE));
 for(const d of ds){const plain={...d};delete plain.private;eq("source.whole."+d.name,O.apiDecl(I.SOURCE,d.name,d.owner),plain);}
 function assertion(d,list,label){
  const hits=list.filter(x=>x.query===d.qualified),want=A(O.publicExample(d)+"\n#print axioms "+d.qualified+"\n",P)[0];
  eq(label+"."+d.name+".occurrence",hits.length,1);if(hits.length!==1)return;
  eq(label+"."+d.name+".binders",n(hits[0].binders),n(d.binders));
  eq(label+"."+d.name+".body-type",n(hits[0].type),n(want.type));
  eq(label+"."+d.name+".proof",n(hits[0].proof),n(want.proof));
  ck(label+"."+d.name+".namespace",hits[0].opens.includes(d.namespace));
 }
 for(const d of a.public){assertion(d,pub,"public");assertion(d,full,"full");}
 for(const d of a.used_public){const plain={...d};delete plain.owner_identity;
  eq("owner."+d.qualified+".identity",K.ident(I[d.owner]),d.owner_identity);
  eq("owner."+d.qualified+".declaration",O.apiDecl(I[d.owner],d.name,d.owner),plain);
  assertion(d,full,"used");
 }
 eq("counts.public",cnt(pub),{declarations:7,arguments:86,bodies:6});
 eq("counts.full",cnt(full),{declarations:341,arguments:2972,bodies:196});
 eq("counts.parent",cnt(old),{declarations:334,arguments:2886,bodies:190});
 eq("counts.api.public",cnt(pub),a.counts.public);eq("counts.api.full",cnt(full),a.counts.full);
 eq("full.unique",new Set(queries(I.FULL)).size,341);
 eq("full.order",queries(I.FULL),[...queries(I.PARENT_FULL),...a.public.map(x=>x.qualified)]);
 eq("source.queries",queries(I.SOURCE),a.public.map(x=>x.name));
 old.forEach((x,i)=>eq("parent.literal-assertion."+i,full[i].block,x.block));
 const generated=Function(I.GENERATOR+";return generateCoupledCefAudits;")()(O,I.SOURCE,I.PARENT_FULL);
 eq("generator.public",generated.public,I.PUBLIC);eq("generator.full",generated.full,I.FULL);
 eq("inverse.source",v.source_creation.body,I.SOURCE);eq("inverse.public",v.public_creation.body,I.PUBLIC);
 eq("inverse.forward",v.full_audit.prefix+I.PARENT_FULL+v.full_audit.suffix,I.FULL);
 eq("inverse.reverse",I.FULL.slice(v.full_audit.prefix.length,-v.full_audit.suffix.length),I.PARENT_FULL);
 eq("inverse.prefix",generated.prefix,v.full_audit.prefix);eq("inverse.suffix",generated.suffix,v.full_audit.suffix);
 for(const d of a.copied_private){
  const role=d.owner===K.ident(I.PARENT_SOURCE).git_blob?"PARENT_SOURCE":"A_OWNER";
  eq("copy.donor."+d.name,O.apiDecl(I[role],d.name,"DONOR").declaration,d.declaration);
  eq("copy.selected."+d.name,by[d.name].declaration,d.declaration);
  const inv=v.literal_private_reuse.find(x=>x.name===d.name);
  eq("copy.inverse."+d.name,inv.declaration,d.declaration);eq("copy.identity."+d.name,inv.identity,K.ident(d.declaration));
 }
 const raw=by.seventeen_fifteen_nine_cef_gate,parent=O.apiDecl(I.PARENT_SOURCE,"seventeen_fifteen_nine_b_gate","PARENT");
 eq("raw17.binders",raw.binders,parent.binders);eq("raw17.args",raw.args,parent.args);
 eq("raw17.parent-first",n(strip(F(raw.type,P)[0].text)),n(strip(parent.type)));
 eq("raw17.parent-call-once",(raw.body.match(/\bseventeen_fifteen_nine_b_gate\b/g)||[]).length,1);
 eq("raw17.inverse-binders",v.original_seventeen,raw.binders);eq("raw17.supply-binders",sup.original_inputs,raw.binders);
 ck("raw17.no-extra-width-age-room",!/\((?:room|age|width|center|incoming|occurrence)\s*:/.test(raw.binders));
 const anchors={
  CarryTriple:["carry b i + 2 * carry c i + 4 * carry e i"],
  CefBoundaryResidue:["(3 * (8 + (CarryTriple b c e s +","2 * CarryTriple b c e (L - (s + 2))) % 8 -","4 * CarryTriple b c e (s + 2) +","2 * CarryTriple b c e (L - s)) % 8)) % 8"],
  CefCoupledBalance:["2 < s ∧ s + 1 < J","EightSevenSecondIncoming L b c ∧ EightSevenOuterIncoming L J c e f","carry b (L - (s + 1)) = CefBoundaryResidue L a b c e s % 2","carry c (L - (s + 1)) = (CefBoundaryResidue L a b c e s / 2) % 2","carry e (L - (s + 1)) = CefBoundaryResidue L a b c e s / 4","800 * carry f (s + 2)","80 * carry f (J - (s - 1)) + 792 * carry f (J - s)","8 * f (s - 1) + 88 * f s + 80 * f (s + 1)"],
  actual_coupled_balance:["have width : W = L + 1 := aWindow.2.2.1","have room : s + 1 < J := by omega","have bCurrent := bWindow.2.2.2.2.1","have bFollowing := bWindow.2.2.2.2.2","exact unique_binary_signature _ _ _ _ _ _ boundV1 congruent","rw [signature] at decoded balanced"],
  NineZeroCefIncomingData:["NineZeroBIncomingData L W P a r u v q h p g b s ∧","s + 1 ≤ W / 2 ∧ CefCoupledBalance"],
  refine_supplied_nine_cef_gate:["old count positive bounded walk nine","have selectedCenter : i + 2 * count + 1 ≤ W / 2 := by omega","⟨sameExit, gate, selectedCenter, actual_coupled_balance"],
  SeventeenFifteenNineCefData:["SeventeenFifteenNineBData L W P a r u v q h p g b ∧"],
  seventeen_fifteen_nine_cef_gate:["refine ⟨retained, ?_⟩","(allBGates.1.1 k hk exited before ten).1.1.1.1","have second : EightSevenSecondIncoming L b c := old.2.1","have outer : EightSevenOuterIncoming L J c e f := old.2.2.1"]
 };
 for(const[name,spans]of Object.entries(anchors))spans.forEach((span,i)=>ck("source-port."+name+"."+i,by[name].body.includes(span)));
 const actual=by.actual_coupled_balance.body;
 for(const needle of ["actual_ng_cell L c s","actual_ng_cell L c (s + 1)","actual_ng_cell L e s","actual_ng_cell L e (s + 1)","actual_growing_cell J f s","actual_growing_cell J f (s + 1)"])ck("room.before."+needle,actual.indexOf("have room :")>=0&&actual.indexOf("have room :")<actual.indexOf(needle));
 eq("actual.four-nongrowing-cells",(actual.match(/\bactual_ng_cell\b/g)||[]).length,4);
 eq("actual.two-growing-cells",(actual.match(/\bactual_growing_cell\b/g)||[]).length,2);
 eq("actual.three-pair-eliminations",(actual.match(/\bnongrowing_pair_balance\b/g)||[]).length,3);
 eq("actual.one-growing-elimination",(actual.match(/\bgrowing_pair_balance\b/g)||[]).length,1);
 eq("restriction.same-count-once",(by.refine_supplied_nine_cef_gate.body.match(/old count positive bounded walk nine/g)||[]).length,1);
 eq("scope.no-new-count",sup.selected_count.no_new_selected_count,true);
 eq("scope.entire-parent",sup.parent_call.whole_result_first,true);
 const older=a.used_public.find(d=>d.name==="EightSeventeenOlderData");
 const of=F(older.body,P);eq("supplier.C",n(of[1].text),"EightSevenSecondIncoming L b c");eq("supplier.EF",n(of[2].text),"EightSevenOuterIncoming L J c e f");
 const outer=a.used_public.find(d=>d.name==="EightSevenOuterIncoming");
 const ef=F(outer.body,P);
 eq("supplier.J-width",n(ef[0].text),"J + 1 = L");
 eq("supplier.E-admissible",n(ef[1].text),"Admissible L e");eq("supplier.E-end",n(ef[2].text),"carry e L = 0");
 eq("supplier.E-map",n(strip(ef[3].text)),"∀ i, i < L → nextColumns e L i = c i");
 eq("supplier.F-admissible",n(ef[8].text),"Admissible J f");eq("supplier.F-end",n(ef[9].text),"carry f J = 1");
 eq("supplier.F-map",n(strip(ef[10].text)),"∀ i, i < L → nextColumns f J i = e i");
 const norm=o=>Object.fromEntries(Object.entries(o).filter(([,v])=>v!==0).sort(([x],[y])=>x.localeCompare(y)));
 const sum={};for(const[k,row]of Object.entries(poly.rows))for(const[x,c]of Object.entries(row))sum[x]=(sum[x]||0)+poly.weights[k]*c;
 eq("linear.weights",poly.weights,{B0:1,B1:10,C0:2,C1:20,E0:4,E1:40,F0:8,F1:80});
 const want={
 A0:1,A1:10,ba2:100,bb0:10,bb1:99,ca2:200,cb0:20,cb1:198,ea2:400,eb0:40,eb1:396,
 fa2:800,fbOuter:80,fb0:792,Fprevious:-8,F0:-88,F1:-80,fa0:-8,fb1:-80,ba0:-1,ca0:-2,ea0:-4,bb2:-10,cb2:-20,eb2:-40};
 for(const[key,value]of Object.entries(want))eq("linear.remaining."+key,sum[key],value);
 for(const key of ["ba1","ca1","ea1","fa1","B0","B1","C0","C1","E0","E1"])eq("linear.shared-elimination."+key,sum[key]||0,0);
 eq("linear.full",norm(sum),norm(want));eq("linear.saved-computed",poly.computed,norm(sum));eq("linear.saved-expected",poly.expected,norm(want));
 eq("residue.inverse",(3*3)%8,1);eq("residue.max-bit-sum",1+2+4,7);
 eq("residue.remaining-moduli",[100%8,10%8,99%8],[4,2,3]);
 for(const coefficient of [800,80,792,8,88,80,8,80])eq("residue.growing-elimination."+coefficient,coefficient%8,0);
 const pair=by.nongrowing_pair_balance;
 eq("pair.non-growing.arity",pair.arity,12);eq("pair.growing.arity",by.growing_pair_balance.arity,13);
 ck("pair.non-growing.no-middle-outlet",!n(pair.type).includes("a1"));
 ck("pair.growing.no-middle-outlet",!n(by.growing_pair_balance.type).includes("a1"));
 const signature=by.unique_binary_signature;
 ck("signature.original-bound",signature.binders.includes("(bounded : v1 ≤ 7)"));
 ck("signature.exact-factor",signature.type.includes("v1 = (3 * (8 + (u0 + 2 * v2) % 8 -"));
 eq("signature.not-enumerated",(signature.body.match(/by_cases|rcases|cases|decide/g)||[]).length,0);
 ck("final-balance.no-new-intermediate-ordinary",!/(?:carry [bcef] \(s \+ 1\))/.test(by.CefCoupledBalance.body));
 const parentApi=JSON.parse(I.PARENT_API),carryAudit=full.find(x=>x.query==="DecimalDigits.carry");
 eq("carry.owner",K.ident(I.FOUNDATION),parentApi.primitive_carry.source);
 eq("carry.body-span",I.FOUNDATION.slice(parentApi.primitive_carry.offset,parentApi.primitive_carry.offset+parentApi.primitive_carry.declaration.length),parentApi.primitive_carry.declaration);
 eq("carry.recursive-owner",(carryAudit.type.match(/\bDecimalDigits\.carry\b/g)||[]).length,2);
 ck("carry.no-false-owner",!/\bFoldedDecimal\.carry\b/.test(carryAudit.type));
 eq("entry.selected-owner",a.current_entry_owner.git_blob,"32e190756b755826b57422246af4c528bd66edca");
 const pc=JSON.parse(I.PARENT_COMPLETE);eq("parent.record-count",pc.records.length,16);
 for(const m of pc.records)eq("parent.custody."+m.role,K.ident(m.body),m.identity);
 const failures=r.filter(x=>!x.pass);
 return {schema:"p196.390.q9-coupled-cef.author-checks.v1",status:failures.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
 selected:a.selected,checks:r.length,passed:r.length-failures.length,failed:failures.length,failures,results:r,
 counts:{public:cnt(pub),full:cnt(full),parent:cnt(old),declarations:ds.length,copied_private:a.copied_private.length,used_owner_contracts:a.used_public.length},
 input_roles:Object.keys(pins).length,source_topics:31,
 qualification:"Executed JavaScript source/API/inverse comparisons and symbolic coefficient cancellation. No port assignments, Lean elaboration or native proof run.",
 execution:{javascript_source_data:1,symbolic_linear_identity:1,lean_parser:0,lean_elaboration:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return checkCoupledCef;

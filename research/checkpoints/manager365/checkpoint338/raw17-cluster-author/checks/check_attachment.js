const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();



function checkAttachment(I,pins) {
  const {H:hash,P:O}=Function(I.HELPER)(),rows=[];
  const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(!pass?{detail}:{} )});
  const eq=(id,a,b)=>add(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
  const norm=s=>O.scanLean(s).replace(/\s+/g," ").trim();
  const strip=s=>{s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let n=0;n<s.length;n++){if(s[n]==="(")d++;else if(s[n]===")")d--;if(d===0&&n<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;};
  for(const [key,id] of Object.entries(pins))eq("input."+key,hash.ident(I[key]),id);
  const api=JSON.parse(I.API),inv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const pub=A(I.PUBLIC,P),full=A(I.FULL,P),cluster=A(I.CLUSTER_FULL,P),joint=A(I.JOINT_FULL,P);
  const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
  const count=a=>({queries:a.length,arguments:a.reduce((n,x)=>n+x.args.length,0),bodies:a.filter(x=>/\brfl\b|\bconstructor\b/.test(x.proof)).length});
  for(const key of ["SOURCE","PUBLIC","FULL"])eq("selected."+key,hash.ident(I[key]),api.selected[key.toLowerCase()]);
  eq("source.imports",I.SOURCE.match(/^import .+$/gm),api.direct_imports.map(x=>"import "+x.module));
  eq("source.options",I.SOURCE.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  eq("source.public.names",[...I.SOURCE.matchAll(/^(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),api.public.map(x=>x.name));
  eq("source.private.names",[...I.SOURCE.matchAll(/^private (?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]),api.private.map(x=>x.name));
  eq("source.public.arities",api.public.map(x=>x.arity),[10,19,10,19,11,17]);
  add("source.no-proof-placeholder",!/\b(?:sorry|admit|axiom|native_decide|by_contra)\b/.test(O.scanLean(I.SOURCE)));
  eq("source.no-query-reproof",queries(I.SOURCE),[]);
  for(const d of [...api.public,...api.private])eq("own."+d.name+".complete",O.apiDecl(I.SOURCE,d.name,d.owner),d);
  const checkAudit=(d,list,prefix)=>{
    const expected=A(O.publicExample(d)+"\n#print axioms "+d.qualified+"\n",P)[0],hits=list.filter(x=>x.query===d.qualified);
    eq(prefix+"."+d.name+".occurrence",hits.length,1);if(hits.length!==1)return;
    eq(prefix+"."+d.name+".binders",norm(hits[0].binders),norm(d.binders));
    eq(prefix+"."+d.name+".complete-type-or-body",norm(hits[0].type),norm(expected.type));
    eq(prefix+"."+d.name+".proof",norm(hits[0].proof),norm(expected.proof));
    add(prefix+"."+d.name+".namespace",hits[0].opens.includes(d.namespace));
  };
  for(const d of api.public){checkAudit(d,pub,"public");checkAudit(d,full,"full");}
  for(const d of api.used_public){
    const copy={...d};delete copy.input;delete copy.source_identity;
    if ("historical_owner_pin" in copy) {
      eq("owner."+d.qualified+".historical-owner-metadata",copy.historical_owner_pin,api.selected_entry_owner.historical.git_blob);
      delete copy.historical_owner_pin;
    }
    eq("owner."+d.qualified+".identity",hash.ident(I[d.input]),d.source_identity);
    eq("owner."+d.qualified+".complete-declaration",O.apiDecl(I[d.input],d.name,d.owner),copy);
    checkAudit(d,full,"used");
  }
  const carry=api.primitive_carry,foundation=I["OWNER_"+carry.source.git_blob],c=full.find(x=>x.query===carry.qualified);
  eq("carry.owner",hash.ident(foundation),carry.source);
  eq("carry.literal-span",foundation.slice(carry.offset,carry.offset+carry.declaration.length),carry.declaration);
  eq("carry.span-identity",hash.ident(carry.declaration),carry.identity);
  eq("carry.recursive-owner-occurrences",(c.type.match(/\bDecimalDigits\.carry\b/g)||[]).length,2);
  add("carry.no-false-owner",!/\bFoldedDecimal\.carry\b/.test(c.type));
  const historical=O.apiDecl(I.HISTORICAL_ENTRY,"EightEntrySystem","HISTORICAL"),current=api.used_public.find(x=>x.name==="EightEntrySystem");
  eq("entry.current.identity",hash.ident(I[current.input]),api.selected_entry_owner.current);
  eq("entry.historical.identity",hash.ident(I.HISTORICAL_ENTRY),api.selected_entry_owner.historical);
  eq("entry.complete-declaration-parity",current.declaration,historical.declaration);
  eq("entry.current-owner",current.owner,"32e190756b755826b57422246af4c528bd66edca");
  for(const [name,list]of [["public",pub],["cluster",cluster],["joint",joint],["full",full]])eq("counts."+name,count(list),api.counts[name]);
  eq("full.query-inventory",queries(I.FULL),api.full_query_inventory);
  eq("full.distinct-queries",new Set(queries(I.FULL)).size,full.length);
  eq("full.own-query-order",queries(I.FULL).slice(-6),api.public.map(x=>x.qualified));
  const build=Function(I.GENERATOR+";return buildAttachmentAudits;")()(O,I.SOURCE,I.CLUSTER_FULL,I.JOINT_FULL);
  eq("generator.public",build.public,I.PUBLIC);eq("generator.full",build.full,I.FULL);
  eq("generator.supplier-tail",build.supplier_tail,inv.supplier_completion.exact_tail);
  eq("supplier.missing-records",build.supplier_missing,api.supplier_tail.missing);
  eq("supplier.missing-count",build.supplier_missing.length,20);
  const base=O.assertionBlocks(I.CLUSTER_FULL),supp=O.assertionBlocks(I.JOINT_FULL),bq=queries(I.CLUSTER_FULL),sq=queries(I.JOINT_FULL);
  const byBody=new Map(base.map((x,i)=>[norm(x),bq[i]])),byQuery=new Map(base.map((x,i)=>[bq[i],norm(x)]));
  let shared=0,conflicts=0;
  supp.forEach((block,index)=>{const normalized=norm(block),match=byBody.has(normalized);
    if(match)shared++;if(byQuery.has(sq[index])&&byQuery.get(sq[index])!==normalized)conflicts++;
    add("supplier.assertion."+index,match?byBody.get(normalized)===sq[index]:build.supplier_missing.some(y=>y.index===index&&y.query===sq[index]&&y.block===block));
  });
  eq("supplier.shared-count",shared,338);eq("supplier.conflicts",conflicts,0);
  eq("supplier.recorded-counts",{duplicate_assertions:shared,conflicts},{duplicate_assertions:api.supplier_tail.duplicate_assertions,conflicts:api.supplier_tail.conflicts});
  eq("inverse.source-create",inv.source_creation.body,I.SOURCE);
  eq("inverse.public-create",inv.public_creation.body,I.PUBLIC);
  eq("inverse.full-forward",inv.full_audit.prefix+I.CLUSTER_FULL+inv.full_audit.suffix,I.FULL);
  eq("inverse.full-backward",I.FULL.slice(inv.full_audit.prefix.length,-inv.full_audit.suffix.length),I.CLUSTER_FULL);
  eq("inverse.full-before",hash.ident(I.CLUSTER_FULL),inv.full_audit.before);
  eq("inverse.full-after",hash.ident(I.FULL),inv.full_audit.after);
  eq("inverse.generator-prefix",build.prefix,inv.full_audit.prefix);eq("inverse.generator-suffix",build.suffix,inv.full_audit.suffix);
  eq("inverse.supplier-missing",build.supplier_missing,inv.supplier_completion.missing);
  const jointSource=I.OWNER_829d8a07b26fc59b32ad74b4d96f22fa209a16d0,clusterSource=I.OWNER_fa7e30ef7d5e63eaac04edcb6a86cb0435a3ffbc;
  const names=Object.fromEntries([...api.public,...api.private].map(x=>[x.name,x])),center=names.supplied_exit_center_bound;
  eq("copy.center.literal",center.declaration,inv.copied_center.declaration);
  eq("copy.center.owner-declaration",O.apiDecl(jointSource,center.name,"OWNER").declaration,center.declaration);
  eq("copy.center.identity",hash.ident(center.declaration),inv.copied_center.identity);
  add("copy.h4.owner-span",clusterSource.includes(inv.copied_h4_case.original_span));
  add("copy.h4.selected-span",names.supplied_h4_edge.body.includes(inv.copied_h4_case.selected_span));
  eq("copy.h4.forward",inv.copied_h4_case.original_span.replace(/^ {4}/gm,""),inv.copied_h4_case.selected_span);
  eq("copy.h4.inverse",inv.copied_h4_case.selected_span.replace(/^  /gm,"      "),inv.copied_h4_case.original_span);
  const parentCount=O.apiDecl(jointSource,"ResolvedHCountData","OWNER"),parentRaw=O.apiDecl(jointSource,"seventeen_fifteen_resolved_h_departures","OWNER");
  eq("count.original-whole-body",parentCount.body,inv.original_count_contract.body);
  eq("count.same-renamed-witness",parentCount.body.replace(/^∃ count, /,"").replace(/\bcount\b/g,"selected"),inv.original_count_contract.selected_body);
  add("count.selected-whole-record",names.ResolvedHClusterData.body.includes(inv.original_count_contract.selected_body));
  eq("count.extracted-once",(names.resolved_h_cluster_same_count.body.match(/rcases old\.2 with/g)||[]).length,1);
  add("count.path1",names.ResolvedHClusterData.body.includes("path 1 = i + selected"));
  add("count.same-walk-lastStep",names.resolved_h_cluster_same_count.body.includes("⟨selected, positive, bounded, walk, lastStep, selectedOutcome, rfl⟩"));
  add("count.full-selected-return",names.resolved_h_cluster_same_count.body.includes("selected, ⟨positive, bounded, walk, lastStep, alternatives⟩"));
  add("count.old-first",names.ResolvedHClusterData.body.startsWith("ResolvedHExitData W P q h p g u v i j ∧"));
  add("count.saved-old",names.resolved_h_cluster_same_count.body.includes("have saved := old")&&names.resolved_h_cluster_same_count.body.includes("⟨saved, ?_, selected"));
  for(const name of ["h_four_departure_transport","h_six_departure_same_exit","reversed_h_to_existing_exit","reversed_h_to_existing_exit_resolve_all","cluster_macro_step"])add("supply.no-prefix-rerun."+name,!new RegExp("\\b"+name+"\\b").test(O.scanLean(I.SOURCE)));
  eq("supply.new-tail-call-count",(O.scanLean(I.SOURCE).match(/\bcluster_to_classified_terminal\b/g)||[]).length,1);
  add("supply.h4-full",names.resolved_h_cluster_same_count.body.includes("j h4 exited"));
  add("supply.h6-full",names.resolved_h_cluster_same_count.body.includes("⟨departure, six, same.symm, following, rfl⟩"));
  add("supply.h4-notFlat",names.supplied_h4_edge.body.includes("nextState, notFlat"));
  add("supply.h4-directFlat",names.supplied_h4_edge.body.includes("⟨fullFlat, flatPorts⟩"));
  const fifteen=names.fifteen_cluster_attachment,raw=names.seventeen_cluster_attachment;
  eq("fifteen.old-first",norm(F(fifteen.type,P)[0].text),"FifteenResolvedHRefinement W P q h p g u v i j");
  eq("fifteen.same-count-call-once",(fifteen.body.match(/old count positive bounded walk fifteen/g)||[]).length,1);
  add("fifteen.same-m-n-departure",fifteen.body.includes("⟨m, n, departure, ?_⟩"));
  add("fifteen.low-retained",fifteen.body.includes("exact Or.inl low"));
  eq("raw17.binders",raw.binders,parentRaw.binders);eq("raw17.arity",raw.args.length,17);
  eq("raw17.parent-first",norm(strip(F(raw.type,P)[0].text)),norm(strip(parentRaw.type)));
  eq("raw17.parent-call-once",(raw.body.match(/\bseventeen_fifteen_resolved_h_departures\b/g)||[]).length,1);
  add("raw17.saved-first",raw.body.includes("refine ⟨retained, ?_⟩"));
  add("raw17.same-system",raw.body.includes("have system := old.1.1.1"));
  add("raw17.room-before-calls",raw.body.indexOf("have room : 3 + k < W")<raw.body.indexOf("resolved_h_cluster_same_count"));
  add("raw17.center-original-before",raw.body.includes("supplied_exit_center_bound W P q h p g k ctx.1 (by omega) before"));
  add("raw17.q15-a9",raw.body.includes("selected.1 qFifteen aNine"));
  add("raw17.q15-full-continuation",raw.body.includes("⟨original.1, resolved_h_cluster_same_count W P q h p g u v 8 (3 + k)"));
  add("raw17.q10-six-same-count",raw.body.includes("selected.2.1 ten count positive bounded walk six"));
  add("raw17.q10-six-low",raw.body.includes("rcases original.2 with low | continued")&&raw.body.includes("exact Or.inl low"));
  add("raw17.q10-fifteen",raw.body.includes("room (selected.2.2 ten)).2"));
  eq("inverse.raw17.binders",inv.raw17_parent_result.binders,parentRaw.binders);
  eq("inverse.raw17.result",inv.raw17_parent_result.complete_result,parentRaw.type);
  const older=api.used_public.find(x=>x.name==="EightSeventeenOlderData"),entry=api.used_public.find(x=>x.name==="EightEntrySystem");
  add("supply.older-first-carry",older.body.startsWith("(EightSeventeenCarryData L W P a r u v q h p g b ∧"));
  const carryData=full.find(x=>x.query.endsWith(".EightSeventeenCarryData"));
  add("supply.inherited-carry-first-system",norm(carryData.type).includes("↔ (EightEntrySystem L W P a r u v q h p g ∧"));
  const fields=F(entry.body,P);eq("supply.system.fields",fields.length,16);
  eq("supply.system.large",norm(fields[0].text),"8 < L");eq("supply.system.width",norm(fields[1].text),"W = L + 1");
  eq("supply.system.context",norm(fields[2].text),"SameGrowingCoupledContext W P q h p g");
  add("scope.no-new-raw-room",!/\((?:room|age|clock|width)\s*:/.test(raw.binders));
  add("scope.no-raw-return-premise",!/\b(?:FirstGReturn|PostReturn)\b/.test(raw.binders));
  eq("supply.public-bindings",supply.public_arguments,api.public.map(({name,arity,args,binders,type})=>({name,arity,args,binders,type})));
  eq("supply.new-premise-counts",[supply.new_width_age_occurrence_hypotheses,supply.new_selected_exit,supply.new_ancestor,supply.rerun_supplied_prefix_constructor],[0,0,0,0]);
  for(const key of ["JOINT_PEER","CLUSTER_PEER"]){
    const peer=JSON.parse(I[key]),sel=peer.selected;
    eq(key+".source",sel.SOURCE||sel.source,hash.ident(key==="JOINT_PEER"?jointSource:clusterSource));
    eq(key+".full",sel.FULL||sel.full_audit,hash.ident(key==="JOINT_PEER"?I.JOINT_FULL:I.CLUSTER_FULL));
    eq(key+".status",peer.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  }
  const jc=JSON.parse(I.JOINT_COMPLETE);
  for(const [key,id] of [["SOURCE",hash.ident(jointSource)],["FULL",hash.ident(I.JOINT_FULL)],["API",hash.ident(I.JOINT_API)]]){
    const m=jc.members.find(x=>x.identity.git_blob===id.git_blob);
    add("joint.author-custody."+key,!!m&&JSON.stringify(hash.ident(m.body))===JSON.stringify(id));
  }
  const failures=rows.filter(x=>!x.pass);
  return {schema:"p196.manager365.raw17-cluster.author-checks.v1",status:failures.length?"CHANGES_REQUESTED_SOURCE_DATA_CHECKS":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",
    role:"AUTHOR_SUPPORT_FOR_FROZEN_ROOT_SOURCE; independent peer assigned to agent392",
    selected:api.selected,checks:rows.length,passed:rows.length-failures.length,failed:failures.length,failures,results:rows,
    counts:{public:count(pub),cluster:count(cluster),joint:count(joint),full:count(full),defined_public:api.public.length,defined_private:api.private.length,used_owner_contracts:api.used_public.length},
    input_roles:Object.keys(pins).length,execution:{javascript_source_data_checks:1,lean_parser:0,lean_elaboration:0,native:0,host:0,provider:0,enumeration:0,ref:0},
    qualification:"Exact source/API/body/identity/assembly comparisons; these checks do not execute Lean or independently prove the mathematics."};
}
return checkAttachment;

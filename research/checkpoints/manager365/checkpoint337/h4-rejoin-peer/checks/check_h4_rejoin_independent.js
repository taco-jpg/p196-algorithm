const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();


const checks=[];
const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
const decode=s=>JSON.parse(s);
const summarize=x=>typeof x==="string"&&x.length>320?{identity:H.ident(x)}:Array.isArray(x)&&JSON.stringify(x).length>900?{length:x.length,identity:H.ident(JSON.stringify(x))}:x;
const eq=(label,actual,expected)=>{const ok=JSON.stringify(actual)===JSON.stringify(expected);checks.push({label,ok,actual:summarize(actual),expected:summarize(expected)});};
const yes=(label,value)=>eq(label,!!value,true);
const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};});
const one=(ds,n)=>{const list=ds.filter(x=>x.name===n);if(list.length!==1)throw Error("declaration "+n+" count "+list.length);return list[0];};
const whole=decode(I.authorComplete),receipt=decode(I.authorReceipt),api=decode(I.api),inv=decode(I.inverse),supply=decode(I.supply);
const src=I.source,ds=scan(src),pub=ds.filter(d=>!d.private);
const bysha=new Map(Object.values(I).map(b=>[H.ident(b).git_blob,b]));
for(const [role,pin]of Object.entries(M))eq("identity/"+role,H.ident(I[role]),pin);
eq("author/complete_receipt",H.ident(I.authorComplete),receipt.complete);
eq("author/member_count",whole.members.length,19);
for(const m of whole.members){
 eq("author/member_identity/"+m.path,H.ident(m.body),m.identity);
 eq("author/member_readback/"+m.path,I["member:"+m.path],m.body);
 const r=receipt.members.find(r=>r.path===m.path);
 eq("author/member_receipt/"+m.path,r&&r.identity,m.identity);
 eq("author/member_whole_read/"+m.path,r&&r.whole_read,true);
}
const authorM=decode(I["member:checks/INPUTS.json"]);
const authorI=Object.fromEntries(Object.keys(authorM.records).map(k=>[k,I[k]]));
const reproduced=Function("I","M",I["member:checks/check_h4_rejoin.js"])(authorI,authorM);
const initial=Function("I","M",I["member:history/FIRST_CHECKER.js"])(authorI,authorM);
eq("author/selected_515", [reproduced.passed,reproduced.total,reproduced.failed],[515,515,[]]);
eq("author/selected_exact",JSON.stringify(reproduced,null,2)+"\n",I["member:checks/REPORT.json"]);
eq("author/original_514",[initial.passed,initial.total,initial.failed],[514,515,["existing_transport.same_j_call"]]);
eq("author/original_exact",JSON.stringify(initial,null,2)+"\n",I["member:history/FIRST_REPORT.json"]);
const observer=decode(I["member:history/OBSERVER_CORRECTION.json"]);
eq("author/observer_exact_delta",I["member:history/FIRST_CHECKER.js"].replace(observer.change.from,observer.change.to),I["member:checks/check_h4_rejoin.js"]);
eq("author/observer_no_source_change",[observer.source_changed,observer.public_audit_changed,observer.full_audit_changed],[false,false,false]);
eq("api/selected_source",api.source,H.ident(src));eq("api/selected_public",api.public_audit,H.ident(I.publicAudit));eq("api/selected_full",api.full_audit,H.ident(I.fullAudit));
eq("api/module",api.module,"P196.Direct196Nongrowth.TwoEntryBothReversedFourRejoin");
eq("own/decl_names",ds.map(d=>d.name),api.declarations.map(d=>d.name));
eq("own/declaration_count",ds.length,20);
eq("own/private_public_count",[ds.filter(d=>d.private).length,pub.length],[18,2]);
for(const d of ds){
 const a=one(api.declarations,d.name);
 for(const k of ["qualified","kind","header","binders","type","args","arity","declaration","body"])eq("own/"+d.name+"/"+k,d[k],a[k]);
 eq("own/"+d.name+"/source_owner",a.owner,H.ident(src).git_blob);
 eq("own/"+d.name+"/source_span",src.slice(a.offset,a.offset+a.declaration.length),a.declaration);
}
const donor=scan(I.owner_25df7df2652131d6b4f979d4968b2e728a221375);
const copied=inv.source_creation.literal_private.concat([inv.source_creation.last_literal]);
eq("donor/literal_count",copied.length,17);
for(const c of copied){
 eq("donor/"+c.name+"/actual_old",one(donor,c.name).declaration,c.body);
 eq("donor/"+c.name+"/actual_selected",one(ds,c.name).declaration,c.body);
}
const ad=inv.source_creation.amended_private;
eq("adapter/old_exact",ad.original,one(donor,"h7_low_step").declaration);
let changed=ad.original;
for(const [oldpart,newpart]of ad.changes){eq("adapter/unique/"+oldpart,changed.split(oldpart).length,2);changed=changed.replace(oldpart,newpart);}
eq("adapter/four_changes",ad.changes,[["h7_low_step","h4_one_zero_first"],["i 3 7 14 0 0 1 0","i 3 4 9 0 0 1 0"],["_h7","_oldH"],["_p14","_oldP"]]);
eq("adapter/selected_record",changed,ad.selected);eq("adapter/selected_source",changed,one(ds,"h4_one_zero_first").declaration);
let reverse=changed;
for(const [oldpart,newpart]of inv.reverse.private_replacements){eq("adapter/reverse_unique/"+oldpart,reverse.split(oldpart).length,2);reverse=reverse.replace(oldpart,newpart);}
eq("adapter/reverse",reverse,ad.original);
for(const n of ["_oldH","_oldP"])eq("adapter/unused_value/"+n,(P.mask(changed).match(new RegExp("\\b"+n+"\\b","g"))||[]).length,1);
const sc=inv.source_creation;
eq("inverse/source_all_bytes",sc.prefix+sc.literal_private.map(c=>c.body).join(sc.separator)+sc.separator+ad.selected+sc.separator+sc.last_literal.body+sc.suffix,src);
eq("inverse/public_all_bytes",inv.public_creation.import_prefix+inv.public_creation.body,I.publicAudit);
const fa=inv.full_assembly;
eq("inverse/full_all_bytes",fa.import_prefix+I.parentFull+fa.separator+fa.appended_public_without_import,I.fullAudit);
eq("inverse/full_parent_reverse",I.fullAudit.slice(fa.import_prefix.length,I.fullAudit.length-(fa.separator+fa.appended_public_without_import).length),I.parentFull);
eq("inverse/parent_pin",H.ident(I.parentFull),fa.parent_full);
const audits={public:A(I.publicAudit,P),full:A(I.fullAudit,P),parent:A(I.parentFull,P)};
const stat=xs=>[xs.length,xs.reduce((n,x)=>n+x.args.length,0),xs.filter(x=>/\brfl\b|\bconstructor\b/.test(P.mask(x.proof))).length];
eq("audit/public_count",stat(audits.public),[2,32,1]);eq("audit/full_count",stat(audits.full),[361,3322,203]);eq("audit/parent_count",stat(audits.parent),[359,3290,202]);
eq("audit/api_counts",api.counts,{public:[2,32,1],full:[361,3322,203]});
for(let k=0;k<audits.parent.length;k++){
 eq("audit/parent_assertion/"+k,audits.full[k].block,audits.parent[k].block);
 eq("audit/parent_query/"+k,audits.full[k].query,audits.parent[k].query);
}
for(let k=0;k<pub.length;k++){
 const d=pub[k],a=audits.public[k];
 eq("audit/public/"+d.name+"/binders",norm(a.binders),norm(d.binders));
 eq("audit/public/"+d.name+"/args",a.args,d.args);
 eq("audit/public/"+d.name+"/query",a.query,d.qualified);
 eq("audit/public/"+d.name+"/type",norm(a.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔\n("+d.body+")":d.type));
 eq("audit/public/"+d.name+"/proof",norm(a.proof),norm(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
 yes("audit/public/"+d.name+"/own_namespace",a.opens.includes(d.namespace));
 eq("audit/public/"+d.name+"/appended",audits.full[audits.parent.length+k].block,a.block);
 eq("audit/public/"+d.name+"/appended_query",audits.full[audits.parent.length+k].query,a.query);
}
const sourceOpens=[...src.matchAll(/^open ([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
for(const d of api.used_contracts){
 const owner=bysha.get(d.owner);if(!owner)throw Error("missing owner "+d.owner);
 eq("used/"+d.name+"/owner",H.ident(owner),d.identity);
 eq("used/"+d.name+"/span",owner.slice(d.offset,d.offset+d.declaration.length),d.declaration);
 const parsed=one(scan("namespace "+d.namespace+"\n"+d.declaration+"\nend "+d.namespace),d.name);
 for(const k of ["header","binders","type","args","arity","body"])eq("used/"+d.name+"/"+k,parsed[k],d[k]);
 const selected=audits.full.filter(a=>a.query===d.qualified);
 eq("used/"+d.name+"/audit_count",selected.length,1);
 const a=selected[0];
 eq("used/"+d.name+"/audit_args",a.args,d.args);
 eq("used/"+d.name+"/audit_binders",norm(a.binders),norm(d.binders));
 eq("used/"+d.name+"/audit_type",norm(a.type),norm(d.kind==="def"?d.qualified+" "+d.args.join(" ")+(d.type==="Prop"?" ↔\n(":" =\n(")+d.body+")":d.type));
 const desired=d.kind==="def"?(d.type==="Prop"?"exact Iff.rfl":"exact rfl"):"exact "+d.qualified+" "+d.args.join(" ");
 eq("used/"+d.name+"/audit_proof",norm(a.proof).replace(/^exact @/,"exact "),norm(desired));
 yes("used/"+d.name+"/audit_namespace",a.opens.includes(d.namespace));
 yes("used/"+d.name+"/source_namespace",sourceOpens.includes(d.namespace));
}
const c=api.primitive_carry,foundation=I.owner_8a865176625283648a8a20dd2411ed77670eb0a2;
eq("carry/owner",H.ident(foundation),c.source);
eq("carry/exact_recursive_declaration",foundation.slice(c.offset_utf16,c.end_utf16),c.body);
eq("carry/declaration_identity",H.ident(c.body),c.identity);
eq("carry/canonical_namespace",c.declared_namespace,"DecimalDigits");
const carryAudit=audits.full.filter(a=>a.query==="DecimalDigits.carry");
eq("carry/one_query",carryAudit.length,1);
eq("carry/full_body",norm(carryAudit[0].type),norm("DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)"));
eq("carry/full_proof",norm(carryAudit[0].proof),norm("funext n cases n <;> rfl"));
yes("carry/no_wrong_owner_assertion",!/\bFoldedDecimal\.carry\b/.test(P.mask(I.fullAudit)));
const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
eq("imports/direct",imports(src),["P196.Direct196Nongrowth.TwoEntryBothReversedNineTransport"]);
eq("imports/parent",imports(I.parentSource),["P196.Direct196Nongrowth.TwoEntryReversedPHighNineReduction"]);
eq("imports/high",imports(I.importHigh),["P196.Direct196Nongrowth.TwoEntryReversedPDepartureTransport"]);
eq("imports/departure",imports(I.importDeparture),["P196.Direct196Nongrowth.TwoEntryReversedPNineTransport"]);
eq("imports/transport",imports(I.owner_dec0171ad5edab2449d271533635f1592af00271),["P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]);
eq("imports/public",imports(I.publicAudit),[api.module]);
eq("imports/full_added",imports(I.fullAudit),[api.module,...imports(I.parentFull)]);
const method=one(ds,"h4_rejoin_to_existing_exit"),first=one(ds,"h4_one_zero_first"),second=one(ds,"h4_reversed_p_step"),next=one(ds,"next_at"),data=one(ds,"BothReversedFourRejoinData");
eq("contract/22_binders",method.args,["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","state","exited","before"]);
eq("contract/no_new_binders",method.binders,first.binders);
eq("contract/data_10",data.args,["W","P","q","h","p","g","u","v","i","j"]);
eq("contract/result",method.type,"BothReversedFourRejoinData W P q h p g u v i j");
eq("contract/supply_args",supply.public_arguments,method.args);
const fields=F(data.body,P).map(x=>norm(x.text));
eq("contract/first_five",fields.slice(0,5),[
"H4NineAt W P q h p g u v i 3 4 9 0 0 1 0",
"GrowingCoupledLowExit W P q h p g j",
"(∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t)",
"i + 1 < j","H4NineAt W P q h p g u v (i + 1) 1 4 9 0 1 1 0"]);
eq("contract/six_fields",fields.length,6);
yes("contract/parent_values_retained",method.body.includes("refine ⟨state, exited, before, middleStrict, middle, ?_⟩"));
yes("contract/first_original_call",norm(method.body).includes(norm("h4_one_zero_first W P q h p g u v i j ctx hu hv cu cv uv vq limit room state exited before")));
yes("contract/second_same_j",norm(method.body).includes(norm("h4_reversed_p_step W P q h p g u v (i + 1) j ctx hu hv cu cv uv vq (by omega) room middle exited middleBefore")));
eq("contract/one_existing_transport",(P.mask(method.body).match(/\breversed_p_to_existing_exit\b/g)||[]).length,1);
yes("contract/existing_call_same_j",norm(method.body).includes(norm(supply.call)));
yes("contract/no_new_words",!/\b(?:choose|Classical\.choose|n196|Canonical|FirstGReturn|PostReturn)\b/.test(P.mask(src)));
yes("contract/full_transport_data",data.body.includes("ReversedPExitData W P q h p g u v (i + 2) j")&&method.body.includes("nextMode, continued.2"));
yes("contract/right_mode_constructor",method.body.includes("Or.inr nextState"));
eq("contract/right_mode_exact",norm(one(api.used_contracts,"ReversedPNineAt").body),norm("H4NineAt W P q h p g u v i 1 9 9 0 1 1 0 ∨ H4NineAt W P q h p g u v i 8 9 9 0 1 1 0"));
yes("index/normalization",method.body.includes("have index : i + 1 + 1 = i + 2 := by omega"));
yes("index/original_before_middle",norm(method.body).includes(norm("have middleBefore : ∀ t, i + 1 ≤ t → t < j → GrowingCoupledNineAt W P q h p g t := by intro t lower upper exact before t (by omega) upper")));
yes("index/original_before_rejoin",norm(method.body).includes(norm("have nextBefore : ∀ t, i + 2 ≤ t → t < j → GrowingCoupledNineAt W P q h p g t := by intro t lower upper exact before t (by omega) upper")));
yes("room/first_before_physical",next.body.indexOf("have nextRoom")<next.body.indexOf("have cells := physical_cells"));
yes("room/alias_strict_before_room",first.body.indexOf("obtain ⟨nextStrict, nextBand⟩ := nineAt g9")<first.body.indexOf("have furtherRoom"));
yes("room/alias_room_before_physical",first.body.indexOf("have furtherRoom")<first.body.indexOf("have further := physical_cells"));
yes("room/next_from_same_exit",norm(next.body).includes(norm("have strict : i < j"))&&norm(next.body).includes(norm("have exitSmall : g j ≤ 4 := exited.1.1.1")));
yes("physical/full_guard",next.body.includes("nine_band_step P g i ag gend guard"));
yes("physical/trueUV",one(ds,"physical_cells").body.includes("true_uv_at W u v q i hu hv cu cv uv vq room"));
yes("physical/q_actual_growth",one(ds,"physical_cells").body.includes("actual_growing_cell W q i aq qend positive room"));
yes("physical/hp_actual_nongrowth",one(ds,"physical_cells").body.includes("actual_ng_cell P h i ah hend")&&one(ds,"physical_cells").body.includes("actual_ng_cell P p i ap pend"));
yes("physical/alias_q_ports",norm(first.body).includes(norm("rw [q9, qout1, qback0] at fqc")));
yes("physical/alias_hp_ports",norm(first.body).includes(norm("rw [hl0, hb0] at fhc rw [pl0, pb0] at fpc")));
yes("low/Q9_preserved",one(ds,"one_growth_ten").type.includes("x = 9 ∧ previous = 1 ∧ l = 0 ∧ outer = 0 ∧ lo = 0 ∧ b = 0 ∧ bi = 0"));
yes("low/Q18_preserved",one(ds,"one_growth_ten").type.includes("x = 18 ∧ lo = 1 ∧ b = 1"));
yes("low/whole_kind4",data.body.includes("H4LowAt W P q h p g u v (i + 2) 4")&&second.body.includes("Or.inr (Or.inr"));
yes("low/exact_original_index",norm(method.body).includes(norm("Or.inl (by simpa only [index] using low)")));
yes("nonflat/carry_witness",second.body.includes("flat.2.2.2.2.2.1"));
yes("nonflat/retained",data.body.includes("¬ FlatNineAt P h p g (i + 2)")&&method.body.includes("using nonflat"));
const bad=(/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|run_tac|by_contra|strong_induction_on)\b/g);
eq("source/no_unchecked_or_exposed_tactics",P.mask(src).match(bad)||[],[]);
eq("source/no_eval",P.mask(src).match(/#(?:eval|reduce)/g)||[],[]);
eq("source/options",[...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
eq("source/no_raw17_wrapper",pub.map(d=>d.arity),[10,22]);
const add=decode(I["member:PARENT_PEER_ADDENDUM.json"]),peer=decode(I.parentPeerDecision),pr=decode(I.parentPeerReceipt);
eq("parent/at_construction",api.parent.peer_status_at_construction,"ACTIVE_295");
eq("parent/later_decision",H.ident(I.parentPeerDecision),add.later_parent_peer.decision);
eq("parent/later_receipt",H.ident(I.parentPeerReceipt),add.later_parent_peer.receipt);
eq("parent/later_complete",pr.complete,add.later_parent_peer.complete);
yes("parent/source_binding",JSON.stringify(peer).includes(H.ident(I.parentSource).git_blob));
eq("scope/source_only",api.status,"SOURCE_ONLY_UNCOMPILED");
return {
 schema:"p196.agent390.h4-rejoin-independent-source-check.v1",
 status:checks.every(x=>x.ok)?"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED":"FAIL_SOURCE_CHECK",
 total:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).map(x=>x.label),
 author:{selected:[reproduced.passed,reproduced.total],original:[initial.passed,initial.total],selected_byte_exact:JSON.stringify(reproduced,null,2)+"\n"===I["member:checks/REPORT.json"],original_byte_exact:JSON.stringify(initial,null,2)+"\n"===I["member:history/FIRST_REPORT.json"]},
 selected:{source:H.ident(src),public:H.ident(I.publicAudit),full:H.ident(I.fullAudit)},
 counts:{own_declarations:ds.length,private_declarations:ds.filter(d=>d.private).length,literal_private:copied.length,adapted_private:1,public:stat(audits.public),full:stat(audits.full),used_contracts:api.used_contracts.length},
 checks,execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0,axiom_evaluation:0}
};

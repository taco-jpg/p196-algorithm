return function checkSeventeenIncomingSix(inputs){
const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const pins={"raw":{"bytes":22679,"sha256":"fea730bbd7193c09b3572c4dc5df321d02ceafbe1c470bd0cda21194b2097abf","git_blob":"248b9310cb98a84360a676df4970ac37346194d1"},"actual":{"bytes":7128,"sha256":"cd4a999675e70e39353a45f1b188a8fc869b61e70160a49fd42cf97c9bd32558","git_blob":"45e3e3ccc73dee80ac308cf1ea9845851aae3126"},"rawAudit":{"bytes":4965,"sha256":"5714bfd49952b1cc2e6b6004735be379fef5cbcaba4dbdbe1513584686e9789a","git_blob":"cb0406928f65f21c951af3fe3af1c884a817f6a1"},"actualAudit":{"bytes":2260,"sha256":"31b83dc0a587cade514177d2073ccee6bc3218e42cb3c2f5345936d7451042ae","git_blob":"9f5270ee0c3f165a3bbd770e84f06e2742bc873f"},"publicAudit":{"bytes":7103,"sha256":"1d276fcc3c625b3b5d0fe48c116080ac0ed2851bd4928b919ea075baf622256c","git_blob":"1b6236a8fc6ffb95c243c2ff66b17ab7ff9bc45f"},"usedAudit":{"bytes":9854,"sha256":"22557bc0544a48f86bb78ced8952bb6330e6c5002436981d5ade22ad1b027d99","git_blob":"960afcbe0e0e947d6a38d2b8a0ad6fcfbb463a31"},"fullAudit":{"bytes":392795,"sha256":"c09805ede9a0a695e698490ce6ffc961537efdd295b3a6a910271045b52dd975","git_blob":"d8695528bb2630bce7c78e1be83f839ee2b1dc10"},"api":{"bytes":88222,"sha256":"cb4d1f698bdfbe99c2996ea9b156171e2990f3a2c9b565dc95d59ed6919cffbb","git_blob":"5ab385872ff1378cc9b8243d09b8f30cee2f8cfd"},"inverse":{"bytes":128549,"sha256":"ae4726533ade9542161fc51cddd9ef07223cd70bedf43370e3f625831bb88aff","git_blob":"be0d592c7fee7ca683062e0411f93c3d3c1f0272"},"supply":{"bytes":7659,"sha256":"e786d80f4b17d6703620e8be27781b6dda7b6e0d90f165b44420c6da8fe9ff48","git_blob":"59551732db0d657959d59f40ed0d8ca43f230630"},"argument":{"bytes":6398,"sha256":"36bd5e5bc1de6cb45725586c59f591a87e99bc210d6d298ac4aa96a54153602c","git_blob":"8f888448ace4b624f4109959b0835fae353cba40"},"checkpoint":{"bytes":7165,"sha256":"f82474d94ec0578ebbc8a1f20c5d5a1cbaf14e65b1b0bc6e6bfbf5df505862f2","git_blob":"ed964241e809212c9a59e97862074054558cf7b5"},"parentActual":{"bytes":22528,"sha256":"cbd18c383cc5d7106b33619e00e64546b536cecdeb8f236c2657f549da7f4c80","git_blob":"415e42db71dac99141e45d3bbb2c64a0eb60d336"},"parentFull":{"bytes":375887,"sha256":"2d6a22925cdb0a2dd227f9c24b50b58dcdd9c9b694e6f9e23dc47b8041b13e8f","git_blob":"957d5456be3b0e18f9bb052854f0923464d8c889"},"parentPorts":{"bytes":21662,"sha256":"1ed74ba425e95b763d5bd68dd5bf5b3a947fc6768c06eb5b51174f4506b006e7","git_blob":"7a2804d4e1583e80c2045d0425d6fddbf0ab1a4f"},"historicalPorts":{"bytes":21650,"sha256":"78ae71ccd05b938b979b94271ba4f6fd7525dab8256d93bd2e5fa481c5a075af","git_blob":"a10cfc77027fb1a1b76362001188223d48008324"},"outerCore":{"bytes":20273,"sha256":"7be72e20dd17e76bb911ba4f0b9e9f8c884c79fa58afca7c7ab05a246bef058d","git_blob":"afaaca96039d6d25d54d6377b4626ec58462df81"},"outerActual":{"bytes":23767,"sha256":"3ff5edfe193ca2dd35b3abf483a37b4c30089163cc515dae1bdaf3b838bda1c3","git_blob":"653cca964c934cd700f5e460ba1659b60a44d50a"},"older":{"bytes":17070,"sha256":"1d25e9fc4f4ea5b05c0f13fcb02dff9907445cb6ac90d9c5808e51d03555972e","git_blob":"548575a4c343217174f34d8cf4f109daeffe7618"},"secondOwner":{"bytes":8495,"sha256":"8ea16183e7da44b3f42c6aed1d397374e623043cd462789a333a6cb016bf3f7e","git_blob":"5e0ed504880c9398b8d16c719a08b433d4c9d2b1"},"fourStepOwner":{"bytes":12831,"sha256":"adcf077d27171700115971c97e7fa6a23a0afcaf8a351893952d00a18a8df147","git_blob":"618e22904cdfe5b1c7b977622368ec87ecc10c6d"},"draftActual":{"bytes":24791,"sha256":"bb1be0fb66fbec72a4960a0287bed8844770fb458243da6190c6b757cdc151e7","git_blob":"e82f75dfd1b7947ec37366e9a70a636c683a21e6"}};

const checks=[];
const check=(name,pass)=>checks.push({name,pass:!!pass});
const eq=(name,a,b)=>check(name,a===b);
const clean=d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};};
const ds=k=>P.scan(inputs[k]).map(clean), find=(xs,n)=>{const d=xs.find(d=>d.name===n);if(!d)throw Error("missing "+n);return d;};
for(const[k,id]of Object.entries(pins))eq("identity:"+k,JSON.stringify(H.ident(inputs[k])),JSON.stringify(id));
const raw=ds("raw"),actual=ds("actual"),own=raw.concat(actual),outer=ds("outerCore"),oa=ds("outerActual"),ports=ds("parentPorts"),historical=ds("historicalPorts");
const api=JSON.parse(inputs.api),inv=JSON.parse(inputs.inverse),supply=JSON.parse(inputs.supply);
const auditData=Object.fromEntries(["rawAudit","actualAudit","publicAudit","usedAudit","fullAudit"].map(k=>[k,A(inputs[k],P)]));
const expected={rawAudit:[5,66,2],actualAudit:[1,23,0],publicAudit:[6,89,2],usedAudit:[8,34,7],fullAudit:[277,2167,152]};
const counts={};
for(const[k,as]of Object.entries(auditData)){
 const got=[as.length,as.reduce((s,a)=>s+a.args.length,0),as.filter(a=>/\brfl\b/.test(a.proof)||a.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];
 counts[k]=got;eq("counts:"+k,JSON.stringify(got),JSON.stringify(expected[k]));
 eq("unique_queries:"+k,new Set(as.map(a=>a.query)).size,as.length);
 check("queries_present:"+k,as.every(a=>a.query&&inputs[k].includes("#print axioms "+a.query+"\n")));
}
function audit(d,k){
 const as=auditData[k].filter(a=>a.query===d.qualified);eq(k+":"+d.name+":one",as.length,1);
 if(as.length!==1)return;const a=as[0],app=d.qualified+(d.args.length?" "+d.args.join(" "):"");
 eq(k+":"+d.name+":binders",a.binders,d.binders);
 eq(k+":"+d.name+":arguments",JSON.stringify(a.args),JSON.stringify(d.args));
 eq(k+":"+d.name+":complete_type_body",a.type,d.kind==="def"?app+" ↔\n    ("+d.body+")":d.type);
 eq(k+":"+d.name+":proof",a.proof,d.kind==="def"?"exact Iff.rfl":"exact "+app);
 check(k+":"+d.name+":namespace",a.opens.includes(d.namespace));
}
for(const d of own.filter(d=>!d.private)){audit(d,d.namespace.endsWith("TwoEntryTenSeventeenIncomingSix")?"rawAudit":"actualAudit");audit(d,"publicAudit");audit(d,"fullAudit");}
for(const d of api.used){audit(d,"usedAudit");audit(d,"fullAudit");}
for(const d of own){
 const a=api.own.find(a=>a.qualified===d.qualified);check("API:"+d.name+":present",!!a);
 if(a){eq("API:"+d.name+":header",a.header,d.header);eq("API:"+d.name+":body",a.body,d.body);eq("API:"+d.name+":args",JSON.stringify(a.args),JSON.stringify(d.args));}
}
const sources={Q617_SECOND_OWNER:ds("secondOwner"),Q617_OUTER_CORE:outer,Q617_OUTER_ACTUAL:oa,Q617_OLDER_SUPPLIER:ds("older")};
for(const d of api.used){const a=find(sources[d.source_key],d.name);eq("used:"+d.name+":header",d.header,a.header);eq("used:"+d.name+":body",d.body,a.body);}
const oldAudit=A(inputs.parentFull,P),full=auditData.fullAudit;
for(let i=0;i<oldAudit.length;i++){
 const select=a=>({binders:a.binders,args:a.args,type:a.type,proof:a.proof,query:a.query});
 eq("literal_inherited_audit:"+i+":"+oldAudit[i].query,JSON.stringify(select(full[i])),JSON.stringify(select(oldAudit[i])));
}
eq("literal_parent_full_assembly",inputs.fullAudit,inv.full_audit.prefix+inputs.parentFull+inv.full_audit.suffix);
check("correct_carry_owner",!inputs.fullAudit.includes("FoldedDecimal.carry"));
for(const d of ds("checkpoint"))eq("checkpoint_decl_literal:"+d.name,find(raw,d.name).declaration,d.declaration);
for(const d of ports.filter(d=>!d.private)){eq("guarded_parent_header:"+d.name,d.header,find(historical,d.name).header);if(d.kind==="def")eq("guarded_parent_body:"+d.name,d.body,find(historical,d.name).body);}
for(const r of api.copied_private)eq("private_literal:"+r.name,find(raw,r.name).declaration,find(outer,r.name).declaration);
for(const n of ["Cell","actual_ng_cell","flat_twelve_zero_zero"])eq("private_literal:"+n,find(raw,n).declaration,find(outer,n).declaration);
eq("literal_existing_actual_supply",find(actual,"supply_same_outer_history").declaration,find(oa,"supply_same_outer_history").declaration);
eq("literal_same_C_bridge",find(actual,"same_c_incoming").declaration,find(ds("draftActual"),"same_c_incoming").declaration);
const endpoint=find(actual,"same_actual_seventeen_outer_six");
eq("pointwise_public_count",actual.filter(d=>!d.private).length,1);eq("pointwise_arg_count",endpoint.args.length,23);
check("no_new_original9_wrapper",!actual.some(d=>/retain_same_ten|PhaseAt|ActualTen.*History/.test(d.name)));
check("no_new_room_age_argument",!endpoint.binders.includes("room :")&&!endpoint.binders.includes("age :")&&!endpoint.binders.includes("110"));
check("whole_guarded_result_first",endpoint.type.startsWith("(EightEntrySystem L W P"));
check("both_original_maps_retained_first",endpoint.type.includes("SameNongrowingFourStep (t - 9) L a b K [10,18,9,12] [5,9,4,16] ∧\n    SameNongrowingFourStep ((t - 9) - 1) K b c H"));
check("selected_actual_constructor_same_maps",endpoint.body.includes("exact ⟨restricted.1, beforeB, beforeC, e, I, f, J, n,"));
check("selected_actual_full_supply_kept",endpoint.body.includes("supplied, restricted.2.1, restricted.2.2.2"));
check("selected_actual_room_from_System",endpoint.body.includes("have room : 8 < L := system.1"));
eq("single_existing_actual_supplier",(find(actual,"supply_same_outer_history").body.match(/actual_two_fourteen_incoming_history/g)||[]).length,1);
for(const n of [11,12,13])check("actual_clock:t-"+n,find(actual,"supply_same_outer_history").body.includes("Canonical (orbit 196 (t - "+n+"))"));
check("actual_widths_and_n_retained",find(actual,"supply_same_outer_history").body.includes("retained, hHL, canonicalE, hIH, nextE"));
check("actual_existing_C_call",endpoint.body.includes("same_c_incoming t L K H b c beforeB.2.1 beforeC"));
check("actual_existing_outer_call",endpoint.body.includes("supply_same_outer_history t L K H b c room beforeB.2.1 beforeC"));
check("actual_same_columns_application",endpoint.body.includes("(columnSum a L) r u v q h p g (columnSum b K)")&&endpoint.body.includes("(columnSum c H) (columnSum e I) (columnSum f J)"));
const rm=find(raw,"same_seventeen_outer_six"),bm=find(raw,"same_seventeen_b_six");
eq("one_guarded_parent_call",(bm.body.match(/eight_fifteen_seventeen_ports L W P/g)||[]).length,1);
check("raw_whole_guarded_result_first",rm.type.startsWith("(EightEntrySystem L W P"));
check("q7_not_added_caller",!rm.binders.includes("q 7"));
check("raw_room_from_System",rm.body.includes("have room : 8 < L := system.1"));
check("all_same_map_cells",["mapped_flat_cell L c b","mapped_flat_cell L e c","mapped_growing_cell J L f e"].every(x=>rm.body.includes(x)));
check("exact_growing_reflection_indices",find(raw,"actual_growing_cell").type.includes("carry a (L - (i - 1))")&&find(raw,"actual_growing_cell").type.includes("carry a (L - (i + 1))"));
check("low_family_C10_E5",rm.body.includes("flat_two_one_one")&&rm.body.includes("flat_ten_zero_zero"));
check("low_family_same_growth_contradiction",rm.body.includes("growing_after_nine")&&rm.body.includes("(f 6) 5 (carry f 7)"));
check("high_family_C6_E2",rm.body.includes("flat_twelve_zero_zero")&&rm.body.includes("flat_six_one_zero"));
const result=find(raw,"SeventeenOuterSixData").body;
check("both_F4_phases_retained",result.includes("f 4 = 8")&&result.includes("f 4 = 17"));
for(const s of ["b 4 = 9","b 5 = 7","b 6 = 12","c 4 = 14","c 5 = 3","c 6 = 6","e 4 = 16","e 5 = 11","e 6 = 2","f 5 = 12","f 6 = 9","carry f 6 = 1","carry f (J - 5) = 1","carry f 7 = 1","carry f (J - 6) = 0","carry f (J - 7) = 0"])check("retained_port:"+s,result.includes(s));
check("correlated_F6_two_helper",find(raw,"growing_sixth_two").type.includes("previous = 12 ∧ inlet = 1 ∧ outer = 1")&&find(raw,"growing_sixth_two").type.includes("x = 9 ∧ lo = 1 ∧ back = 0 ∧ inner = 0"));
for(const k of ["raw","actual"]){
 const z=P.mask(inputs[k]);check(k+":no_admissions_or_native_decide",!/\b(sorry|admit|native_decide|axiom)\b/.test(z));
 check(k+":strict_options",z.includes("set_option autoImplicit false")&&z.includes("set_option Elab.async false"));
 check(k+":no_reserved_prefix_binder",!/\b(?:have|let)\s+prefix\b|\(\s*prefix\s*:/.test(z));
 check(k+":no_linter_suppression",!z.includes("linter.unusedVariables false"));
 check(k+":ground_rewrite_guard",!/(?:rw|simp only)\s*\[[^\n]*\]\s*\n\s*decide\b/.test(z));
}
for(const d of own.filter(d=>d.kind==="def"))for(const arg of d.args)check("bound_argument:"+d.name+":"+arg,new RegExp("\\b"+arg+"\\b").test(P.mask(d.body)));
let forward=inputs.checkpoint;
for(const[i,o]of inv.checkpoint.operations.entries()){eq("raw_inverse:forward_unique:"+i,forward.split(o.before).length,2);forward=forward.replace(o.before,o.after);}
eq("raw_inverse:whole_forward",forward,inputs.raw);let reverse=inputs.raw;
for(const[i,o]of [...inv.checkpoint.operations].reverse().entries()){eq("raw_inverse:reverse_unique:"+i,reverse.split(o.after).length,2);reverse=reverse.replace(o.after,o.before);}
eq("raw_inverse:whole_reverse",reverse,inputs.checkpoint);
for(const f of inv.new_files){eq("new_file:"+f.path+":identity",JSON.stringify(H.ident(f.body)),JSON.stringify(f.after));eq("new_file:"+f.path+":absent_before",f.before,null);}
eq("scope_inverse:old_body",inv.scope_correction.before_body,inputs.draftActual);eq("scope_inverse:new_body",inv.scope_correction.after_body,inputs.actual);
eq("scope_inverse:old_identity",JSON.stringify(H.ident(inv.scope_correction.before_body)),JSON.stringify(inv.scope_correction.before));
eq("scope_inverse:new_identity",JSON.stringify(H.ident(inv.scope_correction.after_body)),JSON.stringify(inv.scope_correction.after));
check("scope:source_only",api.status==="SOURCE_ONLY_UNCOMPILED"&&supply.status==="SOURCE_ONLY_UNCOMPILED");
check("scope:no_new_original9_wrapper_metadata",api.original_nine.new_original9_wrapper===false&&supply.original9.new_original9_wrapper===false);
check("scope:Root_integration_ownership",supply.original9.status==="ROOT_OWNS_UNIFIED_HISTORY_APPLICATION");
check("scope:no_live_actions",Object.values(api.actions).every(x=>x===0));
check("scope:no_branch_exclusion",api.scope.not_claimed.includes("q6=17 branch exclusion"));
const manual=[
"Three B cells keep both carry recurrences and all bounds; four A6=4/13 correlations follow symbolically.",
"Old guarded A6=4/A7=9/q7=18 and genuine nine/k>=5 result remains whole.",
"All C/E1/E2 equations use SAME supplied rows and full maps.",
"System room8<L and J+1=L supply every used physical index.",
"C column3 into B3=16 fixes cut4 ordinary/reflected1/1.",
"E1 column3 into C3=17 fixes cut4; E2 coefficient8 fixes reflected3=0.",
"Low B phase yields C[11,13,10] and E1[15,6,5].",
"E2_4=7 cannot produce E1_5=6; E2_4=16 forces E2_5=9.",
"SAME growing column6 requires E1_6>=9 and contradicts5 only in that B phase.",
"High B phase yields C[14,3,6] and E1[16,11,2] with true cuts.",
"Both E2_4 phases8/17 remain correlated to ordinary5/reflected4.",
"Column6 output2 forces E2_5=12/E2_6=9 and the retained cuts.",
"Surviving record is necessary compatibility, not whole-word or actual196 existence.",
"SAME B/C canonical records and widths are retained from the existing history.",
"Existing548575 is applied once to SAME C at t-11; no replacement C is chosen.",
"Complete E1/E2 canonical histories, n and center qualification are retained.",
"No original caller room, age, FwdW3 or independent-word premise is added.",
"Root owns unified Original9 application; the earlier cumulative draft is preserved unselected.",
"Selected pointwise theorem returns complete guarded result and both maps first.",
"277/2167/152 audit includes literal original263/2044/143 plus6 own and8 used assertions.",
"Own namespaces precede assertions; exact DecimalDigits.carry owner remains.",
"All artifact checks are JS source/DATA; no Lean elaboration, kernel or native claim."
];
return {schema:"p196-agent390-q617-source-data-report-v1",status:checks.every(c=>c.pass)?"AUTHOR_SOURCE_DATA_PASS_UNCOMPILED":"AUTHOR_SOURCE_DATA_FAILED",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,audits:counts,manual_topics:manual.length},checks,manual_topics:manual,actions:{host:0,native:0,provider:0,enumeration:0,ref:0},limitations:["Source and DATA checks do not elaborate Lean.","No independent peer/admission is issued by this author checker."]};
};
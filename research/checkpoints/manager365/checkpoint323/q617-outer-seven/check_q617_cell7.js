return function checkSameSeventeenCellSeven(inputs){
const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();
const pins={"source":{"bytes":8530,"sha256":"75d7f55cc906eaa2a28e9837affac4a2557209123943caaf28980505ee5a2885","git_blob":"a3656f45d7ce8dad93e706fa0f521d31a2ee486c"},"publicAudit":{"bytes":2156,"sha256":"74c2cdc3c1b3c4bfbe951fded2bc39232e8805bd60778d8c91acdf0fb9851710","git_blob":"144d8bcdcb1bc4236959c226f9048172aaedb527"},"fullAudit":{"bytes":394937,"sha256":"639bc40818492c687b86c8e45223c0a2fae469efc34bf1729dba2bef5b3848c3","git_blob":"b2488445c72d0d54167db6655423ef5e5fa0c26f"},"api":{"bytes":20014,"sha256":"47f8f42fc460831ef8cd89495eb6e4b926c8df81b40c5d384771376e57c81528","git_blob":"ec173dd7bd380bb11345150153fb714942a1fc7d"},"inverse":{"bytes":14916,"sha256":"75e201cdf2022a03e9426c9e40f6f222b4403edd5d0dd5c12e05dc777769b9e5","git_blob":"6cdee0dd4d92d8d1ec0b6e43fbccbbec706d4f7a"},"argument":{"bytes":3435,"sha256":"b193ba9afaf084ef4815e75344b385d091bc45f2a326db4f5263ae3a1a245acc","git_blob":"c35a2ee3d5258e85b726a3f3b997cf3527f3e5f5"},"supply":{"bytes":3863,"sha256":"a6615f70690e782fc987ac0ed493078d6b87bd3b55b7945af9104e1f42ca6f3a","git_blob":"2136205eb1af9684ee31abbb3989c30532a259f3"},"parentSource":{"bytes":22679,"sha256":"fea730bbd7193c09b3572c4dc5df321d02ceafbe1c470bd0cda21194b2097abf","git_blob":"248b9310cb98a84360a676df4970ac37346194d1"},"parentFull":{"bytes":392795,"sha256":"c09805ede9a0a695e698490ce6ffc961537efdd295b3a6a910271045b52dd975","git_blob":"d8695528bb2630bce7c78e1be83f839ee2b1dc10"},"portsSource":{"bytes":21662,"sha256":"1ed74ba425e95b763d5bd68dd5bf5b3a947fc6768c06eb5b51174f4506b006e7","git_blob":"7a2804d4e1583e80c2045d0425d6fddbf0ab1a4f"}};

const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),eq=(n,a,b)=>check(n,a===b);
const clean=d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};};
const ds=k=>P.scan(inputs[k]).map(clean),get=(xs,n)=>{const d=xs.find(d=>d.name===n);if(!d)throw Error(n);return d;};
for(const[k,id]of Object.entries(pins))eq("identity:"+k,JSON.stringify(H.ident(inputs[k])),JSON.stringify(id));
const own=ds("source"),parent=ds("parentSource"),ports=ds("portsSource"),api=JSON.parse(inputs.api),inv=JSON.parse(inputs.inverse),supply=JSON.parse(inputs.supply);
const pa=A(inputs.publicAudit,P),fa=A(inputs.fullAudit,P),oldAudit=A(inputs.parentFull,P);
const count=as=>[as.length,as.reduce((s,a)=>s+a.args.length,0),as.filter(a=>/\brfl\b/.test(a.proof)||a.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits").length];
eq("public_count",JSON.stringify(count(pa)),JSON.stringify([2,23,1]));eq("full_count",JSON.stringify(count(fa)),JSON.stringify([279,2190,153]));
for(const[k,as]of [["public",pa],["full",fa]])eq(k+":unique_queries",new Set(as.map(a=>a.query)).size,as.length);
for(const d of own.filter(d=>!d.private))for(const[k,as]of [["public",pa],["full",fa]]){
 const aa=as.filter(a=>a.query===d.qualified);eq(k+":"+d.name+":one",aa.length,1);if(aa.length!==1)continue;
 const a=aa[0],app=d.qualified+" "+d.args.join(" ");
 eq(k+":"+d.name+":binders",a.binders,d.binders);eq(k+":"+d.name+":args",JSON.stringify(a.args),JSON.stringify(d.args));
 eq(k+":"+d.name+":complete_type_body",a.type,d.kind==="def"?app+" ↔\n    ("+d.body+")":d.type);
 eq(k+":"+d.name+":proof",a.proof,d.kind==="def"?"exact Iff.rfl":"exact "+app);
 check(k+":"+d.name+":namespace_open",a.opens.includes(d.namespace));
 check(k+":"+d.name+":query_line",inputs[k==="public"?"publicAudit":"fullAudit"].includes("#print axioms "+d.qualified+"\n"));
}
for(const d of own){
 const a=api.own.find(x=>x.name===d.name);check("api:"+d.name+":present",!!a);
 if(a){eq("api:"+d.name+":header",a.header,d.header);eq("api:"+d.name+":body",a.body,d.body);eq("api:"+d.name+":args",JSON.stringify(a.args),JSON.stringify(d.args));}
}
for(const n of ["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","mapped_flat_cell","mapped_growing_cell"])eq("literal_helper:"+n,get(own,n).declaration,get(parent,n).declaration);
const th=get(own,"same_seventeen_outer_seven"),oldTh=get(parent,"same_seventeen_outer_six"),data=get(parent,"SeventeenOuterSixData");
eq("whole_old_result_exact",api.old_type_exact,oldTh.type);
check("whole_old_result_first",th.type.startsWith("("+oldTh.type+") ∧"));
eq("source_old_type",th.binders.slice(th.binders.indexOf("(old : ")+7,-1),oldTh.type);
check("same_old_constructor",th.body.includes("exact ⟨kept, seventh_cells"));
check("kept_is_old",th.body.includes("have kept := old"));
check("room_is_old_System",th.body.includes("have room : 8 < L := old.1.1.1"));
check("no_new_room_age_binder",!th.binders.includes("(room")&&!th.binders.includes("(age")&&!th.binders.includes("(ht"));
eq("public_theorem_args",th.args.length,17);
const fields=F(data.body),names=th.body.match(/rcases previous with\s*⟨([\s\S]*?)⟩/)[1].split(",").map(x=>x.trim());
eq("old_six_field_count",fields.length,38);eq("destructure_field_count",names.length,38);
for(let i=0;i<fields.length;i++)eq("bound_field:"+i,JSON.stringify(api.port_bindings[i]),JSON.stringify({name:names[i],field:fields[i].text}));
const expected={bl7:"carry b 7 = 1",bb7:"carry b (L - 7) = 0",cl7:"carry c 7 = 0",cb7:"carry c (L - 7) = 0",el7:"carry e 7 = 0",eb7:"carry e (L - 7) = 1",f6:"f 6 = 9",fl7:"carry f 7 = 1",fb6:"carry f (J - 6) = 0",fb7:"carry f (J - 7) = 0"};
for(const[n,t]of Object.entries(expected)){const at=names.indexOf(n);check("inlet:"+n,at>=0);if(at>=0)eq("inlet_identity:"+n,fields[at].text,t);}
const pf=F(get(ports,"EightFifteenSeventeenPorts").body);
eq("A7_exact_parent_field",pf[2].text,"a 7 = 9");
check("A7_projection",th.body.includes("have a79 : a 7 = 9 := ports.2.2.1"));
check("all_same_flat_maps",["mapped_flat_cell L b a 7","mapped_flat_cell L c b 7","mapped_flat_cell L e c 7"].every(s=>th.body.includes(s)));
check("same_growing_map7",th.body.includes("mapped_growing_cell J L f e 7 width af endF mapF"));
check("four_shared_E2_inlets",th.body.includes("rw [f6, fl7, fb6, fb7] at cellF"));
check("true_E2_reflection_indices",th.body.includes("(carry f 7) (carry f (J - 6))")&&th.body.includes("(carry f 8) (carry f (J - 7)) (carry f (J - 8))"));
const scalar=get(own,"seventh_cells");
for(const s of ["Cell b 9 1 0 lb bb","Cell c b 0 0 lc bc","Cell e c 0 1 le be","GCell f 9 e 1 0 lf 0 bf"])check("scalar_complete_cell:"+s,scalar.binders.includes(s));
eq("scalar_only_B_bit_split",(scalar.body.match(/by_cases/g)||[]).length,1);check("scalar_split_actual_low",scalar.body.includes("by_cases low : lb = 0"));
const result=get(own,"SeventeenOuterSevenData").body;
for(const s of ["carry b (L - 8) = 0","carry c 8 = 0","carry e 8 = 1","carry e (L - 8) = 0","carry f 8 = 0","carry f (J - 8) ≤ 1","b 7 = 4","carry b 8 = 0","c 7 = 2","carry c (L - 8) = 0","e 7 = 11","f 7 = 1","b 7 = 9","carry b 8 = 1","c 7 = 4","carry c (L - 8) = 1","e 7 = 12","f 7 = 2"])check("result:"+s,result.includes(s));
check("no_fixed_E2_reflected8",!result.includes("carry f (J - 8) ="));
for(const arg of get(own,"SeventeenOuterSevenData").args)check("definition_bound_argument:"+arg,new RegExp("\\b"+arg+"\\b").test(P.mask(result)));
for(let i=0;i<oldAudit.length;i++){
 const pick=a=>({query:a.query,binders:a.binders,args:a.args,type:a.type,proof:a.proof});
 eq("literal_inherited:"+i+":"+oldAudit[i].query,JSON.stringify(pick(fa[i])),JSON.stringify(pick(oldAudit[i])));
}
eq("literal_full_assembly",inputs.fullAudit,inv.full_audit.prefix+inputs.parentFull+inv.full_audit.suffix);
for(const f of inv.new_files){eq("new_file_identity:"+f.path,JSON.stringify(H.ident(f.body)),JSON.stringify(f.after));eq("new_file_absent:"+f.path,f.before,null);}
const z=P.mask(inputs.source);
check("no_admissions_native_decide",!/\b(sorry|admit|axiom|native_decide)\b/.test(z));
check("strict_options",z.includes("set_option autoImplicit false")&&z.includes("set_option Elab.async false"));
check("no_reserved_prefix_binder",!/\b(?:have|let)\s+prefix\b|\(\s*prefix\s*:/.test(z));
check("no_new_existential_row",!z.includes("∃")&&!/\bobtain\b/.test(z));
check("no_wrong_carry_owner",!inputs.fullAudit.includes("FoldedDecimal.carry"));
check("Original9_Root_owned",api.original9_merge_owner==="Root"&&api.new_original9_wrapper===false);
check("no_q8_search_or_occurrence",api.scope.q8_search===false&&api.scope.realization_claim===false);
check("no_live_actions",Object.values(api.actions).every(x=>x===0));
const topics=[
"Complete old result type is literal and first; no assumption or old carry field is dropped.",
"All four row functions are the same supplied B/C/E1/E2 maps.",
"Old guarded A7=9 is obtained from the exact first-three Ports fields.",
"System8<L and J+1=L give all actual column7 bounds, including7<J.",
"All38 earlier-six conjuncts are destructured in exact order; ten used inlet identities match.",
"Nongrowing B inlet1/0 yields B7=4/9 with reflected8=0.",
"C inlet0/0 yields C7=2/4 and the correlated reflected8.",
"E1 inlet0/1 yields E1_7=11/12 with ordinary8=1/reflected8=0.",
"Growing E2 keeps previous6=9, ordinary7=1, reflected6=0 and reflected7=0 together.",
"The full growing equation yields E2_7=1/2, ordinary8=0.",
"The appended record leaves E2 reflected8 bounded and does not choose it.",
"The private proof splits only the true B ordinary carry and runs no enumeration.",
"No new q8 value, inverse ancestor or replacement first-return index appears.",
"Existing actual supply can assemble this raw input without a new older-history call.",
"Original9 composition remains Root-owned; no competing cumulative wrapper is authored.",
"Both necessary alternatives remain; neither realization nor branch exclusion is claimed.",
"Full279/2190/153 audit preserves all277 inherited assertions literally.",
"Text/DATA checks and source inspection remain distinct from Lean elaboration/native admission."
];
return {schema:"p196-q617-cell7-author-checks-v1",status:checks.every(c=>c.pass)?"AUTHOR_SOURCE_DATA_PASS_UNCOMPILED":"AUTHOR_SOURCE_DATA_FAILED",counts:{executed:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,manual_topics:topics.length,public:count(pa),full:count(fa)},checks,manual_topics:topics,actions:{host:0,native:0,provider:0,enumeration:0,ref:0,budget:0},limitation:"No Lean parser/elaboration/kernel execution or independent peer admission."};
};
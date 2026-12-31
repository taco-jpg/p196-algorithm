const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();


function checkHighTransport(I,pins,H) {
  const checks=[];
  const norm=s=>P.mask(String(s)).replace(/\s+/g," ").trim();
  const clean=s=>s.slice(0,P.mask(s).trimEnd().length).trimEnd();
  const scan=s=>P.scan(s).map(d=>{const declaration=clean(d.declaration);return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim(),offset:s.indexOf(declaration)};});
  function check(label,ok,detail){checks.push({label,pass:!!ok,...(!ok&&detail?{detail}:{})});}
  function eq(label,a,b){const aa=typeof a==="string"?a:JSON.stringify(a),bb=typeof b==="string"?b:JSON.stringify(b);check(label,aa===bb,aa===bb?undefined:{actual:H.ident(aa),expected:H.ident(bb),actual_preview:aa.slice(0,160),expected_preview:bb.slice(0,160)});}
  const ident=(label,body,pin)=>{const got=H.ident(body);for(const f of["bytes","sha256","git_blob"])eq(label+"."+f,got[f],pin[f]);};
  const bySha={};for(const[role,body]of Object.entries(I)){ident("input."+role,body,pins[role]);bySha[pins[role].git_blob]=body;}
  const api=JSON.parse(I.API),iv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY),parentApi=JSON.parse(I.PARENT_API);
  const ds=scan(I.SOURCE),pub=ds.filter(d=>!d.private);
  eq("source.declarations",ds.length,17);eq("source.private",ds.filter(d=>d.private).length,11);
  eq("source.public_contract_counts",[pub.length,pub.reduce((n,d)=>n+d.arity,0),pub.filter(d=>d.kind==="def").length],[6,97,3]);
  for(const d of ds){
    const x=api.declarations.find(a=>a.qualified===d.qualified);check("own."+d.name+".present",!!x);if(!x)continue;
    for(const f of["name","kind","private","qualified","namespace","header","binders","args","arity","type","body","declaration","offset"])eq("own."+d.name+"."+f,d[f],x[f]);
    eq("own."+d.name+".owner",x.owner,pins.SOURCE.git_blob);ident("own."+d.name+".identity",I.SOURCE,x.identity);
  }
  eq("used.count",api.used_contracts.length,50);
  const ownerCache={};
  for(const x of api.used_contracts){
    const body=bySha[x.owner];check("used."+x.qualified+".owner_present",typeof body==="string");if(typeof body!=="string")continue;
    ident("used."+x.qualified+".identity",body,x.identity);
    eq("used."+x.qualified+".source_span",body.slice(x.offset,x.offset+x.declaration.length),x.declaration);
    let d;
    if(x.owner==="8a865176625283648a8a20dd2411ed77670eb0a2")d=scan("namespace "+x.namespace+"\n"+body.slice(x.offset,x.offset+x.declaration.length)+"\nend "+x.namespace+"\n")[0];
    else{ownerCache[x.owner]||=scan(body);d=ownerCache[x.owner].find(a=>a.qualified===x.qualified);}
    check("used."+x.qualified+".declaration_present",!!d);if(!d)continue;
    for(const f of["name","kind","qualified","namespace","header","binders","args","arity","type","body","declaration"])eq("used."+x.qualified+"."+f,d[f],x[f]);
  }
  for(const c of api.copied_private){
    const owner=bySha[c.owner.git_blob],d=scan(owner).find(x=>x.name===c.name),own=ds.find(x=>x.name===c.name);
    check("copied."+c.name+".donor",!!d);check("copied."+c.name+".selected",!!own);
    if(d&&own){eq("copied."+c.name+".whole_donor",d.declaration,c.body);eq("copied."+c.name+".whole_selected",own.declaration,c.body);}
    ident("copied."+c.name+".identity",c.body,c.declaration_identity);
  }
  eq("copied.exact_count",api.copied_private.length,10);
  const carry=api.primitive_carry;
  eq("carry.owner",carry.declared_namespace,"DecimalDigits");
  eq("carry.whole_span",bySha[carry.source.git_blob].slice(carry.offset_utf16,carry.end_utf16),carry.body);
  ident("carry.identity",carry.body,carry.identity);
  const std=api.standard_recursor;
  ident("stdlib.identity",I.STDLIB_SOURCE,std.owner);
  const stdDecl=I.STDLIB_SOURCE.slice(std.declaration_start_utf16).split("\n\n")[0];
  eq("stdlib.exact_interface",norm(stdDecl),norm(std.interface));
  check("stdlib.actual_strongRecOn",I.SOURCE.includes("induction fuel using Nat.strongRecOn with\n  | ind fuel ih =>"));
  check("stdlib.no_unverified_alias",!I.SOURCE.includes("Nat.strong_induction_on"));
  const ownAs=A(I.PUBLIC,P),fullAs=A(I.FULL,P),parentAs=A(I.PARENT_FULL,P);
  const counts=a=>[a.length,a.reduce((n,x)=>n+x.args.length,0),a.filter(x=>/\brfl\b|\bconstructor\b/.test(x.proof)).length];
  eq("audit.public_counts",counts(ownAs),[6,97,3]);eq("audit.full_counts",counts(fullAs),[366,3350,206]);eq("audit.parent_counts",counts(parentAs),[360,3253,203]);
  for(const[role,as]of[["PUBLIC",ownAs],["FULL",fullAs]]){eq("audit."+role+".unique_queries",new Set(as.map(x=>x.query)).size,as.length);eq("audit."+role+".query_count",(I[role].match(/^#print axioms /gm)||[]).length,as.length);}
  function assertContract(d,a,label){
    check(label+".present",!!a);if(!a)return;
    eq(label+".query",a.query,d.qualified);eq(label+".binders",norm(a.binders),norm(d.binders));eq(label+".arguments",a.args,d.args);
    const app=d.qualified+(d.args.length?" "+d.args.join(" "):"");
    const expected=d.kind==="def"?app+(norm(d.type)==="Prop"?" ↔ ":" = ")+"("+d.body+")":d.type;
    eq(label+".type_or_body",norm(a.type),norm(expected));
    if(d.kind==="def")check(label+".body_proof",/\brfl\b|\bconstructor\b/.test(a.proof));
    else eq(label+".full_application",norm(a.proof),norm("exact "+(d.qualified==="Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step"?"@":"")+app));
    check(label+".own_namespace_visible",a.opens.includes(d.namespace)||a.query===d.qualified);
  }
  for(const d of pub){assertContract(d,ownAs.find(a=>a.query===d.qualified),"public."+d.name);assertContract(d,fullAs.find(a=>a.query===d.qualified),"full.own."+d.name);}
  for(const d of api.used_contracts)assertContract(d,fullAs.find(a=>a.query===d.qualified),"full.used."+d.qualified);
  for(let n=0;n<360;n++)eq("full.literal_parent."+n,fullAs[n].block,parentAs[n].block);
  for(let n=0;n<6;n++)eq("full.literal_own."+n,fullAs[360+n].block,ownAs[n].block);
  check("audit.explicit_own_open",I.PUBLIC.indexOf("open Direct196Nongrowth.TwoEntryDirectFlatHighTransport")<I.PUBLIC.indexOf("example "));
  check("audit.full_explicit_own_open",I.FULL.lastIndexOf("open Direct196Nongrowth.TwoEntryDirectFlatHighTransport")<fullAs[360].offset);
  check("audit.canonical_carry_owner",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
  const sc=iv.source_creation;
  eq("inverse.local_creation",sc.prefix+sc.copied_private.map(x=>x.body).join(sc.helper_separator)+sc.helper_separator+sc.local+sc.end,I.LOCAL_CHECKPOINT);
  eq("inverse.selected_creation",sc.prefix+sc.copied_private.map(x=>x.body).join(sc.helper_separator)+sc.helper_separator+sc.local+sc.extension+sc.end,I.SOURCE);
  const pair=iv.local_to_selected.spans[0];eq("inverse.single_span",iv.local_to_selected.spans.length,1);
  eq("inverse.before_unique",I.LOCAL_CHECKPOINT.split(pair[0]).length-1,1);eq("inverse.forward",I.LOCAL_CHECKPOINT.replace(pair[0],pair[1]),I.SOURCE);
  eq("inverse.after_unique",I.SOURCE.split(pair[1]).length-1,1);eq("inverse.reverse",I.SOURCE.replace(pair[1],pair[0]),I.LOCAL_CHECKPOINT);
  const pc=iv.public_creation;eq("inverse.public",pc.prefix+pc.opens+pc.separator+pc.examples.join(pc.separator),I.PUBLIC);
  const fa=iv.full_assembly;eq("inverse.full",fa.prefix+I.PARENT_FULL+fa.separator+fa.ownRest,I.FULL);
  eq("inverse.parent_bytes",I.FULL.slice(fa.prefix.length,fa.prefix.length+I.PARENT_FULL.length),I.PARENT_FULL);
  const local=ds.find(x=>x.name==="high_ten_two_step"),localDef=ds.find(x=>x.name==="HighDirectFlatTwoStepData"),walk=ds.find(x=>x.name==="HighDirectFlatWalk"),exit=ds.find(x=>x.name==="HighDirectFlatExitData"),induction=ds.find(x=>x.name==="exit_by_distance"),end=ds.find(x=>x.name==="direct_flat_high_to_existing_exit");
  const parent=parentApi.declarations.find(x=>x.name==="direct_flat_uv_return");
  eq("adapter.literal_parent_binders",end.binders,parent.binders);eq("adapter.literal_parent_arguments",end.args,parent.args);
  eq("supply.local_input_list",local.args,supply.common_inputs);eq("supply.adapter_input_list",end.args,supply.original_adapter_inputs);
  check("adapter.full_parent_first",norm(end.type).startsWith("DirectFlatUVReturnData W P q h p g u v i j ∧"));
  eq("adapter.one_parent_call",(end.body.match(/\bdirect_flat_uv_return\b/g)||[]).length,1);
  check("adapter.two_ordered_conditions",norm(end.type).includes("((carry u (W - i) = 1 ∧ carry v (W - i) = 1) → q (i + 1) = 10 →"));
  check("local.full_start_low_before",norm(localDef.body).startsWith("HighDirectFlatUVTenAt W P q h p g u v i ∧ GrowingCoupledLowExit W P q h p g j ∧ (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧"));
  check("local.proven_middle_gap",localDef.body.includes("i + 1 < j ∧ i + 2 < W"));
  check("local.full_middle_data",localDef.body.includes("HighDirectFlatUVMiddleAt W P q h p g u v (i + 1)"));
  check("local.whole_middle_return",localDef.body.includes("DirectFlatUVReturnData W P q h p g u v (i + 1) j"));
  check("local.full_second_cells",localDef.body.includes("H4CellsAt W P q h p g u v (i + 2)"));
  check("local.conditional_not_forced_ten",norm(localDef.body).includes("(q (i + 2) = 10 → i + 2 < j ∧ HighDirectFlatUVTenAt"));
  check("local.terminal_preserved",norm(localDef.body).includes("(i + 2 = j ∧ GrowingCoupledLowExit W P q h p g (i + 2) ∧ q (i + 2) ≠ 10)"));
  check("local.full_six_strict_domain",norm(localDef.body).includes("q (i + 2) = 1 ∨ q (i + 2) = 6 ∨ q (i + 2) = 9 ∨ q (i + 2) = 10 ∨ q (i + 2) = 15 ∨ q (i + 2) = 18"));
  check("local.true_reflected_high_pair",norm(local.body).includes("returned.2.2.2 ⟨uInner, vInner⟩ tenAt"));
  check("local.rules_out_other_middle_only_by_actual_cuts",norm(local.body).includes("rcases returned.1.2.2 with ⟨n0, _oneMiddle⟩ | ⟨_n1, m0, _phaseMiddle⟩ | high"));
  check("local.correct_shifted_Q_previous",local.body.includes("have previous : i + 1 - 1 = i := by omega"));
  check("local.correct_second_shifted_previous",local.body.includes("have previous2 : i + 2 - 1 = i + 1 := by omega"));
  check("local.same_before_for_second",local.body.includes("before (i + 2)"));
  check("walk.complete_local_records",norm(walk.body)==="∀ t, t < count → HighDirectFlatTwoStepData W P q h p g u v (i + 2 * t) j");
  check("exit.positive_count",exit.body.includes("∃ count, 0 < count ∧ i + 2 * count ≤ j"));
  check("exit.not_ten",exit.body.includes("q (i + 2 * count) ≠ 10"));
  check("exit.last_step",exit.body.includes("HighDirectFlatTwoStepData W P q h p g u v (i + 2 * (count - 1)) j"));
  check("exit.original_j",exit.body.includes("i + 2 * count = j"));
  check("exit.strict_non10_domain",norm(exit.body).includes("q (i + 2 * count) = 1 ∨ q (i + 2 * count) = 6 ∨ q (i + 2 * count) = 9 ∨ q (i + 2 * count) = 15 ∨ q (i + 2 * count) = 18"));
  check("induction.actual_ten_test",induction.body.includes("by_cases ten : q (i + 2) = 10"));
  check("induction.strict_smaller_distance",induction.body.includes("ih (j - (i + 2)) (by omega) (i + 2) (by omega) nextStep"));
  check("induction.distance_identity",induction.type.includes("i + fuel = j"));
  check("induction.full_local_prepended",induction.body.includes("simpa only [Nat.mul_zero, Nat.add_zero] using kept"));
  check("induction.actual_index_shift",induction.body.includes("i + 2 + 2 * (t - 1) = i + 2 * t"));
  check("induction.last_index_shift",induction.body.includes("i + 2 + 2 * (count - 1) = i + 2 * ((count + 1) - 1)"));
  check("induction.stops_on_non10",induction.body.includes("using ten"));
  const roomHelper=ds.find(x=>x.name==="next_at").body;
  check("room.before_first_physical_cells",roomHelper.indexOf("have nextRoom : i + 1 < W")<roomHelper.indexOf("have cells := physical_cells"));
  check("source.no_old_phase_cast",!/\bTenCarryPhaseAt\b/.test(P.mask(I.SOURCE)));
  check("source.no_actual_or_return_wrapper",!/\b(?:FirstGReturn|PostReturn|Original9|n196|Actual196)\b/.test(P.mask(I.SOURCE)));
  check("source.no_unsupported_tactic_or_axiom",!/\b(?:by_contra|native_decide|sorry|admit|axiom)\b/.test(P.mask(I.SOURCE)));
  eq("source.direct_imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility"]);
  check("source.autoImplicit_false",I.SOURCE.includes("set_option autoImplicit false"));check("source.async_false",I.SOURCE.includes("set_option Elab.async false"));
  eq("parent.pending_at_construction",api.direct_imports[0].peer_at_construction,"AGENT392_PENDING_AT_CONSTRUCTION");
  const complete=JSON.parse(I.PARENT_COMPLETE);for(const m of complete.members)ident("parent_whole_member."+m.path,m.body,m.identity);
  for(const[k,v]of Object.entries(api.execution))eq("execution."+k,v,0);
  return {schema:"p196.agent390.direct-flat-high.transport.checks.v1",status:"SOURCE_DATA_ONLY_UNCOMPILED",totals:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,scope:{source_only:true,lean_elaboration:false,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
return {checkHighTransport};

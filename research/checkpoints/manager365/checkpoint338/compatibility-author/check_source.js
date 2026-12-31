const H=Function("\nfunction utf8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a}\nfunction pad(b){const a=b.slice(),n=a.length*8;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/4294967296),lo=n>>>0;for(let j=24;j>=0;j-=8)a.push((hi>>>j)&255);for(let j=24;j>=0;j-=8)a.push((lo>>>j)&255);return a}\nfunction hex(h){return h.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\")}\nfunction sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);const L=(x,n)=>(x<<n)|(x>>>(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<80;t++)w[t]=L(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);let[A,B,C,D,E]=h;for(let t=0;t<80;t++){const f=t<20?(B&C)|(~B&D):t<40?B^C^D:t<60?(B&C)|(B&D)|(C&D):B^C^D,k=t<20?0x5a827999:t<40?0x6ed9eba1:t<60?0x8f1bbcdc:0xca62c1d6;const z=(L(A,5)+f+E+k+w[t])|0;E=D;D=C;C=L(B,30);B=A;A=z}for(const [j,v]of [A,B,C,D,E].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nconst K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\nfunction sha256(b){const a=pad(b),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let i=0;i<a.length;i+=64){for(let t=0;t<16;t++)w[t]=(a[i+4*t]<<24)|(a[i+4*t+1]<<16)|(a[i+4*t+2]<<8)|a[i+4*t+3];for(let t=16;t<64;t++){const x=w[t-15],y=w[t-2];w[t]=((R(x,7)^R(x,18)^(x>>>3))+w[t-16]+(R(y,17)^R(y,19)^(y>>>10))+w[t-7])|0}let[A,B,C,D,E,F,G,H]=h;for(let t=0;t<64;t++){const q=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+K[t]+w[t])|0,z=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+q)|0;D=C;C=B;B=A;A=(q+z)|0}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return hex(h)}\nreturn {ident:s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:sha1(utf8(\"blob \"+b.length+\"\\0\").concat(b))}}};\n")();
const P=Function(" function mask(s){\n  let out=s.split(\"\"),b=0,line=false,str=false;\n  for(let i=0;i<s.length;i++){\n   if(line){if(s[i]===\"\\n\")line=false;else out[i]=\" \";continue;}\n   if(b){if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b++;i++;}else if(s.slice(i,i+2)===\"-/\"){out[i]=out[i+1]=\" \";b--;i++;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(str){if(s[i]===\"\\\\\"&&i+1<s.length){out[i]=out[i+1]=\" \";i++;}else if(s[i]==='\"'){out[i]=\" \";str=false;}else if(s[i]!==\"\\n\")out[i]=\" \";continue;}\n   if(s.slice(i,i+2)===\"--\"){out[i]=out[i+1]=\" \";line=true;i++;}\n   else if(s.slice(i,i+2)===\"/-\"){out[i]=out[i+1]=\" \";b=1;i++;}\n   else if(s[i]==='\"'){out[i]=\" \";str=true;}\n  }\n  if(b||str)throw Error(\"Unterminated bounded lexical input\");return out.join(\"\");\n }\n function top(s,needle,start=0){\n  let depth=0;const z=mask(s);\n  for(let i=start;i<z.length;i++){if(depth===0&&z.startsWith(needle,i))return i;\n   if(\"([{\".includes(z[i]))depth++;else if(\")]}\".includes(z[i]))depth--;\n   if(depth<0)throw Error(\"Unbalanced top-level input\");\n  }return -1;\n }\n function args(b){\n  const z=mask(b),a=[];let i=0;\n  while(i<z.length){if(/\\s/.test(z[i])){i++;continue;}\n   if(!\"({[\".includes(z[i]))throw Error(\"Unexpected binder: \"+z.slice(i,i+25));\n   let start=i,depth=0;do{if(\"({[\".includes(z[i]))depth++;else if(\")}]\".includes(z[i]))depth--;i++;if(i>z.length)throw Error(\"Unclosed binder\");}while(depth);\n   const group=z.slice(start+1,i-1),colon=top(group,\":\");\n   if(colon<0)throw Error(\"Unnamed bounded binder \"+group);\n   a.push(...group.slice(0,colon).trim().split(/\\s+/).filter(Boolean));\n  }return a;\n }\n function scan(s){\n  const z=mask(s),ns=/^namespace ([^\\s]+)$/m.exec(z)?.[1];\n  if(!ns)throw Error(\"No owner namespace\");\n  const marks=[...z.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z_0-9']*)/gm)];\n  return marks.map((d,i)=>{\n   const start=d.index,next=i+1<marks.length?marks[i+1].index:z.length;\n   const stop=/^(?:#print axioms |end(?: |$))/m.exec(z.slice(start,next));\n   const end=stop?start+stop.index:next,chunk=s.slice(start,end).trim(),pos=top(chunk,\":=\");\n   if(pos<0)throw Error(\"Missing declaration assignment \"+d[3]);\n   const header=chunk.slice(0,pos).trim(),intro=/^(?:private )?(?:def|theorem) [A-Za-z_][A-Za-z_0-9']*/.exec(header)[0];\n   const rest=header.slice(intro.length),colon=top(rest,\":\");\n   if(colon<0)throw Error(\"Missing return type \"+d[3]);\n   const binders=rest.slice(0,colon).trim(),type=rest.slice(colon+1).trim(),as=args(binders);\n   return {name:d[3],kind:d[2],private:!!d[1],qualified:ns+\".\"+d[3],namespace:ns,header,binders,args:as,arity:as.length,type,body:chunk.slice(pos+2).trim(),declaration:chunk};\n  });\n }\n\nreturn {mask,top,args,scan};")();
const A=Function("function audits(s,P){\n const out=[],qs=[...s.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(m=>m[1]);\n for(const m of s.matchAll(/^example\\b/gm)){\n  const rest=s.slice(m.index+7);\n  const end=/^(?:example\\b|#print\\b|#check\\b|open\\b|set_option\\b|namespace\\b|section\\b|end\\b|import\\b)/m.exec(rest);\n  const block=rest.slice(0,end?end.index:rest.length).trim();\n  const marks=[...block.matchAll(/:=\\s*by\\b/g)], mark=marks[marks.length-1];\n  if(!mark)throw Error(\"Missing final proof boundary at \"+m.index);\n  const header=block.slice(0,mark.index).trim(), colon=P.top(header,\":\");\n  const binders=header.slice(0,colon).trim(),prefix=s.slice(0,m.index);\n  const opens=[...prefix.matchAll(/^open\\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\\s+/));\n  out.push({offset:m.index,block,binders,args:P.args(binders),type:header.slice(colon+1).trim(),\n     proof:block.slice(mark.index+mark[0].length).trim(),query:qs[out.length],opens});\n }\n return out;\n};return audits;")();
const F=Function("function fields(s){\n const z=s.trim();const comma=(str)=>{let depth=0;for(let i=0;i<str.length;i++){if(\"([{\".includes(str[i]))depth++;else if(\")]}\".includes(str[i]))depth--;else if(str[i]===\",\"&&depth===0)return i;}return -1;};\n function split(x){x=x.trim();if(x.startsWith(\"∀\"))return[{kind:\"fact\",text:x}];if(x.startsWith(\"∃\")){const c=comma(x);if(c<0)throw Error(\"existential boundary\");return x.slice(1,c).trim().split(/\\s+/).map(name=>({kind:\"witness\",text:name})).concat(split(x.slice(c+1)));}let d=0;for(let i=0;i<x.length;i++){if(\"([{\".includes(x[i]))d++;else if(\")]}\".includes(x[i]))d--;else if(x[i]===\"∧\"&&d===0)return [{kind:\"fact\",text:x.slice(0,i).trim()}].concat(split(x.slice(i+1)));}return[{kind:\"fact\",text:x}];}return split(z);\n};return fields;")();


function checkDirectFlatCompatibility(I, pins, H) {
  const checks = [];
  const norm = s => P.mask(String(s)).replace(/\s+/g," ").trim();
  const clean = s => s.slice(0,P.mask(s).trimEnd().length).trimEnd();
  const scan = s => P.scan(s).map(d => {
    const declaration = clean(d.declaration);
    return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim(),
      offset:s.indexOf(declaration)};
  });
  function check(label,ok,detail) { checks.push({label,pass:!!ok,...(!ok&&detail?{detail}: {})}); }
  function eq(label,a,b) {
    const aa=typeof a==="string"?a:JSON.stringify(a);
    const bb=typeof b==="string"?b:JSON.stringify(b);
    check(label,aa===bb,aa===bb?undefined:{actual:H.ident(aa),expected:H.ident(bb),
      actual_preview:aa.slice(0,160),expected_preview:bb.slice(0,160)});
  }
  const ident=(label,body,pin)=>{const got=H.ident(body);for(const f of ["bytes","sha256","git_blob"])eq(label+"."+f,got[f],pin[f]);return got;};
  const bySha={};
  for(const [role,body] of Object.entries(I)){ident("input."+role,body,pins[role]);bySha[pins[role].git_blob]=body;}
  const api=JSON.parse(I.API),iv=JSON.parse(I.INVERSE),supply=JSON.parse(I.SUPPLY);
  const ds=scan(I.SOURCE),pubs=ds.filter(d=>!d.private);
  eq("source.declaration_count",ds.length,17);
  eq("source.private_count",ds.filter(d=>d.private).length,11);
  eq("source.public_count",pubs.length,6);
  eq("source.public_arity",pubs.reduce((n,d)=>n+d.arity,0),69);
  eq("source.public_definition_count",pubs.filter(d=>d.kind==="def").length,4);
  for(const d of ds){
    const a=api.declarations.find(x=>x.qualified===d.qualified);
    check("own."+d.name+".api_present",!!a);
    if(!a)continue;
    for(const f of ["name","kind","private","qualified","namespace","header","binders","args","arity","type","body","declaration","offset"])eq("own."+d.name+"."+f,d[f],a[f]);
    eq("own."+d.name+".owner",a.owner,pins.SOURCE.git_blob);
    ident("own."+d.name+".source_identity",I.SOURCE,a.identity);
  }
  eq("api.all_public_counts",api.counts.public,[6,69,4]);
  eq("api.all_full_counts",api.counts.full,[360,3253,203]);
  eq("api.used_count",api.used_contracts.length,44);
  const ownerCache={};
  for(const u of api.used_contracts){
    const body=bySha[u.owner];
    check("used."+u.qualified+".owner_present",typeof body==="string");
    if(typeof body!=="string")continue;
    ident("used."+u.qualified+".owner_identity",body,u.identity);
    let d;
    if(u.owner==="8a865176625283648a8a20dd2411ed77670eb0a2"){
      const bounded=body.slice(u.offset,u.offset+u.declaration.length);
      d=scan("namespace "+u.namespace+"\n"+bounded+"\nend "+u.namespace+"\n")[0];
    } else {
      ownerCache[u.owner] ||= scan(body);
      d=ownerCache[u.owner].find(x=>x.qualified===u.qualified);
    }
    check("used."+u.qualified+".declaration_present",!!d);
    if(!d)continue;
    for(const f of ["name","kind","qualified","namespace","header","binders","args","arity","type","body","declaration"])eq("used."+u.qualified+"."+f,d[f],u[f]);
    eq("used."+u.qualified+".literal_span",body.slice(u.offset,u.offset+u.declaration.length),u.declaration);
  }
  const carry=api.primitive_carry,foundation=bySha[carry.source.git_blob];
  eq("carry.owner_namespace",carry.declared_namespace,"DecimalDigits");
  eq("carry.exact_span",foundation.slice(carry.offset_utf16,carry.end_utf16),carry.body);
  ident("carry.declaration_identity",carry.body,carry.identity);
  eq("carry.literal_recursion",norm(carry.body),norm("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  eq("copied_private.count",api.copied_private.length,10);
  for(const c of api.copied_private) {
    const owner=bySha[c.owner.git_blob],own=ds.find(d=>d.name===c.name),orig=scan(owner).find(d=>d.name===c.name);
    check("copy."+c.name+".owner_found",!!orig);
    check("copy."+c.name+".selected_found",!!own);
    if(orig&&own){eq("copy."+c.name+".literal_owner",orig.declaration,c.body);eq("copy."+c.name+".literal_selected",own.declaration,c.body);}
    ident("copy."+c.name+".declaration_identity",c.body,c.declaration_identity);
  }
  for(const role of ["PUBLIC","FULL","UV_PUBLIC","UV_FULL","ONE_PUBLIC","ONE_FULL"]){
    const as=A(I[role],P),expected={PUBLIC:[6,69,4],FULL:[360,3253,203],UV_PUBLIC:[3,22,1],UV_FULL:[335,2919,187],ONE_PUBLIC:[7,108,4],ONE_FULL:[320,2749,179]}[role];
    const got=[as.length,as.reduce((n,a)=>n+a.args.length,0),as.filter(a=>/\brfl\b|\bconstructor\b/.test(a.proof)).length];
    eq("audit."+role+".counts",got,expected);
    eq("audit."+role+".query_unique",new Set(as.map(a=>a.query)).size,as.length);
    eq("audit."+role+".query_count",(I[role].match(/^#print axioms /gm)||[]).length,as.length);
  }
  const ownAs=A(I.PUBLIC,P),fullAs=A(I.FULL,P),uvAs=A(I.UV_FULL,P),oneAs=A(I.ONE_FULL,P);
  function contractAudit(d,a,label) {
    check(label+".present",!!a);if(!a)return;
    eq(label+".query",a.query,d.qualified);
    eq(label+".binders",norm(a.binders),norm(d.binders));
    eq(label+".args",a.args,d.args);
    const app=d.qualified+(d.args.length?" "+d.args.join(" "):"");
    const expected=d.kind==="def"?app+(norm(d.type)==="Prop"?" ↔ ":" = ")+"("+d.body+")":d.type;
    eq(label+".full_type_or_body",norm(a.type),norm(expected));
    if(d.kind==="def") {
      check(label+".body_audit",/\brfl\b|\bconstructor\b/.test(a.proof));
    } else {
      eq(label+".exact_application",norm(a.proof),norm("exact "+(d.qualified==="Direct196Nongrowth.TwoEntryUniformNineBandCore.nine_band_step"?"@":"")+app));
    }
    const namespace=d.namespace||d.qualified.slice(0,d.qualified.lastIndexOf("."));
    check(label+".namespace_visible",a.opens.includes(namespace)||a.query===d.qualified);
  }
  for(const d of pubs){contractAudit(d,ownAs.find(a=>a.query===d.qualified),"public."+d.name);contractAudit(d,fullAs.find(a=>a.query===d.qualified),"full.own."+d.name);}
  for(const u of api.used_contracts)contractAudit(u,fullAs.find(a=>a.query===u.qualified),"full.used."+u.qualified);
  for(let n=0;n<uvAs.length;n++)eq("full.parent_assertion."+n,fullAs[n].block,uvAs[n].block);
  for(let n=0;n<301;n++)eq("supplier.shared_prefix."+n,norm(oneAs[n].block),norm(uvAs[n].block));
  for(let n=301;n<320;n++)eq("full.added_supplier."+n,fullAs[335+n-301].block,oneAs[n].block);
  for(let n=0;n<6;n++)eq("full.own_order."+n,fullAs[354+n].block,ownAs[n].block);
  check("audit.own_open_precedes_first_public",I.PUBLIC.indexOf("open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility")<I.PUBLIC.indexOf("example "));
  check("audit.own_open_precedes_first_own_full",I.FULL.lastIndexOf("open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility")<fullAs[354].offset);
  check("audit.no_wrong_carry_owner",!/\bFoldedDecimal\.carry\b/.test(I.FULL));
  const cs=iv.source_creation;
  eq("inverse.partition_creation",cs.prefix+cs.partition+cs.end,I.PARTITION_PREDECESSOR);
  eq("inverse.appended_creation",cs.prefix+cs.copied_private.map(x=>x.body).join(cs.separator)+cs.separator+cs.new_scalar+cs.separator+cs.partition+"\n"+cs.return+cs.end,I.APPENDED_PREDECESSOR);
  let s=I.PARTITION_PREDECESSOR;
  for(let n=0;n<iv.stages.length;n++){
    const stage=iv.stages[n];ident("inverse.stage."+n+".from",s,stage.from);
    for(let k=0;k<stage.spans.length;k++){
      const [old,next]=stage.spans[k];
      eq("inverse.stage."+n+".span."+k+".unique_before",s.split(old).length-1,1);
      s=s.replace(old,next);
    }
    ident("inverse.stage."+n+".to",s,stage.to);
  }
  eq("inverse.cumulative_forward",s,I.SOURCE);
  for(let n=iv.stages.length-1;n>=0;n--){
    const stage=iv.stages[n];
    for(let k=stage.spans.length-1;k>=0;k--){
      const [old,next]=stage.spans[k];
      eq("inverse.reverse."+n+"."+k+".unique_after",s.split(next).length-1,1);
      s=s.replace(next,old);
    }
    ident("inverse.reverse."+n+".from",s,stage.from);
  }
  eq("inverse.cumulative_reverse",s,I.PARTITION_PREDECESSOR);
  const pc=iv.public_creation;
  eq("inverse.public_creation",pc.import_prefix+pc.opens+pc.separator+pc.examples.join(pc.separator),I.PUBLIC);
  const fa=iv.full_assembly;
  eq("inverse.supplier_tail",I.ONE_FULL.slice(fa.supplier_tail_start_utf16),fa.supplier_tail);
  eq("inverse.supplier_tail_anchor",I.ONE_FULL.slice(0,fa.supplier_tail_start_utf16).trimEnd().split("\n").at(-1),fa.supplier_tail_anchor.trimEnd());
  eq("inverse.full_creation",fa.prefix+I.UV_FULL+fa.separator+fa.supplier_tail+fa.separator+fa.ownRest,I.FULL);
  eq("inverse.full_parent_removal",I.FULL.slice(fa.prefix.length,fa.prefix.length+I.UV_FULL.length),I.UV_FULL);
  const ac=iv.audit_completion;
  ident("audit_completion.before",I.PRE_CLOSURE_FULL,ac.from);
  ident("audit_completion.after",I.FULL,ac.to);
  eq("audit_completion.forward_unique",I.PRE_CLOSURE_FULL.split(ac.before).length-1,1);
  eq("audit_completion.forward",I.PRE_CLOSURE_FULL.replace(ac.before,ac.after),I.FULL);
  eq("audit_completion.reverse_unique",I.FULL.split(ac.after).length-1,1);
  eq("audit_completion.reverse",I.FULL.replace(ac.after,ac.before),I.PRE_CLOSURE_FULL);
  eq("audit_completion.source_unchanged",ac.source_unchanged,true);
  eq("audit_completion.public_unchanged",ac.public_unchanged,true);
  const expectedImports=["P196.Direct196Nongrowth.TwoEntryDirectFlatUVInverse","P196.Direct196Nongrowth.TwoEntryTenOneTwoStepReturn","P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"];
  eq("source.direct_imports",[...I.SOURCE.matchAll(/^import (.+)$/gm)].map(x=>x[1]),expectedImports);
  eq("api.direct_imports",api.direct_imports.map(x=>x.module),expectedImports);
  eq("api.uv_pending_at_construction",api.direct_imports[0].peer_at_construction,"ROOT_PENDING_AT_CONSTRUCTION");
  eq("supply.uv_pending_at_construction",supply.parent_peer_at_construction,"ROOT_PENDING_AT_CONSTRUCTION");
  const comp=ds.find(x=>x.name==="DirectFlatUVCompatibilityData"),ret=ds.find(x=>x.name==="DirectFlatUVReturnData"),high=ds.find(x=>x.name==="HighDirectFlatUVMiddleAt"),ten=ds.find(x=>x.name==="HighDirectFlatUVTenAt"),returnProof=ds.find(x=>x.name==="direct_flat_uv_return");
  check("retain.supplied_first",norm(comp.body).startsWith("H4NineAt W P q h p g u v i 8 9 9 0 1 0 1 ∧ EightSeventeenUVAt W u v q i ∧"));
  check("retain.return_old_low_before",norm(ret.body).startsWith("DirectFlatUVCompatibilityData W P q h p g u v i ∧ GrowingCoupledLowExit W P q h p g j ∧ (∀ t, i ≤ t → t < j → GrowingCoupledNineAt W P q h p g t) ∧"));
  eq("public.partition_inputs",pubs.find(d=>d.name==="direct_flat_uv_compatibility").args,["W","P","q","h","p","g","u","v","i","supplied"]);
  eq("public.return_inputs",returnProof.args,["W","P","q","h","p","g","u","v","i","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","supplied","exited","before"]);
  eq("supply.return_inputs",supply.conditional_return.arguments,returnProof.args);
  check("partition.N0_exact_parameters",norm(comp.body).includes("OneTenMiddleAt W P q h p g u v i (1 - carry u (W - i)) (carry u i) (carry v i)"));
  check("partition.N1M0_exact_parameters",norm(comp.body).includes("TenPhaseMiddleAt W P q h p g u v i (carry u i) (carry v i)"));
  check("high.Q8_b0",norm(high.body).includes("carry v i = 0 ∧ v i = 14 ∧ u i + carry u i = 17"));
  check("high.Q8_b1",norm(high.body).includes("carry v i = 1 ∧ v i = 13 ∧ u i = 16"));
  check("high.Q17_refinement",norm(high.body).includes("q i = 17 ∧ v i = 18 ∧ u i + carry u i = 19 ∧ carry u i = 1 ∧ u i = 18"));
  check("high.U_cap_supplied",I.SOURCE.includes("have uCap : u i ≤ 18 := inverse.1.1.1"));
  check("return.trigger_conditional",norm(ret.body).includes("((carry u (W - i) = 1 ∧ carry v (W - i) = 1) → q (i + 1) = 10 → i + 1 < j"));
  check("return.same_data_first",returnProof.body.includes("refine ⟨data, exited, before, ?_⟩"));
  check("return.same_j_call",norm(returnProof.body).includes("next_at W P q h p g u v i j ctx hu hv cu cv uv vq limit room supplied.1 exited before"));
  check("return.true_uv_ordinary_inlets",norm(ten.body).includes("carry u i = 1 ∧ carry v i = 1"));
  check("return.true_uv_inner_cuts",norm(ten.body).endsWith("carry u (W - (i + 1)) = 1 ∧ carry v (W - (i + 1)) = 1"));
  check("return.scalar_full_inlets",norm(ds.find(x=>x.name==="high_uv_ten_cells").header).includes("(uc : Cell U V 1 M ul ui) (vc : Cell V 10 1 N vl vi)"));
  check("return.no_TenCarryPhaseAt",!/\bTenCarryPhaseAt\b/.test(P.mask(I.SOURCE)));
  check("scope.no_FirstGReturn_PostReturn",!/\b(?:FirstGReturn|PostReturn)\b/.test(P.mask(I.SOURCE)));
  check("scope.no_actual_wrapper",!/\b(?:Actual196|n196|Original9|EightEntrySystem)\b/.test(P.mask(I.SOURCE)));
  check("source.no_unsupported_tactic",!/\b(?:by_contra|native_decide|sorry|admit)\b/.test(P.mask(I.SOURCE)));
  check("source.autoImplicit_false",I.SOURCE.includes("set_option autoImplicit false"));
  check("source.async_false",I.SOURCE.includes("set_option Elab.async false"));
  const next=ds.find(x=>x.name==="next_at").body;
  check("room.before_physical_cells",next.indexOf("have nextRoom : i + 1 < W")<next.indexOf("have cells := physical_cells"));
  check("same_exit.low_prevents_equality",next.includes("have exitSmall : g j ≤ 4 := exited.1.1.1"));
  check("same_exit.before_retained",next.includes("before (i + 1)"));
  const parent=JSON.parse(I.UV_COMPLETE);
  for(const m of parent.members)ident("parent_carrier."+m.path,m.body,m.identity);
  eq("parent.carrier_selected_source",JSON.stringify(parent.selected).includes(pins.UV_SOURCE.git_blob),true);
  for(const [k,v] of Object.entries(api.execution))eq("execution."+k,v,0);
  return {schema:"p196.agent390.direct-flat-uv.author-checks.v1",status:"SOURCE_DATA_ONLY_UNCOMPILED",
    totals:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},
    checks,scope:{source_only:true,lean_elaboration:false,mathematical_proof_execution:false,native:0,provider:0,host:0,ref:0,enumeration:0}};
}
return {checkDirectFlatCompatibility};

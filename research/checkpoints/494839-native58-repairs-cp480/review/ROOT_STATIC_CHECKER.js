
function utf8Bytes(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return Uint8Array.from(out);}
function byteLength(s){return utf8Bytes(s).length;}
function padHashBytes(bytes){const n=bytes.length,m=Math.ceil((n+9)/64)*64,b=new Uint8Array(m);b.set(bytes);b[n]=128;const bits=n*8;for(let i=0;i<8;i++)b[m-1-i]=Math.floor(bits/2**(8*i))&255;return b;}
function sha256Bytes(bytes){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],b=padHashBytes(bytes),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(r(x,7)^r(x,18)^(x>>>3))+w[i-7]+(r(y,17)^r(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,j,k]=h;for(let i=0;i<64;i++){const t=(k+(r(f,6)^r(f,11)^r(f,25))+((f&g)^((~f)&j))+K[i]+w[i])>>>0,u=((r(a,2)^r(a,13)^r(a,22))+((a&c)^(a&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t)>>>0;e=d;d=c;c=a;a=(t+u)>>>0;}const v=[a,c,d,e,f,g,j,k];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha1Bytes(bytes){const b=padHashBytes(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80),rot=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let g,k;if(i<20){g=(c&d)|((~c)&e);k=0x5a827999;}else if(i<40){g=c^d^e;k=0x6ed9eba1;}else if(i<60){g=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{g=c^d^e;k=0xca62c1d6;}const t=(rot(a,5)+g+f+k+w[i])>>>0;f=e;e=d;d=rot(c,30)>>>0;c=a;a=t;}const v=[a,c,d,e,f];for(let i=0;i<5;i++)h[i]=(h[i]+v[i])>>>0;}return h.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha256Text(s){return sha256Bytes(utf8Bytes(s));}
function gitBlobBytes(b){const head=utf8Bytes("blob "+b.length+"\0"),all=new Uint8Array(head.length+b.length);all.set(head);all.set(b,head.length);return sha1Bytes(all);}



function reviewRepairs(api, inverse, registry, ledger, record, H) {
 const counts={}, findings=[], checks=[];
 const stable=v=>JSON.stringify(v,(_k,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
 const eq=(a,b)=>stable(a)===stable(b);
 function ck(group,label,ok,detail){counts[group]=(counts[group]||0)+1;if(!ok)findings.push({group,label,detail});checks.push([group,label,!!ok]);}
 function pin(group,label,raw,p){ck(group,label+":bytes",typeof raw==="string"&&H.byteLength(raw)===p.bytes);if(typeof raw!=="string")return;ck(group,label+":sha256",H.sha256Text(raw)===p.sha256);ck(group,label+":git_blob",H.gitBlobBytes(H.utf8Bytes(raw))===p.git_blob);}
 const files=inverse.subjects||inverse.sources||inverse.files;
 const reg=new Map(registry.map(x=>[x.module,x])), own=new Map(api.subjects.map(s=>[s.module,s])), whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 const coneRows=api.recursive_import_cone||api.import_closure, cone=new Map(coneRows.map(x=>[x.module,x])), boundary=new Map(api.accepted_external_import_boundary.map(x=>[x.module,x])), used=new Set(ledger.consumed_source_ids);
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const lines=(s,re)=>[...s.matchAll(re)].map(x=>x[0].trimEnd());
 function decls(s){
  const all=[...s.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|instance)\s+([^\s(:]+)/gm)];
  return all.map((m,i)=>{
   let end=all[i+1]?.index??s.length;
   const tail=s.slice(m.index+m[0].length,end),stop=tail.search(/^(?:#|end\b|namespace\b|elab\b|set_option\b)/m);
   if(stop>=0)end=m.index+m[0].length+stop;
   const d=s.slice(m.index,end).trimEnd(),p=d.indexOf(":=");
   return {start:m.index,kind:m[1],name:m[2],header:(p<0?d:d.slice(0,p)).trimEnd()};
  });
 }
 for(const s of api.subjects){
  const f=files.find(x=>x.module===s.module),before=f.complete_before??f.original_full_source,after=f.complete_after??f.current_full_source,old=f.old??f.original_source,current=f.current??f.current_source;
  pin("subject",s.module+":old",before,old);pin("subject",s.module+":new",after,current);
  ck("subject",s.module+":api_source",eq(s.source,current));
  ck("subject",s.module+":api_whole",whole.get(s.module)?.full_source===after);
  const d=record.dispositions.find(x=>x.module===s.module);
  ck("original",s.module+":rejected",d?.raw_status==="REJECTED"&&d?.classification==="CONSUMED_COMPLETE");
  ck("original",s.module+":exact_pin",eq(d?.source,old));
  ck("original",s.module+":old_consumed",used.has(old.git_blob));
  ck("original",s.module+":fresh",old.git_blob!==current.git_blob&&!used.has(current.git_blob));
  const ops=f.operations||f.sequential_forward_operations||f.exact_forward_edits;
  let forward=before;
  for(const [i,o] of ops.entries()){
   const p=o.offset_utf16??forward.indexOf(o.before);
   ck("inverse",s.module+":forward:"+i,p>=0&&forward.slice(p,p+o.before.length)===o.before);
   if(o.offset_utf16===undefined)ck("inverse",s.module+":forward_unique:"+i,p>=0&&forward.indexOf(o.before,p+1)<0);
   forward=forward.slice(0,p)+o.after+forward.slice(p+o.before.length);
  }
  ck("inverse",s.module+":complete_forward",forward===after);
  let back=after;
  for(const [i,o] of [...ops].reverse().entries()){
   const p=o.offset_utf16??back.indexOf(o.after);
   ck("inverse",s.module+":reverse:"+i,p>=0&&back.slice(p,p+o.after.length)===o.after);
   if(o.offset_utf16===undefined)ck("inverse",s.module+":reverse_unique:"+i,p>=0&&back.indexOf(o.after,p+1)<0);
   back=back.slice(0,p)+o.before+back.slice(p+o.after.length);
  }
  ck("inverse",s.module+":complete_reverse",back===before);
  ck("syntax",s.module+":imports",eq(imports(before),imports(after))&&eq(imports(after),s.imports));
  ck("syntax",s.module+":options",eq(lines(before,/^set_option[^\n]*/gm),lines(after,/^set_option[^\n]*/gm)));
  ck("syntax",s.module+":audits",eq(lines(before,/^#print axioms[^\n]*/gm),lines(after,/^#print axioms[^\n]*/gm)));
  const code=after.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("syntax",s.module+":no_holes",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b|^\s*axiom\b/m.test(code));
  const a=decls(before),b=decls(after),reported=api.own_declarations.filter(x=>x.module===s.module);
  ck("header",s.module+":count",a.length===b.length&&b.length===reported.length);
  for(let i=0;i<b.length;i++){
   ck("header",s.module+":"+i+":preserved",a[i]?.header===b[i].header);
   const r=reported.find(x=>x.source_start_utf16===b[i].start);ck("header",s.module+":"+i+":located",!!r);
   if(r)ck("header",s.module+":"+i+":complete",r.full_type.trimEnd()===b[i].header||(r.kind==="structure"&&b[i].header.startsWith(r.full_type)&&!b[i].header.slice(r.full_type.length).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").trim()));
  }
 }
 for(const w of api.whole_sources){
  pin("whole",w.module,w.full_source,w.source);
  ck("whole",w.module+":canonical",eq(w.source,(own.get(w.module)||reg.get(w.module))?.source));
  ck("whole",w.module+":imports",eq(imports(w.full_source),w.imports));
 }
 const contracts=[...api.own_declarations,...(api.retained_defining_contracts||api.inherited_supplier_contracts||[]),...(api.directly_called_or_projected_defining_contracts||api.directly_called_or_defining_contracts||api.called_declarations||[])];
 for(const [i,d] of contracts.entries()){
  const w=whole.get(d.module),p=d.source_start_utf16??w?.full_source.indexOf(d.full_declaration);
  ck("contract",i+":nonempty",!!d.full_declaration?.trim()&&!!d.full_type?.trim());
  ck("contract",i+":owner",!!w&&eq(w.source,d.source));
  ck("contract",i+":exact_whole",!!w&&p>=0&&w.full_source.slice(p,p+d.full_declaration.length)===d.full_declaration,{name:d.qualified_name});
  ck("contract",i+":type_prefix",d.full_declaration.startsWith(d.full_type));
  if(d.declaration_identity)pin("contract",i+":identity",d.full_declaration,d.declaration_identity);
 }
 for(const n of coneRows){
  const t=own.get(n.module)||reg.get(n.module);
  ck("closure",n.module+":source",!!t&&eq(n.source,t.source));
  ck("closure",n.module+":imports",!!t&&eq(n.imports,t.imports));
  if(!own.has(n.module))ck("closure",n.module+":exact_provider",eq(Object.fromEntries(Object.keys(reg.get(n.module)||{}).map(k=>[k,boundary.get(n.module)?.[k]])),reg.get(n.module)));
  for(const im of n.imports)ck("closure",n.module+"->"+im,cone.has(im)||im==="Std"||im==="Lean");
 }
 ck("closure","unique",cone.size===coneRows.length&&boundary.size===api.accepted_external_import_boundary.length);
 ck("closure","complete",cone.size===own.size+boundary.size);
 ck("closure","no_pending",(api.pending_external_dependencies||api.pending_dependencies||[]).length===0);
 const order=api.dependency_order||api.import_order,seen=new Set(["Std","Lean"]);
 for(const m of order){const n=cone.get(m);ck("order",m,!!n&&n.imports.every(x=>seen.has(x)));seen.add(m);}
 ck("order","complete",order.length===cone.size&&new Set(order).size===cone.size);
 const bindings=[...(api.direct_private_helper_bindings||api.imported_private_helper_bindings||api.private_helper_bindings||[]),...(api.inherited_private_helper_bindings||[])];
 for(const [i,b] of bindings.entries()){
  const owner=whole.get(b.binding_module),target=b.target_contract||b.target,t=whole.get(b.target_module);
  ck("private",i+":binding",!!owner&&owner.full_source.includes(b.full_binding)&&eq(owner.source,b.binding_source));
  ck("private",i+":target",!!t&&t.full_source.includes(target.full_declaration)&&eq(t.source,b.target_source||target.source));
 }
 return {schema:"P196_ROOT_REPAIR_STATIC_CHECK_SUMMARY_V2",status:findings.length?"FINDINGS":"CLOSED_STATIC_NO_NATIVE_ACCEPTANCE",counts:{checks:checks.length,findings:findings.length,subjects:own.size,whole_sources:whole.size,contract_records:contracts.length,private_bindings:bindings.length,recursive_modules:cone.size,accepted_boundary:boundary.size},groups:counts,findings,checks_digest:H.sha256Text(JSON.stringify(checks)),qualification:"Static source and exact API checks. No Lean or accepted-provider invocation. Reproduction uses the exact published APIs, inverse packets, canonical1006/655 and f833 original57 record."};
}
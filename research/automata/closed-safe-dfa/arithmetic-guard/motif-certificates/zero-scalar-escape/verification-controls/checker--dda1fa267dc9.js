
function utf8(s){const out=[];for(const ch of s){let c=ch.codePointAt(0);if(c>=0xD800&&c<=0xDFFF)c=0xFFFD;if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function padded(a){const b=a.slice(),n=a.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)b.push((lo>>>(8*i))&255);return b;}
function hex(words){return words.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(a){const p=padded(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,q;if(i<20){f=(b&c)|(~b&d);q=0x5a827999;}else if(i<40){f=b^c^d;q=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);q=0x8f1bbcdc;}else{f=b^c^d;q=0xca62c1d6;}const t=(rol(a,5)+f+e+q+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}h[0]=(h[0]+a)|0;h[1]=(h[1]+b)|0;h[2]=(h[2]+c)|0;h[3]=(h[3]+d)|0;h[4]=(h[4]+e)|0;}return hex(h);}
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],p=padded(a),ro=(x,n)=>(x>>>n)|(x<<(32-n));for(let k=0;k<p.length;k+=64){const w=[];for(let i=0;i<16;i++)w[i]=(p[k+4*i]<<24)|(p[k+4*i+1]<<16)|(p[k+4*i+2]<<8)|p[k+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=((ro(x,7)^ro(x,18)^(x>>>3))+w[i-16]+(ro(y,17)^ro(y,19)^(y>>>10))+w[i-7])|0;}let [a,b,c,d,e,f,g,z]=h;for(let i=0;i<64;i++){const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}const q=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+q[i])|0;}return hex(h);}
function textPin(raw){const b=utf8(raw);return{git_blob:sha1(utf8("blob "+b.length+"\0").concat(b)),bytes:b.length,sha256:sha256(b)};}
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object"){const o={};for(const k of Object.keys(v).sort())o[k]=canon(v[k]);return o;}return v;}
function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}

function maskLean(raw){let a=raw.split(""),i=0,depth=0,str=false;while(i<raw.length){if(depth){if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth++;i+=2;}else if(raw.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";depth--;i+=2;}else{if(raw[i]!=="\n"&&raw[i]!=="\r")a[i]=" ";i++;}}else if(str){if(raw[i]==="\\"){i+=2;}else if(raw[i]==='"'){str=false;i++;}else i++;}else if(raw.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";depth=1;i+=2;}else if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n"){a[i]=" ";i++;}}else if(raw[i]==='"'){str=true;i++;}else i++;}if(depth)throw Error("unclosed comment");return a.join("");}

function contractDeclarations(raw) {
 const mask=maskLean(raw);
 const re=/^(?:(?:@\[[^\]]*\])[ \t]*(?:\r?\n[ \t]*)?)*(?:(?:private|noncomputable|protected|unsafe|partial)\s+)*(?:theorem|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm;
 const ms=[...mask.matchAll(re)];
 return ms.map((m,k)=>{
  let stop=k+1<ms.length?ms[k+1].index:mask.length;
  const tail=mask.slice(m.index,stop);
  const endCmd=tail.search(/^#(?:print|eval|check)|^end(?:\s|$)|^namespace\s|^open\s|^set_option\s|^attribute\s|^instance\b/gm);
  if(endCmd>=0)stop=m.index+endCmd;
  let end=stop;while(end>m.index&&/\s/.test(mask[end-1]))end--;
  let depth=0,headerEnd=-1;
  for(let j=m.index;j<end-1;j++){
   if("([{".includes(mask[j]))depth++;
   if(")]}".includes(mask[j]))depth--;
   if(depth===0&&(mask.slice(j,j+2)===":="||mask.slice(j,j+5)==="where")){headerEnd=j;break;}
   if(depth===0&&mask[j]==="\n"&&/^[ \t]*\|/.test(mask.slice(j+1))){headerEnd=j;break;}
  }
  if(headerEnd<0)throw Error("header delimiter: "+m[1]);
  while(headerEnd>m.index&&/\s/.test(raw[headerEnd-1]))headerEnd--;
  return {name:m[1],private:/\bprivate\s/.test(m[0]),source_start_utf16:m.index,source_end_utf16:end,full_header:raw.slice(m.index,headerEnd),full_declaration:raw.slice(m.index,end)};
 });
}
function typeFromHeader(h){const m=/^(?:theorem|def|abbrev)\s+[A-Za-z_][A-Za-z0-9_'.]*\s*/.exec(h);if(!m)throw Error(h);let rest=h.slice(m[0].length),d=0,at=-1;for(let i=0;i<rest.length;i++){if("([{".includes(rest[i]))d++;if(")]}".includes(rest[i]))d--;if(d===0&&rest[i]===":"){at=i;break;}}if(at<0)throw Error("colon "+h);const b=rest.slice(0,at).trim(),t=rest.slice(at+1).trim();return b?"∀ "+b+",\n    "+t:t;}
function validate(I) {
 const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),eq=(name,a,b)=>check(name,equal(a,b));
 const D=I.documents,get=k=>JSON.parse(D[k].raw);
 for(const[k,d]of Object.entries(D))eq("whole_"+k,textPin(d.raw),d.pin);
 const src=D.source.raw,drv=D.driver.raw,decl=get("declarations"),types=get("types"),cc=get("contracts"),sd=get("standard"),cl=get("closure"),reuse=get("reuse"),add=get("addition"),packet=get("source_packet"),rows=get("authority").providers,current=get("current");
 eq("source_packet_source",packet.source_utf8,src);
 eq("source_packet_driver",packet.driver_utf8,drv);
 eq("declarations_own_pin",decl.source,D.source.pin);
 eq("types_own_pin",types.source,D.source.pin);eq("types_driver_pin",types.driver,D.driver.pin);
 const parsed=contractDeclarations(src);
 eq("declaration_count",parsed.length,decl.declarations.length);
 for(let i=0;i<parsed.length;i++){const p=parsed[i],d=decl.declarations[i],label="decl_"+i;
  for(const k of ["name","private","source_start_utf16","source_end_utf16","full_header","full_declaration"])eq(label+"_"+k,d[k],p[k]);
  eq(label+"_source",d.source,D.source.pin);eq(label+"_header_hash",textPin(d.full_header),d.header_identity);eq(label+"_body_hash",textPin(d.full_declaration),d.declaration_identity);
  eq(label+"_byte_start",textPin(src.slice(0,d.source_start_utf16)).bytes,d.source_start_byte);eq(label+"_byte_end",textPin(src.slice(0,d.source_end_utf16)).bytes,d.source_end_byte);
 }
 const pub=decl.declarations.filter(d=>!d.private);
 eq("public_type_order",types.types.map(t=>t.qualified_name),pub.map(d=>d.qualified_name));
 eq("public_count",types.types.length,decl.counts.public);
 eq("public_type_document_count",types.counts.full_public_types,decl.counts.public);
 eq("audit_document_count",types.counts.axiom_audits,types.ordered_axiom_audits.length);
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 eq("source_audit_order",audits(src),types.ordered_axiom_audits);eq("driver_audit_order",audits(drv),types.ordered_axiom_audits);
 for(const [i,t]of types.types.entries()){const d=pub[i],label="type_"+i;
  eq(label+"_header",t.complete_source_type,d.full_header);eq(label+"_complete_type",t.complete_imported_type,typeFromHeader(d.full_header));
  eq(label+"_driver_extent",drv.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);
  check(label+"_fully_applied",t.complete_imported_example.endsWith("@"+t.qualified_name));
  eq(label+"_type_hash",textPin(t.complete_imported_type),t.type_identity);eq(label+"_example_hash",textPin(t.complete_imported_example),t.example_identity);
  eq(label+"_extent",[t.source_start_utf16,t.source_end_utf16],[d.source_start_utf16,d.source_end_utf16]);
 }
 for(const [i,c]of cc.contracts.entries()){const w=cc.whole_sources.find(x=>x.module===c.module),label="project_"+i;
  check(label+"_whole_owner",!!w);if(!w)continue;
  eq(label+"_source",c.source,w.source);eq(label+"_extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(label+"_header_hash",textPin(c.full_header),c.header_identity);eq(label+"_body_hash",textPin(c.full_declaration),c.declaration_identity);
  eq(label+"_byte_start",textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes,c.source_start_byte);eq(label+"_byte_end",textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes,c.source_end_byte);
  const node=cl.nodes.find(n=>n.module===c.module);eq(label+"_closure_owner",c.source,node.source);
 }
 for(const [i,w]of cc.whole_sources.entries())eq("project_whole_"+i,textPin(w.full_source_utf8),w.source);
 for(const [i,c]of sd.contracts.entries()){const w=sd.whole_sources.find(x=>x.module===c.module),label="sdk_"+i;
  eq(label+"_owner",c.source,w.source);eq(label+"_extent",w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);
  eq(label+"_header_hash",textPin(c.full_header),c.header_identity);eq(label+"_body_hash",textPin(c.full_declaration),c.declaration_identity);
  eq(label+"_byte_start",textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes,c.source_start_byte);eq(label+"_byte_end",textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes,c.source_end_byte);
 }
 for(const [i,w]of sd.whole_sources.entries())eq("sdk_whole_"+i,textPin(w.full_source_utf8),w.source);
 const own=cl.root,seen=new Set(),topo=cl.topological_order;
 for(const n of cl.nodes){const label="node_"+n.index;
  check(label+"_unique",!seen.has(n.module));seen.add(n.module);
  eq(label+"_whole_source",textPin(n.full_source_utf8),n.source);
  const im=[...n.full_source_utf8.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));eq(label+"_imports",im,n.imports);
  for(const m of im.filter(x=>x.startsWith("P196.")))check(label+"_prior_"+m,topo.indexOf(m)>=0&&topo.indexOf(m)<topo.indexOf(n.module));
  if(n.module===own){eq(label+"_own_source",n.source,D.source.pin);eq(label+"_own_object",n.object,null);}
  else if(n.object){const q=n.qualification,r=rows[q.path[1]];
   eq(label+"_authority",q.authority,D.authority.pin);eq(label+"_complete_scope",q.complete_original_scope,r);
   eq(label+"_source",n.source,r.source);eq(label+"_object",n.object,r.object);eq(label+"_module",n.module,r.module);
  }else{eq(label+"_pending_source",n.qualification.source,n.source);check(label+"_pending_no_object",n.object===null);}
 }
 eq("closure_nodes_count",cl.nodes.length,cl.counts.project_modules);
 eq("qualified_count",cl.nodes.filter(n=>n.object).length,cl.counts.qualified_imported);
 eq("pending_count",cl.nodes.filter(n=>!n.object&&n.module!==own).length,cl.counts.pending_imported);
 eq("authority_count",rows.length,cl.current_authority.provider_count);
 eq("context_count",current.count,cl.current_authority.excluded_source_count);
 check("own_unconsumed",!current.excluded_source_ids.includes(D.source.pin.git_blob));

 for (const [i,r] of reuse.adapters.entries()) {
  const d=parsed.find(x=>x.name===r.name),label="literal_adapter_"+i;
  let renamed=r.donor_full_declaration;
  for (const [from,to] of r.substitutions) renamed=renamed.split(from).join(to);
  eq(label+"_token_renaming",renamed,r.current_full_declaration);
  eq(label+"_own_body",d.full_declaration,r.current_full_declaration);
  check(label+"_whole_donor",reuse.complete_donor_source_utf8.includes(r.donor_full_declaration));
  eq(label+"_donor_hash",textPin(reuse.complete_donor_source_utf8),r.donor_source);
 }
 const repair=get("source_inverse"),before=repair.before.whole_source_utf8;
 eq("repair_before_pin",textPin(before),repair.before.source);
 eq("repair_after_pin",textPin(src),repair.after.source);
 eq("repair_after_whole",src,repair.after.whole_source_utf8);
 eq("repair_driver_whole",drv,repair.driver.whole_driver_utf8);
 eq("repair_driver_pin",D.driver.pin,repair.driver.source);
 let forward=before,offset=0;
 for(const [i,e] of repair.edits.entries()){
  eq("repair_before_fragment_"+i,before.slice(e.before_start_utf16,e.before_end_utf16),e.before);
  const at=e.before_start_utf16+offset;
  forward=forward.slice(0,at)+e.after+forward.slice(at+e.before.length);
  offset+=e.after.length-e.before.length;
  eq("repair_after_fragment_"+i,src.slice(e.after_start_utf16,e.after_end_utf16),e.after);
 }
 eq("whole_forward_repair",forward,src);
 let reverse=src;
 for(const e of repair.edits.slice().reverse()) reverse=reverse.slice(0,e.after_start_utf16)+e.before+reverse.slice(e.after_end_utf16);
 eq("whole_inverse_repair",reverse,before);
 const prior=contractDeclarations(before),changed=repair.scope.changed_declarations;
 eq("all_header_order_literal",parsed.map(d=>d.full_header),prior.map(d=>d.full_header));
 for(const [i,d]of parsed.entries())if(!changed.includes(d.name))eq("unchanged_declaration_"+d.name,d.full_declaration,prior[i].full_declaration);
 eq("only_measured_bodies_changed",parsed.filter((d,i)=>d.full_declaration!==prior[i].full_declaration).map(d=>d.name),changed);
 eq("complete_measured_stdout",repair.native19.whole_stdout,D.diagnostic.raw);
 eq("measured_stdout_identity",repair.native19.stdout,D.diagnostic.pin);
 eq("rejected_source_status",repair.native19.source_status,"REJECTED");
 eq("uninvoked_type_status",repair.native19.type_status,"UNINVOKED");
 eq("rejected_source_not_admitted",repair.native19.source_admission,false);
 for(const c of cc.contracts){const i=rows.findIndex(r=>r.module===c.module);
  eq("project_current_scope_"+c.index,c.current_qualification.complete_original_scope,rows[i]);
  eq("project_current_locator_"+c.index,c.current_qualification.path,["providers",i]);
  eq("project_current_authority_"+c.index,c.current_qualification.authority,D.authority.pin);
 }
 eq("addition_empty_before",add.before,{source_utf8:"",driver_utf8:""});eq("addition_after_source",add.after.source_utf8,src);eq("addition_after_driver",add.after.driver_utf8,drv);
 check("source_no_placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(maskLean(src)));
 check("driver_no_placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(maskLean(drv)));
 const findings=checks.filter(c=>!c.ok);
 return{schema:"P196_SCALAR_ESCAPE_NATIVE19_REPAIR_STATIC_RESULT_V1",status:findings.length?"FINDINGS":"PASS",subject:{source:D.source.pin,driver:D.driver.pin},comparisons:checks.length,findings,checks,scope:"Static byte/header/contract/import/qualification checks, not Lean execution.",execution:{compiler:0,native:0,provider_replays:0,original_endpoints:0}};
}

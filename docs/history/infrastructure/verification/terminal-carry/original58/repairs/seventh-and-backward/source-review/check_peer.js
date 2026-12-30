const sha256Text = function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");};
const sha1Text = function sha1Text(t){
 const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;
 a.push(128);while(a.length%64!==56)a.push(0);
 const bits=n*8;for(let i=7;i>=0;i--)a.push(Math.floor(bits/2**(8*i))&255);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<a.length;off+=64){
  const w=new Array(80);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let A=h0,B=h1,C=h2,D=h3,E=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const v=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=v;}
  h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
 }
 return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
};
const gitBlobText = raw=>sha1Text("blob "+unescape(encodeURIComponent(raw)).length+"\0"+raw);
const parseLeanText = function parseLeanText(raw,module,pin){
 const sha=sha256Text,git=gitBlobText;
 const starts=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|structure|instance)\s+[^\s(:]+/gm)];
 return starts.map((m,i)=>{
  const start=m.index,upper=i+1<starts.length?starts[i+1].index:raw.length;
  let block=raw.slice(start,upper);
  const stop=block.search(/^(?:#print\b|end\b|namespace\b|elab\b)/m);if(stop>=0)block=block.slice(0,stop);
  const full=block.trimEnd()+"\n";
  const head=full.match(/^(?:(private|protected|noncomputable)\s+)*(def|abbrev|theorem|lemma|structure|instance)\s+([^\s(:]+)/);
  const kind=head[2],name=head[3];
  const before=raw.slice(0,start),ns=[...before.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]).at(-1)||"";
  const type=kind==="structure"?full.trimEnd():full.slice(0,full.indexOf(":=")>=0?full.indexOf(":="):full.length).trimEnd();
  const identity={git_blob:git(full),bytes:unescape(encodeURIComponent(full)).length,sha256:sha(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"};
  return {module,name,qualified_name:ns?ns+"."+name:name,kind,visibility:/^private\s/.test(full)?"private":"public",full_type:type,full_declaration:full,source:pin,declaration_identity:identity,source_start_utf16:start};
 });
};



function checkSemantic58Repair(d){
 const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),bytes=s=>unescape(encodeURIComponent(s)).length;
 const samePin=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const pin=(name,s,p)=>{check(name+".bytes",bytes(s)===p.bytes);check(name+".sha256",sha256Text(s)===p.sha256);check(name+".git",sha1Text("blob "+bytes(s)+"\0"+s)===p.git_blob);};
 const a=d.api,byM=new Map(a.whole_sources.map(x=>[x.module,x])),ownMap=new Map(a.own_declarations.map(x=>[x.module+"."+x.name,x]));
 const reg=new Map(d.registry.map(x=>[x.module,x])),consumed=new Set(d.ledger.consumed_source_ids),disp=new Map(d.record.dispositions.map(x=>[x.source.git_blob,x]));
 let changed=0,headers=0,unchanged=0,audits=0;
 for(const r of d.inverse.sources){
  const key="source"+r.original_index;
  pin(key+".old",r.full_old_source,r.old);pin(key+".new",r.full_new_source,r.new);
  let f=r.full_old_source;
  for(const op of r.sequential_operations){check(key+".forward_unique."+op.operation,f.split(op.before).length===2);f=f.replace(op.before,op.after);}
  check(key+".whole_forward",f===r.full_new_source);
  let b=r.full_new_source;
  for(const op of r.inverse_operations){check(key+".inverse_unique."+op.operation,b.split(op.before).length===2);b=b.replace(op.before,op.after);}
  check(key+".whole_inverse",b===r.full_old_source);
  const od=parseLeanText(r.full_old_source,r.module,r.old),nd=parseLeanText(r.full_new_source,r.module,r.new);
  check(key+".declaration_order",JSON.stringify(od.map(x=>x.name))===JSON.stringify(nd.map(x=>x.name)));
  const expected=r.original_index===32?["middle_first","middle_second","middle_third"]:["source56_ports"];
  for(const o of od){
   const n=nd.find(x=>x.name===o.name),row=ownMap.get(r.module+"."+o.name);
   check(key+"."+o.name+".header",o.full_type===n.full_type);headers++;
   check(key+"."+o.name+".changed_scope",(o.full_declaration!==n.full_declaration)===expected.includes(o.name));
   if(o.full_declaration===n.full_declaration)unchanged++;else changed++;
   check(key+"."+o.name+".api_body",row?.full_declaration.split("\n#print axioms ")[0].trimEnd()===n.full_declaration.trimEnd());
   check(key+"."+o.name+".api_type",row?.full_type===n.full_type);
   check(key+"."+o.name+".api_visibility",row?.visibility===n.visibility);
  }
  for(const prefix of ["import ","set_option ","#print axioms "])check(key+".preserve."+prefix,JSON.stringify(r.full_old_source.split("\n").filter(x=>x.startsWith(prefix)))===JSON.stringify(r.full_new_source.split("\n").filter(x=>x.startsWith(prefix))));
  const lines=r.full_new_source.split("\n").filter(x=>x.startsWith("#print axioms "));audits+=lines.length;
  check(key+".audits",JSON.stringify(lines.map(x=>x.slice(14)))===JSON.stringify(a.subjects.find(x=>x.module===r.module).ordered_audits));
  check(key+".no_placeholders",!/\b(?:sorry|admit|native_decide)\b|#eval|^\s*axiom\s/m.test(r.full_new_source));
  check(key+".decide_tokens",JSON.stringify(r.full_old_source.match(/\bdecide(?:\s+\+kernel)?/g))===JSON.stringify(r.full_new_source.match(/\bdecide(?:\s+\+kernel)?/g)));
  for(const k of ["original_receipt","original_consumed_marker","original_stdout","original_stderr"])pin(key+"."+k,r[k].full_raw,r[k].pin);
  const receipt=JSON.parse(r.original_receipt.full_raw),marker=JSON.parse(r.original_consumed_marker.full_raw);
  check(key+".receipt",receipt.status==="REJECTED"&&receipt.original_invocations===1&&receipt.exit_code===1&&receipt.adoptable_object===false&&receipt.module===r.module&&samePin(receipt.source,r.old));
  check(key+".marker",marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&samePin(marker.target.source,r.old));
  check(key+".limits",receipt.limits.timeout_seconds===1200&&receipt.limits.address_space_bytes===6442450944&&receipt.limits.jobs===1);
  check(key+".stdout_receipt",receipt.stdout.bytes===r.original_stdout.pin.bytes&&receipt.stdout.sha256===r.original_stdout.pin.sha256);
  check(key+".stderr_receipt",receipt.stderr.bytes===r.original_stderr.pin.bytes&&receipt.stderr.sha256===r.original_stderr.pin.sha256);
  const ev=d.failures.failures.find(x=>x.index===r.original_index),outcome=disp.get(r.old.git_blob);
  check(key+".exact_failure",ev.full_source===r.full_old_source&&ev.stdout.full_raw===r.original_stdout.full_raw&&ev.receipt.full_raw===r.original_receipt.full_raw);
  check(key+".canonical_rejected",outcome?.raw_status==="REJECTED"&&outcome.classification==="CONSUMED_COMPLETE"&&consumed.has(r.old.git_blob));
  check(key+".fresh",!consumed.has(r.new.git_blob)&&!reg.has(r.module));
  check(key+".whole_api",byM.get(r.module)?.full_source===r.full_new_source&&samePin(byM.get(r.module)?.source,r.new));
 }
 check("four_changed_bodies",changed===4);check("twenty_eight_headers",headers===28);check("twenty_four_other_bodies",unchanged===24);check("twenty_two_audits",audits===22);
 for(const w of a.whole_sources){
  pin(w.module,w.full_source,w.source);
  check(w.module+".imports",JSON.stringify([...w.full_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(w.imports));
 }
 const contracts=[...a.directly_called_defining_contracts,...a.retained_defining_contracts];
 for(const x of contracts){
  const w=byM.get(x.module),body=x.full_declaration;
  check(x.qualified_name+".source_authority",samePin(w?.source,x.source));
  check(x.qualified_name+".exact_body_region",typeof body==="string"&&body.length>0&&w?.full_source.includes(body));
  check(x.qualified_name+".nonempty_header",typeof x.full_type==="string"&&x.full_type.length>0&&body?.startsWith(x.full_type));
  check(x.qualified_name+".body_identity",!x.declaration_identity||(bytes(body)===x.declaration_identity.bytes&&sha256Text(body)===x.declaration_identity.sha256));
 }
 for(const b of a.inherited_private_helper_bindings){
  check(b.alias+".binding_body",byM.get(b.binding_module)?.full_source.includes(b.full_binding));
  check(b.alias+".binding_pin",samePin(byM.get(b.binding_module)?.source,b.binding_source));
  check(b.alias+".target_body",byM.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration));
  check(b.alias+".target_pin",samePin(byM.get(b.target_module)?.source,b.target_source));
  check(b.alias+".private",b.target_declaration.visibility==="private");
 }
 const cone=new Map(a.recursive_import_cone.map(x=>[x.module,x])),order=new Map(a.dependency_order.map((x,i)=>[x,i]));
 for(const n of a.recursive_import_cone){
  const isOwn=a.subjects.some(s=>s.module===n.module),p=reg.get(n.module);
  check(n.module+".authority",isOwn?samePin(a.subjects.find(s=>s.module===n.module).source,n.source):samePin(p?.source,n.source));
  if(!isOwn)check(n.module+".accepted_status",n.status==="ACCEPTED1022_RESTORE_ONLY");
  for(const imp of n.imports.filter(x=>x.startsWith("P196."))){
   check(n.module+"->"+imp+".closed",cone.has(imp));
   check(n.module+"->"+imp+".ordered",order.get(imp)<order.get(n.module));
  }
 }
 for(const b of a.accepted_external_import_boundary){
  const p=reg.get(b.module);
  check(b.module+".accepted_record_source",samePin(p?.source,b.source));
  check(b.module+".accepted_record_object",JSON.stringify(p?.object)===JSON.stringify(b.object));
  check(b.module+".accepted_record_provider",JSON.stringify(p?.provider)===JSON.stringify(b.provider));
 }
 check("no_pending_external",a.pending_external_dependencies.length===0);
 check("accepted89",a.accepted_external_import_boundary.length===89);
 check("whole63",a.whole_sources.length===63);
 check("direct12",a.directly_called_defining_contracts.length===12);
 check("retained926",a.retained_defining_contracts.length===926);
 check("current_registry_pin",samePin(a.accepted_registry,d.registry_pin));
 check("current_ledger_pin",samePin(a.cumulative_consumption,d.ledger_pin));
 check("current_record_pin",samePin(a.canonical_original58_record,d.record_pin));
 return {scope:"INDEPENDENT_TEXT_SOURCE_INTERFACE_EVIDENCE_AND_STATUS_ONLY",check_count:checks.length,checks,findings:checks.filter(x=>!x.ok),counts:{changed,headers,unchanged,audits}};
}

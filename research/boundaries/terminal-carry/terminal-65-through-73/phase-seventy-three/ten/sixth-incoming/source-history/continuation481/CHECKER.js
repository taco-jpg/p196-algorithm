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
function checkRoot73Sixth(input){
 const {api,parent,addition,registry,ledger,record,semanticInverse,runtimeInverse}=input;
 const checks=[],assert=(name,condition,detail)=>checks.push({name,pass:Boolean(condition),...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const whole=new Map(api.whole_sources.map(x=>[x.module,x])),cone=new Map(api.recursive_import_cone.map(x=>[x.module,x])),reg=new Map(registry.map(x=>[x.module,x])),oldWhole=new Map(parent.whole_sources.map(x=>[x.module,x]));
 const ownSet=new Set(api.subjects.map(x=>x.module)),consumed=new Set(ledger.consumed_source_ids);
 const imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const options=s=>[...s.matchAll(/^set_option\s+.+$/gm)].map(x=>x[0]);
 const audits=s=>[...s.matchAll(/^#print axioms\s+(.+)$/gm)].map(x=>x[1]);
 const identity=(prefix,raw,pin)=>{assert(prefix+"/git",gitBlobText(raw)===pin.git_blob);assert(prefix+"/bytes",unescape(encodeURIComponent(raw)).length===pin.bytes);assert(prefix+"/sha256",sha256Text(raw)===pin.sha256);};
 assert("counts/own_sources",api.subjects.length===2);assert("counts/own_declarations",api.own_declarations.length===23);assert("counts/own_audits",api.subjects.reduce((n,s)=>n+s.audits.length,0)===10);
 assert("scope/no_execution",Object.values(api.execution).every(x=>x===false));
 assert("scope/current_registry",registry.length===1006&&api.accepted_registry.git_blob==="82bc6147e6bd050bb654ea6f1a533cc05a4e9b6f");
 assert("scope/current_consumed",consumed.size===655&&api.cumulative_consumption.git_blob==="65811fe0c1a158c4dbd13755adb57e8247cdbb94");
 assert("scope/canonical_record",api.canonical_original57_record.git_blob==="f8334cbd405b58c46f26505c7b0e221353e8f1b9");
 assert("addition/two_files",addition.files.length===2&&addition.existing_source_edits.length===0&&addition.original57_selection_changed===false);
 for(const s of api.subjects){
  const tag="own/"+s.module;
  identity(tag,s.full_source,s.source);
  assert(tag+"/imports",eq(imports(s.full_source),s.imports));
  assert(tag+"/options",eq(options(s.full_source),s.options));
  assert(tag+"/ordered_audits",eq(audits(s.full_source),s.audits));
  assert(tag+"/literal_audits",eq(s.literal_ordered_audits,s.audits.map(a=>"#print axioms "+a)));
  assert(tag+"/path",s.relative_source===s.module.replaceAll(".","/")+".lean");
  assert(tag+"/unconsumed",!consumed.has(s.source.git_blob));
  assert(tag+"/no_placeholder",!/\b(?:sorry|admit|axiom)\b/.test(s.full_source));
  const f=addition.files.find(x=>x.git_blob===s.source.git_blob);
  assert(tag+"/addition_exact",!!f&&f.before===null&&f.after===s.full_source&&f.path===s.relative_source);
  assert(tag+"/addition_reverse",!!f&&f.inverse==="Remove only this newly added file; every parent source remains byte-identical.");
  const parsed=parseLeanText(s.full_source,s.module,s.source),own=api.own_declarations.filter(d=>d.module===s.module);
  assert(tag+"/all_declarations",eq(parsed.map(d=>d.name),own.map(d=>d.name)));
  for(const a of s.audits)assert(tag+"/audit_target/"+a,own.some(d=>d.name===a));
 }
 for(const s of api.whole_sources){
  const tag="whole/"+s.module;identity(tag,s.full_source,s.source);
  assert(tag+"/imports",eq(imports(s.full_source),s.imports));
  assert(tag+"/cone_identity",cone.get(s.module)?.source.git_blob===s.source.git_blob);
 }
 const all=[...api.own_declarations,...api.retained_defining_contracts,...api.directly_called_or_projected_defining_contracts],keys=new Set();
 for(let i=0;i<all.length;i++){
  const d=all[i],s=whole.get(d.module),tag="contract/"+i+"/"+d.module+"/"+d.name;
  assert(tag+"/whole_source",!!s&&s.source.git_blob===d.source.git_blob);
  assert(tag+"/nonempty",typeof d.full_declaration==="string"&&d.full_declaration.trim().length>0&&typeof d.full_type==="string"&&d.full_type.trim().length>0);
  assert(tag+"/full_body",!!s&&s.full_source.includes(d.full_declaration.trimEnd()));
  assert(tag+"/type_prefix",d.full_declaration.trimStart().startsWith(d.full_type.trim()));
  if(d.declaration_identity){assert(tag+"/body_sha",sha256Text(d.full_declaration)===d.declaration_identity.sha256);if(d.declaration_identity.git_blob)assert(tag+"/body_git",gitBlobText(d.full_declaration)===d.declaration_identity.git_blob);}
 }
 const position=new Map(api.dependency_order.map((x,i)=>[x,i]));
 assert("cone/unique",cone.size===api.recursive_import_cone.length);
 assert("cone/order_size",position.size===cone.size);
 for(const s of api.recursive_import_cone){
  const tag="cone/"+s.module,r=reg.get(s.module),isAccepted=r?.source.git_blob===s.source.git_blob;
  assert(tag+"/accepted_exact",isAccepted===(s.status==="ACCEPTED1006_RESTORE_ONLY"));
  if(isAccepted){assert(tag+"/accepted_imports",eq(s.imports,r.imports));assert(tag+"/full_registry_row",api.accepted_external_import_boundary.some(x=>x.module===s.module&&eq(x,r)));}
  else {assert(tag+"/pending_unconsumed",!consumed.has(s.source.git_blob));assert(tag+"/pending_full_body",whole.get(s.module)?.source.git_blob===s.source.git_blob);}
  for(const im of s.imports){assert(tag+"/edge/"+im,api.import_edges.some(e=>e.from===s.module&&e.to===im));if(im.startsWith("P196.")){assert(tag+"/import_exists/"+im,cone.has(im));assert(tag+"/order/"+im,position.get(im)<position.get(s.module));}else assert(tag+"/sdk/"+im,api.sdk_imports.includes(im));}
 }
 for(const alias of [...api.direct_private_helper_bindings,...api.inherited_private_helper_bindings]){
  const tag="alias/"+alias.binding_module+"/"+alias.alias,bs=whole.get(alias.binding_module),ts=whole.get(alias.target_module),d=alias.target_declaration;
  assert(tag+"/binding_source",!!bs&&bs.source.git_blob===alias.binding_source.git_blob);
  assert(tag+"/binding_text",!!bs&&bs.full_source.includes(alias.full_binding));
  assert(tag+"/target_source",!!ts&&ts.source.git_blob===alias.target_source.git_blob);
  assert(tag+"/target_body",!!ts&&!!d&&ts.full_source.includes(d.full_declaration.trimEnd()));
  assert(tag+"/target_name",!!d&&(d.name===alias.target_name||d.qualified_name===alias.target_name||d.qualified_name===alias.target_qualified_name));
  if(alias.use_source){const use=whole.get(alias.use_module);assert(tag+"/local_alias",use?.source.git_blob===alias.use_source.git_blob&&use.full_source.includes(alias.local_declaration.full_declaration.trimEnd()));}
 }
 const invRows=[...runtimeInverse.sources.map(x=>({index:x.index,module:x.module,before:x.original_full_source,after:x.current_full_source,operations:x.sequential_forward_operations})),...semanticInverse.subjects.map(x=>({index:x.index,module:x.module,before:x.complete_before,after:x.complete_after,operations:x.operations}))];
 for(const o of api.measured_parent_status_overlay){
  const tag="repair/"+o.original57_index,r=invRows.find(x=>x.index===o.original57_index),current=whole.get(o.module),old=oldWhole.get(o.module),d=record.dispositions.find(x=>x.index===o.original57_index);
  assert(tag+"/current_source",current?.source.git_blob===o.current.git_blob);
  assert(tag+"/canonical_rejection",d?.raw_status==="REJECTED"&&d.source.git_blob===o.consumed_rejected_original.git_blob&&consumed.has(d.source.git_blob));
  assert(tag+"/old_body",!!r&&r.before===old?.full_source);
  assert(tag+"/current_body",!!r&&r.after===current?.full_source);
  if(!r)continue;
  let forward=r.before,valid=true;
  for(let j=0;j<r.operations.length;j++){const op=r.operations[j],at=Number.isInteger(op.offset_utf16)?op.offset_utf16:forward.indexOf(op.before),unique=at>=0&&forward.slice(at,at+op.before.length)===op.before&&(Number.isInteger(op.offset_utf16)||forward.indexOf(op.before,at+1)<0);assert(tag+"/forward_site/"+j,unique);if(!unique){valid=false;break;}forward=forward.slice(0,at)+op.after+forward.slice(at+op.before.length);}
  assert(tag+"/whole_forward",valid&&forward===r.after);
  let reverse=r.after;valid=true;
  for(let j=r.operations.length-1;j>=0;j--){const op=r.operations[j],at=Number.isInteger(op.offset_utf16)?op.offset_utf16:reverse.indexOf(op.after),unique=at>=0&&reverse.slice(at,at+op.after.length)===op.after&&(Number.isInteger(op.offset_utf16)||reverse.indexOf(op.after,at+1)<0);assert(tag+"/reverse_site/"+j,unique);if(!unique){valid=false;break;}reverse=reverse.slice(0,at)+op.before+reverse.slice(at+op.after.length);}
  assert(tag+"/whole_reverse",valid&&reverse===r.before);
  const bd=parseLeanText(r.before,o.module,o.consumed_rejected_original),ad=parseLeanText(r.after,o.module,o.current);
  assert(tag+"/declaration_names",eq(bd.map(x=>x.name),ad.map(x=>x.name)));
  for(let j=0;j<bd.length;j++)assert(tag+"/header/"+bd[j].name,bd[j].full_type===ad[j]?.full_type);
  assert(tag+"/imports_preserved",eq(imports(r.before),imports(r.after)));
  assert(tag+"/options_preserved",eq(options(r.before),options(r.after)));
  assert(tag+"/audits_preserved",eq(audits(r.before),audits(r.after)));
 }
 const ownActual=api.subjects[1].full_source,ownPure=api.subjects[0].full_source,old=api.caller_and_witnesses.old_witness_names,newNames=api.caller_and_witnesses.new_witnesses.map(x=>x.name),full=[...old,...newNames];
 assert("witness/prior89",old.length===89&&new Set(old).size===89);assert("witness/add6",newNames.length===6);assert("witness/total95",full.length===95&&new Set(full).size===95);
 const structure=api.own_declarations.find(x=>x.name==="OriginalProfile").full_declaration.split(": Prop where")[0];
 const binders=[...structure.matchAll(/\(([^():\n]+)\s*:\s*(?:Fin (?:2|19)|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).filter(x=>!["width","base"].includes(x));
 assert("witness/typed_binder_order",eq(binders,full));
 assert("witness/old_obtain_order",ownActual.includes("obtain ⟨"+old.join(",")+",old⟩"));
 assert("witness/new_obtain_order",ownActual.includes("obtain ⟨"+full.join(",")+",profile⟩"));
 assert("witness/result_order",ownActual.includes("exact ⟨"+full.join(",")+",profile⟩"));
 assert("witness/prior_call_order",ownActual.includes("width rows hc base hb "+old.join(" ")+" old"));
 assert("witness/profile_result_order",ownActual.includes("width rows base "+full.join(" ")+" := by"));
 for(const literal of ["(hfive : (Q rows base 57).getD 2 0=5)","(hseventeen : (Q rows base 57).getD 3 0=17)","(hfifth : (Q rows base 57).getD 4 0=17)","(hone : (Q rows base 69).getD 2 0=1)","(htwo : (Q rows base 69).getD 3 0=2)","(rows.getD (nextBase base) []).getD 4 0∈[5,6,10,11]"])assert("caller/"+literal,ownActual.includes(literal));
 for(const s of [73,74,75])assert("crop/"+s,ownActual.includes("width rows hc base hb "+s+" (by decide) (by decide) 6 (by decide) hw6 6 (by decide)"));
 for(const literal of ["(x+A73.val)/10=1","(v+V75.val)/10=0","IncomingPort x u v n76 v77 A73.val V75.val A76.val","old.prior.prior.prior.late.prior.prior.a73cut.symm.trans","old.prior.prior.prior.late.prior.prior.c75cut.symm.trans","⟨old,incoming⟩"])assert("joins/"+literal,ownActual.includes(literal));
 assert("certificate/closed_Fin_binders",ownPure.includes("theorem incoming_certificate : ∀ (x : Fin 19) (a b c d : Fin 2),"));
 assert("certificate/kernel_spelling",ownPure.includes("  unfold IncomingPort\n  decide +kernel"));
 assert("certificate/no_native_decide",!ownPure.includes("native_decide"));
 assert("counts/accepted515",api.accepted_external_import_boundary.length===515);
 assert("counts/pending38",api.pending_external_dependencies.length===38);
 assert("counts/full_cone555",api.recursive_import_cone.length===555);
 assert("counts/whole204",api.whole_sources.length===204);
 assert("counts/repair6",api.measured_parent_status_overlay.length===6);
 assert("counts/direct21",api.directly_called_or_projected_defining_contracts.length===21);
 assert("counts/retained2636",api.retained_defining_contracts.length===2636);
 assert("counts/aliases3plus61",api.direct_private_helper_bindings.length===3&&api.inherited_private_helper_bindings.length===61);
 const findings=checks.filter(c=>!c.pass);
 return{schema:"P196_ROOT73_SIXTH_TEXT_IDENTITY_INTERFACE_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",checks,counts:{checks:checks.length,findings:findings.length},findings,execution:{lean:false,finite_certificate:false,source:false,native:false,provider:false}};
}
({checkRoot73Sixth,sha256Text,gitBlobText,parseLeanText})

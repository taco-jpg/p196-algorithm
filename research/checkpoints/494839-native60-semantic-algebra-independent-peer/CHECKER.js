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






function peerSemantic60(inputs,H){
 const {api,inv,index,overlay,record,registry,ledger,oldregistry,selection,failure,remotes,pins}=inputs;
 const checks=[], failures=[]; const stable=v=>v===undefined?"undefined":v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(stable).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";
 const check=(name,ok,detail)=>{const row={name,ok:!!ok};if(detail!==undefined)row.detail=detail;checks.push(row);if(!ok)failures.push(row);};
 const eq=(name,a,b)=>check(name,stable(a)===stable(b),stable(a)===stable(b)?undefined:{actual:a,expected:b});
 const id=raw=>({git_blob:H.gitBlobText(raw),bytes:unescape(encodeURIComponent(raw)).length,sha256:H.sha256Text(raw)});
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const lines=(raw,re)=>raw.split("\n").filter(x=>re.test(x)).map(x=>x.trim());
 const imports=raw=>lines(raw,/^import\s+/).flatMap(x=>x.slice(7).trim().split(/\s+/));
 const options=raw=>lines(raw,/^set_option\s+/);
 const audits=raw=>lines(raw,/^#print axioms\s+/);
 const own=new Map(api.subjects.map(x=>[x.module,x]));
 const rmap=new Map(registry.map(x=>[x.module,x])),oldmap=new Map(oldregistry.map(x=>[x.module,x]));
 const consumed=new Set(ledger.consumed_source_ids),whole=new Map(api.whole_sources.map(x=>[x.module,x]));
 const nodes=new Map(api.import_graph.nodes.map(x=>[x.module,x]));
 eq("subjects.indices",api.subjects.map(x=>x.original60_index),[18,38,49]);
 eq("inverse.indices",inv.subjects.map(x=>x.index),[18,38,49]);
 eq("no_new_private_aliases",api.private_helper_bindings_introduced,[]);
 eq("original_failure_indices",failure.failure_indices,[2,11,18,21,38,45,49]);
 eq("current_registry_count",registry.length,1053);eq("current_ledger_count",ledger.count,732);eq("current_ledger_ids_count",consumed.size,732);
 eq("record_adoption_authorized",record.adoption_authorized,true);eq("record_root_adoption_required",record.root_adoption_required,false);
 eq("record_registry_pin",pin(record.accepted_registry_after),pin(pins.registry));eq("record_ledger_pin",pin(record.consumption_after),pin(pins.ledger));
 eq("overlay_api_pin",pin(overlay.api),pin(pins.api));eq("overlay_index_pin",pin(overlay.index),pin(pins.index));
 for(const [field,key] of [["registry","registry"],["consumption","ledger"],["canonical_record","record"],["adoption","adoption"]])eq("overlay_authority."+field,pin(overlay[field]),pin(pins[key]));
 let declCount=0,unchangedCount=0,auditCount=0;
 for(const s of api.subjects){
  const n=s.original60_index,b=inv.subjects.find(x=>x.index===n),f=failure.failures.find(x=>x.index===n),sel=selection.subjects.find(x=>x.index===n),d=record.dispositions.find(x=>x.index===n);
  const before=b.before.raw,after=b.after.raw,label="subject."+n;
  eq(label+".module",s.module,b.module);eq(label+".old_identity",id(before),pin(s.original_source));eq(label+".new_identity",id(after),pin(s.source));
  eq(label+".inverse_old_identity",id(before),pin(b.before.identity));eq(label+".inverse_new_identity",id(after),pin(b.after.identity));
  eq(label+".api_new_body",s.full_source,after);eq(label+".remote_new_body",remotes[n],after);
  eq(label+".original_evidence_body",before,f.records["SOURCE.lean.txt"].raw);
  eq(label+".original_selection",pin(sel.source),pin(s.original_source));eq(label+".original_selection_module",sel.module,s.module);
  eq(label+".original_record",pin(d.source),pin(s.original_source));eq(label+".original_disposition",d.classification,"CONSUMED_COMPLETE_REJECTED");
  eq(label+".original_invocations",d.invocations,1);eq(label+".original_exit",d.exit_code,1);eq(label+".original_reentry",d.source_reentry_allowed,false);
  check(label+".original_consumed",consumed.has(s.original_source.git_blob));check(label+".successor_unconsumed",!consumed.has(s.source.git_blob));check(label+".successor_not_accepted",!rmap.has(s.module));
  eq(label+".one_forward_region",b.operations.length,1);eq(label+".one_inverse_region",b.reverse_operations.length,1);
  let patched=before;
  for(const [j,o] of b.operations.entries()){eq(label+".operation."+j+".old_span",patched.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);patched=patched.slice(0,o.offset_utf16)+o.insert+patched.slice(o.offset_utf16+o.remove.length);}
  eq(label+".whole_forward",patched,after);
  let reverted=after;
  for(const [j,o] of b.reverse_operations.entries()){eq(label+".inverse."+j+".new_span",reverted.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);reverted=reverted.slice(0,o.offset_utf16)+o.insert+reverted.slice(o.offset_utf16+o.remove.length);}
  eq(label+".whole_reverse",reverted,before);
  const oldDecl=H.parseLeanText(before,s.module,s.original_source),newDecl=H.parseLeanText(after,s.module,s.source);
  eq(label+".declaration_count",newDecl.length,oldDecl.length);
  eq(label+".comparison_count",s.declaration_comparison.length,newDecl.length);
  const changed=[];
  for(let j=0;j<newDecl.length;j++){
   const x=oldDecl[j],y=newDecl[j],c=s.declaration_comparison[j],a=api.own_declarations.find(z=>z.module===s.module&&z.name===y.name),p=label+".declaration."+y.name;
   eq(p+".name",y.name,x.name);eq(p+".kind",y.kind,x.kind);eq(p+".visibility",y.visibility,x.visibility);eq(p+".type",y.full_type,x.full_type);
   eq(p+".comparison_name",c.name,y.name);eq(p+".comparison_old_type",c.old_type,x.full_type);eq(p+".comparison_new_type",c.current_type,y.full_type);
   eq(p+".comparison_old_body",c.old_declaration.trimEnd(),x.full_declaration.trimEnd());eq(p+".comparison_new_body",c.current_declaration.trimEnd(),y.full_declaration.trimEnd());eq(p+".exact_old_source_slice",before.slice(x.source_start_utf16,x.source_start_utf16+c.old_declaration.length),c.old_declaration);eq(p+".exact_new_source_slice",after.slice(y.source_start_utf16,y.source_start_utf16+c.current_declaration.length),c.current_declaration);
   eq(p+".comparison_type_flag",c.type_equal,true);eq(p+".comparison_body_flag",c.body_equal,x.full_declaration===y.full_declaration);
   check(p+".own_record_present",!!a);if(a){eq(p+".own_body",a.full_declaration.trimEnd(),y.full_declaration.trimEnd());eq(p+".own_type",a.full_type,y.full_type);eq(p+".own_source",pin(a.source),pin(s.source));}
   if(x.full_declaration!==y.full_declaration)changed.push(y.name);else unchangedCount++;
   declCount++;
  }
  eq(label+".only_measured_declaration",changed,[b.measured_theorem]);
  for(const [name,extract,declared] of [["imports",imports,s.imports],["options",options,s.options],["literal_audits",audits,s.literal_ordered_audits]]){
   eq(label+"."+name+".preserved",extract(before),extract(after));eq(label+"."+name+".declared",extract(after),declared);
  }
  eq(label+".literal_audits_inverse",audits(after),b.literal_ordered_audits);eq(label+".ordered_audits_inverse",s.audits,b.ordered_audits);
  eq(label+".ordered_audits_original",s.audits,f.audits);eq(label+".original_selection_audits",s.audits,sel.audits);auditCount+=s.audits.length;
  for(const o of b.operations)check(label+".no_new_trust_bypass",!/\b(sorry|admit|unsafe|native_decide)\b/.test(o.insert));
  const evidenceMap={"STDOUT.txt":"stdout","STDERR.txt":"stderr","RECEIPT.json":"receipt","SOURCE_CONSUMED.json":"consumed_marker"};
  for(const [path,key] of Object.entries(evidenceMap)){
   const x=b[key],original=f.records[path];
   eq(label+"."+key+".identity",id(x.raw),pin(x.identity));eq(label+"."+key+".original_raw",x.raw,original.raw);
   eq(label+"."+key+".original_pin",pin(x.identity),pin(original.identity));eq(label+"."+key+".canonical_file",pin(x.identity),pin(d.files[path]));
   eq(label+"."+key+".api_pin",pin(s.evidence[key]),pin(x.identity));
  }
  const rr=JSON.parse(b.receipt.raw),mm=JSON.parse(b.consumed_marker.raw);
  eq(label+".receipt_parsed",rr,b.receipt.parsed);eq(label+".marker_parsed",mm,b.consumed_marker.parsed);
  eq(label+".receipt_status",rr.status,"REJECTED");eq(label+".receipt_source",pin(rr.source),pin(s.original_source));eq(label+".receipt_provider_invocations",rr.accepted_provider_invocations,0);
  eq(label+".receipt_invocations",rr.original_invocations,1);eq(label+".receipt_adoptable",rr.adoptable_object,false);
  eq(label+".limits",rr.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200});
  eq(label+".marker_status",mm.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq(label+".marker_reentry",mm.reentry_allowed,false);eq(label+".marker_source",pin(mm.target.source),pin(s.original_source));
  eq(label+".marker_module",mm.target.module,s.module);eq(label+".marker_index",mm.target.index,n);
  check(label+".measured_diagnostic_present",b.stdout.raw.includes(n===18?"omega could not prove":n===38?"type mismatch":"change"));
  check(label+".rejected_audit_retained",b.stdout.raw.includes("sorryAx"));
 }
 eq("total_declared_headers",declCount,66);eq("total_other_bodies",unchangedCount,63);eq("total_audits",auditCount,46);
 for(const w of api.whole_sources){
  const name="whole."+w.module;eq(name+".identity",id(w.full_source),pin(w.source));eq(name+".imports",imports(w.full_source),w.imports);
  const authority=own.get(w.module)||rmap.get(w.module);check(name+".authority_present",!!authority);if(authority)eq(name+".source_authority",pin(w.source),pin(authority.source));
 }
 eq("whole_source_count",api.whole_sources.length,59);eq("whole_source_bytes",api.whole_sources.reduce((n,x)=>n+unescape(encodeURIComponent(x.full_source)).length,0),403163);
 for(const [group,rows] of [["own",api.own_declarations],["direct",api.direct_definition_contracts]]){
  for(const x of rows){
   const w=whole.get(x.module),name=group+"."+x.module+"."+x.name;
   check(name+".whole_present",!!w);if(!w)continue;
   eq(name+".source_pin",pin(x.source),pin(w.source));eq(name+".body_identity",id(x.full_declaration),pin(x.declaration_identity));
   eq(name+".source_offset",w.full_source.slice(x.source_start_utf16,x.source_start_utf16+x.full_declaration.length),x.full_declaration);
   check(name+".type_prefix",x.full_declaration.startsWith(x.full_type));check(name+".type_nonempty",!!x.full_type);
  }
 }
 eq("own_records",api.own_declarations.length,66);eq("direct_records",api.direct_definition_contracts.length,19);
 eq("graph.nodes",nodes.size,99);eq("graph.order_unique",new Set(api.import_graph.order).size,99);
 eq("graph.roots",api.import_graph.roots,api.subjects.map(x=>x.module));
 const project=[],sdk=[];
 for(const n of api.import_graph.nodes){
  const name="node."+n.module,authority=own.get(n.module)||rmap.get(n.module);
  check(name+".authority_present",!!authority);if(authority){eq(name+".source",pin(n.source),pin(authority.source));eq(name+".imports",n.imports,authority.imports);}
  eq(name+".full_body_flag",n.full_source_embedded,whole.has(n.module));
  for(const to of n.imports){const edge={from:n.module,to};if(to.startsWith("P196.")){project.push(edge);check(name+".supplier."+to,nodes.has(to));}else sdk.push(edge);}
 }
 const sortedEdges=xs=>xs.map(x=>x.from+" -> "+x.to).sort();
 eq("graph.project_set",sortedEdges(api.import_graph.project_edges),sortedEdges(project));eq("graph.sdk_set",sortedEdges(api.import_graph.sdk_edges),sortedEdges(sdk));
 eq("graph.project_count",project.length,148);eq("graph.sdk_count",sdk.length,5);
 const pos=new Map(api.import_graph.order.map((x,i)=>[x,i]));
 for(const e of project)check("graph.topology."+e.from+"->"+e.to,pos.get(e.to)<pos.get(e.from));
 const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const p of nodes.get(m).imports)if(p.startsWith("P196."))visit(p);}
 for(const root of api.import_graph.roots)visit(root);
 eq("graph.reachable",reached.size,99);
 eq("historical_accepted_count",api.accepted_provider_boundary.length,95);
 for(const r of api.accepted_provider_boundary){const old=oldmap.get(r.module),cur=rmap.get(r.module),n="historical."+r.module;check(n+".old_present",!!old);check(n+".current_present",!!cur);if(old){eq(n+".old_source",pin(r.source),pin(old.source));eq(n+".old_imports",r.imports,old.imports);eq(n+".old_object",r.object,old.object);eq(n+".old_provider",r.provider,old.provider);}if(cur)eq(n+".current_source",pin(r.source),pin(cur.source));}
 eq("overlay.node_count",overlay.rows.length,99);eq("overlay.external_accepted_count",overlay.counts.accepted_external,96);eq("overlay.pending_external",overlay.counts.pending_external,0);eq("overlay.fresh_count",overlay.counts.fresh_own,3);
 for(const r of overlay.rows){const n=nodes.get(r.module),ownRow=own.get(r.module),reg=rmap.get(r.module);check("overlay."+r.module+".node",!!n);if(n)eq("overlay."+r.module+".source",pin(r.source),pin(n.source));if(ownRow)check("overlay."+r.module+".fresh",r.current_status.includes("FRESH")||r.current_status.includes("REPAIR"));else{check("overlay."+r.module+".accepted",r.current_status.startsWith("ACCEPTED1053"));check("overlay."+r.module+".registry",!!reg);if(reg)eq("overlay."+r.module+".registry_source",pin(r.source),pin(reg.source));}}
 eq("overlay.newly_accepted_dependency",overlay.newly_accepted_dependency,rmap.get("P196.W20ScalarT240.Terminal2ElevenNineLowEightSeventhAlgebra"));
 const s18=api.subjects.find(x=>x.original60_index===18).full_source,s38=api.subjects.find(x=>x.original60_index===38).full_source,s49=api.subjects.find(x=>x.original60_index===49).full_source;
 check("repair18.image_only_simp",s18.includes("simp only [hleft,hright] at image <;> omega"));check("repair18.no_whole_context_simp_in_repaired_theorem",!api.own_declarations.find(x=>x.module===api.subjects[0].module&&x.name==="eighth52_ports").full_declaration.includes("simp_all only [hleft,hright]"));
 check("repair38.explicit_literal_zero",s38.includes("have low : (9+1)%10=0 := rfl\n    simpa only [low,rem,Nat.zero_add] using simage"));
 check("repair49.explicit_literal_zero",s49.includes("have low : (9+1)%10=0 := rfl\n    rw [low,Nat.zero_add] at vimage"));
 return {schema:"P196_FRONTIER_INDEPENDENT_SEMANTIC60_ALGEBRA_REPAIR_TEXT_CHECKS_V1",execution_scope:"TEXT_HASH_INTERFACE_AND_CUSTODY_ONLY",counts:{checks:checks.length,findings:failures.length,headers:declCount,other_bodies:unchangedCount,audits:auditCount,whole_sources:59,direct_contracts:19,graph_modules:99,current_accepted_external:96,pending_external:0},checks,findings:failures};
}

// Input: immutable API, inverse, source/evidence bytes, and exact canonical registries.
// Output: text/hash/interface checks only. This checker never invokes Lean or any source/certificate.

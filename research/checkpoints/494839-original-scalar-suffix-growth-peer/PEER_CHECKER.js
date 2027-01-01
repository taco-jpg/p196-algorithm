function checkScalarSuffixPacket(d,H){
 const records=[];const ck=(topic,pass)=>records.push({index:records.length,topic,pass:!!pass});const eq=(a,b)=>H.equal(a,b);
 const ex=function(raw,declaredName){
 const esc=declaredName.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:@\\[[^\\n]*\\][ \\t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\\s+)*(?:theorem|def|structure|inductive|abbrev|axiom)\\s+"+esc+"(?=[\\s{(:])","gm");
 const m=re.exec(raw);if(!m)throw Error("declaration not found "+declaredName);
 let start=m.index;
 const prev=raw.slice(0,start),attrStart=prev.lastIndexOf("\n@[")+1;
 if(attrStart>0){const a=prev.slice(attrStart);let d=0,ended=-1,str=false;for(let i=1;i<a.length;i++){if(a[i]==='"'&&a[i-1]!=="\\"){str=!str;continue;}if(str)continue;if(a[i]==="[")d++;if(a[i]==="]"){d--;if(d===0){ended=i+1;break;}}}if(ended>0&&a.slice(ended).trim()==="")start=attrStart;}
 const rest=raw.slice(m.index+m[0].length);
 const bound=/\n(?:\/-|@\[|#print|end(?:\s|$)|namespace\s|section(?:\s|$)|(?:@\[[^\n]*\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|def|structure|inductive|abbrev|axiom|instance|class|opaque)\b)/.exec(rest);
 let end=bound?m.index+m[0].length+bound.index:raw.length;
 while(end>start&&/\s/.test(raw[end-1]))end--;
 const declaration=raw.slice(start,end);
 let depth=0,str=false,sep=-1;for(let i=0;i<declaration.length;i++){const ch=declaration[i];if(ch==='"'&&declaration[i-1]!=="\\"){str=!str;continue;}if(str)continue;if("([{".includes(ch))depth++;if(")]}".includes(ch))depth--;if(depth===0){if(declaration.slice(i,i+2)===":="){sep=i;break;}if(/\s/.test(declaration[i-1]||" ")&&declaration.slice(i,i+5)==="where"&&!/[A-Za-z0-9_]/.test(declaration[i+5]||"")){sep=i;break;}if(ch==="|"&&(i===0||/[\n ]/.test(declaration[i-1]))){sep=i;break;}}}
 if(sep<0)throw Error("header boundary "+declaredName);
 const header=declaration.slice(0,sep).trimEnd();
 return{source_start_utf16:start,source_end_utf16:end,source_start_byte:H.textPin(raw.slice(0,start)).bytes,source_end_byte:H.textPin(raw.slice(0,end)).bytes,full_header:header,full_declaration:declaration,header_identity:H.textPin(header),declaration_identity:H.textPin(declaration)};
};
 const src=d.source.raw,drv=d.driver.raw,a=d.API;
 const norm=s=>s.replace(/\s+/g," ").trim();
 ck("source whole identity",eq(H.textPin(src),d.source.pin));
 ck("driver whole identity",eq(H.textPin(drv),d.driver.pin));
 ck("API subject exact",eq(a.subject.source,d.source.pin)&&eq(a.subject.driver,d.driver.pin));
 ck("API whole source and driver",a.subject.full_source_utf8===src&&a.subject.full_driver_utf8===drv&&a.complete_public_type_driver.full_driver_utf8===drv&&eq(a.complete_public_type_driver.source,d.driver.pin)&&a.complete_public_type_driver.type_count===1&&a.complete_public_type_driver.audit_count===1);
 ck("source packet literal",d.packet.full_source_utf8===src&&d.packet.full_driver_utf8===drv&&eq(d.packet.source,d.source.pin)&&eq(d.packet.driver,d.driver.pin));
 ck("exact direct import",eq([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.OriginalMotifCertificate"]));
 ck("source-only gate",!/^\s*(?:#eval|#reduce|axiom\s)|\b(?:sorry|admit|native_decide)\b/m.test(src.replace(/\/\-[\s\S]*?\-\//g,"")));
 ck("complete declaration packet",d.declarations.full_source_utf8===src&&eq(d.declarations.declarations,a.own_declarations));
 for(const r of a.own_declarations){
  const v=ex(src,r.name);
  ck("own complete declaration "+r.name,r.full_declaration===v.full_declaration);
  ck("own complete header "+r.name,r.full_header===v.full_header);
  ck("own exact extents "+r.name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>r[k]===v[k]));
  ck("own hashes "+r.name,eq(r.declaration_identity,v.declaration_identity)&&eq(r.header_identity,v.header_identity)&&eq(r.source,d.source.pin));
 }
 ck("all seven declarations",a.own_declarations.length===7&&a.own_declarations.filter(r=>r.private).length===6);
 ck("full type packet literal",d.types.full_driver_utf8===drv&&eq(a.public_types,d.types.types)&&d.types.types.length===1);
 const ty=d.types.types[0],pub=a.own_declarations.find(r=>!r.private),v=ex(src,pub.name);
 ck("complete source theorem type",ty.complete_source_type===pub.full_header);
 ck("full imported theorem conclusion",norm(ty.complete_imported_type)===norm(pub.full_header.replace(/^theorem\s+matched_scalar_suffix_can_grow\s*:\s*/,"")));
 ck("whole driver example exact",drv.slice(ty.driver_start_utf16,ty.driver_end_utf16)===ty.complete_imported_example);
 ck("example type and value exact",norm(ty.complete_imported_example)===norm("example : "+ty.complete_imported_type+" := @"+ty.qualified_name));
 ck("full type identities",eq(H.textPin(ty.complete_imported_type),ty.type_identity)&&eq(H.textPin(ty.complete_imported_example),ty.example_identity));
 ck("source type extents exact",["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>ty[k]===v[k]));
 const audits=raw=>[...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 ck("all source/driver/API audits",eq(audits(src),[pub.qualified_name])&&eq(audits(src),audits(drv))&&eq(audits(src),a.ordered_axiom_audits)&&eq(audits(src),d.types.ordered_axiom_audits));
 ck("used project contracts exact",eq(a.direct_defining_contracts,d.contracts.contracts));
 for(const doc of [d.contracts,d.SDK]){
  for(const w of doc.whole_sources)ck("whole supplier identity "+w.module,eq(H.textPin(w.full_source_utf8),w.source));
  for(const r of doc.contracts){
   const w=doc.whole_sources.find(x=>x.module===r.module),label=r.qualified_name||"anonymous instance "+r.index;
   ck("contract source owner "+label,!!w&&eq(w.source,r.source));
   const slice=w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16);
   ck("full contract source slice "+label,slice===r.full_declaration);
   ck("full contract byte positions "+label,H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
   ck("full contract hashes "+label,eq(H.textPin(r.full_header),r.header_identity)&&eq(H.textPin(r.full_declaration),r.declaration_identity));
   if(r.name!==null){const v=ex(w.full_source_utf8,r.name);ck("canonical full declaration "+label,v.full_declaration===r.full_declaration);ck("canonical complete header "+label,v.full_header===r.full_header);}
   else{ck("anonymous instance complete header "+label,r.kind==="instance"&&r.full_header===r.full_declaration.slice(0,r.full_declaration.indexOf(" :=")));ck("anonymous exact instance route "+label,r.visibility==="SOURCE_LOCAL_ANONYMOUS_INSTANCE"&&r.qualified_name===null);}
   if(r.current_qualification){const i=d.providers.providers.findIndex(p=>p.module===r.module);ck("exact current contract scope "+label,i>=0&&eq(r.current_qualification.path,["providers",i])&&eq(r.current_qualification.complete_original_scope,d.providers.providers[i])&&eq(r.current_qualification.authority,d.authority.providers));}
   if(r.official_url)ck("official SDK version "+label,["https://github.com/leanprover/lean4/blob/v4.19.0/src/","https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/"].some(pre=>r.official_url===pre+r.module.replace(/\./g,"/")+".lean"));
  }
 }
 const seen=[];
 for(const n of d.closure.nodes){
  ck("whole closure source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
  ck("literal closure imports "+n.module,eq([...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim()),n.imports));
  for(const m of n.imports.filter(m=>m.startsWith("P196.")))ck("topological dependency "+n.module+" -> "+m,seen.includes(m));
  seen.push(n.module);
  if(n.module===d.module)ck("own source pending "+n.module,n.object===null&&n.qualification===null&&eq(n.source,d.source.pin));
  else{const i=d.providers.providers.findIndex(p=>p.module===n.module),p=d.providers.providers[i];ck("current closure row "+n.module,i>=0&&eq(n.qualification.path,["providers",i])&&eq(n.qualification.complete_original_scope,p));ck("current closure source/object "+n.module,eq(p.source,n.source)&&eq(p.object,n.object));ck("current closure authority "+n.module,eq(n.qualification.authority,d.authority.providers));}
 }
 ck("exact closure order",eq(seen,d.closure.topological_order));
 ck("thirteen qualified plus own",seen.length===14&&d.closure.nodes.filter(n=>n.qualification).length===13);
 for(const r of d.qualification.qualified_parent_rows){const i=d.providers.providers.findIndex(p=>p.module===r.module);ck("qualification exact original row "+r.module,i>=0&&eq(r.path,["providers",i])&&eq(r.complete_original_scope,d.providers.providers[i])&&eq(r.authority,d.authority.providers));}
 ck("qualified subject unchanged",eq(d.qualification.subject.source,d.source.pin)&&eq(d.qualification.subject.driver,d.driver.pin));
 ck("new complete addition",d.addition.before.source===null&&d.addition.before.driver===null&&d.addition.after.full_source_utf8===src&&d.addition.after.full_driver_utf8===drv);
 ck("no literal donor claim",d.reuse.records.length===0&&a.counts.literal_private_reuse===0);
 for(const w of d.reuse.whole_sources)ck("pattern credit whole source "+(w.module||""),eq(H.textPin(w.full_source_utf8),w.source));
 for(const [field,tag,path] of [["complete_declarations","DECLARATIONS",["declarations"]],["used_defining_contracts","CONTRACTS",["contracts"]],["standard_library_contracts","SDK",["contracts"]],["dependency_closure","CLOSURE",["nodes"]]])ck("API exact document "+field,eq(a[field],{document:d.pins[tag],path}));
 for(const [field,tag]of [["full_type_packet","TYPES"],["current_qualification","QUALIFICATION"],["whole_addition","ADDITION"],["literal_reuse","REUSE"],["source_packet","PACKET"]])ck("API exact pin "+field,eq(a[field],field==="full_type_packet"?{document:d.pins[tag],path:["types"]}:d.pins[tag]));
 ck("current authority exact",eq(a.current_authority,d.authority));
 ck("one direct qualified MotifCertificate parent",a.parents.length===1&&a.parents[0].module==="P196.OriginalMotifCertificate"&&eq(a.parents[0].qualification,d.closure.nodes.find(n=>n.module===a.parents[0].module).qualification));
 ck("retained body peer subject",eq(d.bodyReview.source,d.source.pin)&&eq(d.bodyReview.driver,d.driver.pin)&&d.bodyReview.comparisons===53&&d.bodyReview.findings.length===0);
 ck("no subject execution",a.native_invocations===0&&a.source_compiler_invocations===0&&a.imported_driver_invocations===0&&a.grid_evaluations===0&&a.original_endpoint_requests===0&&a.ref_mutations===0);
 return{schema:"P196_SCALAR_SUFFIX_COMPLETE_PEER_CHECKS_V1",status:records.every(r=>r.pass)?"CLOSED":"FINDINGS",comparisons:records.length,records,findings:records.filter(r=>!r.pass),execution:{source:0,driver:0,native:0,grid:0,refs:0,original_endpoints:0}};
}

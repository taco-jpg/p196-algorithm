function runNormalizedCarryChecks(d,H) {
 const records=[]; const ck=(topic,pass)=>records.push({index:records.length,topic,pass:!!pass}); const eq=(a,b)=>H.equal(a,b);
 const baseEx=(function(raw,declaredName){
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
});
 const ex=(raw,name)=>{
  const v=baseEx(raw,name);
  if(/^(?:private\s+)?theorem\b/.test(v.full_declaration) &&
     v.full_declaration.includes("\n    let ")){
   const j=v.full_declaration.indexOf(" := by");
   if(j<0)throw Error("let-type header boundary "+name);
   const header=v.full_declaration.slice(0,j);
   return {...v,full_header:header,header_identity:H.textPin(header)};
  }
  return v;
 };
 const src=d.source.raw,drv=d.driver.raw;
 ck("exact full source identity",eq(H.textPin(src),d.source.pin));
 ck("exact full imported driver identity",eq(H.textPin(drv),d.driver.pin));
 ck("source packet source literal",d.sourcePacket.full_source_utf8===src&&eq(d.sourcePacket.source,d.source.pin));
 ck("source packet driver literal",d.sourcePacket.complete_public_type_driver===drv&&eq(d.sourcePacket.driver,d.driver.pin));
 ck("exact CycleCarry and RightPadding direct imports",eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.OriginalMotifCycleCarry","P196.OriginalMotifRightPadding"]));
 ck("no source evaluator or admitted placeholder",!/^\s*(?:#eval|#reduce|axiom\s)|\b(?:sorry|admit|native_decide)\b/m.test(src.replace(/\/\-[\s\S]*?\-\//g,"")));
 for(const r of d.declarations.declarations){
  const v=ex(src,r.name);
  ck("whole own declaration "+r.name,r.full_declaration===v.full_declaration);
  ck("complete own header "+r.name,r.full_header===v.full_header);
  ck("own exact source "+r.name,eq(r.source,d.source.pin));
  ck("own full extents "+r.name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>r[k]===v[k]));
  ck("own declaration/header identities "+r.name,eq(r.header_identity,v.header_identity)&&eq(r.declaration_identity,v.declaration_identity));
 }
 const publics=d.declarations.declarations.filter(r=>!r.private);
 function importedType(r){let s=r.full_header.replace(/^(?:theorem|def)\s+[^\s{(:]+/,"").trim();let dep=0,pos=-1;for(let i=0;i<s.length;i++){if("({[".includes(s[i]))dep++;if(")}]".includes(s[i]))dep--;if(dep===0&&s[i]===":"){pos=i;break;}}if(pos<0)throw Error("type separator");const bind=s.slice(0,pos).trim(),body=s.slice(pos+1).trim();return bind?"∀ "+bind+", "+body:body;}
 const norm=s=>s.replace(/\s+/g," ").trim();
 for(const r of d.types.types){
  const p=publics.find(p=>p.name===r.name),v=ex(src,r.name);
  ck("public source header "+r.name,r.complete_source_type===p.full_header);
  ck("full quantified imported type "+r.name,norm(r.complete_imported_type)===norm(importedType(p)));
  ck("whole example byte slice "+r.name,drv.slice(r.driver_start_utf16,r.driver_end_utf16)===r.complete_imported_example);
  ck("whole example exact identity "+r.name,eq(H.textPin(r.complete_imported_example),r.example_identity)&&eq(H.textPin(r.complete_imported_type),r.type_identity));
  ck("source declaration extents "+r.name,r.source_start_utf16===v.source_start_utf16&&r.source_end_utf16===v.source_end_utf16);
  ck("driver byte extents "+r.name,H.textPin(drv.slice(0,r.driver_start_utf16)).bytes===r.driver_start_byte&&H.textPin(drv.slice(0,r.driver_end_utf16)).bytes===r.driver_end_byte);
  ck("example applies own public name "+r.name,r.complete_imported_example.slice(r.complete_imported_example.lastIndexOf(":=")+2).trim().replace(/^@/,"")===r.qualified_name);
 }
 const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 ck("all source/driver audits exact",eq(audits(src),audits(drv))&&eq(audits(src),publics.map(p=>p.qualified_name)));
 ck("all three complete types and audits present",publics.length===3&&d.types.types.length===3&&audits(src).length===3);
 for(const doc of [d.contracts,d.SDK]){
  for(const w of doc.whole_sources)ck("whole defining source "+w.module,eq(H.textPin(w.full_source_utf8),w.source));
  for(const r of doc.contracts){
   const w=doc.whole_sources.find(w=>w.module===r.module),v=ex(w.full_source_utf8,r.name);
   ck("defining owner "+r.qualified_name,eq(w.source,r.source));
   ck("complete declaration literal "+r.qualified_name,r.full_declaration===v.full_declaration);
   ck("complete header literal "+r.qualified_name,r.full_header===v.full_header);
   ck("complete extents "+r.qualified_name,["source_start_utf16","source_end_utf16","source_start_byte","source_end_byte"].every(k=>r[k]===v[k]));
   ck("complete declaration hashes "+r.qualified_name,eq(r.header_identity,v.header_identity)&&eq(r.declaration_identity,v.declaration_identity));
   if(r.current_qualification){const i=d.providers.providers.findIndex(x=>x.module===r.module);ck("contract exact current owner "+r.qualified_name,i>=0&&eq(r.current_qualification.path,["providers",i])&&eq(r.current_qualification.complete_original_scope,d.providers.providers[i]));}
   if(r.pending_parent)ck("closed-source contract owner "+r.qualified_name,eq(r.pending_parent.source,d.paddingAPI.subject.source)&&eq(r.pending_parent.driver,d.paddingAPI.subject.driver)&&eq(r.pending_parent.API,d.paddingAPIpin)&&eq(r.pending_parent.source_peer,d.paddingPeerPin)&&r.current_qualification===null);
   if(r.official_url)ck("exact SDK release "+r.qualified_name,["https://github.com/leanprover/lean4/blob/v4.19.0/src/","https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/"].some(prefix=>r.official_url===prefix+r.module.replace(/\./g,"/")+".lean"));
  }
 }
 const modules=d.closure.nodes.map(n=>n.module),seen=[];
 for(const n of d.closure.nodes){
  ck("closure whole source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));
  ck("closure imports literal "+n.module,eq([...n.full_source_utf8.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim()),n.imports));
  for(const m of n.imports.filter(x=>x.startsWith("P196.")))ck("topological import "+n.module+" -> "+m,seen.includes(m));
  seen.push(n.module);
  if(n.module===d.module){ck("own remains uncompiled",n.object===null&&n.qualification===null&&eq(n.source,d.source.pin));}
  else if(n.module==="P196.OriginalMotifRightPadding"){
   ck("closed pending RightPadding source",eq(n.source,d.paddingAPI.subject.source)&&eq(n.driver,d.paddingAPI.subject.driver)&&eq(n.API,d.paddingAPIpin));
   ck("closed pending RightPadding peer",eq(n.source_peer,d.paddingPeerPin)&&eq(d.paddingPeer.subject.source,n.source)&&eq(d.paddingPeer.subject.driver,n.driver)&&eq(d.paddingPeer.subject.API,n.API)&&d.paddingPeer.findings.length===0);
   ck("RightPadding native status retained",n.object===null&&n.qualification===null&&n.status==="PENDING_SOURCE_TYPE_API_PEER_CLOSED");
  }
  else{const i=d.providers.providers.findIndex(p=>p.module===n.module),p=d.providers.providers[i];ck("qualified row locator "+n.module,i>=0&&eq(n.qualification.path,["providers",i]));ck("qualified full original scope "+n.module,eq(n.qualification.complete_original_scope,p));ck("qualified source/object "+n.module,eq(p.source,n.source)&&eq(p.object,n.object));ck("qualified authority "+n.module,eq(n.qualification.authority,d.authority.providers));}
 }
 ck("exact topological module list",eq(modules,d.closure.topological_order));
 ck("exact seventeen qualified parents plus one closed source parent",d.closure.nodes.length===19&&d.closure.nodes.filter(n=>n.qualification).length===17);
 for(const r of d.reuse.rows){
  const w=d.reuse.whole_donor_sources.find(w=>w.module===r.donor_module),a=ex(src,r.name),b=ex(w.full_source_utf8,r.name),i=d.providers.providers.findIndex(p=>p.module===r.donor_module);
  ck("whole donor identity "+r.name,eq(H.textPin(w.full_source_utf8),r.donor_source));
  ck("literal credited local adapter "+r.name,a.full_declaration===b.full_declaration);
  ck("complete donor/subject extents "+r.name,eq(a,r.current_extent)&&eq(b,r.donor_extent));
  ck("qualified donor locator "+r.name,i>=0&&eq(r.current_donor_qualification.path,["providers",i])&&eq(r.current_donor_qualification.complete_original_scope,d.providers.providers[i]));
 }
 ck("all three literal private adapters",d.reuse.rows.length===3);
 for(const n of d.qualification.qualified_parent_rows){const i=d.providers.providers.findIndex(p=>p.module===n.module);ck("qualification adjunct exact "+n.module,i>=0&&eq(n.path,["providers",i])&&eq(n.complete_original_scope,d.providers.providers[i]));}
 ck("all eight own declarations",d.declarations.declarations.length===8&&d.declarations.declarations.filter(r=>r.private).length===5);
 ck("all seventeen public imported contracts",d.contracts.contracts.length===17&&d.contracts.contracts.every(r=>!r.private));
 ck("all twenty SDK contracts",d.SDK.contracts.length===20&&d.SDK.whole_sources.length===9);
 ck("complete source addition",d.addition.full_source_utf8===src&&d.addition.full_driver_utf8===drv&&eq(d.addition.after.source,d.source.pin)&&eq(d.addition.after.driver,d.driver.pin));
 ck("one exact pending source row",d.qualification.pending_parent_rows.length===1&&eq(d.qualification.pending_parent_rows[0].source,d.paddingAPI.subject.source)&&eq(d.qualification.pending_parent_rows[0].source_peer,d.paddingPeerPin));
 ck("driver history preserved",eq(d.sourcePacket.pre_entry_driver_history,d.driverInversePin)&&eq(d.addition.driver_preentry_history,d.driverInversePin));
 return {schema:"P196_NORMALIZED_CARRY_STATIC_CHECKS_V1",status:records.every(r=>r.pass)?"CLOSED":"FINDINGS",comparisons:records.length,findings:records.filter(r=>!r.pass),records,execution:{source:0,driver:0,native:0,original_endpoints:0,refs:0}};
}

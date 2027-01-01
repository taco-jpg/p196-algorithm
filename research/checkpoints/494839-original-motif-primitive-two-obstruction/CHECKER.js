function checkPrimitiveTwoPacket(d,H) {
 const results=[], check=(name,ok)=>results.push({name,ok:!!ok});
 const same=(a,b)=>H.equal(a,b), norm=s=>s.replace(/\s+/g,"");
 check("whole source identity",same(H.textPin(d.source.raw),d.source.pin));
 check("whole driver identity",same(H.textPin(d.driver.raw),d.driver.pin));
 check("five declarations",d.declarations.length===5);
 check("two public declarations",d.declarations.filter(x=>!x.private).length===2);
 check("three private finite-carrier declarations",d.declarations.filter(x=>x.private).length===3);
 check("no proof placeholders",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/gm.test(d.source.raw));
 check("exact source import sequence",same([...d.source.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),d.imports));
 check("exact single driver import",same([...d.driver.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),[d.module]));
 const sourceAudits=[...d.source.raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 const driverAudits=[...d.driver.raw.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
 check("ordered full source audits",same(sourceAudits,d.types.map(x=>x.qualified_name)));
 check("ordered full driver audits",same(sourceAudits,driverAudits));
 for(const r of d.declarations){
  check(r.name+" exact source extent",d.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  check(r.name+" full header prefix",r.full_declaration.startsWith(r.full_header));
  check(r.name+" full header identity",same(H.textPin(r.full_header),r.header_identity));
  check(r.name+" full declaration identity",same(H.textPin(r.full_declaration),r.declaration_identity));
  check(r.name+" exact UTF8 start",H.textPin(d.source.raw.slice(0,r.source_start_utf16)).bytes===r.source_start_byte);
  check(r.name+" exact UTF8 end",H.textPin(d.source.raw.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
 }
 for(const r of d.types){
  const decl=d.declarations.find(x=>x.qualified_name===r.qualified_name);
  check(r.name+" source header",r.complete_source_type===decl.full_header);
  check(r.name+" complete driver example",d.driver.raw.slice(r.driver_start_utf16,r.driver_end_utf16)===r.complete_imported_example);
  check(r.name+" example identity",same(H.textPin(r.complete_imported_example),r.example_identity));
  check(r.name+" type identity",same(H.textPin(r.complete_imported_type),r.type_identity));
  check(r.name+" literal theorem RHS",r.complete_imported_example.slice(r.complete_imported_example.lastIndexOf(":=")+2).trim()===r.qualified_name);
  const rest=decl.full_header.replace(/^theorem\s+[A-Za-z0-9_']+/,"").trim();
  let level=0,split=-1;for(let i=0;i<rest.length;i++){if("([{".includes(rest[i]))level++;else if(")]}".includes(rest[i]))level--;else if(rest[i]===":"&&level===0){split=i;break;}}
  check(r.name+" complete quantified type",split>=0&&norm(r.complete_imported_type)===norm("∀ "+rest.slice(0,split).trim()+", "+rest.slice(split+1).trim()));
 }
 for(const kind of ["project","SDK"]){
  const packet=d[kind],owners=packet.whole_sources;
  for(const s of owners)check(kind+" whole owner "+s.module,same(H.textPin(s.full_source_utf8),s.source));
  for(const r of packet.contracts){
   const s=owners.find(x=>x.module===r.module);
   check(kind+" "+r.qualified_name+" exact owner",!!s&&same(r.source,s.source));
   check(kind+" "+r.qualified_name+" complete source slice",!!s&&s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
   check(kind+" "+r.qualified_name+" complete header",r.full_declaration.startsWith(r.full_header));
   check(kind+" "+r.qualified_name+" header hash",same(H.textPin(r.full_header),r.header_identity));
   check(kind+" "+r.qualified_name+" declaration hash",same(H.textPin(r.full_declaration),r.declaration_identity));
   if(kind==="project")check(kind+" "+r.qualified_name+" exported visibility",r.private===false&&r.visibility==="public");
  }
 }
 const seen=new Set(),current=d.providers.providers;
 for(const [i,n] of d.closure.nodes.entries()){
  check("closure unique "+n.module,!seen.has(n.module));seen.add(n.module);
  check("closure position "+n.module,n.index===i&&d.closure.topological_order[i]===n.module);
  check("closure whole source "+n.module,same(H.textPin(n.full_source_utf8),n.source));
  check("closure literal imports "+n.module,same([...n.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),n.imports));
  if(n.status==="QUALIFIED_CURRENT159"){
   const index=current.findIndex(x=>x.module===n.module),r=current[index];
   check("current locator "+n.module,index>=0&&same(n.qualification.path,["providers",index]));
   check("current source "+n.module,!!r&&same(n.source,r.source));
   check("current object "+n.module,!!r&&same(n.object,r.object));
   check("complete qualification "+n.module,!!r&&same(n.qualification.complete_original_scope,r));
  }else check("uncompiled subject has no object "+n.module,!n.object);
 }
 check("qualified count40",d.closure.nodes.filter(x=>x.status==="QUALIFIED_CURRENT159").length===40);
 check("pending parent count1",d.closure.nodes.filter(x=>x.status==="PENDING_REVIEWED_SOURCE_ONLY_PARENT").length===1);
 check("own source exact",same(d.closure.nodes.at(-1).source,d.source.pin));
 for(const edge of d.closure.edges){
  const from=d.closure.nodes.findIndex(x=>x.module===edge.from),to=d.closure.nodes.findIndex(x=>x.module===edge.to);
  check("import topology "+edge.from+" -> "+edge.to,0<=to&&to<from&&d.closure.nodes[from].imports.includes(edge.to));
 }
 for(const edge of d.closure.standard_edges)check("official boundary "+edge.from+" -> "+edge.to,!edge.to.startsWith("P196.")&&d.closure.nodes.find(x=>x.module===edge.from).imports.includes(edge.to));
 for(const file of d.addition.files){
  check("whole addition before "+file.path,file.before_utf8===""&&same(H.textPin(""),file.before));
  check("whole addition after "+file.path,same(H.textPin(file.after_utf8),file.after));
  check("whole addition inverse "+file.path,file.inverse_after_to_before==="");
 }
 return {schema:"P196_PRIMITIVE_TWO_AUTHOR_CHECKS_V1",comparisons:results.length,findings:results.filter(x=>!x.ok),results,execution:"Pure UTF8, declaration, full-type, source-owner, graph and immutable qualification comparisons only. No Lean/source/native/helper evaluation."};
}

function checkRightCapBalance(I,H,T) {
 const checks=[], ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const S=I.source,D=I.driver,C=I.closure;
 ck("whole source identity",pinEq(H.textPin(S),I.source_pin));
 ck("whole driver identity",pinEq(H.textPin(D),I.driver_pin));
 ck("own source and driver forbidden-token gate",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S.replace(/^#print axioms .*$/gm,""))&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(D.replace(/^#print axioms .*$/gm,"")));
 ck("six public types",I.types.types.length===6);
 ck("eleven complete declarations",I.declarations.declarations.length===11);
 for(const r of I.declarations.declarations){
   ck(r.name+" whole declaration extent",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
   ck(r.name+" complete header prefix",r.full_declaration.startsWith(r.full_header));
   ck(r.name+" header hash",pinEq(H.textPin(r.full_header),r.header_identity));
   ck(r.name+" declaration hash",pinEq(H.textPin(r.full_declaration),r.declaration_identity));
   ck(r.name+" source byte extents",H.textPin(S.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(S.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
 }
 for(const r of I.types.types){
   const own=I.declarations.declarations.find(d=>d.qualified_name===r.qualified_name);
   ck(r.qualified_name+" complete source header",!!own&&!own.private&&own.full_header===r.full_source_header);
   ck(r.qualified_name+" complete Pi type",T.typeFromHeader(own.full_header)===r.full_public_type);
   ck(r.qualified_name+" exact imported example",D.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
   ck(r.qualified_name+" exact explicit theorem reference",r.full_imported_example==="example : "+r.full_public_type+" :=\n  @"+r.qualified_name);
   ck(r.qualified_name+" type identity",pinEq(H.textPin(r.full_public_type),r.type_identity));
   ck(r.qualified_name+" example identity",pinEq(H.textPin(r.full_imported_example),r.example_identity));
 }
 const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 ck("source complete ordered audit list",eq(audits(S),I.types.ordered_qualified_audits));
 ck("driver complete ordered audit list",eq(audits(D),I.types.ordered_qualified_audits));
 ck("all public theorem audits present",eq(I.declarations.declarations.filter(r=>!r.private&&r.kind==="theorem").map(r=>r.qualified_name),audits(S)));
 for(const doc of I.addition.documents){
   ck(doc.name+" whole before",pinEq(H.textPin(doc.before.utf8),doc.before.pin));
   ck(doc.name+" whole after",pinEq(H.textPin(doc.after.utf8),doc.after.pin));
   const f=doc.forward,b=doc.inverse;
   ck(doc.name+" forward addition",doc.before.utf8.slice(0,f.at_utf16)+f.insert_utf8+doc.before.utf8.slice(f.at_utf16+f.remove_utf8.length)===doc.after.utf8);
   ck(doc.name+" inverse removal",doc.after.utf8.slice(0,b.at_utf16)+b.insert_utf8+doc.after.utf8.slice(b.at_utf16+b.remove_utf8.length)===doc.before.utf8);
 }
 for(const [label,doc,ownerField]of [["project",I.contracts,"whole_suppliers"],["SDK",I.standard,"whole_sources"]]){
   for(const w of doc[ownerField])ck(label+" "+w.module+" whole source",pinEq(H.textPin(w.full_source_utf8),w.source));
   for(const r of doc.contracts){
     const w=doc[ownerField].find(w=>w.module===r.module);
     ck(r.qualified_name+" whole defining source",!!w&&pinEq(w.source,r.source));
     ck(r.qualified_name+" declaration extent",w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
     ck(r.qualified_name+" full header prefix",r.full_declaration.startsWith(r.full_header));
     ck(r.qualified_name+" declaration hash",pinEq(H.textPin(r.full_declaration),r.declaration_identity));
     ck(r.qualified_name+" header hash",pinEq(H.textPin(r.full_header),r.header_identity));
     ck(r.qualified_name+" exact byte extents",H.textPin(w.full_source_utf8.slice(0,r.source_start_utf16)).bytes===r.source_start_byte&&H.textPin(w.full_source_utf8.slice(0,r.source_end_utf16)).bytes===r.source_end_byte);
   }
 }
 ck("current138 and current1044 exact",I.providers.providers.length===138&&I.context.count===1044);
 const seen=new Set();
 for(const node of C.nodes){
   ck(node.module+" exact source",pinEq(H.textPin(node.full_source_utf8),node.source));
   for(const dep of node.imports.filter(m=>m.startsWith("P196.")))ck(node.module+" prior import "+dep,seen.has(dep));
   if(node.object){
     const i=node.qualification.path[1],p=I.providers.providers[i];
     ck(node.module+" exact current provider source",p?.module===node.module&&pinEq(p.source,node.source));
     ck(node.module+" exact current provider object",pinEq(p.object,node.object));
   }else{
     ck(node.module+" no consumed source identity",!I.context.excluded_source_ids.includes(node.source.git_blob));
     ck(node.module+" pending source explicitly unqualified",/PENDING|UNCOMPILED|FINDING_OPEN/.test(node.status));
   }
   seen.add(node.module);
 }
 ck("17-module closure",C.nodes.length===17);
 ck("16 admitted parents",C.nodes.filter(n=>n.object).length===16);
 ck("no pending imported parents",C.nodes.filter(n=>!n.object&&n.module!==C.root).length===0);

 const pending=C.nodes.filter(n=>!n.object&&n.module!==C.root);
 for(const node of pending){
  const ap=I.parent_APIs.find(r=>r.value.subject.module===node.module);
  const rp=I.parent_peers.find(r=>r.value.subject.source.git_blob===node.source.git_blob);
  ck(node.module+" complete parent API",ap&&pinEq(H.textPin(ap.raw),node.API)&&ap.value.whole_source_utf8===node.full_source_utf8);
  ck(node.module+" closed peer pin",rp&&pinEq(H.textPin(rp.raw),node.peer));
  ck(node.module+" exact peer source",pinEq(rp?.value.subject.source,node.source));
  ck(node.module+" exact peer driver",pinEq(rp?.value.subject.driver,node.driver));
  ck(node.module+" exact peer API",pinEq(rp?.value.subject.API,node.API));
  ck(node.module+" closed native-pending status",rp?.value.status==="COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING"&&rp.value.findings.length===0);
 }

 for(const node of C.nodes.filter(n=>n.object)){
   const i=node.qualification.path[1];
   ck(node.module+" complete original provider scope",eq(node.qualification.complete_original_scope,I.providers.providers[i]));
 }
 for(const r of I.contracts.contracts){
   const p=I.providers.providers[r.current_qualification.path[1]];
   ck(r.qualified_name+" exact adopted defining owner",p?.module===r.module&&pinEq(p.source,r.source));
 }
 for(const d of I.reuse.literal_private_adapters){
   const own=I.declarations.declarations.find(x=>x.name===d.name);
   ck(d.name+" literal accepted private adapter",own.full_declaration===d.full_donor_declaration&&S.slice(d.consumer_start_utf16,d.consumer_end_utf16)===d.full_donor_declaration);
 }
 const headers=I.types.types.map(x=>x.full_public_type);
 ck("three public definitions and three theorem types",I.declarations.declarations.filter(x=>!x.private&&x.kind==="def").length===3&&I.declarations.declarations.filter(x=>!x.private&&x.kind==="theorem").length===3);
 ck("terminal type retains original center and terminal rule",headers[3].includes("(ht : Terminal s c)")&&headers[3].includes("(terminalCenter s c).toList.sum")&&headers[3].includes("18 * terminalCarryCharge s c"));
 ck("suffix type retains original edge and empty bridge",headers[4].includes("(e : MotifEdge a b)")&&headers[4].includes("(hb : e.bridge = [])")&&headers[4].includes("18 * C")&&headers[4].includes("2 * portDelay e.port"));
 ck("returned cycle binds same original gain and port schedules",headers[5].includes("g j = (e j hj).added")&&headers[5].includes("s j = (e j hj).port")&&headers[5].includes("(hreturn : f p = f 0)"));
 ck("returned residue retains all right-cap and port terms",["rightCapMass (f 0)","budgetSum g p","(f 0).motif.sum","(s j).high","(s j).low","portDelay (s j)"].every(s=>headers[5].includes(s)));
 return {schema:"P196_RIGHT_CAP_BALANCE_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,counts:{comparisons:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok).length},qualification_blockers:pending.map(n=>({module:n.module,source:n.source,status:n.status,peer:n.peer})),execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,provider_recompilations:0,original_endpoint_requests:0,ref_mutations:0}};
}
function checkRightCapStackRepair(I,H,T) {
 const full=checkRightCapBalance(I.current,H,T);
 const checks=full.checks.slice(),ck=(name,ok)=>checks.push({name,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const inv=I.inverse,old=I.before.source,now=I.current.source;
 ck("whole rejected source identity",eq(H.textPin(old),inv.before.pin));
 ck("whole corrected source identity",eq(H.textPin(now),inv.after.pin));
 let forward=old,reverse=now;
 for(const r of [...inv.regions].reverse()) {
  ck("exact before region at "+r.before_start_utf16,old.slice(r.before_start_utf16,r.before_end_utf16)===r.before);
  ck("exact after region at "+r.after_start_utf16,now.slice(r.after_start_utf16,r.after_end_utf16)===r.after);
  forward=forward.slice(0,r.before_start_utf16)+r.after+forward.slice(r.before_end_utf16);
  reverse=reverse.slice(0,r.after_start_utf16)+r.before+reverse.slice(r.after_end_utf16);
 }
 ck("whole source forward reconstruction",forward===now);
 ck("whole source reverse reconstruction",reverse===old);
 ck("unchanged driver bytes",I.before.driver===I.current.driver);
 ck("exact unchanged imports",eq(old.match(/^import .*$/gm),now.match(/^import .*$/gm)));
 ck("exact unchanged options",eq(old.match(/^set_option .*$/gm),now.match(/^set_option .*$/gm)));
 const changed=[];
 for(let i=0;i<I.before.declarations.declarations.length;i++){
  const a=I.before.declarations.declarations[i],b=I.current.declarations.declarations[i];
  ck(a.name+" unchanged name",a.name===b.name);
  ck(a.name+" unchanged complete header",a.full_header===b.full_header);
  if(a.full_declaration!==b.full_declaration)changed.push(a.name);
 }
 ck("only three specified proof bodies changed",eq(changed,inv.changed_declarations));
 for(let i=0;i<I.before.types.types.length;i++){
  const a=I.before.types.types[i],b=I.current.types.types[i];
  ck(a.qualified_name+" unchanged complete public type",a.full_public_type===b.full_public_type);
  ck(a.qualified_name+" unchanged imported example",a.full_imported_example===b.full_imported_example);
 }
 ck("literal ordered audits",eq(I.before.types.ordered_qualified_audits,I.current.types.ordered_qualified_audits));
 ck("literal imported provider rows",eq(I.before.closure.nodes.filter(n=>n.object),I.current.closure.nodes.filter(n=>n.object)));
 ck("literal project contract declarations",eq(I.before.contracts.contracts,I.current.contracts.contracts));
 ck("literal standard contracts",eq(I.before.standard,I.current.standard));
 ck("expanding modular simp removed",! /simp(?:a)? only \[[^\]]*Nat\.(?:add|mul)_mod/.test(now));
 ck("bounded variable-factor residue transport present",now.includes("congrArg (fun x : Nat => (g r % 9 * x) % 9) hs"));
 ck("three public definitions and three theorem headers retained",I.current.types.types.length===6);
 ck("saved diagnostic is exact stack abort",I.stderr==="\nStack overflow detected. Aborting.\n");
 return {schema:"P196_RIGHT_CAP_NATIVE15_REPAIR_AUTHOR_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS":"FAIL",checks,counts:{comparisons:checks.length,passed:checks.filter(c=>c.ok).length,findings:checks.filter(c=>!c.ok).length},limits:{static_identity_and_projection_only:true,current_source_uncompiled:true,crash_declaration_not_localized:true},execution:{compiler_invocations:0,native_invocations:0,original_endpoint_calls:0}};
}

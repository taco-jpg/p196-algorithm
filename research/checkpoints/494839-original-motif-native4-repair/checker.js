function checkMotifNative4Repair(I,textPin){
 const rows=[],findings=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canon(a)===canon(b);
 const ck=(name,yes)=>{rows.push({name,pass:!!yes});if(!yes)findings.push(name);};
 const j=x=>JSON.parse(x.raw),D=j(I.declarations),OD=j(I.old_declarations),T=j(I.types),OT=j(I.old_types),G=j(I.closure),OG=j(I.old_closure),S=j(I.suppliers),Q=j(I.qualified106),R=j(I.donors),OR=j(I.old_donors),B=j(I.addition),V=j(I.inverse),E=j(I.boundary),A=j(I.adoption),C=j(I.context),RC=j(I.receipt),QR=j(I.qualified_receipt),CM=j(I.consumed);
 for(const [name,w]of Object.entries(I)){if(w&&typeof w.raw==="string"&&w.pin)ck("whole input identity "+name,eq(textPin(w.raw),w.pin));}
 ck("three source regions",V.regions.length===3);
 ck("source inverse before whole",V.before.whole_utf8===I.old_source.raw&&eq(V.before.pin,I.old_source.pin));
 ck("source inverse after whole",V.after.whole_utf8===I.source.raw&&eq(V.after.pin,I.source.pin));
 let s=I.old_source.raw;for(const r of V.regions){ck("forward exact slice "+r.label,s.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);s=s.slice(0,r.start_utf16)+r.after+s.slice(r.start_utf16+r.before.length);}ck("full forward",s===I.source.raw);
 for(const r of [...V.regions].reverse()){ck("reverse exact slice "+r.label,s.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);s=s.slice(0,r.start_utf16)+r.before+s.slice(r.start_utf16+r.after.length);}ck("full reverse",s===I.old_source.raw);
 ck("fresh source differs",I.source.pin.git_blob!==I.old_source.pin.git_blob);
 ck("source byte delta",I.source.pin.bytes===I.old_source.pin.bytes-76);
 ck("direct nil contradiction",I.source.raw.includes("| nil =>\n    exact False.elim (hmotif hm)"));
 ck("reserved prefix field absent",!/^  prefix\s*:/m.test(I.source.raw)&&!/\be\.prefix\b/.test(I.source.raw));
 ck("current prefix field type",I.source.raw.includes("  prefixPath : PairPath (initial overflow) a.left outLeft port"));
 ck("current prefix projection",I.source.raw.includes("(path_append e.prefixPath (loop_power e.loop (k + 1))) e.suffix"));
 ck("loop field literal",I.source.raw.includes("  loop : PairPath port a.motif outMotif port"));
 ck("suffix field literal",I.source.raw.includes("  suffix : PairPath port a.right outRight finish"));
 ck("complete declarations count",D.declarations.length===16);
 ck("public count",D.declarations.filter(x=>!x.private).length===9);
 ck("private count",D.declarations.filter(x=>x.private).length===7);
 const changed=[];
 for(const [i,x]of D.declarations.entries()){const o=OD.declarations[i];
  ck("declaration name/order "+i,x.name===o.name&&x.qualified_name===o.qualified_name&&x.kind===o.kind&&x.private===o.private);
  ck("declaration source "+i,eq(x.source,I.source.pin));
  ck("declaration full extent "+i,I.source.raw.slice(x.source_start_utf16,x.source_end_utf16)===x.full_declaration);
  ck("all headers literal "+i,x.full_header===o.full_header);
  ck("header hash "+i,eq(textPin(x.full_header),x.header_identity));
  ck("declaration hash "+i,eq(textPin(x.full_declaration),x.declaration_identity));
  if(x.full_declaration!==o.full_declaration)changed.push(x.name);
 }
 ck("only three named declarations change",eq(changed,["old_one_sided_cycle_no_gain","MotifEdge","motif_edge_sound"]));
 const oldEdge=OD.declarations.find(x=>x.name==="MotifEdge").full_declaration,newEdge=D.declarations.find(x=>x.name==="MotifEdge").full_declaration;
 ck("all dependent fields literal under rename",oldEdge.replace("  prefix :","  prefixPath :")===newEdge);
 const oldSound=OD.declarations.find(x=>x.name==="motif_edge_sound").full_declaration,newSound=D.declarations.find(x=>x.name==="motif_edge_sound").full_declaration;
 ck("edge proof only renamed projection",oldSound.replace("e.prefix ","e.prefixPath ")===newSound);
 ck("type packet source",eq(T.source,I.source.pin));
 ck("driver unchanged",eq(T.driver,I.driver.pin)&&T.full_driver_utf8===I.driver.raw&&I.driver.raw===OT.full_driver_utf8);
 ck("all nine complete types",T.types.length===9);
 for(const [i,x]of T.types.entries()){const old=OT.types[i],d=D.declarations.find(d=>d.name===x.name);
  for(const key of ["qualified_name","namespace","kind","source_declaration_name","complete_header","header_identity","complete_type","full_type","type_interpretation","driver","driver_start_utf16","driver_end_utf16","full_example","full_imported_example","example_identity"])ck("literal type "+i+" "+key,eq(x[key],old[key]));
  ck("current type source "+i,eq(x.source,I.source.pin));
  ck("current type extent "+i,x.source_start_utf16===d.source_start_utf16&&x.source_end_utf16===d.source_end_utf16);
  ck("exact driver slice "+i,I.driver.raw.slice(x.driver_start_utf16,x.driver_end_utf16)===x.full_example);
 }
 const ns="P196.OriginalMotifCertificate",audits=x=>Array.from(x.matchAll(/^#print axioms (\S+)$/gm),m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
 ck("source audits literal",eq(audits(I.source.raw),audits(I.old_source.raw)));
 ck("driver audits literal",eq(audits(I.driver.raw),T.ordered_audits));
 ck("four audits",T.ordered_audits.length===4);
 const forbidden=/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m;
 ck("fresh source token gate",!forbidden.test(I.source.raw));ck("driver token gate",!forbidden.test(I.driver.raw));
 ck("external defining contract packet literal",j(I.old_API).used_defining_contracts.document.git_blob===I.contracts.pin.git_blob);
 ck("external contracts count44",j(I.contracts).contracts.length===44);
 ck("external whole suppliers12",j(I.contracts).whole_suppliers.length===12);
 ck("current provider table106",Q.providers.length===106);
 ck("supplier subset12",S.rows.length===12);
 for(const [i,r]of S.rows.entries()){const p=r.current_qualification.path,actual=p.reduce((v,k)=>v[k],Q),o=j(I.old_suppliers).rows[i];
  ck("supplier current authority "+i,eq(r.current_qualification.document,I.qualified106.pin));
  ck("supplier exact source/object "+i,actual.module===r.module&&eq(actual.source,r.source)&&eq(actual.object,r.object));
  ck("supplier literal prior source "+i,eq(r.source,o.source)&&eq(r.object,o.object));
  ck("supplier original scope literal "+i,eq(r.original_scope,o.original_scope));
 }
 ck("closure13",G.modules.length===13&&G.counts.qualified_parents===12&&G.counts.pending_parent_sources===0);
 ck("closure graph literal",eq(G.edges,OG.edges)&&eq(G.topological_order,OG.topological_order)&&eq(G.standard_imports,OG.standard_imports));
 for(const [i,n]of G.modules.entries()){const o=OG.modules[i];
  ck("closure module order "+i,n.module===o.module);
  ck("closure imports literal "+i,eq(n.imports,o.imports));
  if(n.module===ns){ck("closure fresh own source",eq(n.source,I.source.pin)&&n.full_source_utf8===I.source.raw);ck("closure own uncompiled",n.status==="OWN_FRESH_MEASURED_REPAIR_UNCOMPILED"&&n.native_claim===false);}
  else {ck("closure literal parent source "+i,eq(n.source,o.source)&&n.full_source_utf8===o.full_source_utf8);ck("closure literal parent object "+i,eq(n.object,o.object)&&eq(n.qualification,o.qualification));const r=n.current_qualification.path.reduce((v,k)=>v[k],S);ck("closure current supplier path "+i,eq(n.current_qualification.document,I.suppliers.pin)&&r.module===n.module&&eq(r.source,n.source));}
 }
 ck("closure exact bytes",G.counts.all_source_bytes===G.modules.reduce((z,x)=>z+x.source.bytes,0));
 ck("closure current106",eq(G.authority.qualified106,I.qualified106.pin));
 ck("closure current1006",eq(G.authority.current1006,I.context.pin));
 ck("closure actual Native4",eq(G.authority.native4_adoption,I.adoption.pin));
 ck("all donor reuse bodies literal",eq(R.reused,OR.reused)&&eq(R.donor_whole_sources,OR.donor_whole_sources));
 ck("donor current owner",eq(R.source,I.source.pin));
 ck("whole addition current source",eq(B.source.pin,I.source.pin)&&B.source.after_utf8===I.source.raw);
 ck("whole addition unchanged driver",eq(B.driver.pin,I.driver.pin)&&B.driver.after_utf8===I.driver.raw);
 ck("actual receipt module",RC.module===ns);
 ck("actual receipt rejected",RC.status==="REJECTED"&&RC.exit_code===1&&RC.adoptable_object===false);
 ck("actual receipt oldsource",eq(RC.source,I.old_source.pin));
 ck("actual receipt exact stdout",RC.stdout.bytes===I.stdout.pin.bytes&&RC.stdout.sha256===I.stdout.pin.sha256);
 ck("actual qualified rejection",QR.status==="REJECTED"&&QR.usable_fresh_object===false&&eq(QR.original,RC)&&eq(QR.source,I.old_source.pin));
 ck("actual consumed marker",CM.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&CM.reentry_allowed===false&&eq(CM.target.source,I.old_source.pin));
 ck("actual consumption API/driver",eq(CM.target.api,I.old_API.pin)&&eq(CM.target.public_type_audit.source,I.driver.pin));
 ck("Root zero admissions",A.source_and_type_admissions.length===0&&A.provider_count_after_admission===106&&eq(A.qualified_providers,I.qualified106.pin));
 ck("Root actual old rejection",A.rejected_sources.some(x=>x.module===ns&&eq(x.source,I.old_source.pin)&&x.consumed===true&&x.admitted===false));
 ck("context1006",C.count===1006&&C.excluded_source_ids.length===1006&&new Set(C.excluded_source_ids).size===1006);
 ck("old consumed excluded",C.excluded_source_ids.includes(I.old_source.pin.git_blob));
 ck("fresh never entered",!C.excluded_source_ids.includes(I.source.pin.git_blob));
 ck("boundary current source/driver",eq(E.subject.source,I.source.pin)&&eq(E.subject.driver,I.driver.pin));
 ck("boundary receipts",eq(E.original_evidence.source_receipt,I.receipt.pin)&&eq(E.original_evidence.qualified_rejection,I.qualified_receipt.pin));
 ck("boundary no author execution",Object.values(E.scope).every(x=>x===0));
 for(const [key,module]of [["insertion","P196.OriginalMotifInsertion"],["subsequence","P196.OriginalMotifSubsequence"]]){const x=I[key],row=A.uninvoked.find(r=>r.module===module);
  ck("consumer exact uninvoked "+key,Boolean(row)&&eq(row.source,x.pin)&&row.status==="EXPLICIT_UNINVOKED"&&row.consumed===false);
  ck("consumer no renamed field "+key,!/\.prefix\b|\bprefix\s*:=|\bprefix\s*:/.test(x.raw));
  ck("consumer unconsumed "+key,!C.excluded_source_ids.includes(x.pin.git_blob));
 }
 return {schema:"P196_ORIGINAL_MOTIF_NATIVE4_REPAIR_STATIC_CHECKS_V1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,findings,checks:rows,execution:{source_compiler_invocations:0,imported_driver_invocations:0,provider_compiler_invocations:0,original_endpoint_requests:0,ref_mutations:0}};
}

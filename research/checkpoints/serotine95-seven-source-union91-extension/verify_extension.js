function verifySevenSourceExtension(I,H,L){
 const U=I.prior_union,T=I.targets,S=I.sources,checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const edges={...U.restore_closure.edges},seen=new Set(U.restore_closure.order);seen.add("Std");
 for(const t of T){
  const s=S[t.id+":source"].content,a=S[t.id+":audit"].content,D=L.declarations(s).filter(x=>!x.private),E=L.auditExamples(a),imports=s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  add(t.id+" source pin",H(s).git_blob===t.source.git_blob);
  add(t.id+" audit pin",H(a).git_blob===t.audit.git_blob);
  add(t.id+" complete public and imported type",D.length===1&&E.length===1&&D[0].raw_type.trim()===E[0].raw_type.trim()&&same(t.full_public_types,{[t.module+"."+D[0].name]:D[0].raw_type}));
  add(t.id+" no unselected dependency",imports.every(x=>seen.has(x))&&same(imports,t.direct_imports));
  for(const role of ["source","audit"]){const b=I.origin_bindings.find(x=>x.id===t.id&&x.role===role),p=t[role];add(t.id+" actual "+role+" origin",!!b&&b.commit===p.commit&&b.path===p.path&&b.entry.sha===p.git_blob&&I.actual_metadata[p.commit].tree.sha===b.root);}
  edges[t.module]=imports;seen.add(t.module);
 }
 function closure(roots){const done=new Set(),active=new Set(),order=[];function visit(x){if(x==="Std"||done.has(x))return;if(active.has(x))throw Error("Cycle "+x);if(!edges[x])throw Error("Missing "+x);active.add(x);edges[x].forEach(visit);active.delete(x);done.add(x);order.push(x);}roots.forEach(visit);return order;}
 const required=closure(T.map(x=>x.module)),newSet=new Set(T.map(x=>x.module)),providers=required.filter(x=>!newSet.has(x)),project=U.restore_closure.order.concat(T.map(x=>x.module));
 add("seven new full1 source targets",T.length===7&&T.every(x=>x.full_imported_types===1));
 add("same88 required provider union",providers.length===88&&providers.every(x=>U.required_provider_modules.includes(x))&&U.required_provider_modules.every(x=>providers.includes(x)));
 add("unchanged91 restoration rows",U.complete_restore_rows.length===91&&U.restore_closure.order.length===91);
 add("minimal95 and preserved98 project",required.length===95&&project.length===98&&new Set(project).size===98);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196-seven-source-metadata-checks-v1",status:failed.length?"BLOCKED":"SOURCE_DEPENDENCY_METADATA_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,required_provider_modules:providers,project_order:project,project_edges:edges,native_actions:0,original_requests:0,binary_reads:0,accepted_proof_replay:0,scalar_census:0};
}

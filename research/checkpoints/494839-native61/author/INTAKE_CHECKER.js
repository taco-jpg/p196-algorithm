function sourceContract61(text){const re=/^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|elab|instance)\s+(?:"([^"]+)"|([A-Za-z0-9_'\.]+))/gm;const ms=[...text.matchAll(re)];return {declarations:ms.map((m,i)=>{let b=text.slice(m.index,i+1<ms.length?ms[i+1].index:text.length);const a=b.indexOf("\n#print axioms");if(a>=0)b=b.slice(0,a);b=b.trimEnd();const p=b.indexOf(" := by"),v=b.indexOf(" := ");return{name:m[2]||m[3],kind:m[1],header:p>=0?b.slice(0,p):v>=0?b.slice(0,v):b};}),imports:text.split(/\r?\n/).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/)),options:text.split(/\r?\n/).filter(x=>x.startsWith("set_option ")),audits:text.split(/\r?\n/).filter(x=>x.startsWith("#print axioms "))};}

function checkNative61Intake(ctx,H,C){
 const checks=[];function check(label,ok,details){checks.push({label,ok:!!ok,...(details?{details}:{})});if(!ok)throw Error(label);}
 const {subjects,registry,ledger,original_manifest,original_record,old_sources,repairs,new_sources}=ctx;
 check("canonical registry count",registry.length===1053);check("canonical ledger count",ledger.consumed_source_ids.length===732&&new Set(ledger.consumed_source_ids).size===732);
 check("original manifest count",original_manifest.subjects.length===72&&original_record.dispositions.length===72);
 const pass=original_record.dispositions.filter(r=>r.classification==="CONSUMED_COMPLETE_PASS"),rejected=original_record.dispositions.filter(r=>r.classification==="CONSUMED_COMPLETE_REJECTED"),uninvoked=original_record.dispositions.filter(r=>r.classification==="EXPLICIT_UNINVOKED");
 check("original partition",pass.length===15&&rejected.length===7&&uninvoked.length===50);
 check("repair original positions",H.equal(repairs.map(r=>r.index),[2,11,18,21,38,45,49]));
 const bodyMap=new Map(old_sources.map(x=>[x.source.git_blob,x.full_source]));for(const r of repairs)bodyMap.set(r.new_pin.git_blob,r.after);for(const r of new_sources)bodyMap.set(r.source.git_blob,r.full_source);
 const available=new Set([...registry.map(x=>x.module),"Lean","Std"]),consumed=new Set(ledger.consumed_source_ids),acceptedIds=new Set(registry.map(x=>x.source.git_blob)),ids=new Set(),modules=new Set(),sources=[];
 for(const row of subjects){
  const raw=bodyMap.get(row.source.git_blob);check("whole body "+row.index,typeof raw==="string");check("whole identity "+row.index,H.equal(H.textPin(raw),row.source));const c=C(raw);
  check("imports "+row.index,H.equal(c.imports,row.imports));check("module path "+row.index,row.relative_source===row.module.replaceAll(".","/")+".lean");
  check("fresh "+row.index,!consumed.has(row.source.git_blob)&&!acceptedIds.has(row.source.git_blob));check("unique "+row.index,!ids.has(row.source.git_blob)&&!modules.has(row.module)&&!available.has(row.module));
  for(const name of row.imports)check("topological "+row.index+" "+name,available.has(name));check("audit count "+row.index,c.audits.length===row.audits.length);
  for(let i=0;i<c.audits.length;i++){const n=c.audits[i].slice("#print axioms ".length).trim();check("audit declaration "+row.index+" "+i,row.audits[i]===n||row.audits[i].endsWith("."+n));}
  if(row.literal_ordered_audits)check("literal audits "+row.index,H.equal(c.audits,row.literal_ordered_audits));if(row.options)check("options "+row.index,H.equal(c.options,row.options));
  ids.add(row.source.git_blob);modules.add(row.module);available.add(row.module);sources.push({module:row.module,relative_source:row.relative_source,source:row.source,imports:row.imports,audits:row.audits,full_source:raw});
 }
 const retained=original_record.dispositions.filter(r=>r.classification!=="CONSUMED_COMPLETE_PASS");
 check("retained original relative order",H.equal(subjects.slice(0,57).map(r=>r.original60_index),retained.map(r=>r.index)));
 for(const prior of uninvoked){const after=subjects.find(r=>r.original60_index===prior.index);check("uninvoked exact disposition "+prior.index,H.equal(after.original60_disposition,prior));for(const key of ["module","relative_source","source","imports","audits"])check("uninvoked exact "+key+" "+prior.index,H.equal(after[key],original_manifest.subjects[prior.index][key]));}
 let headers=0,audits=0;
 for(const r of repairs){
  const prior=original_manifest.subjects[r.index],after=subjects.find(s=>s.original60_index===r.index);
  check("repair original bytes "+r.index,H.equal(H.textPin(r.before),prior.source));check("repair current bytes "+r.index,H.equal(H.textPin(r.after),after.source));check("repair exact rejected receipt "+r.index,H.equal(r.original_disposition,original_record.dispositions[r.index]));
  let forward=r.before;for(const [j,o] of r.operations.entries()){const chars=Array.from(forward),prefix=chars.slice(0,o.offset_chars).join("");check("repair exact region "+r.index+" "+j,chars.slice(o.offset_chars,o.offset_chars+Array.from(o.old).length).join("")===o.old&&H.textPin(prefix).bytes===o.offset_bytes);forward=prefix+o.replacement+chars.slice(o.offset_chars+Array.from(o.old).length).join("");}
  let inverse=r.after;for(const [j,o] of [...r.operations].reverse().entries()){const chars=Array.from(inverse);check("repair exact inverse region "+r.index+" "+j,chars.slice(o.offset_chars,o.offset_chars+Array.from(o.replacement).length).join("")===o.replacement);inverse=chars.slice(0,o.offset_chars).join("")+o.old+chars.slice(o.offset_chars+Array.from(o.replacement).length).join("");}
  check("repair whole inverse "+r.index,forward===r.after&&inverse===r.before);check("repair public contract "+r.index,H.equal(C(r.before),C(r.after))&&H.equal(C(r.before),r.original_contract));headers+=r.original_contract.declarations.length;audits+=r.original_contract.audits.length;
  check("repair closed peer "+r.index,after.source_review_authority.independent_peer.git_blob===r.peer.git_blob);
 }
 check("all repair contracts",headers===102&&audits===61);
 const byModule=new Map([...registry.map(r=>[r.module,{kind:"ACCEPTED1053_RESTORE_ONLY",source:r.source,imports:r.imports,provider:r}]),...subjects.map(r=>[r.module,{kind:"CURRENT61_SOURCE_ONLY",source:r.source,imports:r.imports,index:r.index}])]),visited=new Set(),active=new Set(),order=[],edges=[],missing=[],cycles=[];
 function visit(n){if(n==="Lean"||n==="Std")return;if(active.has(n)){cycles.push(n);return;}if(visited.has(n))return;const r=byModule.get(n);if(!r){missing.push(n);return;}active.add(n);for(const dep of r.imports){edges.push({from:n,to:dep,kind:dep==="Lean"||dep==="Std"?"SDK":"PROJECT"});visit(dep);}active.delete(n);visited.add(n);order.push(n);}
 for(const r of subjects)visit(r.module);check("complete import closure",missing.length===0&&cycles.length===0);
 const nodes=order.map(n=>({module:n,...byModule.get(n)})),acceptedNodes=nodes.filter(n=>n.kind==="ACCEPTED1053_RESTORE_ONLY"),direct=subjects.flatMap(s=>s.imports.map(t=>({from:s.module,to:t,kind:t==="Lean"||t==="Std"?"SDK":modules.has(t)?"COHORT":"ACCEPTED"})));
 const counts={subjects:subjects.length,ordered_audits:subjects.reduce((s,x)=>s+x.audits.length,0),source_bytes:subjects.reduce((s,x)=>s+x.source.bytes,0),measured_original60_repairs:7,unchanged_original60_explicit_uninvoked:50,new_mathematical_modules:subjects.length-57,new_diagnostic_modules:subjects.filter(x=>x.source_kind==="RETIRED_CLAIM_COUNTEREXAMPLE_DIAGNOSTIC").length,accepted_external_providers:acceptedNodes.length,full_import_closure:nodes.length,project_import_edges:edges.filter(e=>e.kind==="PROJECT").length,sdk_import_edges:edges.filter(e=>e.kind==="SDK").length,total_import_edges:edges.length,direct_project_import_edges:direct.filter(e=>e.kind!=="SDK").length,direct_cohort_import_edges:direct.filter(e=>e.kind==="COHORT").length,direct_accepted_import_edges:direct.filter(e=>e.kind==="ACCEPTED").length,direct_sdk_import_edges:direct.filter(e=>e.kind==="SDK").length,missing_imports:missing.length,cycles:cycles.length};
 return {checks,sources,graph:{roots:subjects.map(r=>r.module),nodes,edges,topological_modules:order,missing,cycles,counts},counts};
}

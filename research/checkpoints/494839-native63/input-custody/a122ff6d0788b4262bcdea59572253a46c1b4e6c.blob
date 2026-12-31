
function verifyIntake(ctx,H){
 const checks=[];function c(name,ok,detail){checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});}
 const {subjects,sources,registry,ledger,record,base,supp,phase}=ctx;
 c("source_count",subjects.length===71);c("ordered_audits",subjects.reduce((n,s)=>n+s.audits.length,0)===542);
 c("source_bytes",subjects.reduce((n,s)=>n+s.source.bytes,0)===1131729);
 c("base56_literal",H.equal(subjects.slice(0,56),base.subjects));
 c("registry1073",registry.length===1073);c("ledger756",ledger.count===756&&ledger.consumed_source_ids.length===756&&new Set(ledger.consumed_source_ids).size===756);
 const src=new Map(sources.map(s=>[s.module,s])),sel=new Map(subjects.map(s=>[s.module,s])),reg=new Map(registry.map(s=>[s.module,s])),consumed=new Set(ledger.consumed_source_ids);
 c("unique_selected_modules",sel.size===71);c("unique_sources",new Set(subjects.map(s=>s.source.git_blob)).size===71);c("unique_paths",new Set(subjects.map(s=>s.relative_source)).size===71);
 const core=s=>({module:s.module,relative_source:s.relative_source,source:s.source,imports:s.imports,audits:s.audits});
 const unresolved=record.dispositions.filter(s=>s.classification!=="CONSUMED_COMPLETE_PASS");
 c("unresolved_positions",unresolved.length===56);
 for(let i=0;i<subjects.length;i++){
  const s=subjects[i],z=src.get(s.module);c(i+"/index",s.index===i);c(i+"/whole_source_present",!!z);if(!z)continue;
  c(i+"/whole_source_identity",H.equal(H.textPin(z.full_source),s.source));c(i+"/source_metadata",H.equal(core(z),core(s)));
  c(i+"/path",s.relative_source===s.module.replaceAll(".","/")+".lean");c(i+"/not_consumed",!consumed.has(s.source.git_blob));c(i+"/not_accepted_module",!reg.has(s.module));
  const imports=[...z.full_source.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));c(i+"/literal_imports",H.equal(imports,s.imports));
  const options=[...z.full_source.matchAll(/^set_option[^\r\n]+$/gm)].map(m=>m[0]);c(i+"/literal_options",H.equal(options,s.options));
  const audits=[...z.full_source.matchAll(/^#print axioms[^\r\n]+$/gm)].map(m=>m[0]);c(i+"/literal_audit_commands",H.equal(audits,s.literal_ordered_audits));c(i+"/audit_count",audits.length===s.audits.length);
  c(i+"/fresh_status",/UNINVOKED/.test(s.status));
  for(let j=0;j<s.imports.length;j++){const d=s.imports[j];if(sel.has(d))c(i+"/import/"+j+"/topological",sel.get(d).index<i);else c(i+"/import/"+j+"/available",reg.has(d)||/^(Lean|Std|Init)(\.|$)/.test(d));}
  if(i<56){const old=unresolved[i];c(i+"/original_order",s.original61_index===old.index&&s.module===old.module);c(i+"/disposition_literal",H.equal(s.original61_disposition,old));if(s.partition==="unchanged_uninvoked"){c(i+"/uninvoked_identity",old.classification==="EXPLICIT_UNINVOKED"&&H.equal(s.source,old.source));}else{c(i+"/rejected_fresh",old.classification==="CONSUMED_COMPLETE_REJECTED"&&s.source.git_blob!==old.source.git_blob);c(i+"/original_source",H.equal(s.original_source,old.source));}}
  else{const p=i<69?supp.subjects[i-56]:phase[i-69];c(i+"/math_core",H.equal(core(s),core(p)));c(i+"/closed_peer_pin",!!s.independent_peer?.git_blob);}
 }
 const nodes=[],edges=[],sdk=[],visiting=new Set(),done=new Set(),missing=[],cycles=[];
 function visit(m){if(done.has(m))return;if(visiting.has(m)){cycles.push(m);return;}visiting.add(m);const row=sel.get(m)||reg.get(m);if(!row){missing.push(m);visiting.delete(m);return;}const kind=sel.has(m)?"SELECTED_SOURCE_ONLY":"ACCEPTED1073_RESTORE_ONLY";
 for(const d of row.imports||[]){if(/^(Lean|Std|Init)(\.|$)/.test(d)){sdk.push({from:m,to:d});continue;}edges.push({from:m,to:d});visit(d);}
 visiting.delete(m);done.add(m);nodes.push({module:m,classification:kind,source:row.source,imports:row.imports,...(kind==="SELECTED_SOURCE_ONLY"?{index:row.index,partition:row.partition}:{object:row.object})});}
 subjects.forEach(s=>visit(s.module));c("closure_no_missing",missing.length===0,missing);c("closure_no_cycles",cycles.length===0,cycles);
 c("registry_no_selected_identity",registry.every(r=>!subjects.some(s=>s.source.git_blob===r.source.git_blob)));
 const privateRows=[];for(const s of subjects){const z=src.get(s.module);for(let j=0;j<s.literal_ordered_audits.length;j++){const literal=s.literal_ordered_audits[j].replace(/^#print axioms\s+/,"");const short=literal.split(".").at(-1);if(new RegExp("(?:^|\\n)private\\s+(?:theorem|lemma|def|opaque|axiom)\\s+"+short+"(?:\\s|\\()").test(z.full_source)){privateRows.push({index:s.index,module:s.module,audit_index:j,command:s.literal_ordered_audits[j],expected:s.audits[j]});c(s.index+"/private_audit/"+j,s.audits[j].startsWith("_private."+s.module+".0.")&&s.audits[j].endsWith("."+short));}}}
 return {checks,failures:checks.filter(x=>!x.ok),graph:{nodes,project_edges:edges,sdk_edges:sdk,missing,cycles,counts:{nodes:nodes.length,selected:nodes.filter(x=>x.classification==="SELECTED_SOURCE_ONLY").length,accepted:nodes.filter(x=>x.classification==="ACCEPTED1073_RESTORE_ONLY").length,project_edges:edges.length,sdk_edges:sdk.length}},private_audits:privateRows};
}

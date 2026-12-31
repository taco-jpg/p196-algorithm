/* Static source/metadata checks only; no Lean, certificate, provider or native execution. */
const parseSource = function(raw,module){
 const matches=[...raw.matchAll(/^(?:(private|protected)\s+)?(theorem|lemma|def|abbrev|structure|inductive|elab)\s+("[^"]+"|[^\s(:]+)/gm)];
 const ns=[...raw.matchAll(/^namespace ([^\n]+)$/gm)][0]?.[1]||"";
 const declarations=matches.map((m,i)=>{
  let end=i+1<matches.length?matches[i+1].index:raw.length;
  const tail=raw.slice(m.index,end),stop=tail.search(/^#print |^end(?: |$)/m);if(stop>=0)end=m.index+stop;
  const body=raw.slice(m.index,end).trimEnd()+"\n";
  const pos=m[2]==="elab"?body.indexOf("=>"):body.indexOf(":= by")>=0?body.indexOf(":= by"):body.indexOf(":=");
  const type=["structure","inductive"].includes(m[2])||pos<0?body.trimEnd():body.slice(0,pos).trimEnd();
  const name=m[3].replace(/^"|"$/g,"");
  return {module,name,qualified_name:m[2]==="elab"?name:ns+"."+name,kind:m[2],visibility:m[1]||"public",full_type:type,full_declaration:body,start_utf16:m.index,end_utf16:end};
 });
 return {module,namespace:ns,imports:[...raw.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),options:[...raw.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0]),literal_ordered_audits:[...raw.matchAll(/^#print axioms [^\n]+$/gm)].map(x=>x[0]),declarations};
};
const checkRepair = function(api,registry,ledger,H,parse){
 const checks=[];function check(label,ok,detail){checks.push({label,ok:!!ok,...(detail===undefined?{}:{detail})});}
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));const rm=new Map(registry.map(r=>[r.module,r]));
 for(const sub of api.subjects){
  const prior=parse(sub.old_full_source,sub.module),now=parse(sub.full_source,sub.module);
  check("old source identity "+sub.original61_index,eq(H.textPin(sub.old_full_source),sub.original_source));
  check("fresh source identity "+sub.original61_index,eq(H.textPin(sub.full_source),sub.source));
  check("fresh differs "+sub.original61_index,sub.original_source.git_blob!==sub.source.git_blob);
  check("fresh absent consumed732 "+sub.original61_index,!ledger.consumed_source_ids.includes(sub.source.git_blob));
  for(const k of ["imports","options","literal_ordered_audits"])check(k+" preserved "+sub.original61_index,eq(prior[k],now[k])&&eq(now[k],sub[k]));
  check("declaration count "+sub.original61_index,prior.declarations.length===now.declarations.length);
  const changed=[];
  for(let i=0;i<prior.declarations.length;i++){const a=prior.declarations[i],b=now.declarations[i];check("declaration name "+sub.original61_index+"/"+i,a.name===b.name);check("declaration contract "+sub.original61_index+"/"+a.name,a.full_type===b.full_type);if(a.full_declaration!==b.full_declaration)changed.push(a.name);else check("unchanged whole declaration "+sub.original61_index+"/"+a.name,true);}
  check("measured changed bodies "+sub.original61_index,eq(changed,sub.changed_bodies));
  let w=sub.old_full_source;for(const e of sub.edits){check("forward region "+sub.original61_index+"/"+e.name,w.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);check("UTF8 offset "+sub.original61_index+"/"+e.name,H.textPin(w.slice(0,e.offset_utf16)).bytes===e.offset_utf8);w=w.slice(0,e.offset_utf16)+e.after+w.slice(e.offset_utf16+e.before.length);}
  check("whole forward "+sub.original61_index,w===sub.full_source);
  for(const e of [...sub.edits].reverse()){check("reverse region "+sub.original61_index+"/"+e.name,w.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);w=w.slice(0,e.offset_utf16)+e.before+w.slice(e.offset_utf16+e.after.length);}
  check("whole reverse "+sub.original61_index,w===sub.old_full_source);
  const ev=sub.measured_evidence,receipt=JSON.parse(ev.originals["RECEIPT.json"].raw),marker=JSON.parse(ev.originals["SOURCE_CONSUMED.json"].raw);
  for(const [name,v]of Object.entries(ev.originals)){const pin=H.textPin(v.raw);check("original blob "+sub.original61_index+"/"+name,eq(pin,v.identity));}
  check("receipt source "+sub.original61_index,eq(receipt.source,sub.original_source));check("receipt reject "+sub.original61_index,receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&receipt.adoptable_object===false);
  check("consumption before entry "+sub.original61_index,marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&eq(marker.target.source,sub.original_source));
  check("limits preserved "+sub.original61_index,receipt.limits.address_space_bytes===6442450944&&receipt.limits.timeout_seconds===1200&&receipt.limits.jobs===1);
  for(const k of ["stdout","stderr"]){const raw=ev.originals[k.toUpperCase()+".txt"].raw,id=H.textPin(raw);check("stream receipt "+sub.original61_index+"/"+k,id.bytes===receipt[k].bytes&&id.sha256===receipt[k].sha256);}
  check("literal audits "+sub.original61_index,now.literal_ordered_audits.length===sub.audits.length);
  const delta=sub.edits.map(e=>e.after).join("\n");check("no replacement axiom/evaluation escape "+sub.original61_index,!/\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\baxiom\b/.test(delta));
 }
 const wm=new Map(api.whole_sources.map(s=>[s.module,s])),gm=new Map(api.current_dependency_graph.map(s=>[s.module,s]));
 for(const s of api.whole_sources){const pin=H.textPin(s.full_source),p=parse(s.full_source,s.module);check("whole source "+s.module,eq(pin,s.source));check("whole imports "+s.module,eq(p.imports,s.imports));check("whole options "+s.module,eq(p.options,s.options));check("whole audit lines "+s.module,eq(p.literal_ordered_audits,s.literal_ordered_audits));check("whole current binding "+s.module,eq(gm.get(s.module)?.source,s.source));}
 for(const d of api.direct_contracts){const s=wm.get(d.module);check("direct source "+d.module+"::"+d.name,!!s&&eq(s.source,d.source));check("direct whole declaration "+d.module+"::"+d.name,!!s&&s.full_source.includes(d.full_declaration.trimEnd()));check("nonempty full type "+d.module+"::"+d.name,!!d.full_type&&d.full_declaration.startsWith(d.full_type));}
 for(const a of api.private_helper_bindings){check("alias binding "+a.alias,wm.get(a.binding.module)?.full_source.includes(a.binding.full_declaration.trimEnd()));check("alias defining module "+a.alias,a.binding.full_declaration.includes("`"+a.target.module));check("alias target "+a.alias,a.binding.full_declaration.includes("`"+a.target.qualified_name));check("alias exact private target "+a.alias,a.target.visibility==="private"&&wm.get(a.target.module)?.full_source.includes(a.target.full_declaration.trimEnd()));}
 const visiting=new Set(),done=new Set();function dfs(m){if(!gm.has(m))return;check("acyclic entry "+m,!visiting.has(m));if(visiting.has(m)||done.has(m))return;visiting.add(m);const r=gm.get(m);for(const d of r.imports){check("dependency resolved "+m+"->"+d,!d.startsWith("P196.")||gm.has(d));if(d.startsWith("P196."))dfs(d);}visiting.delete(m);done.add(m);}
 for(const r of api.current_dependency_graph){if(r.status==="ACCEPTED1053_EXACT_OBJECT_RESTORE_ONLY"){check("accepted registry source "+r.module,eq(r.source,rm.get(r.module)?.source));check("accepted registry imports "+r.module,eq(r.imports,rm.get(r.module)?.imports));}else check("selected or own status "+r.module,["SELECTED_ORIGINAL61_OUTCOME_PENDING_CANONICAL_RECONCILIATION","FRESH_MEASURED_ORIGINAL61_REPAIR_UNINVOKED"].includes(r.status));}
 for(const s of api.subjects)dfs(s.module);
 check("counts accepted",api.counts.accepted_external===api.current_dependency_graph.filter(r=>r.status==="ACCEPTED1053_EXACT_OBJECT_RESTORE_ONLY").length);
 check("counts pending",api.counts.selected61_external_pending===2);check("canonical1053/732",registry.length===1053&&ledger.count===732);
 return {checks,check_count:checks.length,findings:checks.filter(x=>!x.ok),finite_evaluation:false,source_execution:false};
};

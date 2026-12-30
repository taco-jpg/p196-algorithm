function reviewRoot59Six(C,H) {
  const checks=[], findings=[];
  const add=(id,ok,detail)=>{ const row={id,ok:!!ok}; if(detail!==undefined)row.detail=detail; checks.push(row); if(!ok)findings.push(row); };
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const eq=(id,x,y)=>add(id,stable(x)===stable(y));
  const pin=(id,raw,p)=>{add(id+".pin",!!p&&/^[0-9a-f]{40}$/.test(p.git_blob));eq(id+".bytes",H.utf8ByteLength(raw),p.bytes);eq(id+".sha256",H.sha256Text(raw),p.sha256);};
  const lines=(s,re)=>[...s.matchAll(re)].map(m=>m[0]);
  function decls(s) {
    const mark=[...s.matchAll(/^(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|structure|instance)\b[^\n]*/gm)];
    return mark.map((m,i)=>{
      let b=s.slice(m.index,i+1<mark.length?mark[i+1].index:s.length);
      const terminal=b.search(/^#print axioms /m);
      if(terminal>=0)b=b.slice(0,terminal);
      else if(i===mark.length-1){const e=b.search(/^end(?:\s|$)/m);if(e>=0)b=b.slice(0,e);}
      const at=b.indexOf(":=");
      return {first:m[0],header:at<0?b:b.slice(0,at),body:b.trimEnd(),start:m.index};
    });
  }
  const A=C.api.parsed,I=C.inverse.parsed,G=C.graph.parsed;
  const registry=new Map(C.registry.parsed.map(x=>[x.module,x]));
  const ledger=new Set(C.ledger.parsed.consumed_source_ids);
  const subjects=new Map(A.subjects.map(s=>[s.module,s]));
  for(const [key,o]of Object.entries(C.artifacts))pin("artifact."+key,o.raw,o.identity);
  eq("subjects.indices",A.subjects.map(s=>s.index),[20,24,26,28,57,63]);
  eq("canonical.registry.pin",A.accepted_registry,C.registry.identity);
  eq("canonical.adoption.pin",A.adoption,C.adoption.identity);
  eq("canonical.consumption.pin",A.consumption,C.ledger.identity);
  eq("canonical.record.registry",C.record.parsed.accepted_registry_after,C.registry.identity);
  eq("registry.count",registry.size,1038);
  eq("ledger.count",ledger.size,710);
  eq("inverse.run",I.original_run,52832473395);
  eq("inverse.job",I.original_job,163545394901);
  eq("inverse.batch",I.original_batch,C.batch.identity);
  eq("api.inverse",A.whole_inverse,C.inverse.identity);
  eq("api.graph",A.dependency_graph,C.graph.identity);
  eq("limits",A.limits_preserved,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
  eq("api.execution_count",A.execution_count,0);
  eq("inverse.execution_count",I.execution_count,0);
  const changes=[], currentBindings=[];
  let declCount=0,unchanged=0,auditCount=0,editSites=0;
  for(const s of A.subjects) {
    const tag="source."+s.index, E=C.evidence[s.index], remote=C.newSources[s.index];
    pin(tag+".new",s.full_source,s.source);pin(tag+".old",s.original_full_source,s.old_source);
    eq(tag+".new.remote",remote.raw,s.full_source);eq(tag+".new.remote.identity",remote.identity,s.source);
    eq(tag+".old.remote",E.source.raw,s.original_full_source);eq(tag+".old.remote.identity",E.source.identity,s.old_source);
    const si=I.subjects.find(x=>x.index===s.index);eq(tag+".inverse.subject",si,s);
    const edits=I.edits.filter(x=>x.index===s.index);
    let forward=s.original_full_source,back=s.full_source;
    for(let i=0;i<edits.length;i++){const e=edits[i];eq(tag+".edit."+i+".old_occurrences",forward.split(e.old).length-1,e.count);forward=forward.split(e.old).join(e.new);editSites+=e.count;}
    eq(tag+".forward_whole",forward,s.full_source);
    for(let i=edits.length-1;i>=0;i--){const e=edits[i];eq(tag+".edit."+i+".new_occurrences",back.split(e.new).length-1,e.count);back=back.split(e.new).join(e.old);}
    eq(tag+".inverse_whole",back,s.original_full_source);
    const ns=decls(s.full_source),os=decls(s.original_full_source);
    const own=A.own_declarations.find(x=>x.module===s.module)?.declarations||[];
    eq(tag+".decl_count",ns.length,os.length);eq(tag+".api_decl_count",own.length,ns.length);
    const changed=[];
    ns.forEach((n,j)=>{
      const o=os[j];eq(tag+".decl."+j+".header",n.header,o?.header);
      eq(tag+".decl."+j+".API_header",n.header,own[j]?.header);
      eq(tag+".decl."+j+".API_body",n.body,own[j]?.body.trimEnd());
      eq(tag+".decl."+j+".API_first",n.first,own[j]?.first);
      if(n.body===o?.body)unchanged++;else changed.push({first:n.first,old_line:s.original_full_source.slice(0,o.start).split("\n").length,new_line:s.full_source.slice(0,n.start).split("\n").length});
    });
    declCount+=ns.length;
    const imports=lines(s.full_source,/^import .+$/gm).map(x=>x.slice(7));
    const options=lines(s.full_source,/^set_option .+$/gm),audits=lines(s.full_source,/^#print axioms .+$/gm);
    eq(tag+".imports",imports,s.imports);eq(tag+".imports_preserved",imports,lines(s.original_full_source,/^import .+$/gm).map(x=>x.slice(7)));
    eq(tag+".options",options,s.options);eq(tag+".options_preserved",options,lines(s.original_full_source,/^set_option .+$/gm));
    eq(tag+".audits",audits,s.literal_ordered_audits);eq(tag+".audits_preserved",audits,lines(s.original_full_source,/^#print axioms .+$/gm));
    const nsName=s.full_source.match(/^namespace (.+)$/m)?.[1];
    eq(tag+".qualified_audit_order",audits.map(x=>nsName+"."+x.slice(14)),s.audits);
    auditCount+=audits.length;
    add(tag+".no_new_escape",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s.full_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
    const canonical=C.record.parsed.dispositions.find(x=>x.index===s.index);
    eq(tag+".canonical.source",canonical?.source,s.old_source);eq(tag+".canonical.module",canonical?.module,s.module);eq(tag+".canonical.status",canonical?.raw_status,"REJECTED");
    for(const name of ["receipt","marker","stdout","stderr","source"]){const o=E[name];pin(tag+".evidence."+name,o.raw,o.identity);}
    eq(tag+".receipt.source",E.receipt.parsed.source,s.old_source);eq(tag+".receipt.module",E.receipt.parsed.module,s.module);
    eq(tag+".receipt.status",E.receipt.parsed.status,"REJECTED");eq(tag+".receipt.exit",E.receipt.parsed.exit_code,1);
    eq(tag+".receipt.invocations",E.receipt.parsed.original_invocations,1);eq(tag+".receipt.provider_invocations",E.receipt.parsed.accepted_provider_invocations,0);
    eq(tag+".receipt.limits",E.receipt.parsed.limits,A.limits_preserved);eq(tag+".marker.limits",E.marker.parsed.limits,A.limits_preserved);
    eq(tag+".marker.status",E.marker.parsed.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq(tag+".marker.reentry",E.marker.parsed.reentry_allowed,false);
    eq(tag+".marker.source",E.marker.parsed.target.source,s.old_source);eq(tag+".marker.module",E.marker.parsed.target.module,s.module);eq(tag+".marker.index",E.marker.parsed.target.index,s.index);
    eq(tag+".marker.imports",E.marker.parsed.target.imports,s.imports);eq(tag+".marker.audits",E.marker.parsed.target.audits,s.audits);
    for(const stream of ["stdout","stderr"]){eq(tag+".receipt."+stream+".bytes",E.receipt.parsed[stream].bytes,E[stream].identity.bytes);eq(tag+".receipt."+stream+".sha",E.receipt.parsed[stream].sha256,E[stream].identity.sha256);}
    eq(tag+".diagnostic.raw",s.diagnostic,s.index===63?E.stderr.raw:E.stdout.raw);
    eq(tag+".diagnostic.pin",s.diagnostic_pin,s.index===63?E.stderr.identity:E.stdout.identity);
    const canonicalNames={receipt:"RECEIPT.json",marker:"SOURCE_CONSUMED.json",source:"SOURCE.lean.txt",stdout:"STDOUT.txt",stderr:"STDERR.txt"};
    for(const [k,n]of Object.entries(canonicalNames))eq(tag+".canonical."+n,canonical.files[n],E[k].identity);
    add(tag+".old_consumed",ledger.has(s.old_source.git_blob));add(tag+".fresh_unconsumed",!ledger.has(s.source.git_blob));add(tag+".not_accepted",registry.get(s.module)?.source?.git_blob!==s.source.git_blob);
    eq(tag+".fresh_status",s.status,"MEASURED_ORIGINAL59_REPAIR_UNINVOKED");
    const errorLines=[...E.stdout.raw.matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>Number(m[1]));
    const changesAtLine=line=>os.findIndex((d,j)=>line>=s.original_full_source.slice(0,d.start).split("\n").length&&(j+1===os.length||line<s.original_full_source.slice(0,os[j+1].start).split("\n").length));
    if(s.index!==63){add(tag+".original_errors_present",errorLines.length>0);for(const line of [...new Set(errorLines)]){const j=changesAtLine(line);add(tag+".error_line."+line+".changed_body",j>=0&&ns[j].body!==os[j].body);}}
    else{eq(tag+".OOM.stdout_empty",E.stdout.raw,"");eq(tag+".OOM.stderr_exact",E.stderr.raw,"INTERNAL PANIC: out of memory\n");add(tag+".OOM.no_location",!/:\\d+:\\d+:/.test(E.stderr.raw));}
    eq(tag+".preservation_count",s.declaration_preservation.declarations,ns.length);
    eq(tag+".preservation_unchanged",s.declaration_preservation.unchanged_declarations,ns.length-changed.length);
    changes.push({index:s.index,module:s.module,old_source:s.old_source,new_source:s.source,changed_declarations:changed,diagnostic_lines:[...new Set(errorLines)],diagnostic_location_known:s.index!==63});
    currentBindings.push({index:s.index,module:s.module,current_source:s.source,current_whole_body:{bundle:C.api.identity,json_pointer:"/subjects/"+A.subjects.indexOf(s)+"/full_source",source_blob:s.source.git_blob},historical_whole_body:s.whole_body,historical_peer:s.peer,historical_source_review_authority:s.source_review_authority,historical_all_required_source_peers_closed:s.all_required_source_peers_closed,qualification:"Historical whole_body/peer/source_review_authority/all_required_source_peers_closed fields concern earlier sources. Current full_source and this peer's bindings supersede those fields for this repair only. No source execution or acceptance follows from this review."});
  }
  eq("totals.declarations",declCount,126);eq("totals.unchanged_declarations",unchanged,113);eq("totals.audits",auditCount,83);eq("totals.edit_records",I.edits.length,11);eq("totals.edit_sites",editSites,13);
  const nodeMap=new Map(G.nodes.map(n=>[n.module,n]));
  eq("graph.unique_modules",nodeMap.size,G.nodes.length);eq("graph.node_count",nodeMap.size,110);
  let expectedEdges=[];const ownModules=new Set(subjects.keys());
  for(const n of G.nodes){
    const s=subjects.get(n.module),r=registry.get(n.module);
    if(s){eq("graph.own."+n.module+".source",n.source,s.source);eq("graph.own."+n.module+".imports",n.imports,s.imports);eq("graph.own."+n.module+".status",n.status,"MEASURED_ORIGINAL59_REPAIR_UNINVOKED");eq("graph.own."+n.module+".object",n.object,null);}
    else{add("graph.accepted."+n.module+".exists",!!r);eq("graph.accepted."+n.module+".source",n.source,r?.source);eq("graph.accepted."+n.module+".imports",n.imports,r?.imports);eq("graph.accepted."+n.module+".object",n.object,r?.object);eq("graph.accepted."+n.module+".status",n.status,"ACCEPTED");}
    for(const im of n.imports){expectedEdges.push({from:n.module,to:im});add("graph.edge_available."+n.module+"->"+im,nodeMap.has(im)||im==="Lean"||im==="Std");}
  }
  const edgeKey=e=>e.from+" -> "+e.to;
  eq("graph.exact_edges",G.edges.map(edgeKey).sort(),expectedEdges.map(edgeKey).sort());
  eq("graph.unique_edges",new Set(G.edges.map(edgeKey)).size,G.edges.length);
  eq("graph.project_edges",G.edges.filter(e=>e.to.startsWith("P196.")).length,159);
  eq("graph.sdk_edges",G.edges.filter(e=>!e.to.startsWith("P196.")).length,5);
  eq("graph.SDK_names",[...new Set(G.edges.filter(e=>!e.to.startsWith("P196.")).map(e=>e.to))].sort(),["Lean","Std"]);eq("graph.SDK_list",G.sdk.slice().sort(),["Lean","Std"]);
  const seen=new Set(),visit=m=>{if(seen.has(m))return;seen.add(m);for(const n of nodeMap.get(m)?.imports||[])if(nodeMap.has(n))visit(n);};ownModules.forEach(visit);eq("graph.exact_reachability",[...seen].sort(),[...nodeMap.keys()].sort());
  eq("support.count",A.accepted_dependency_sources.length,10);
  for(const s of A.accepted_dependency_sources){
    const tag="support."+s.module,r=registry.get(s.module);
    pin(tag+".source",s.full_source,s.source);
    for(const field of ["source","imports","object","destination","provider"])eq(tag+"."+field,s[field],r?.[field]);
    eq(tag+".imports_text",lines(s.full_source,/^import .+$/gm).map(x=>x.slice(7)),s.imports);
    const ds=decls(s.full_source);
    let previous=-1;
    s.declarations.forEach((d,j)=>{
      const p=s.full_source.indexOf(d.body,previous+1);
      add(tag+".region."+j+".whole_text",p>=0);
      add(tag+".region."+j+".ordered",p>previous);
      if(p>=0){eq(tag+".region."+j+".header",s.full_source.slice(p,p+d.header.length),d.header);eq(tag+".region."+j+".first",s.full_source.slice(p).split("\n")[0],d.first);}
      previous=p;
    });
    for(let j=0;j<ds.length;j++){const d=ds[j];add(tag+".independent_decl."+j+".covered",s.declarations.some(x=>x.body.includes(d.body)||x.body.trimEnd()===d.body));}
    // The author's textual regions retain two private noncomputable instances inside preceding Gate regions.
    // They are independently identified and covered above; no claim that this metadata is a Lean AST.
  }
  const rules=A.direct_binding_rules;
  for(const [short,names]of Object.entries(rules)){
    const candidates=A.accepted_dependency_sources.filter(s=>s.module.endsWith("."+short+"Algebra"));
    add("direct."+short+".defining_source",candidates.length===1);
    for(const name of names){if(short==="Terminal76Boundary"&&name!=="step"){add("direct."+short+"."+name+".transitive_import_scope",nodeMap.has("P196.W20ScalarT240.Spec"));continue;}
      add("direct."+short+"."+name+".definition",candidates.some(s=>new RegExp("^(?:(?:private|protected|noncomputable)\\s+)*(?:theorem|lemma|def|abbrev|structure)\\s+"+name+"\\b","m").test(s.full_source)));
    }
  }
  for(const n of C.index.parsed.files){const p=n.pin||n.identity; const raw=C.fileTexts[p?.git_blob]; add("index."+n.path+".known",typeof raw==="string"); if(typeof raw==="string")pin("index."+n.path,raw,p);}
  return {schema:"P196_NATIVE60_ROOT_SIX_REPAIR_INDEPENDENT_STATIC_CHECKS_V1",status:findings.length?"OPEN_FINDINGS":"CLOSED_STATIC_CHECKS",checks,findings,summary:{static_checks:checks.length,findings:findings.length,subjects:6,headers:declCount,unchanged_whole_declarations:unchanged,ordered_audits:auditCount,changed_declarations:declCount-unchanged,literal_edit_records:I.edits.length,literal_edit_sites:editSites,full_supporting_sources:A.accepted_dependency_sources.length,graph_nodes:nodeMap.size,project_edges:159,sdk_edges:5},changes,current_binding_overlay:currentBindings,source_execution:0,provider_execution:0,classifier_evaluation:0,controller_execution:0};
}

function reviewFiniteText(C){
 const checks=[],findings=[];
 const add=(id,ok,detail)=>{const x={id,ok:!!ok};if(detail!==undefined)x.detail=detail;checks.push(x);if(!ok)findings.push(x);};
 for(const item of [{i:57,variables:[["x",19,"xv","xeq"],["a",2,"av","aeq"],["b",2,"bv","beq"],["c",2,"cv","ceq"],["d",2,"dv","deq"]],property:"IncomingPort"},{i:28,variables:[["i",6,"iv","ieq"],["n",19,"nv","neq"],["p",2,"pv","peq"],["q",2,"qv","qeq"],["r",2,"rv","req"]],property:"FourIncoming"}]){
  const raw=C.newSources[item.i].raw;
  for(const [v,n,h,e]of item.variables){
   const start=raw.indexOf("have "+h+" : "),end=raw.indexOf(" := by",start),clause=raw.slice(start+("have "+h+" : ").length,end);
   add("finite."+item.i+"."+v+".exact_domain",clause===Array.from({length:n},(_,i)=>v+".val="+i).join(" ∨ "));
   add("finite."+item.i+"."+v+".bound_source",raw.includes("have bound := "+v+".isLt"));
   add("finite."+item.i+"."+v+".all_cases",raw.includes("rcases "+h+" with "+Array(n).fill(e).join(" | ")));
  }
  add("finite."+item.i+".same_closed_property",raw.includes("simp only ["+item.variables.map(x=>x[3]).join(",")+","+item.property+"] <;> decide +kernel"));
 }
 const r63=C.newSources[63].raw;
 add("return63.scalar_clear_12",(r63.match(/clear uimage vimage ib kb/g)||[]).length===12);
 add("return63.exfalso_5",(r63.match(/^\s+exfalso$/gm)||[]).length===5);
 add("return63.constructed_7",(r63.match(/^\s+exact Or\.(?:inl|inr)/gm)||[]).length===7);
 const support=C.api.parsed.accepted_dependency_sources.find(s=>s.module.endsWith(".Terminal13LowFifthAlgebra"));
 add("return63.FifthCover.bound",support.full_source.includes("(k=1 ∧ ((v=12 ∧ a=1) ∨ (v=13 ∧ a=0)"));
 add("return63.parameter_order",r63.includes("theorem return_selected (b c i k m K V A z u : Nat)"));
 add("return63.OOM_qualification",C.api.parsed.qualification.includes("not a proven compiler cause"));
 return {checks,findings};
}

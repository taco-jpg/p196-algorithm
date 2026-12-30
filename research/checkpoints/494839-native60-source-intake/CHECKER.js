function intakeStatic60(){
 const {textPin}=eval(load("cut69/hash_helper_raw")+";({textPin})");
 const subjects=load("native60/candidate_subjects"),bodies=load("native60/candidate_source_bodies"),prior=load("repair59/manifest_data"),rec=load("repair59/record_data"),registry=load("repair59/registry1038_data"),ledger=load("repair59/ledger710_data");
 const checks=[];const check=(name,ok,detail)=>{checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pass=[0,1,2,4,5,6,7,17,23,25,30,40,41,53,71,73],rejected=[3,8,14,20,24,26,28,57,63];
 check("subjects72",subjects.length===72);check("baseline1038",registry.length===1038);check("barrier710",ledger.count===710&&ledger.consumed_source_ids.length===710);
 const known=new Map(registry.map(x=>[x.module,x])),seen=new Set(),all=new Map(registry.map(x=>[x.module,x]));
 const groups=Object.fromEntries(load("native60/next8_inventory_data").closed_peers.map(p=>[p.pair,{author_inventory:load("native60/next8_inventory_pin"),independent_peer:p.index,current_overlay:null}]));
 groups.No18={author_index:load("native60/no18_index_pin"),independent_peer:load("native60/no18_peer_pin"),current_overlay:null};
 groups.No9={author_index:load("native60/no9_index_pin"),independent_peer:load("native60/no9_peer_pin"),current_overlay:load("native60/no9_overlay_pin")};
 groups.P15={author_index:load("native60/p15_index_pin"),independent_peer:load("native60/p15_peer_pin"),current_overlay:load("native60/p15_overlay_pin")};
 let projectEdges=0,cohortEdges=0,acceptedEdges=0,sdkEdges=0;
 for(const [i,s] of subjects.entries()){
   const raw=bodies[s.source.git_blob];check("wholeSource:"+i,typeof raw==="string"&&eq(textPin(raw),s.source));check("index:"+i,s.index===i);
   const lines=raw.split("\n"),imports=lines.filter(l=>/^import\s/.test(l)).flatMap(l=>l.replace(/^import\s+/,"").trim().split(/\s+/));
   const ns=lines.filter(l=>/^namespace\s/.test(l));check("one namespace:"+i,ns.length===1);
   const prefix=ns[0].slice("namespace ".length).trim();const auditLines=lines.filter(l=>/^#print axioms /.test(l));
   const audits=auditLines.map(l=>{const n=l.slice("#print axioms ".length).trim();return n.startsWith("W20ScalarT240.")?n:prefix+"."+n});
   check("imports:"+i,eq(imports,s.imports));
   if(i<58)check("prior ordered audits:"+i,eq(audits,s.audits));
   else {
     const advertised=s.historical_source_metadata.audit_lines||s.historical_source_metadata.literal_ordered_audits||s.historical_source_metadata.audits;
     check("new literal or qualified audits:"+i,eq(advertised,auditLines)||eq(advertised,audits));
     s.audits=audits;s.source_review_authority=groups[s.new_pair];
   }
   s.literal_ordered_audits=auditLines;s.options=lines.filter(l=>l.startsWith("set_option "));
   check("safe project path:"+i,s.relative_source===s.module.replaceAll(".","/")+".lean");
   check("fresh consumed:"+i,!ledger.consumed_source_ids.includes(s.source.git_blob));check("fresh accepted:"+i,!registry.some(r=>r.source.git_blob===s.source.git_blob));
   check("unique module:"+i,!seen.has(s.module)&&!known.has(s.module));seen.add(s.module);
   check("imports topo:"+i,imports.every(n=>known.has(n)||n==="Lean"||n==="Std"));
   for(const n of imports){if(n==="Lean"||n==="Std")sdkEdges++;else{projectEdges++;if(registry.some(r=>r.module===n))acceptedEdges++;else cohortEdges++;}}
   known.set(s.module,s);all.set(s.module,s);
   if(i<58){const old=prior.subjects[s.original59_index],row=rec.dispositions[s.original59_index];
     check("same original disposition:"+i,eq(s.original59_disposition,row));
     if(s.partition==="unchanged_uninvoked"){check("actual blocked:"+i,row.classification==="EXPLICIT_UNINVOKED"&&row.raw_status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER");for(const k of ["module","relative_source","source","imports","audits"])check("unchanged "+k+":"+i,eq(s[k],old[k]));}
     else{check("actual failed:"+i,rejected.includes(s.original59_index)&&row.raw_status==="REJECTED");for(const k of ["module","relative_source","imports","audits"])check("repair preserved "+k+":"+i,eq(s[k],old[k]));check("changed source:"+i,s.source.git_blob!==old.source.git_blob);check("current peer:"+i,!!s.source_review_authority.independent_peer?.git_blob);}
   }else check("closed new peer:"+i,!!s.source_review_authority.independent_peer?.git_blob);
 }
 check("exact base order",eq(subjects.slice(0,58).map(s=>s.original59_index),Array.from({length:74},(_,i)=>i).filter(i=>!pass.includes(i))));
 check("nine repairs",eq(subjects.filter(s=>s.partition==="measured_repair").map(s=>s.original59_index),rejected));check("49 unchanged",subjects.filter(s=>s.partition==="unchanged_uninvoked").length===49);check("14 new",subjects.filter(s=>s.partition==="new_math").length===14);
 check("audit449",subjects.reduce((a,s)=>a+s.audits.length,0)===449);
 const done=new Set(),busy=new Set(),edges=[],external=new Set();
 function visit(n){if(done.has(n))return;check("cycle:"+n,!busy.has(n));busy.add(n);const s=all.get(n);check("project provider:"+n,!!s);if(!seen.has(n))external.add(n);for(const v of s.imports){edges.push([n,v]);if(v!=="Lean"&&v!=="Std")visit(v);}busy.delete(n);done.add(n);}
 for(const s of subjects)visit(s.module);
 const summary={subjects:72,ordered_audits:449,source_bytes:subjects.reduce((a,s)=>a+s.source.bytes,0),measured_original59_repairs:9,unchanged_original59_explicit_uninvoked:49,new_mathematical_modules:14,accepted_external_providers:external.size,full_import_closure:done.size,project_import_edges:edges.filter(e=>e[1]!=="Lean"&&e[1]!=="Std").length,sdk_import_edges:edges.filter(e=>e[1]==="Lean"||e[1]==="Std").length,total_import_edges:edges.length,direct_project_import_edges:projectEdges,direct_cohort_import_edges:cohortEdges,direct_accepted_import_edges:acceptedEdges,direct_sdk_import_edges:sdkEdges,missing_imports:0,cycles:0};
 store("native60/candidate_subjects",subjects);store("native60/intake_groups",groups);store("native60/intake_counts",summary);store("native60/intake_checks_data",{schema:"P196_NATIVE60_SOURCE_INTAKE_STATIC_CHECKS_V1",checks,summary,findings:[],execution_count:0});store("native60/intake_closure",Array.from(done).sort().map(n=>({module:n,source:all.get(n).source,imports:all.get(n).imports,status:seen.has(n)?"CURRENT_SOURCE_ONLY_UNINVOKED":"ACCEPTED1038_RESTORE_ONLY"})));
 return {summary,checks:checks.length,findings:[]};
}

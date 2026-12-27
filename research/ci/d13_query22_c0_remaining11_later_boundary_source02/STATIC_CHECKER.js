function verifyRemaining11(I,H,U,D){
 const W=I.W,c=W.caller,old=I.old,ctx=I.ctx,prior=I.prior,rows=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,ok,detail)=>rows.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const pinOnly=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});
 ck("actual373 modules",Object.keys(ctx.modules).length===373);
 ck("actual926 files",Object.keys(ctx.files).length===926);
 ck("complete actual module map",eq(c.modules,ctx.modules));
 ck("context exact",eq(c.accepted_context,W.closed.context));
 ck("prior369 context exact",eq(c.base369_context,old.accepted_context));
 for(const[m,r]of Object.entries(prior.modules))ck("prior module "+m,eq(ctx.modules[m],r));
 for(const[p,r]of Object.entries(prior.files))ck("prior file "+p,eq(ctx.files[p],r));
 const prefix=old.target_order.slice(0,4),newModules=Object.keys(ctx.modules).filter(m=>!Object.hasOwn(prior.modules,m)),newFiles=Object.keys(ctx.files).filter(p=>!Object.hasOwn(prior.files,p));
 ck("only four completed modules",eq(newModules,prefix));
 ck("only eight completed files",eq(newFiles,prefix.flatMap(m=>[ctx.modules[m].source,ctx.modules[m].object])));
 ck("closed original budgets",eq(W.closed.original_acquisitions,{log:1,carrier:4,decode:4,closed:true}));
 ck("fourteen accepted audits",W.closed.audits===14);
 ck("exact original receipt parent",c.parent_commit===W.config.parent&&W.closed.receipt===W.config.parent);
 ck("eleven suffix only",eq(c.target_order,old.target_order.slice(4))&&Object.keys(c.targets).length===11);
 for(const m of prefix)ck("accepted removed from targets "+m,!Object.hasOwn(c.targets,m));
 let audits=0;const first=c.target_order[0];
 for(let i=0;i<c.target_order.length;i++){
  const m=c.target_order[i],t=c.targets[m],r=W.records.targets[i],s=I.texts[r.source.blob],a=I.texts[r.audit.blob];
  audits+=t.endpoints.length;
  ck("source order "+m,r.module===m&&r.order===i);
  ck("not already accepted "+m,!Object.hasOwn(ctx.modules,m));
  ck("imports binding "+m,eq(t.imports,r.imports));
  ck("endpoints binding "+m,eq(t.endpoints,r.endpoints));
  ck("source pin binding "+m,t.source_blob===r.source.blob&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes&&t.public_source_path===r.source.path);
  ck("audit pin binding "+m,eq(t.audit,r.audit));
  ck("source canonical "+m,t.source==="sources/"+m.replaceAll(".","/")+".lean");
  ck("object canonical "+m,t.object==="lib/"+m.replaceAll(".","/")+".olean");
  ck("source pending "+m,r.new_compilation===true&&r.native_acceptance===false);
  ck("source raw identity "+m,eq(H.pinText(s),pinOnly(r.source)));
  ck("source raw imports "+m,eq([...s.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(z=>z[1]),t.imports));
  const inline=[...s.matchAll(/^#print axioms (\S+)\s*$/gm)].map(z=>z[1]);
  ck("inline endpoints "+m,eq(inline,t.endpoints));
  ck("audit raw identity "+m,eq(H.pinText(a),pinOnly(r.audit)));
  ck("external audit commands "+m,eq(a.trim().split(/\r?\n/).map(x=>x.trim().replace(/^#print axioms /,"")),t.endpoints));
  if(i>0){ck("unchanged target "+m,eq(t,old.targets[m]));const ro=U.clone(I.oldRecords.targets[i+4]);ro.order=i;ck("unchanged source record "+m,eq(r,ro));}
 }
 ck("thirtytwo audits",audits===32);
 ck("measured source02 exact",W.revision.source.blob==="ea10216174ff6b9cbba39be4fe5a1296bc7f0317"&&W.revision.peer.blob==="1b3b4f03b674eec2ba19e98872c5a40cd1095d9a");
 const expected={...ctx.files};for(const m of c.target_order){const t=c.targets[m];ck("staging collision absent "+m,!Object.hasOwn(expected,t.source));expected[t.source]={sha256:t.source_sha256,bytes:t.source_bytes};}
 ck("937 staged files",eq(c.files,expected)&&Object.keys(c.files).length===937);
 for(const[p,r]of Object.entries(old.public_files))ck("prior public pin "+p,eq(c.public_files[p],r));
 ck("6976 original public pins",Object.keys(old.public_files).length===6976);
 for(const[p,r]of Object.entries(c.public_files)){
  ck("strict two key public "+p,eq(Object.keys(r).sort(),["bytes","sha256"]));
  ck("registered public "+p,!!I.registry[p]&&r.sha256===I.registry[p].sha256&&r.bytes===I.registry[p].bytes);
  ck("bounded public "+p,Number.isInteger(r.bytes)&&r.bytes>=0&&r.bytes<=32*1024**2);
 }
 ck("caller below8MiB",W.controls.caller.bytes<8*1024**2);
 const priorRefs=[];function refs(x,where,out){if(x&&typeof x==="object"){if(!Array.isArray(x)&&typeof x.path==="string"&&typeof x.sha256==="string"&&Object.hasOwn(x,"bytes"))out.push({...x,where});for(const[k,v]of Object.entries(x))refs(v,where+"/"+k,out);}}
 refs(old,"old",priorRefs);const priorHistoric=new Set(priorRefs.filter(p=>!I.registry[p.path]).map(p=>JSON.stringify([p.path,p.sha256,p.bytes])));
 const allRefs=[];refs(c,"caller",allRefs);
 const historical=new Map;
 for(const p of allRefs){
  const id=JSON.stringify([p.path,p.sha256,p.bytes]);
  if(I.registry[p.path])ck("recursive current binding "+p.where,eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));
  else{ck("unchanged historical locator "+p.where,priorHistoric.has(id));historical.set(id,{path:p.path,sha256:p.sha256,bytes:p.bytes});}
 }
 ck("six historical locators remain unchanged",historical.size===6);
 ck("local helper binding unchanged",eq(c.local_original_scalar_copy,old.local_original_scalar_copy));
 ck("local entries pin unchanged",eq(c.local_original_entries,old.local_original_entries));
 ck("local leaf module names",eq(c.local_original_scalar_copy.module_order,["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"]));
 for(const m of c.local_original_scalar_copy.module_order)ck("qualified local full row "+m,eq(c.modules[m],old.modules[m]));
 ck("qualified original command flags retained",c.scope.includes("without warningAsError")&&c.scope.includes("No hosted local receipt"));
 ck("twenty hosted groups",c.accepted_after322_groups.length===20);
 for(let i=0;i<19;i++)ck("original group preserved "+i,eq(c.accepted_after322_groups[i],old.accepted_after322_groups[i]));
 ck("closed prefix exact group",eq(c.accepted_after322_groups[19],I.group));
 const gm=[];
 for(const g of c.accepted_after322_groups){
  for(const m of g.modules){
   gm.push(m);const p=g.pairs[m],r=ctx.modules[m];
   ck("original group module "+m,!!r);
   ck("original group source "+m,p.source.sha256===r.source_sha256&&p.source.bytes===r.source_bytes);
   ck("original group object "+m,p.object_sha256===r.object_sha256&&p.object_bytes===r.object_bytes);
   for(const k of["source","encoded_object"])ck("original group public pair "+m+"/"+k,eq(c.public_files[p[k].path],{sha256:p[k].sha256,bytes:p[k].bytes}));
  }
  for(const[k,p]of Object.entries(g.records))ck("original record pin "+g.label+"/"+k,eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));
 }
 ck("49 distinct additional hosted pairs",gm.length===49&&new Set(gm).size===49);
 const master=I.master;ck("completed prefix metadata",eq(master.completed_targets,prefix));ck("master failed preserved",master.status==="failed");
 for(const m of prefix){const a=master.targets[m],r=ctx.modules[m];ck("accepted status "+m,a.status==="passed"&&a.stage==="complete");ck("accepted original object "+m,a.object_sha256===r.object_sha256);for(const k of["build","replay","endpoint_audit"]){const z=a[k];ck("original successful "+m+"/"+k,z.status==="passed"&&z.exit_code===0&&!z.wall_timeout);ck("original limits "+m+"/"+k,z.cpu_limit_seconds===1200&&z.wall_limit_seconds===1210&&z.address_space_limit_bytes===8*1024**3&&z.LEAN_NUM_THREADS==="1");}}
 const accepted=new Set,active=new Set,done=new Set,edges=[],topological=[];
 function visit(m){if(done.has(m))return;if(active.has(m))throw Error("dependency cycle "+m);active.add(m);const r=c.targets[m]||ctx.modules[m];if(!r)throw Error("unbound project "+m);if(ctx.modules[m])accepted.add(m);for(const d of r.imports){edges.push([m,d]);if(c.targets[d]||ctx.modules[d])visit(d);else ck("core import "+m+"/"+d,!d.startsWith("P196.")&&!d.startsWith("Query22C0"));}active.delete(m);done.add(m);topological.push(m);}
 c.target_order.forEach(visit);const ao=[...accepted].sort();
 ck("181 exact accepted imports",ao.length===181);
 ck("caller closure arrays",eq(c.current_accepted_import_closure,ao)&&eq(c.target_reachable_project_dependencies,ao)&&c.target_reachable_project_dependency_count===181);
 ck("closure edges",eq(W.closure.edges,edges));ck("closure topology",eq(W.closure.topological,topological));
 for(const m of ao)ck("complete closure row "+m,eq(W.closure.accepted_modules[m],ctx.modules[m]));
 function textDelta(d,before,after){
  let s=before;for(const e of d.edits){ck("edit occurrence count "+d.label+"/"+e.label,e.occurrences===e.positions_before.length&&e.occurrences===e.positions_after.length);for(const p of [...e.positions_before].reverse()){ck("forward literal "+d.label+"/"+e.label+"/"+p,s.slice(p,p+e.before.length)===e.before);s=s.slice(0,p)+e.after+s.slice(p+e.before.length);}}ck("whole forward "+d.label,s===after);
  s=after;for(const e of [...d.edits].reverse())for(const p of [...e.positions_after].reverse()){ck("inverse literal "+d.label+"/"+e.label+"/"+p,s.slice(p,p+e.after.length)===e.after);s=s.slice(0,p)+e.before+s.slice(p+e.after.length);}ck("whole inverse "+d.label,s===before);
  ck("delta input identity "+d.label,eq(H.pinText(before),d.before));ck("delta output identity "+d.label,eq(H.pinText(after),d.after));
 }
 const cd=JSON.parse(W.files[W.deltas.controllers.path].text),ds={wrapper:JSON.parse(W.files[W.deltas.wrapper.path].text),...cd.controls,workflow:JSON.parse(W.files[W.deltas.workflow.path].text)};
 const nt=Object.fromEntries(["wrapper","gate","report","publisher","workflow"].map(k=>[k,W.files[W.controls[k].path].text]));
 for(const k of Object.keys(ds))textDelta(ds[k],I.baseText[k],nt[k]);
 const jd=JSON.parse(W.files[W.deltas.caller.path].text);
 ck("caller full forward",U.json(D.reorder(D.apply(old,jd.operations,false),jd.serialization.forward_key_orders))===W.files[W.controls.caller.path].text);
 ck("caller full inverse",U.json(D.reorder(D.apply(c,jd.operations,true),jd.serialization.inverse_key_orders))===I.oldCallerText);
 for(const[o,i]of jd.operations.map((o,i)=>[o,i]))ck("caller operation supported "+i,["add","remove","replace"].includes(o.op)&&Array.isArray(o.path)&&o.path.length>0);
 const va="    for group in c['accepted_after322_groups']:",vb="    assert set(recovered) == ADDED";
 const chunk=s=>s.slice(s.indexOf(va),s.indexOf(vb,s.indexOf(va)));
 const validation=chunk(nt.wrapper);ck("whole8534 validator exact",validation===chunk(I.baseText.wrapper)&&H.pinText(validation).bytes===8534&&H.pinText(validation).sha256==="17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681");
 function fn(s,n){const a=s.indexOf("def "+n+"(");let b=s.indexOf("\ndef ",a+1);if(b<0)b=s.indexOf("\nif __name__",a+1);if(a<0)throw Error("missing routine "+n);return s.slice(a,b<0?s.length:b);}
 for(const n of["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ck("unchanged gate routine "+n,fn(I.baseText.gate,n)===fn(nt.gate,n));
 ck("validate_plan count only",fn(nt.gate,"validate_plan").replace("== 373","== 369")===fn(I.baseText.gate,"validate_plan"));
 function lit(s,start,end){const a=s.indexOf(start)+start.length,b=s.indexOf(end,a);if(a<start.length||b<0)throw Error("literal block "+start);return JSON.parse(s.slice(a,b));}
 ck("wrapper49 names",eq(lit(nt.wrapper,"ADDED = set(",")\nLATER1").sort(),gm.sort()));
 ck("wrapper11 order",eq(lit(nt.wrapper,"NEW = ","\nPREFIX5"),c.target_order));
 ck("wrapper four-prefix exact",eq(lit(nt.wrapper,"C0PREFIX4 = set(",")\nNEW"),prefix));
 ck("current context SHA binding",nt.wrapper.includes("CONTEXT_SHA = '"+c.accepted_context.sha256+"'")&&nt.gate.includes("CONTEXT_SHA = '"+c.accepted_context.sha256+"'"));
 ck("prior369 SHA binding",nt.wrapper.includes("BASE369_SHA = '"+old.accepted_context.sha256+"'"));
 ck("local helper SHA binding",nt.wrapper.includes("LOCAL_HELPER_SHA = '"+old.local_original_scalar_copy.helper.sha256+"'"));
 ck("all current output roots",["gate","report","publisher","workflow"].every(k=>nt[k].includes(W.config.output_prefix))&&!nt.workflow.includes("d13-query22-c0-remaining15-high-pair-source03"));
 ck("current report roots",["report","publisher"].every(k=>nt[k].includes(W.config.report_prefix)));
 ck("workflow exact branch",nt.workflow.includes("branches: ["+W.config.branch+"]")&&nt.publisher.includes(W.config.branch)&&c.branch===W.config.branch);
 ck("workflow no permissive extra event",/^on:\n  push:\n    branches: \[[^\n]+\]\n    paths:/m.test(nt.workflow)&&!/\n  (?:workflow_dispatch|pull_request|create|delete|workflow_run|schedule):/.test(nt.workflow));
 ck("workflow caller hash",nt.workflow.includes(W.controls.caller.sha256));
 for(const n of["report","publisher"])ck("workflow "+n+" hash",nt.workflow.includes(W.controls[n].sha256));
 ck("workflow controller delta hash",nt.workflow.includes(W.deltas.controllers.sha256));
 ck("unchanged runtime limits",eq(W.plan.limits,I.baselineLimits));
 ck("guard and activation absent",W.plan.guard_created===false&&W.plan.ref_actions===0);
 ck("zero original proof helper",W.plan.proof_calls===0&&W.plan.original_provider_calls===0&&(W.plan.helper_calls===0||W.plan.helper_calls===undefined));
 ck("no fresh parser claim",W.plan.syntax_qualification.includes("no fresh Python AST or YAML parser invocation"));
 ck("source qualification preserves absence of native claim",W.revision.qualification.includes("Native acceptance is pending"));
 const failures=rows.filter(r=>!r.pass);
 return{schema:"p196.remaining11.source02.static-evidence.v1",status:failures.length?"BLOCKED":"PASS",checks:rows.length,failures,rows,historical_locators:[...historical.values()],counts:W.counts,metadata_only:true,source_or_control_execution:0,original_actions:0,construction_qualification:I.construction};
}

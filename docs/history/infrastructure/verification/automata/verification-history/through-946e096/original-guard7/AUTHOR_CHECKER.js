function verifyGuard7Preparation(C,H){
  const rows=[];
  const canon=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(label,a,b)=>rows.push({label,pass:canon(a)===canon(b)});
  const ok=(label,x)=>rows.push({label,pass:!!x});
  const pin=(label,text,p)=>eq(label,H.textPin(text),p);
  const path=(o,p)=>p.reduce((v,k)=>v[k],o);
  const pythonBody=(s,n)=>{const a=s.indexOf("def "+n+"(");if(a<0)throw Error(n);const tail=s.slice(a);const m=/\n(?=def |class |if __name__)/.exec(tail);return (m?tail.slice(0,m.index):tail).trimEnd();};
  const printed=s=>Array.from(s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)).map(m=>({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)}));
  const imports=s=>s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
  let s=C.inverse.complete_before;
  eq("whole parent",s,C.parent_controller);
  for(const [i,o] of C.inverse.sequential_operations.entries()){
    eq("controller inverse region "+i,s.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);
    s=s.slice(0,o.offset_utf16)+o.insert+s.slice(o.offset_utf16+o.remove.length);
  }
  eq("whole forward controller",s,C.controller);pin("current controller pin",s,C.pins.controller);
  for(const [i,o] of C.inverse.reverse_operations.entries()){
    eq("controller reverse region "+i,s.slice(o.offset_utf16,o.offset_utf16+o.remove.length),o.remove);
    s=s.slice(0,o.offset_utf16)+o.insert+s.slice(o.offset_utf16+o.remove.length);
  }
  eq("whole reverse controller",s,C.parent_controller);
  eq("retained function count",C.inverse.retained_function_names.length,24);
  for(const n of C.inverse.retained_function_names)eq("literal historical "+n,pythonBody(C.controller,n),pythonBody(C.parent_controller,n));
  eq("literal failure and cloud tail",C.controller.slice(C.controller.indexOf('if __name__=="__main__":')),C.parent_controller.slice(C.parent_controller.indexOf('if __name__=="__main__":')));
  eq("top-level functions",Array.from(C.controller.matchAll(/^def /gm)).length,28);
  eq("embedded new helper",pythonBody(C.controller,"restore_original_guard6_passes"),C.helper.trimEnd());
  ok("correct member counter",C.helper.includes('inventory["counts"]["raw_files"]')&&!C.helper.includes('inventory["counts"]["files"]'));
  ok("copy helper invokes no compiler",!/\b(?:invoke_original_guard|import_type_audit|install_runtime|subprocess)\s*\(/.test(C.helper));
  ok("copy helper no artifact API",!/\b(?:download|api_json|request)\s*\(/.test(C.helper));
  const main=pythonBody(C.controller,"main");
  ok("no historical quarantine call",!main.includes("restore_original_guard5_quarantine("));
  ok("restoration precedes runtime",main.indexOf("restore_original_guard6_passes(")<main.indexOf("install_runtime("));
  ok("empty current type result list",main.includes("type_results=[]"));
  const oldloop=pythonBody(C.parent_controller,"main").split('    for index,target in enumerate(m["build_order"]):')[1].split("    dependency_calls=")[0];
  const newloop=main.split('    for index,target in enumerate(m["build_order"]):')[1].split("    dependency_calls=")[0];
  eq("literal invocation/audit loop except origin label",newloop,oldloop.replaceAll("ORIGINAL_GUARD6_SOURCE_BUILD","ORIGINAL_GUARD7_SOURCE_BUILD"));
  const m=C.manifest,a=C.authority,sel=C.selection,targets=m.build_order,types=C.types;
  for(const k of ["selection","counts","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","source_reviews"])eq("authority "+k,a[k],m[k]);
  for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","source_bundle","public_types","source_reviews"])eq("selection "+k,sel[k],m[k]);
  eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
  eq("disabled author authority",a.execution_authorized,false);eq("disabled author status",a.status,"DISABLED_PENDING_ROOT_FREEZE");
  ok("disabled author controller",C.controller.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"'));
  eq("Root exact eight source ids",targets.map(t=>t.source.git_blob),a.source_ids);
  eq("no dependency compiler subjects",a.dependency_cache_source_ids,[]);
  eq("source count",targets.length,8);eq("source bytes",targets.reduce((n,t)=>n+t.source.bytes,0),59711);
  eq("source audits",targets.reduce((n,t)=>n+t.audits.length,0),58);
  eq("new type counts",types.new_modules.map(x=>x.rows.length),[24,2,28,3,6,11,6,2]);
  eq("new type total",types.new_modules.reduce((n,x)=>n+x.rows.length,0),82);
  eq("prior type156",types.core.rows.length+types.prior_guard3_passed_modules.reduce((n,x)=>n+x.rows.length,0)+types.prior_guard4_passed_modules.reduce((n,x)=>n+x.rows.length,0)+types.prior_guard6_passed_modules.reduce((n,x)=>n+x.rows.length,0),156);
  eq("source bundle8",C.bundle.rows.length,8);
  const seen=new Set(C.providers.map(x=>x.module)),entered=new Set(C.batch.results.map(r=>r.source.git_blob));
  eq("provider count",seen.size,19);eq("provider bytes",C.providers.reduce((n,x)=>n+x.object.bytes,0),25480592);
  for(const [i,t] of targets.entries()){
    const raw=C.bundle.rows[i].full_source,d=m.new_source_public_type_audits[i],dr=C.driver_texts[i];
    pin("source"+i,raw,t.source);eq("source bundle binding"+i,C.bundle.rows[i].source,t.source);
    eq("subject indices"+i,[t.index,t.new_subject_index],[i,i]);eq("source imports"+i,imports(raw),t.imports);
    for(const im of t.imports)ok("dependency "+i+" "+im,seen.has(im)||["Lean","Std"].includes(im));
    ok("source unique module"+i,!seen.has(t.module));seen.add(t.module);
    ok("no consumed original6 identity"+i,!entered.has(t.source.git_blob));
    ok("no copied source selected"+i,!C.providers.some(p=>p.source.git_blob===t.source.git_blob));
    eq("source options"+i,raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
    eq("literal source audits"+i,raw.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
    ok("no proof bypass"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw));
    eq("source API binding"+i,path(C.source_apis[i],t.source_authority_binding.api_source_path),t.source);
    eq("source peer binding"+i,path(C.source_peers[i],t.source_authority_binding.peer_source_path),t.source);
    eq("source peer status"+i,C.source_peers[i].status,t.source_authority_binding.peer_status);
    eq("type module"+i,types.new_modules[i].module,t.module);eq("type source"+i,types.new_modules[i].source,t.source);
    eq("type driver descriptor"+i,d,t.public_type_audit);pin("type driver pin"+i,dr,d.source);
    eq("driver exact audit order"+i,dr.split("\n").filter(x=>x.startsWith("#print axioms ")),d.audits.map(n=>"#print axioms "+n));
    eq("driver public example count"+i,Array.from(dr.matchAll(/^example\b/gm)).length,d.public_type_count);
    eq("source/type audit agreement"+i,d.audits,t.audits);
    for(const [j,row] of types.new_modules[i].rows.entries()){
      ok("complete source type header"+i+":"+j,raw.includes(row.full_type));
      ok("complete imported example"+i+":"+j,dr.includes(row.example.trim()));
    }
    if(i<3){
      const oi=[0,1,3][i],prev=C.original_manifest.build_order[oi];
      eq("prior whole descriptor"+i,t.historical_guard6_descriptor,prev);
      for(const k of ["imports","options","audits","literal_ordered_audits","public_type_audit"])eq("unchanged source interface"+i+":"+k,t[k],prev[k]);
      if(i===1)eq("explicit noentry source",t.source,C.batch.uninvoked[0].source);
      else{
        const inv=C.measured_inverses[i===0?0:1];let original=C.original_source_texts[oi];
        for(const [j,op]of inv.operations.entries()){
          const before=i===0?op.before:op.remove,after=i===0?op.after:op.insert;
          eq("measured edit"+i+":"+j,original.slice(op.offset_utf16,op.offset_utf16+before.length),before);
          original=original.slice(0,op.offset_utf16)+after+original.slice(op.offset_utf16+before.length);
        }
        eq("whole measured repaired source"+i,original,raw);
      }
    }
  }
  const d=C.restoration,inv=C.inventory,review=C.root_review,ac=C.acceptance,b=C.batch,cache=C.cache;
  eq("original inventory cardinality",inv.files.length,266);eq("original counter raw_files",inv.counts.raw_files,266);
  eq("original inventory rawbytes",inv.files.reduce((n,x)=>n+x.bytes,0),3765528);eq("Rootreview findings",review.counts.findings,0);
  eq("accepted2",ac.accepted.length,2);eq("original6 resultindices",b.results.map(x=>x.index),[0,2,3]);eq("original6 results",b.results.map(x=>x.status),["REJECTED","PASS","REJECTED"]);eq("noentry indices",b.uninvoked.map(x=>x.index),[1]);
  const indexed=Object.fromEntries(inv.files.map(x=>[x.path,x]));
  const get=item=>{const x=indexed[item.path];for(const k of ["git_blob","bytes","sha256"])eq("member "+item.path+" "+k,x[k],item.pin[k]);if(!item.path.endsWith(".olean")){const s=C.original_texts[item.path];pin("member text "+item.path,s,item.pin);return s;}return null;};
  for(const [k,item]of Object.entries(d.control_members)){const v=get(item);eq("whole original control "+k,JSON.parse(v),C.controls[k]);}
  for(const [i,row]of d.rows.entries()){
    for(const [k,v]of Object.entries(ac.accepted[i]))eq("admitted provider"+i+":"+k,row[k],v);
    const raw=Object.fromEntries(Object.entries(row.evidence).map(([k,item])=>[k,get(item)]));
    const typed=Object.fromEntries(Object.entries(row.type_evidence).map(([k,item])=>[k,get(item)]));
    const p=JSON.parse(raw.receipt),q=JSON.parse(raw.qualified_receipt),consumed=JSON.parse(raw.consumed),started=JSON.parse(raw.process_started),audit=JSON.parse(typed.receipt),entry=JSON.parse(typed.entry);
    eq("original source pass"+i,[p.status,p.exit_code,p.original_invocations,p.adoptable_object],["PASS",0,1,true]);
    eq("original object"+i,p.candidate_object,row.object);eq("original source"+i,p.source,row.source);eq("source limits"+i,p.limits,m.limits);
    eq("source stdout metadata"+i,{bytes:H.textPin(raw.stdout).bytes,sha256:H.textPin(raw.stdout).sha256},p.stdout);eq("source stderr empty"+i,raw.stderr,"");
    eq("source ordered audit rows"+i,printed(raw.stdout),p.printed_axioms);eq("source names"+i,p.printed_axioms.map(x=>x.declaration),row.audits);
    for(const [j,r]of p.printed_axioms.entries())ok("allowed source axioms"+i+":"+j,r.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
    eq("original consumed target"+i,consumed.target,row.original_target);eq("original consumed status"+i,consumed.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq("no reentry"+i,consumed.reentry_allowed,false);
    eq("real process"+i,[started.module,started.source,started.new_guard_source_compiler_invocations,started.dependency_cache_compiler_invocations],[row.module,row.source,1,0]);ok("actual pid"+i,Number.isInteger(started.pid)&&started.pid>0);
    eq("type pass"+i,[audit.status,audit.exit_code,audit.public_type_count],["PASS",0,row.imported_public_type_count]);eq("type zero replay"+i,[audit.original_subject_proof_recompilations,audit.accepted_provider_source_invocations],[0,0]);
    eq("type source"+i,audit.source,row.type_descriptor.source);eq("type limits"+i,audit.limits,m.limits);eq("type command"+i,entry.command,audit.command);
    eq("type stdout metadata"+i,H.textPin(typed.stdout),audit.stdout);eq("type stderr metadata"+i,H.textPin(typed.stderr),audit.stderr);eq("type empty stderr"+i,typed.stderr,"");
    eq("type ordered audits"+i,printed(typed.stdout),audit.printed_axioms);eq("type names"+i,audit.printed_axioms.map(x=>x.declaration),row.type_descriptor.audits);
    ok("exact type receipt in original batch"+i,b.imported_type_audit_results.some(x=>canon(x)===canon(audit)));
    if(i===0){
      for(const item of Object.values(row.old_type_evidence))get(item);
      const qual=JSON.parse(get(row.qualification_member));
      eq("old NFA rejection preserved",[q.status,q.usable_fresh_object],["IMPORT_TYPE_AUDIT_REJECTED",false]);
      eq("old proof receipt retained",q.original,p);eq("actual sameobject qualification",qual,b.quarantined_object_qualification);eq("sameobject cache qualification",qual,cache.quarantined_object_qualification);
      eq("new NFA qualification ready",[qual.status,qual.ready,qual.historical_qualification_overwritten],["PASS",true,false]);
      eq("old rejection nested unchanged",qual.original_qualified_receipt,q);eq("new passed audit nested exact",qual.corrected_imported_type_audit,audit);
    }else{eq("Collared original row",q,b.results[1]);eq("Collared readiness",[q.status,q.usable_fresh_object],["PASS",true]);eq("Collared original type",q.imported_type_audit,audit);}
  }
  for(const [name,pinvalue]of Object.entries(C.pins))if(C.raw_artifacts[name])pin("whole artifact "+name,C.raw_artifacts[name],pinvalue);
  ok("separate workflow path",C.workflow.includes("research/checkpoints/494839-original-guard7/ACTIVATE.json"));
  ok("no checkout",!C.workflow.includes("actions/checkout"));ok("workflow no retry",C.workflow.includes("github.run_attempt == 1"));
  ok("workflow exact controller",C.workflow.includes("CONTROLLER_PIN="+JSON.stringify(C.pins.controller)));
  eq("workflow whole inverse before",C.workflow_inverse.complete_before,C.parent_workflow);eq("workflow whole inverse after",C.workflow_inverse.complete_after,C.workflow);
  const expectedWorkflow=C.parent_workflow.replaceAll("original-guard6","original-guard7").replace("original guard6 with same-object NFA audit","original guard7 with nineteen copied providers").replace(/^          CONTROLLER_PIN=.*$/m,"          CONTROLLER_PIN="+JSON.stringify(C.pins.controller)).replace("Restore seventeen providers, audit quarantined NFA, compile four sources and audit sixty new types","Restore nineteen qualified providers, compile eight fresh sources and audit82 new public types");
  eq("exact workflow transformation",C.workflow,expectedWorkflow);
  return {schema:"P196_ORIGINAL_GUARD7_AUTHOR_STATIC_CHECKS_V1",status:rows.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:rows.length,findings:rows.filter(x=>!x.pass),checks:rows,qualification:"JS text and data comparisons only; no Lean, Python controller/helper, source, object binary, artifact or original job-log execution/access."};
}
function verifyNative58Repairs3238(api,inverse,registry,selection,ledger,H) {
  const checks=[];
  const add=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
  function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const identity=(label,raw,pin)=>{add(label+".bytes",H.utf8ByteLength(raw)===pin.bytes);add(label+".sha256",H.sha256Text(raw)===pin.sha256);};
  const subjects=new Map(api.subjects.map(s=>[s.module,s]));
  const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
  const cone=new Map(api.recursive_import_cone.map(s=>[s.module,s]));
  const providers=new Map(registry.map(s=>[s.module,s]));
  const order=new Map(api.dependency_order.map((s,i)=>[s,i]));
  const sdk=new Set(["Std","Lean"]);
  add("subjects.count",subjects.size===2);
  add("inverse.sources",inverse.sources.length===2);
  add("inverse.operations",inverse.sources.reduce((n,s)=>n+s.sequential_operations.length,0)===4);
  add("own.contracts",api.own_declarations.length===28);
  add("direct.contracts",api.directly_called_defining_contracts.length===12);
  add("registry.count",registry.length===1022);
  add("ledger.count",ledger.consumed_source_ids.length===683);
  for(const r of inverse.sources){
    const subject=subjects.get(r.module),p="repair."+r.original_index;
    identity(p+".old",r.full_old_source,r.old);identity(p+".new",r.full_new_source,r.new);
    add(p+".subject",!!subject&&eq(subject.source,r.new)&&subject.full_source===r.full_new_source);
    add(p+".fresh",r.old.git_blob!==r.new.git_blob&&r.old.sha256!==r.new.sha256);
    add(p+".not.consumed",!ledger.consumed_source_ids.includes(r.new.git_blob));
    add(p+".old.consumed",ledger.consumed_source_ids.includes(r.old.git_blob));
    add(p+".frozen.selection",eq(selection.subjects[r.original_index].source,r.old)&&selection.subjects[r.original_index].module===r.module);
    add(p+".not.accepted",!registry.some(x=>eq(x.source,r.new)));
    add(p+".original.status",r.old_status==="CONSUMED_REJECTED_ORIGINAL58_EXIT1_NO_OBJECT");
    add(p+".successor.status",r.current_status==="SOURCE_ONLY_UNINVOKED_SUCCESSOR");
    const old=H.parseModule(r.full_old_source),now=H.parseModule(r.full_new_source);
    add(p+".imports",eq(old.imports,now.imports)&&eq(old.imports,r.imports.before)&&eq(now.imports,r.imports.after));
    add(p+".options",eq(old.options,now.options)&&eq(old.options,r.options.before)&&eq(now.options,r.options.after));
    add(p+".audits",eq(old.audits,now.audits)&&eq(old.audits,r.ordered_audits.before)&&eq(now.audits,r.ordered_audits.after));
    add(p+".declaration.order",eq(old.declarations.map(d=>[d.name,d.kind]),now.declarations.map(d=>[d.name,d.kind])));
    const changed=new Set(r.sequential_operations.map(e=>e.declaration));
    for(let i=0;i<old.declarations.length;i++){
      const a=old.declarations[i],b=now.declarations[i],c=r.declaration_contracts[i];
      add(p+".header."+a.name,a.header===b.header&&c.before_header===a.header&&c.after_header===b.header);
      add(p+".full.contract."+a.name,c.old_full_declaration===a.full_block&&c.new_full_declaration===b.full_block);
      add(p+".change.label."+a.name,c.body_changed===changed.has(a.name));
      if(!changed.has(a.name))add(p+".other.body."+a.name,a.full_block===b.full_block);
    }
    let current=r.full_old_source;
    for(const [i,e]of r.sequential_operations.entries()){
      add(p+".operation."+i+".unique",current.split(e.before).length-1===1);
      current=current.replace(e.before,e.after);
    }
    add(p+".whole.forward",current===r.full_new_source);
    for(const [i,e]of r.inverse_operations.entries()){
      add(p+".inverse."+i+".unique",current.split(e.before).length-1===1);
      current=current.replace(e.before,e.after);
    }
    add(p+".whole.reverse",current===r.full_old_source);
    const failure=api.measured_original58_evidence.selected_failures.find(x=>x.index===r.original_index);
    add(p+".failure.source",!!failure&&eq(failure.source,r.old)&&failure.full_source===r.full_old_source);
    for(const key of ["receipt","consumed_marker","stdout","stderr"]){
      const e=failure[key];identity(p+".evidence."+key,e.full_raw,e.pin);
      add(p+".inverse.evidence."+key,eq(e,r["original_"+key]));
    }
    const rec=JSON.parse(failure.receipt.full_raw),mark=JSON.parse(failure.consumed_marker.full_raw);
    add(p+".receipt.source",eq(rec.source,r.old)&&rec.module===r.module);
    add(p+".receipt.disposition",rec.status==="REJECTED"&&rec.exit_code===1&&rec.adoptable_object===false);
    add(p+".receipt.invocations",rec.original_invocations===1&&rec.accepted_provider_invocations===0);
    add(p+".marker.source",eq(mark.target.source,r.old)&&mark.target.module===r.module);
    add(p+".marker.status",mark.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&mark.reentry_allowed===false);
    add(p+".marker.imports",eq(mark.target.imports,old.imports));
    const ns=/^namespace\s+([^\s]+)/m.exec(r.full_old_source)[1];
    add(p+".marker.audits",eq(mark.target.audits,old.audits.map(a=>ns+"."+a)));
    add(p+".marker.command",mark.command.length===6&&mark.command[1]==="-j"&&mark.command[2]==="1"&&mark.command[3]==="-o"&&mark.command[5]===mark.target.relative_source&&mark.target.relative_source===r.module.replaceAll(".","/")+".lean");
    add(p+".limits",eq(rec.limits,mark.limits));
    add(p+".stdout.identity",rec.stdout.bytes===failure.stdout.pin.bytes&&rec.stdout.sha256===failure.stdout.pin.sha256);
    add(p+".stderr.identity",rec.stderr.bytes===0&&failure.stderr.full_raw==="");
    add(p+".no.new.unsafe",!/\b(sorry|admit|axiom|native_decide)\b/.test(r.full_new_source));
    add(p+".existing.kernel.unchanged",(r.full_old_source.match(/decide \+kernel/g)||[]).length===(r.full_new_source.match(/decide \+kernel/g)||[]).length);
  }
  add("audits.total",inverse.sources.reduce((n,r)=>n+r.ordered_audits.after.length,0)===22);
  for(const s of api.whole_sources){
    const p="whole."+s.module;
    identity(p,s.full_source,s.source);
    add(p+".imports",eq(H.parseModule(s.full_source).imports,s.imports));
    const c=cone.get(s.module);add(p+".cone",!!c&&eq(c.source,s.source)&&eq(c.imports,s.imports));
  }
  for(const s of api.recursive_import_cone){
    const p="cone."+s.module;
    add(p+".order",order.has(s.module));
    for(const dependency of s.imports){
      add(p+".import."+dependency,sdk.has(dependency)||(cone.has(dependency)&&order.get(dependency)<order.get(s.module)));
    }
    if(subjects.has(s.module))add(p+".new",s.status==="SOURCE_ONLY_MEASURED_NATIVE58_REPAIR_UNINVOKED");
    else if(s.status==="ACCEPTED1022_RESTORE_ONLY"){
      const r=providers.get(s.module);add(p+".accepted",!!r&&eq(r.source,s.source)&&eq(r.imports,s.imports));
    } else {
      const prior=selection.subjects[s.original58_index];
      add(p+".pending",s.status==="ORIGINAL58_SELECTED_PENDING_CANONICAL_RECONCILIATION"&&!!prior&&prior.module===s.module&&eq(prior.source,s.source));
    }
  }
  add("accepted.boundary.count",api.accepted_external_import_boundary.length===89);
  for(const row of api.accepted_external_import_boundary)add("provider."+row.module,eq(providers.get(row.module),row));
  add("pending.boundary.count",api.pending_external_dependencies.length===0);
  for(const [kind,rows]of [["own",api.own_declarations],["direct",api.directly_called_defining_contracts],["retained",api.retained_defining_contracts]]){
    for(const [i,c]of rows.entries()){
      const s=whole.get(c.module),p="contract."+kind+"."+i;
      add(p+".source",!!s&&eq(c.source,s.source));
      add(p+".substring",!!s&&s.full_source.slice(c.source_start_utf16,c.source_start_utf16+c.full_declaration.length)===c.full_declaration);
      identity(p+".declaration",c.full_declaration,c.declaration_identity);
    }
  }
  for(const [i,b]of api.inherited_private_helper_bindings.entries()){
    const source=whole.get(b.binding_module),target=whole.get(b.target_module),p="private."+i;
    add(p+".binding.source",!!source&&eq(source.source,b.binding_source));
    add(p+".binding.body",!!source&&source.full_source.includes(b.full_binding));
    add(p+".target.source",!!target&&eq(target.source,b.target_source));
    add(p+".target.body",!!target&&target.full_source.includes(b.target_declaration.full_declaration));
    for(const [j,o]of b.occurrences.entries()){
      const w=whole.get(o.module);add(p+".occurrence."+j,!!w&&eq(w.source,o.source));
    }
  }
  add("sdk.exact",api.sdk_imports.length===2&&api.sdk_imports.every(x=>sdk.has(x)));
  add("execution.none",Object.values(api.execution).every(v=>v===false)&&Object.values(inverse.execution).every(v=>v===false));
  return {checks,counts:{checks:checks.length,findings:checks.filter(c=>!c.pass).length},findings:checks.filter(c=>!c.pass)};
}


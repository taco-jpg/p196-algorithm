function reviewRuntime58(a, registry, consumed, originalSources, record, H) {
  const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
  const pin=(name,raw,p)=>{check(name+":bytes",H.byteLength(raw)===p.bytes);check(name+":sha256",H.sha256Text(raw)===p.sha256);check(name+":git",H.gitBlobBytes(H.utf8Bytes(raw))===p.git_blob);};
  check("two measured subjects",a.subjects.length===2);
  check("no missing or pending parent",a.complete_own_import_cone.missing.length===0&&a.complete_own_import_cone.pending.length===0);
  for(const s of a.subjects){
    const original=originalSources.find(x=>x.module===s.module), d=record.dispositions.find(x=>x.index===s.index);
    check(s.module+":original rejected",d.raw_status==="REJECTED"&&d.source.git_blob===s.original_source.git_blob);
    check(s.module+":whole original",original.full_source===s.full_before);
    pin(s.module+":original",s.full_before,s.original_source); pin(s.module+":current",s.full_source,s.source);
    check(s.module+":fresh",!consumed.includes(s.source.git_blob));
    check(s.module+":no escapes",!(/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s|#eval|run_cmd/m).test(s.full_source));
    check(s.module+":unchanged headers/imports/options/audits",JSON.stringify(s.before_contract)===JSON.stringify(s.after_contract));
    const inv=a.inverse_document.subjects.find(x=>x.module===s.module); let forward=s.full_before, back=s.full_source;
    for(const op of inv.operations){
      check(s.module+":"+op.declaration+":one before",forward.split(op.before).length===2);
      forward=forward.replace(op.before,op.after);
      check(s.module+":"+op.declaration+":header exact",op.before.split(":=")[0]===op.after.split(":=")[0]);
    }
    for(const op of inv.operations.slice().reverse()){check(s.module+":"+op.declaration+":one after",back.split(op.after).length===2);back=back.replace(op.after,op.before);}
    check(s.module+":whole forward",forward===s.full_source); check(s.module+":whole inverse",back===s.full_before);
    for(const k of ["receipt","consumed_marker","stdout","stderr"])pin(s.module+":"+k,s.evidence[k].full_raw,s.evidence[k].pin);
    const receipt=JSON.parse(s.evidence.receipt.full_raw), marker=JSON.parse(s.evidence.consumed_marker.full_raw);
    check(s.module+":receipt binds original",receipt.status==="REJECTED"&&receipt.original_invocations===1&&receipt.exit_code===1&&receipt.source.git_blob===s.original_source.git_blob);
    check(s.module+":marker binds original",marker.target.source.git_blob===s.original_source.git_blob&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
  }
  for(const p of a.accepted_provider_records)check(p.module+":accepted exact",JSON.stringify(p)===JSON.stringify(registry.find(x=>x.module===p.module)));
  for(const p of a.whole_sources){pin(p.module+":whole body",p.full_source,p.source);const own=a.subjects.find(x=>x.module===p.module);check(p.module+":selected provider source",p.source.git_blob===(own?own.source.git_blob:registry.find(x=>x.module===p.module)?.source.git_blob));}
  for(const c of a.unchanged_direct_consumer_contexts){pin(c.module+":consumer body",c.full_source,c.source);check(c.module+":consumer unchanged",originalSources.find(x=>x.module===c.module)?.full_source===c.full_source);check(c.module+":consumer uninvoked",record.dispositions.some(x=>x.module===c.module&&x.classification==="EXPLICIT_UNINVOKED"&&x.source.git_blob===c.source.git_blob));}
  return {checks,findings:checks.filter(x=>!x.pass)};
}
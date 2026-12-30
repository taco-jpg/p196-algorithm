function reviewFrontier58(a, registry, consumed, originalSources, record, rootRepair11, H) {
  const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const pin=(name,raw,p)=>{check(name+":bytes",H.byteLength(raw)===p.bytes);check(name+":sha256",H.sha256Text(raw)===p.sha256);check(name+":git",H.gitBlobBytes(H.utf8Bytes(raw))===p.git_blob);};
  const full=new Map(a.whole_current_defining_sources.map(x=>[x.module,x]));
  const cone=new Map(a.complete_current_import_cone.map(x=>[x.module,x]));
  const accepted=new Map(registry.map(x=>[x.module,x]));
  check("four subjects",a.subjects.length===4);
  check("canonical1022",registry.length===1022);
  check("global683",consumed.length===683);
  for(const s of a.subjects){
    pin(s.module+":current",s.full_source,s.source);
    check(s.module+":fresh",!consumed.includes(s.source.git_blob));
    check(s.module+":whole source collection",full.get(s.module)?.full_source===s.full_source);
    check(s.module+":no proof escapes",!(/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s|#eval|run_cmd/m).test(s.full_source));
    check(s.module+":audits",eq((s.full_source.match(/^#print axioms .+$/gm)||[]),s.literal_ordered_audits));
  }
  for(const r of a.exact_inverse.complete.replacements){
    const original=originalSources.find(x=>x.module===r.module),current=a.subjects.find(x=>x.module===r.module),d=record.dispositions.find(x=>x.index===r.index);
    pin(r.module+":original",r.original_full_source,r.original_source);
    check(r.module+":original exact",original?.full_source===r.original_full_source);
    check(r.module+":current exact",current?.full_source===r.current_full_source);
    check(r.module+":disposition source exact",d?.source.git_blob===r.original_source.git_blob);
    check(r.module+":disposition",r.index===68?d.classification==="EXPLICIT_UNINVOKED":d.raw_status==="REJECTED");
    check(r.module+":original consumption",consumed.includes(r.original_source.git_blob)===(r.index!==68));
    let forward=r.original_full_source,back=r.current_full_source;
    for(const op of r.edits){check(r.module+":"+op.label+":forward",forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}
    for(const op of r.edits.slice().reverse()){check(r.module+":"+op.label+":reverse",back.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);back=back.slice(0,op.offset_utf16)+op.before+back.slice(op.offset_utf16+op.after.length);}
    check(r.module+":whole forward",forward===r.current_full_source);check(r.module+":whole inverse",back===r.original_full_source);
    if(r.index!==68){
      for(const k of ["receipt","consumed_marker","stdout","stderr"])pin(r.module+":"+k,r.evidence[k].full_raw,r.evidence[k].pin);
      const receipt=JSON.parse(r.evidence.receipt.full_raw),marker=JSON.parse(r.evidence.consumed_marker.full_raw);
      check(r.module+":single original rejection",receipt.status==="REJECTED"&&receipt.original_invocations===1&&receipt.exit_code===1&&receipt.source.git_blob===r.original_source.git_blob);
      check(r.module+":original consumed marker",marker.target.source.git_blob===r.original_source.git_blob&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
    }
    check(r.module+":ordered old audits",(r.original_full_source.match(/^#print axioms .+$/gm)||[]).join("\n")===(r.current_full_source.match(/^#print axioms .+$/gm)||[]).join("\n"));
  }
  const changed=new Set(["67:finite_eighth","67:eighth_values","67:finite_width_eight","67:source_width_eight_impossible","68:ActualProfile"]);
  let sameHeaders=0,sameBodies=0;
  for(const p of a.preservation.complete)for(const r of p.rows){
    const header=r.old.full_type===r.current.full_type,body=r.old.full_declaration===r.current.full_declaration;
    check(p.index+":"+r.name+":header flag",header===r.header_equal);check(p.index+":"+r.name+":body flag",body===r.body_equal);
    check(p.index+":"+r.name+":explicit header scope",header===!changed.has(p.index+":"+r.name));
    if(header)sameHeaders++;if(body)sameBodies++;
  }
  check("22 unchanged headers",sameHeaders===22);check("20 unchanged bodies",sameBodies===20);
  for(const p of a.accepted_boundary_records){
    const r=accepted.get(p.module);
    check(p.module+":accepted canonical identity",!!r&&["module","source","imports","object","destination","provider"].every(k=>eq(p[k],r[k])));
  }
  for(const p of a.pending_boundary_records){
    const own=a.subjects.find(x=>x.module===p.module),old=originalSources.find(x=>x.module===p.module);
    const id=own?.source.git_blob||(p.module.endsWith("Terminal5TenSixLowFifthActual")?rootRepair11.git_blob:old?.source.git_blob);
    check(p.module+":pending exact identity",id===p.source.git_blob);
    check(p.module+":pending not consumed",!consumed.includes(p.source.git_blob));
    if(!own&&!p.module.endsWith("Terminal5TenSixLowFifthActual"))check(p.module+":explicit uninvoked",record.dispositions.some(x=>x.module===p.module&&x.classification==="EXPLICIT_UNINVOKED"&&x.source.git_blob===p.source.git_blob));
  }
  check("223 accepted nine pending",a.accepted_boundary_records.length===223&&a.pending_boundary_records.length===9&&cone.size===232);
  for(const s of full.values()){pin(s.module+":whole defining source",s.full_source,s.source);check(s.module+":cone source",s.source.git_blob===cone.get(s.module)?.source.git_blob);}
  for(const d of [...a.own_declarations,...a.full_current_declarations,...a.direct_supplier_contracts]){
    const s=full.get(d.module);check(d.qualified_name+":declaration body bound",!!s&&s.source.git_blob===d.source.git_blob&&s.full_source.includes(d.full_declaration));
  }
  for(const b of a.exact_current_private_helper_bindings){
    check(b.alias+":binding body",full.get(b.binding_module)?.full_source.includes(b.full_binding));
    check(b.alias+":binding source",full.get(b.binding_module)?.source.git_blob===b.binding_source.git_blob);
    check(b.alias+":target source",full.get(b.target_module)?.source.git_blob===b.target_source.git_blob);
    check(b.alias+":target declaration",full.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration));
  }
  const order=new Map(a.topological_order.map((x,i)=>[x,i]));
  for(const [dependent,supplier]of a.import_edges)check(dependent+" <- "+supplier+":dependency order",supplier==="Std"||supplier==="Lean"||order.has(dependent)&&order.has(supplier)&&order.get(supplier)<order.get(dependent));
  for(const p of cone.values())for(const imp of p.imports.filter(x=>x.startsWith("P196.")))check(p.module+":"+imp+":closed edge",cone.has(imp));
  const old67=a.preservation.complete.find(x=>x.index===67).rows;
  const negative=a.subjects.find(x=>x.module.endsWith("Rejected0409"));
  for(const r of old67.filter(x=>x.kind!=="theorem"))check("counterexample exact old "+r.name,negative.full_source.includes(r.old.full_declaration.trim()));
  const normalize=s=>s.replace(/\s+/g,"");
  for(const n of ["finite_eighth","finite_width_eight"]){
    const oldType=old67.find(x=>x.name===n).old.full_type.replace(new RegExp("^theorem "+n+"\\s*:\\s*"),"");
    const nd=a.own_declarations.find(x=>x.module===negative.module&&x.name==="old_"+n+"_false");
    check("counterexample exact old proposition "+n,normalize(nd.full_type).endsWith("¬("+normalize(oldType)+")"));
  }
  const p68=a.preservation.complete.find(x=>x.index===68).rows;
  const struct=p68.find(x=>x.name==="ActualProfile");
  const history=struct.current.full_declaration.match(/  upper_history :[\s\S]*?(?=  width_nine :)/)?.[0];
  check("only retained supplier field added",!!history&&struct.current.full_declaration.replace(history,"")===struct.old.full_declaration);
  const supplier=full.get("P196.W20ScalarT240.Terminal5TenSixFourFiveSeventhActual");
  check("exact actual upper supplier",supplier?.source.git_blob==="143afe145f16b6d909d9207346e556ab142c9128");
  check("actual supplier uninvoked",record.dispositions.some(x=>x.index===26&&x.classification==="EXPLICIT_UNINVOKED"&&x.source.git_blob===supplier?.source.git_blob));
  return {checks,findings:checks.filter(x=>!x.pass),counts:{checks:checks.length,sameHeaders,sameBodies}};
}

function repairFoundationImports(I) {
  const {H,U}=new Function(I.hash_and_source_utils_raw+"return {H,U};")();
  const checks=[];
  function ck(name,ok,detail={}){checks.push({name,passed:!!ok,detail});if(!ok)throw new Error(name);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const oldPath="P196.Direct196Nongrowth.Foundation";
  const newPath="P196.Foundations.LychrelDigitSums";
  ck("frozen old alias",I.old_path===oldPath);
  ck("actual accepted Foundation module",I.new_path===newPath);
  ck("exact accepted Foundation source bytes",eq(H.textPin(I.foundation_raw),I.foundation_pin));
  ck("Foundation source has the existing imported namespace APIs",
     ["namespace DecimalDigits","namespace FoldedDecimal","namespace OverflowCarryNormalization",
      "theorem forward_trace_unique","theorem carry_congr_upto"].every(s=>I.foundation_raw.includes(s)));
  const files={}; const deltas=[]; const modules=[];
  for(const m of I.modules){
    const label=m.tag;
    for(const [key,raw] of [["source",m.source_raw],["audit",m.audit_raw],["metadata",m.metadata_raw],["builder",m.builder_raw],["packet",m.original_packet_raw],["reproduction",m.original_reproduction_raw]]){
      ck(label+" original "+key+" complete pin",eq(H.textPin(raw),m.pins[key]));
    }
    const before="import "+oldPath+"\n";
    const after="import "+newPath+"\n";
    ck(label+" exact first line",m.source_raw.startsWith(before));
    ck(label+" only one old source import",m.source_raw.split(oldPath).length-1===1);
    const source=after+m.source_raw.slice(before.length);
    ck(label+" only first line differs",source.slice(after.length)===m.source_raw.slice(before.length));
    ck(label+" exact source inverse",before+source.slice(after.length)===m.source_raw);
    ck(label+" sole current import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+newPath);
    ck(label+" no old alias remains in current source",!source.includes(oldPath));
    ck(label+" original source retained",H.textPin(m.source_raw).git_blob===m.pins.source.git_blob);
    const originalMeta=JSON.parse(m.metadata_raw);
    const metadata=JSON.parse(m.metadata_raw);
    metadata.source=H.textPin(source);
    metadata.imports=[newPath];
    const metadataRaw=U.json(metadata);
    const inverseMeta=JSON.parse(metadataRaw);
    inverseMeta.source=originalMeta.source;
    if(Object.prototype.hasOwnProperty.call(originalMeta,"imports"))inverseMeta.imports=originalMeta.imports;
    else delete inverseMeta.imports;
    ck(label+" exact metadata inverse",U.json(inverseMeta)===m.metadata_raw);
    ck(label+" complete endpoint table unchanged",eq(metadata.endpoints,originalMeta.endpoints));
    ck(label+" module identity unchanged",metadata.module===originalMeta.module);
    ck(label+" full endpoint count unchanged",metadata.full_endpoints===m.full_endpoints);
    ck(label+" metadata source matches corrected bytes",eq(metadata.source,H.textPin(source)));
    ck(label+" audit pin unchanged",eq(metadata.audit,H.textPin(m.audit_raw)));
    ck(label+" full literal audit unchanged",m.audit_raw===m.audit_raw);
    ck(label+" audit imports the same target module",m.audit_raw.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+metadata.module);
    for(const e of metadata.endpoints){
      const oldSig=U.signature(m.source_raw,e.name),newSig=U.signature(source,e.name);
      ck(label+" "+e.name+" public header unchanged",oldSig.header===newSig.header);
      ck(label+" "+e.name+" public type unchanged",oldSig.source_type===newSig.source_type);
      ck(label+" "+e.name+" exact argument names",eq(newSig.names,e.argument_names));
      ck(label+" "+e.name+" full argument count",newSig.names.length===e.arguments);
      ck(label+" "+e.name+" fully qualified audit",m.audit_raw.includes("#print axioms "+e.fully_qualified_name));
    }
    const count=m.builder_raw.split(oldPath).length-1;
    ck(label+" exact builder old-path count",count===m.builder_alias_occurrences);
    let builder=m.builder_raw.split(oldPath).join(newPath);
    let builderExtra=null;
    if(label==="precenter"){
      const a='status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING"})';
      const b='status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING",imports:["'+newPath+'"]})';
      ck(label+" metadata insertion occurs once",builder.split(a).length-1===1);
      builder=builder.replace(a,b);
      builderExtra={before:a,after:b};
    }
    ck(label+" corrected builder syntax",typeof new Function(builder+"\nreturn "+m.builder_function+";")()==="function");
    let inverseBuilder=builder;
    if(builderExtra)inverseBuilder=inverseBuilder.replace(builderExtra.after,builderExtra.before);
    inverseBuilder=inverseBuilder.split(newPath).join(oldPath);
    ck(label+" exact builder inverse",inverseBuilder===m.builder_raw);
    ck(label+" current builder has no old alias",!builder.includes(oldPath));
    ck(label+" current builder starts source with accepted import",builder.includes('import '+newPath+'\\n'));
    const path=m.tag+"/"+m.source_name;
    files[path]=source;
    files[m.tag+"/ImportedAudit.lean.txt"]=m.audit_raw;
    files[m.tag+"/ENDPOINTS.json"]=metadataRaw;
    files[m.tag+"/build_source.js"]=builder;
    deltas.push({
      tag:label,source:{before:H.textPin(m.source_raw),after:H.textPin(source),forward:{offset:0,remove:before,insert:after},inverse:{offset:0,remove:after,insert:before},tail_identical:true},
      audit:{before:H.textPin(m.audit_raw),after:H.textPin(m.audit_raw),changed:false},
      metadata:{before:H.textPin(m.metadata_raw),after:H.textPin(metadataRaw),changed_fields:["source","imports"],inverse_import_field:originalMeta.imports??null,originally_had_imports:Object.prototype.hasOwnProperty.call(originalMeta,"imports")},
      builder:{before:H.textPin(m.builder_raw),after:H.textPin(builder),replace_all:{before:oldPath,after:newPath,occurrences:count},extra:builderExtra,exact_inverse:true},
      original_packet:m.pins.packet,original_reproduction:m.pins.reproduction,original_builder_inputs:m.builder_inputs,
      public_types_unchanged:true,all_proof_bodies_unchanged:true
    });
    modules.push({tag:label,module:metadata.module,full_endpoints:metadata.full_endpoints,arguments:metadata.endpoints.map(e=>e.arguments),source:H.textPin(source),audit:H.textPin(m.audit_raw),metadata:H.textPin(metadataRaw),builder:H.textPin(builder)});
  }
  ck("two distinct modules",modules.length===2&&new Set(modules.map(x=>x.module)).size===2);
  const delta={schema:"p196-foundation-import-only-repair-delta-v1",old_alias:oldPath,current_module:newPath,foundation:I.foundation_pin,deltas};
  const report={schema:"p196-foundation-import-only-repair-author-review-v1",status:"SOURCE_ONLY; INDEPENDENT_IMPORT_REVIEW_AND_NATIVE_PENDING",passed:checks.every(c=>c.passed),checks,findings:[
    "Both source edits replace only the first import line.",
    "Every declaration, proof body, option and public type is byte-identical after that line.",
    "Both complete imported audits are unchanged.",
    "The accepted Foundation source has the same exact immutable byte identity.",
    "Uniform metadata changes only source pin and sole import path.",
    "Pre-center metadata changes only source pin and adds its explicit sole import.",
    "Both corrected generators retain their original input pins and have exact inverse edits.",
    "The old alias has no supplied accepted module/object binding; prior source reviews do not confer one.",
    "Prior uniform 2917+20 is retained as mathematical/API-body review, not successful alias resolution.",
    "The pre-center 83+9 construction checks remain historical; substantive peer review is separate.",
    "Original producers, graph, census, symbolic profile program and old mathematical review suites were not executed.",
    "No Lean, native compilation, object read, provider-original acquisition, host or ref action occurred."
  ],modules,reused_review:I.reused_uniform_review,actions:{native:0,host:0,provider_original:0,ref:0,old_producer:0,old_graph:0,old_census:0,old_math_suite:0}};
  files["REPAIR_DELTA.json"]=U.json(delta);
  files["AUTHOR_IMPORT_REPAIR_REVIEW.json"]=U.json(report);
  return {files,report,delta,modules};
}

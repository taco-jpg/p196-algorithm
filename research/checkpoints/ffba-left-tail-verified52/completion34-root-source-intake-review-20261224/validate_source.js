function validateSource34(docs, packetRaw, summary, oldDocs, accepted, expectedSources, sha) {
 const byte=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"x").length;
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const m=JSON.parse(docs["manifest.json"]),reg=JSON.parse(docs["registry.json"]).Completion34,inv=JSON.parse(docs["inventory.json"]),review=JSON.parse(docs["source_interface_review.json"]),fr=JSON.parse(docs["freeze_receipt.json"]),stm=JSON.parse(docs["endpoint_statements.json"]);
 const oldM=JSON.parse(oldDocs["manifest.json"]),oldS=JSON.parse(oldDocs["endpoint_statements.json"]),oldSM=new Map(oldS.map(x=>[x.name,x]));
 const core=new Map(accepted.pairs.map(x=>[x.module,x])),targets=new Map(m.targets.map(x=>[x.module,x])),scanner=eval("("+docs["authoring/scan_complete_headers.js"]+")");
 ck("packet digest",sha(packetRaw)==="678855ba54b815c9746e763c50ca40d1855b5b98e6db566b71e12c27bb972359");
 ck("465 files /6745885 bytes",Object.keys(docs).length===465&&Object.values(docs).reduce((s,v)=>s+byte(v),0)===6745885);
 ck("464 inventory rows self excluded",inv.files.length===464&&!inv.files.some(x=>x.path==="inventory.json"));
 for(const f of inv.files)ck("inventory "+f.path,typeof docs[f.path]==="string"&&sha(docs[f.path])===f.sha256&&byte(docs[f.path])===f.utf8_bytes);
 ck("inventory full set",Object.keys(docs).every(k=>k==="inventory.json"||inv.files.some(f=>f.path===k)));
 for(const [p,raw]of Object.entries(oldDocs))ck("original33 preserved "+p,docs["history/completion33/"+p]===raw);
 ck("27 distinct modules /57 distinct audits",targets.size===27&&m.targets.length===27&&reg.modules.length===27&&reg.endpoints.length===57&&new Set(reg.endpoints).size===57);
 ck("ordered registry modules",eq(reg.modules,m.targets.map(x=>x.module)));
 ck("ordered registry audits",eq(reg.endpoints,m.targets.flatMap(x=>x.endpoints)));
 ck("239759 Lean bytes",m.targets.reduce((s,t)=>s+byte(docs[t.source_path]),0)===239759);
 ck("zero accepted selection",m.targets.every(t=>!core.has(t.module)));
 const seen=new Set(),imports=new Set(),dependencyUse=new Set(),allAudits=[],allHeaders=[];
 for(const t of m.targets){
  const raw=docs[t.source_path],parsed=scanner(raw),im=[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ck("source pin "+t.module,sha(raw)===t.source_sha256&&byte(raw)===t.source_utf8_bytes);
  ck("imports "+t.module,eq(im,t.imports));
  ck("endpoint registry "+t.module,t.endpoints.every(ep=>reg.endpoint_modules[ep]===t.module));
  ck("audit literal set "+t.module,eq(parsed.audits,t.endpoints));
  ck("header coverage "+t.module,t.endpoints.every(ep=>parsed.headers.some(h=>h.endpoint===ep)));
  ck("no prohibited proof tokens "+t.module,!/\b(sorry|admit|axiom|native_decide)\b/.test(raw.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
  ck("imports topological "+t.module,im.every(i=>!targets.has(i)||seen.has(i)));
  ck("imports closed "+t.module,im.every(i=>targets.has(i)||core.has(i)||m.external_toolchain_imports.includes(i)));
  for(const i of im){imports.add(i);if(targets.has(i))dependencyUse.add(i);}
  if(expectedSources[t.module])ck("independently reviewed source "+t.module,raw===expectedSources[t.module]);
  else {const o=oldM.targets.find(o=>o.module===t.module);ck("unchanged blocked source "+t.module,!!o&&raw===oldDocs[o.source_path]&&t.provenance.original_completion33_status==="BLOCKED_MISSING_ACCEPTED_IMPORTS");}
  for(const h of parsed.headers)allHeaders.push({...h,module:t.module,source_sha256:t.source_sha256});
  allAudits.push(...parsed.audits);seen.add(t.module);
 }
 ck("exact17 direct accepted dependencies",m.accepted_direct_dependencies.length===17&&eq([...imports].filter(i=>core.has(i)).sort(),m.accepted_direct_dependencies.map(x=>x.module).sort()));
 for(const d of m.accepted_direct_dependencies){const a=core.get(d.module);ck("accepted tuple "+d.module,!!a&&d.source_sha256===a.source_sha256&&d.object_sha256===a.object_sha256&&eq(d.imports,a.imports));}
 const roots=m.targets.filter(t=>!dependencyUse.has(t.module)).map(t=>t.module);ck("two roots",eq(roots,summary.roots)&&eq(roots,fr.registry_roots));
 ck("statement count57",stm.length===57);
 for(const e of stm){const h=allHeaders.find(x=>x.endpoint===e.name);ck("full endpoint type "+e.name,!!h&&h.statement===e.header&&sha(e.header)===e.header_sha256&&h.module===e.module&&h.source_sha256===e.source_sha256);if(oldSM.has(e.name))ck("unchanged original type "+e.name,e.header===oldSM.get(e.name).header);}
 for(const r of review.adopted_review_bindings)ck("adopted review "+r.path,typeof docs[r.path]==="string"&&sha(docs[r.path])===r.sha256);
 ck("module review coverage",review.module_review_coverage.length===27&&m.targets.every(t=>review.module_review_coverage.some(x=>x.module===t.module&&x.source_sha256===t.source_sha256&&x.reviews.length)));
 ck("scope3 repairs14 blocked10 new",m.scope.repaired_actual_failures===3&&m.scope.unchanged_blocked_targets===14&&m.scope.reviewed_new_sources===10&&m.scope.original33_accepted16_selected===0);
 ck("accepted486 context exact",m.accepted_count===486&&m.accepted486_core_sha256==="90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee");
 for(const [key,path] of [["manifest_sha256","manifest.json"],["registry_sha256","registry.json"],["aggregate_review_sha256","source_interface_review.json"],["data_validation_sha256","data_validation.json"],["endpoint_statements_sha256","endpoint_statements.json"],["text_validator_sha256","authoring/build_source_cohort.js"]])ck("freeze "+path,fr[key]===sha(docs[path]));
 return {schema:"p196-completion34-root-source-validation/v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",checks_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,checks,native_calls:0};
}

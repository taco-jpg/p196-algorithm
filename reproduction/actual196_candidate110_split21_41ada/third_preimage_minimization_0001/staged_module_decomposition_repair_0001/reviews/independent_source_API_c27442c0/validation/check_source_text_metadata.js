function checkThird40TextAndMetadata(o){
 const rows=[],canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const compact=v=>typeof v==="string"&&v.length>450?{text_identity:o.H.describe(v),display:"whole text compared; body retained in source custody"}:v;
 const check=(name,a,b)=>{rows.push({name,pass:eq(a,b),actual:compact(a),expected:compact(b)});};
 const N=o.api.canonical_namespace, mods=o.graph.modules, old=o.old;
 const byModule=new Map(mods.map(m=>[m.module,m])), external=new Map(o.closure.modules.map(m=>[m.module,m]));
 check("old whole source identity",o.H.describe(old),o.api.old_source);
 check("old source alias and actual saved snapshot agree",o.oldAlias,old);
 check("source inventory module count",mods.length,40);
 check("unique module names",new Set(mods.map(m=>m.module)).size,40);
 check("unique source paths",new Set(mods.map(m=>m.path)).size,40);
 check("graph source topological order",o.graph.topological_order,mods.map(m=>m.module));
 check("accepted external rows copied exactly",o.graph.accepted_external_context,o.closure.modules);
 check("accepted external count",external.size,13);
 check("old accepted closure has no pending dependency",o.closure.pending_FULL_dependency_modules,[]);
 check("old accepted closure source-only target is historical",o.closure.target.source,o.api.old_source);
 check("new source total bytes",mods.reduce((n,m)=>n+m.source.bytes,0),1706733);
 check("largest source bytes",Math.max(...mods.map(m=>m.source.bytes)),875301);
 check("canonical source bytes",mods.at(-1).source.bytes,12663);
 check("all new objects absent",mods.map(m=>m.object),Array(40).fill(null));
 check("all new compilation flags false",mods.map(m=>m.compiled),Array(40).fill(false));
 check("all new FULL flags false",mods.map(m=>m.FULL_accepted),Array(40).fill(false));
 check("pending prerequisites exact ordered list",o.api.pending_new_prerequisite_modules,mods.slice(0,-1).map(m=>m.module));
 check("both top-level object receipts null",[o.api.all_new_objects,o.api.all_new_FULL_receipts,o.graph.all_new_objects,o.graph.all_new_FULL_receipts],[null,null,null,null]);
 const options="set_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000";
 const textualAudit=[],allExports=[],allPublicDefs=[],allCells=[],allBlocks=[];
 const sourceRawList=mods.map(m=>o.sources[m.path]);
 const pathsSet=new Set(o.manifest.files.map(r=>r.path));
 const position=new Map(mods.map((m,i)=>[m.module,i]));
 for(const m of mods){
  const raw=o.sources[m.path],manifestPin=o.manifest.files.find(x=>x.path===m.path);
  check(m.module+" source pin",o.H.describe(raw),m.source);
  check(m.module+" manifest pin",{bytes:manifestPin.bytes,sha256:manifestPin.sha256,git_blob:manifestPin.git_blob},m.source);
  check(m.module+" path-derived module",m.path.slice(5,-5).replaceAll("/","."),m.module);
  check(m.module+" exact direct import lines",[...raw.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]),m.direct_imports);
  check(m.module+" imports already available",m.direct_imports.every(x=>external.has(x)||(position.has(x)&&position.get(x)<position.get(m.module))),true);
  check(m.module+" frozen options",raw.includes(options),true);
  check(m.module+" canonical namespace",raw.includes("namespace "+N+"\n")&&raw.endsWith("end "+N+"\n"),true);
  check(m.module+" no new trust escape declarations",/^(?:axiom|opaque|unsafe|partial)\s|^\s*(?:sorry|admit)\s*$|^\s*(?:native_decide|run_tac|#eval|#reduce)\b|^attribute\s+\[implemented_by\b/m.test(raw),false);
  const inner=m.kind==="shared_literal_helpers"?"StagedData":m.kind==="bounded_certificate_block"||m.kind==="boolean_reflection_core"?"StagedCertificate":null;
  const audits=[...raw.matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1].startsWith(N+".")?x[1]:N+"."+(inner?inner+".":"")+x[1]);
  check(m.module+" ordered axiom audit names",audits,m.ordered_audit_constants);textualAudit.push(...audits);
  for(const q of m.reviewed_export_names){
   const relative=q.slice((N+".").length), local=relative.replace(/^StagedData\./,"").replace(/^StagedCertificate\./,"");
   const escaped=local.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
   const has=new RegExp("^(?:(?:noncomputable )?(?:def|abbrev|inductive)|theorem) "+escaped+"(?:[ (:{]|$)","m").test(raw);
   check(m.module+" export "+relative,has,true);allExports.push(q);
  }
  if(m.kind==="bounded_certificate_block"){
   const cells=[...raw.matchAll(/^private theorem (transition_mask_cell_\d{4}) :\n([\s\S]*?)(?=\n\n(?:private theorem|theorem))/gm)].map(x=>({name:x[1],text:x[0]}));
   check(m.module+" cell names remain private and local",cells.map(x=>x.name),m.cell_names);
   for(const x of cells){check(m.module+" old exact cell "+x.name,old.includes(x.text),true);allCells.push(x.name);}
   const b=m.module.split(".").at(-1).replace("Block","transition_mask_block_");
   check(m.module+" sole exported block",/theorem (transition_mask_block_\d{4}) :/.exec(raw)?.[1],b);
   check(m.module+" graph row and block signature",raw.includes("∀ i : Fin "+m.row_count+", transitionMaskRow ("+m.row_start+" + i.val)"),true);
   allBlocks.push(b);
  }
 }
 check("all 53 audit constants unique",new Set(textualAudit).size,53);
 check("all 53 audit constants count",textualAudit.length,53);
 check("all 493 moved cells unique",new Set(allCells).size,493);
 check("all 493 moved cells count",allCells.length,493);
 check("all 31 blocks exported",allBlocks.length,31);
 check("same ordered cell names as old source",allCells,[...old.matchAll(/^private theorem (transition_mask_cell_\d{4}) :/gm)].map(x=>x[1]));
 const visit=(key,seen=new Set())=>{if(seen.has(key))return seen;seen.add(key);const m=byModule.get(key);if(m)for(const d of m.direct_imports)visit(d,seen);else if(external.has(key))for(const d of external.get(key).direct_p196_imports)visit(d,seen);return seen;};
 const reached=visit(o.api.canonical_module);
 check("complete canonical reachable closure",reached.size,53);
 check("all forty current modules reachable",mods.every(m=>reached.has(m.module)),true);
 check("all thirteen accepted modules reachable",[...external.keys()].every(m=>reached.has(m)),true);
 check("required imports excluding canonical target",reached.size-1,52);
 let rebuilt="",end=0,operationCount=0;
 check("inverse parts count",o.inverse.parts.length,41);
 check("inverse gap count",o.inverse.gaps.length,42);
 for(let i=0;i<o.inverse.parts.length;i++){
  const p=o.inverse.parts[i],raw=o.sources[p.new_source_path];
  check("inverse "+p.id+" old offsets valid",p.old_start_utf16>=end&&p.old_end_utf16>=p.old_start_utf16&&p.old_end_utf16<=old.length,true);
  check("inverse "+p.id+" unchanged preceding gap",o.inverse.gaps[i],old.slice(end,p.old_start_utf16));
  check("inverse "+p.id+" target complete source pin",p.new_source,byModule.get(p.new_source_path.slice(5,-5).replaceAll("/","."))?.source);
  let restored=raw.slice(p.new_start_utf16,p.new_end_utf16);
  check("inverse "+p.id+" current offsets valid",p.new_start_utf16>=0&&p.new_end_utf16>=p.new_start_utf16&&p.new_end_utf16<=raw.length,true);
  for(let j=0;j<p.inverse_literal_operations.length;j++){
   const op=p.inverse_literal_operations[j],n=restored.split(op.before).length-1;
   check("inverse "+p.id+" literal edit "+j+" occurrence count",n,op.occurrences);
   restored=restored.split(op.before).join(op.after);operationCount++;
  }
  restored+=p.restored_trailing_whitespace;
  check("inverse "+p.id+" whole before-image bytes",restored,old.slice(p.old_start_utf16,p.old_end_utf16));
  check("inverse "+p.id+" before-image descriptor",o.H.describe(restored),p.old_utf8);
  rebuilt+=o.inverse.gaps[i]+restored;end=p.old_end_utf16;
 }
 check("inverse final gap",o.inverse.gaps.at(-1),old.slice(end));
 rebuilt+=o.inverse.gaps.at(-1);
 check("whole old source reconstructed as text only",rebuilt,old);
 check("whole reconstructed identity",o.H.describe(rebuilt),o.api.old_source);
 const combined=sourceRawList.join("\n");
 const patterns={
  leaves:/^private def (?:originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_leaf_\d{4}\s/gm,
  joins:/^private def (?:originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_node_\d{4}\s/gm,
  roots:/^private def (?:originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_tree\s/gm,
  noinline:/^@\[(?:noinline)\]$/gm
 };
 for(const [name,re]of Object.entries(patterns)){const nc=[...combined.matchAll(re)].length,oc=[...old.matchAll(re)].length;check("preserved textual "+name,nc,oc);}
 const moduleByName=new Map(mods.map(m=>[m.module,m]));
 for(const d of o.design.legacy_public_definitions){
  const raw=o.sources[moduleByName.get(d.module).path];
  check("public definition "+d.name+" old text",old.includes(d.text),true);
  check("public definition "+d.name+" current text",raw.includes(d.text),true);
  check("public definition "+d.name+" descriptor",o.H.describe(d.text),d.pin);
 }
 const final=o.sources[o.api.canonical_source_file];
 for(let i=0;i<2;i++){check("canonical endpoint "+i+" statement unchanged",old.includes(o.api.canonical_endpoint_statements[i])&&final.includes(o.api.canonical_endpoint_statements[i]),true);}
 const noPrivateTrees=[mods[7],...mods.slice(8)];
 for(const m of noPrivateTrees)check(m.module+" no private data-tree name leakage",/(?:originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_tree/.test(o.sources[m.path]),false);
 check("two explicit noncomputable checker declarations only",[...combined.matchAll(/^noncomputable def ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),["transitionSymbolCheck","transitionMaskCheck"]);
 check("no public semantic definition made noncomputable",o.design.legacy_public_definitions.some(d=>combined.includes("noncomputable def "+d.name)),false);
 for(const [name,value]of Object.entries(o.current.required_review_fields)){
  let expected;
  if(name==="source_API_schema")expected=o.api.schema;
  else if(name==="source_API_status")expected=o.api.status;
  else if(name==="source_API_sha256")expected=o.apiPin.sha256;
  else if(name==="source_manifest_sha256")expected=o.manifestPin.sha256;
  else if(["reviewed_commit","reviewed_tree","reviewed_owned_tree","reviewed_parent","reviewed_prefix"].includes(name))expected=o.publication[name.slice(9)];
  else expected=o.api[name];
  check("current requested field "+name,value,expected);
 }
 check("required current field count",Object.keys(o.current.required_review_fields).length,89);
 check("source-only stated scope",[o.api.source_only,o.api.compiled,o.api.full_kernel_acceptance,o.api.execution_authorized,o.api.activation_authorized],[true,false,false,false,false]);
 check("current failure exact status",o.api.actual_failure_status,"TIMEOUT");
 check("current failure empty logs",o.api.actual_failure_logs_bytes,[0,0]);
 check("current failure declaration unknown",o.api.actual_failed_declaration,"UNKNOWN");
 check("no observed OOM asserted",o.api.actual_OOM_observed,false);
 check("current prior scope remains closed",o.api.actual_scope_closed,{original:1,observer:1,decoder:1,archive:0});
 check("unchanged per-module resources",o.api.proposed_per_module_resources,{compile_seconds:600,same_object_kernel_seconds:600,fresh_axiom_audit_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true,maxRecDepth:10000,maxHeartbeats:4000000,limits_raised:false,performance_measured:false});
 return {schema:"p196.independent.third40.text_metadata_checks.v1",status:rows.every(x=>x.pass)?"PASS":"FINDINGS",comparison_count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,inverse_literal_operations:operationCount,rows,scope:"Text and immutable metadata only; no Lean parser, proof, finite table, compiler, kernel, or subject evaluation."};
}

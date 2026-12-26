function reviewClockThreeActualPacket(input,H){
 const parse=(function clockThreeDeclarations(source,H){
 const matches=[...source.matchAll(/^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(theorem|def|abbrev|lemma|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];
 return matches.map((m,i)=>{
  const full=source.slice(m.index,i+1<matches.length?matches[i+1].index:source.length).split(/\n(?:\/--|\/-!|#print\b|end\b)/)[0].trim();
  const eq=full.indexOf(":="),pattern=full.indexOf("\n  |");
  let type,body;
  if(pattern>=0&&(eq<0||pattern<eq)){type=full.slice(0,pattern).trim();body=full.slice(pattern).trim();}
  else if(eq>=0){type=full.slice(0,eq).trim();body=full.slice(eq+2).trim();}
  else{type=full;body="";}
  return {name:m[2],kind:m[1],full,type,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
});
 return (function reviewClockThreeActual(input,H,parse){
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const imports=t=>[...t.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const source=input.source.text;
 const actual=parse(source,H);
 const names=["edge_boundary_impossible","caps_boundary_impossible","boundaryCompatible","caps_boundary_compatible","boundaryCompatible_offset"];
 check("exact_current_source",same(H.pin(source),input.source.pin)&&input.source.pin.git_blob==="c8f06712cbf73c40c4f9ec4cb2d3246f941d14ef",input.source.pin);
 check("complete_five_declarations",same(actual.map(d=>d.name),names),actual.map(d=>({name:d.name,kind:d.kind})));
 check("exact_direct_imports",same(imports(source),["Lean.Elab.ElabRules","P196.W20ScalarT240.ClockZeroThreeRowCellFinite","P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport"]),imports(source));
 check("explicit_required_namespaces",source.includes("open JointChargeSupport Terminal20ThreeFiveFourteenLowCoreSupport\nopen ClockZeroThreeRowCellFinite"),"No inherited open command is assumed.");
 check("no_admission_or_native_evaluator",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source),"No source admission or native evaluator.");
 check("source_identity_record",same(input.identity.source,input.source.pin),input.identity.source);
 for(const d of actual){
  const a=input.identity.declarations.find(x=>x.name===d.name);
  check("current_decl_present_"+d.name,!!a,d.full_pin);
  if(a)for(const field of ["full","type","body","full_pin","type_pin","body_pin"])check("current_"+field+"_"+d.name,same(d[field],a[field]),{independent_pin:d[field+"_pin"]||d[field],author_pin:a[field+"_pin"]||a[field]});
 }
 const prints=[...source.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 check("four_prints",same(prints,names.filter(n=>n!=="boundaryCompatible"))&&same(prints,input.identity.prints),prints);
 const ms=source.indexOf('elab "retainedThreeRowCell% "');
 const macro=source.slice(ms,source.indexOf("/--",ms)).trim();
 check("complete_macro_body",macro===input.api.accessor.full&&macro===input.identity.accessor.full,{full:macro,pin:H.pin(macro)});
 check("macro_hash_and_metadata",same(H.pin(macro),input.api.accessor.pin)&&same(input.api.accessor,input.identity.accessor),input.api.accessor);
 check("macro_confined_choice",macro.includes("if kind.getId == `moving then")&&macro.includes("else if kind.getId == `stationary then")&&macro.includes('throwError "Expected retained moving or stationary cell"')&&macro.includes("(← Lean.getEnv).contains name")&&macro.includes("return Lean.mkConst name"),"Two existing constants only, guarded by environment presence.");
 const completeAPIs=[];
 let apiCount=0;
 for(const row of input.api.records){
  const rec=input.sources[row.source.git_blob];
  check("full_API_source_"+row.module,!!rec&&same(H.pin(rec.text),row.source),row.source);
  if(!rec)continue;
  const ds=parse(rec.text,H), out={module:row.module,source:row.source,status:row.status,declarations:[]};
  for(const a of row.declarations){
   apiCount++;const d=ds.find(x=>x.name===a.name);
   check("API_declaration_"+row.module+"."+a.name,!!d,a.full_pin);
   if(!d)continue;
   for(const field of ["full","type","body","full_pin","type_pin","body_pin"])check("API_"+field+"_"+row.module+"."+a.name,same(d[field],a[field]),{independent_pin:d[field+"_pin"]||d[field],author_pin:a[field+"_pin"]||a[field]});
   out.declarations.push(d);
  }
  completeAPIs.push(out);
 }
 check("thirty_full_API_records",apiCount===30,apiCount);
 const core=input.sources["e4957969173f4b34a70a5057f0be24f43c5c67bb"].text;
 const originals=parse(input.lowprofiles.text,H).filter(d=>["high_carry_step","caps_edge"].includes(d.name));
 check("original_private_wrapper_targets",originals.length===2&&originals.every(d=>d.full.startsWith("private theorem "))&&core.includes("Lean.Name.num `_private.P196.W20ScalarT240.Terminal16To18LowProfiles 0"),originals.map(d=>({name:d.name,pin:d.full_pin})));
 for(const token of ["moving","stationary"]){
  const provider=token==="moving"?"MovingNineTail":"StationaryNineTail";
  const map=input.api.accessor.mappings.find(m=>m.token===token);
  check("private_name_"+token,map?.declaration==="_private.P196.W20ScalarT240."+provider+".0.W20ScalarT240."+provider+"."+token+"_cell",map);
  check("direct_import_"+provider,core.includes("import P196.W20ScalarT240."+provider+"\n"),provider);
  const rec=map&&input.sources[map.source.git_blob];
  check("private_helper_body_"+token,!!rec&&parse(rec.text,H).some(d=>d.name===token+"_cell"&&d.full.startsWith("private theorem ")),map?.source);
 }
 const fixed=JSON.parse(JSON.stringify(input.oldAPI));
 const path=input.correction.record_path;
 let cur=fixed;for(const k of path.slice(0,-1))cur=cur[k];cur[path.at(-1)]=input.correction.after_record;
 check("whole_API_forward_inverse",same(fixed,input.api)&&same(input.oldAPI.records[8].declarations[5],input.correction.before_record)&&same(input.api.records[8].declarations[5],input.correction.after_record),input.correction);
 const back=JSON.parse(JSON.stringify(input.api));back.records[8].declarations[5]=input.correction.before_record;
 check("whole_API_reverse_inverse",same(back,input.oldAPI),"Exactly one record replaced; complete declaration unchanged.");
 check("norm_four_fields_only",["type","body","type_pin","body_pin"].every(k=>!same(input.correction.before_record[k],input.correction.after_record[k]))&&Object.keys(input.correction.before_record).filter(k=>!["type","body","type_pin","body_pin"].includes(k)).every(k=>same(input.correction.before_record[k],input.correction.after_record[k])),input.correction.corrected_fields);
 const graph=input.graph, all=[...graph.original_records,...graph.new_sources], map=new Map(all.map(r=>[r.module,r]));
 check("graph_counts",same(graph.counts,{new_sources:2,originals:52,total:54})&&map.size===54,graph.counts);
 check("retained_basis_hash",same(graph.retained_basis,input.basisPin),graph.retained_basis);
 for(const row of graph.original_records){
  const old=input.basis.original_records.find(x=>x.module===row.module);
  check("whole_original_projection_"+row.module,!!old&&same(row,old),{module:row.module,source:row.record.source||row.record.source_sha256,object:row.record.object,qualification:row.record.qualification});
  const known=Object.values(input.sources).find(x=>x.module===row.module);
  if(known){
   check("original_imports_"+row.module,same(imports(known.text),row.imports),row.imports);
   check("original_source_hash_"+row.module,(row.record.source?.sha256||row.record.source_sha256)===H.pin(known.text).sha256,H.pin(known.text));
  }
 }
 for(const row of graph.new_sources){
  const known=Object.values(input.sources).find(x=>x.module===row.module);
  check("new_graph_source_"+row.module,!!known&&same(H.pin(known.text),row.source)&&same(imports(known.text),row.imports)&&row.status==="NOT_INVOKED",row);
 }
 const seen=new Set(),active=new Set(),missing=[],cycles=[];
 function visit(name){
  if(!name.startsWith("P196."))return;
  if(active.has(name)){cycles.push(name);return;}if(seen.has(name))return;
  const r=map.get(name);if(!r){missing.push(name);return;}
  active.add(name);for(const d of r.imports)visit(d);active.delete(name);seen.add(name);
 }
 visit(graph.root);
 check("exact_minimal_closure",seen.size===54&&all.every(r=>seen.has(r.module))&&missing.length===0&&cycles.length===0,{seen:seen.size,missing,cycles});
 const pos=new Map(graph.topological_order.map((n,i)=>[n,i]));
 check("topological_order",pos.size===54&&all.every(r=>pos.has(r.module)&&r.imports.every(d=>!d.startsWith("P196.")||pos.get(d)<pos.get(r.module))),graph.topological_order);
 check("no_pending_graph_suppliers",!["MovingBoundaryCompatibility","ClockOneBoundaryCompatibility","CarryTaggedPrefixTransport"].some(n=>map.has("P196.W20ScalarT240."+n)),"The earlier graph contributes original metadata only.");
 check("forty_file_packet",input.index.count===40&&input.index.files.length===40&&new Set(input.index.files.map(r=>r.path)).size===40,input.index.count);
 for(const r of input.index.files){
  const known=input.files[r.path];
  check("complete_packet_text_"+r.path,!!known&&same(H.pin(known.text),{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256}),r);
 }
 check("manifest_complete39",input.manifest.files.length===39&&input.manifest.files.every(r=>input.index.files.some(x=>x.path===r.path&&x.git_blob===r.git_blob&&x.bytes===r.bytes&&x.sha256===r.sha256)),input.manifest.counts);
 check("old_packet_coherent",input.oldIndex.files.every(r=>input.index.files.some(x=>x.path==="history/before-norm-api-correction/"+r.path&&x.git_blob===r.git_blob&&x.bytes===r.bytes&&x.sha256===r.sha256)),input.oldIndex.count);
 check("old_index_and_handoff_preserved",["INDEX.json","HANDOFF.json"].every(n=>input.index.files.some(r=>r.path==="history/before-norm-api-correction/"+n)),"Complete original descriptor history retained.");
 check("uninvoked_status",input.manifest.subject.invocations===0&&input.manifest.verification.native_status==="NOT_INVOKED"&&input.history.subject_invocations===0&&input.history.model_invocations===0,input.manifest.verification);
 check("prewrite_failure_retained",input.history.source_preparation[0].status==="PRE_WRITE_JAVASCRIPT_SYNTAX_FAILURE"&&input.history.source_preparation[0].source_write_occurred===false,input.history.source_preparation);
 return {schema:"p196-clock-zero-three-row-independent-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_METADATA_ONLY":"FINDINGS_PENDING",subject:input.source.pin,counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,new_declarations:5,accessors:1,public_theorems:4,called_APIs:apiCount,original_private_wrapper_targets:originals.length,original_imports:52,graph_nodes:54,packet_files:40},complete_new_declarations:actual,complete_accessor:input.api.accessor,complete_called_APIs:completeAPIs,additional_original_wrapper_targets:originals,graph,metadata_correction:input.correction,checks,qualification:{subject_invocations:0,finite_or_transition_model_executions:0,old_proof_executions:0,original_payload_reads:0,native_status:"NOT_INVOKED",axiom_output:"PENDING",upstream_finite_peer:input.finitePeerPin}};
})(input,H,parse);
}

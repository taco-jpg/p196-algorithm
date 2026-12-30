function checkFresh18UnionProjection(b,H){
 const c=[],add=(id,pass,evidence)=>c.push({id,pass:!!pass,evidence}),eq=(a,z)=>JSON.stringify(a)===JSON.stringify(z),pe=(a,z)=>["git_blob","bytes","sha256"].every(k=>a[k]===z[k]);
 const p=b.projection,old=b.baseline,available=new Set([...old.foundation_bundle.selected.map(r=>r.module),...p.original_objects.map(r=>r.module)]),subjectSet=new Set(p.subjects.map(r=>r.module)),allPrints=[];
 add("exact11subjects",p.subjects.length===11,p.scope);
 add("subject-unique",subjectSet.size===11,p.subjects.map(r=>r.module));
 add("foundation-whole-unchanged",eq(p.foundation_bundle,old.foundation_bundle),{count:p.foundation_bundle.selected.length});
 for(let i=0;i<old.foundation_bundle.selected.length;i++)add("foundation-row:"+i,eq(p.foundation_bundle.selected[i],old.foundation_bundle.selected[i]),{module:p.foundation_bundle.selected[i].module});
 for(let i=0;i<old.original_objects.length;i++)add("prior-original-row:"+i,eq(p.original_objects[i],old.original_objects[i]),{module:old.original_objects[i].module,qualification:old.original_objects[i].qualification});
 for(const r of b.added){
  const current=p.original_objects.find(x=>x.module===r.module);
  add("added-original-whole:"+r.module,eq(current,r),{qualification:r.qualification,source:r.source,object:r.object});
  add("added-imports:"+r.module,eq(p.imports[r.module],b.native33.imports[r.module]),p.imports[r.module]);
  const f=b.original_sources.find(f=>f.module===r.module);
  add("added-source-pin:"+r.module,!!f&&pe(f.pin,r.source),r.source);
  add("added-source-header:"+r.module,!!f&&eq([...f.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),p.imports[r.module]),p.imports[r.module]);
  if(r.module.endsWith(".PrefixTreeUnion")||r.module.endsWith(".PrefixTreeForest"))add("recent-api-row-exact:"+r.module,eq(r,b.recent.original_objects.find(x=>x.module===r.module)),r.source);
 }
 for(const f of b.subject_sources){
  const r=p.subjects.find(x=>x.module===f.module),ns=(/^namespace (\S+)$/m.exec(f.text)||[])[1]||"",imports=[...f.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),prints=[...f.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>ns+"."+m[1]);
  for(const k of ["git_blob","bytes","sha256"])add("subject-pin:"+f.module+":"+k,H.pin(f.text)[k]===r.source[k],r.source);
  add("subject-imports:"+f.module,eq(imports,r.imports)&&eq(imports,p.imports[f.module]),imports);
  add("subject-prints:"+f.module,eq(prints,r.axiom_commands),prints);
  add("subject-NOT_INVOKED:"+f.module,r.status==="NOT_INVOKED",r.status);
  add("subject-peer-bound:"+f.module,!!r.source_peer&&!!r.source_peer_handoff,{peer:r.source_peer,handoff:r.source_peer_handoff});
  for(const d of imports)add("compile-order:"+f.module+"<-"+d,available.has(d)||subjectSet.has(d)&&p.compile_order.indexOf(d)<p.compile_order.indexOf(f.module),{dependency:d});
  available.add(f.module);allPrints.push(...prints);
 }
 const reached=new Set(),stack=[...subjectSet];
 while(stack.length){const m=stack.pop();if(m==="Std"||reached.has(m))continue;if(!p.imports[m])throw Error("Missing graph node "+m);reached.add(m);stack.push(...p.imports[m]);}
 add("closed42nodes",reached.size===42&&Object.keys(p.imports).length===42,{reached:reached.size,declared:Object.keys(p.imports).length});
 add("minimal-no-unused-nodes",Object.keys(p.imports).every(m=>reached.has(m)),"all graph nodes reachable from subjects");
 add("exact31originals",reached.size-subjectSet.size===31,{foundation:23,other:p.original_objects.length});
 add("exact-original-sets",eq([...reached].filter(m=>!subjectSet.has(m)).sort(),[...old.foundation_bundle.selected.map(r=>r.module),...p.original_objects.map(r=>r.module)].sort()),"same complete dependency set");
 add("exact38prints",allPrints.length===38,allPrints);
 add("prints-unique",new Set(allPrints).size===38,"fully qualified declarations");
 add("excludedContext-preserved",eq(p.excluded_direct_context,b.direct_index.subjects[8]),p.excluded_direct_context.source);
 add("excludedContext-outside",!reached.has(p.excluded_direct_context.module),p.excluded_direct_context.module);
 add("first8-immutable-subjects",b.direct_index.subjects.slice(0,8).every(r=>{const x=p.subjects.find(x=>x.module===r.module);return x&&pe(x.source,r.source)&&eq(x.imports,r.imports)&&eq(x.axiom_commands,r.axiom_commands);}),"no direct-source edit");
 add("compact2-immutable-subjects",old.subjects.every(r=>eq(r,p.subjects.find(x=>x.module===r.module))),"exact original compact2 subject records");
 add("local2-history-unchanged",eq(p.local2_originals,old.local2_originals),p.local2_originals.authentication);
 add("local2-raw-gate",p.current_local2_custody.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL",p.current_local2_custody);
 add("Forward-qualification-preserved",p.official_forward_prerequisite.historical_qualification==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&!p.official_forward_prerequisite.automatic_downstream_adoption,p.official_forward_prerequisite);
 add("unfrozen-inert",!p.ready&&!p.qualification.native_scope_frozen&&!p.qualification.controller_or_restoration_created&&p.qualification.new_source_invocations===0&&p.qualification.object_decode_or_install===0,p.qualification);
 return{schema:"p196-fresh18-union11-metadata-comparison-v1",status:c.every(r=>r.pass)?"EXACT_UNFROZEN_SOURCE_IMPORT_PRINT_PROJECTION":"METADATA_FAILURE",counts:{checks:c.length,failed:c.filter(r=>!r.pass).length,...p.scope},checks:c,execution:{native:0,controller:0,fixture:0,object_decode_or_install:0,source_math_replay:0}};
}

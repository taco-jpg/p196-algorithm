function reviewCompact18Context(bundle,H){
 const checks=[]; const add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const compact=s=>s.replace(/\s+/g,"");
 const api=bundle.api, files=bundle.files, index=bundle.index;
 for(const f of files){
  const p=H.pin(f.text);
  for(const k of ["git_blob","bytes","sha256"]) add("source:"+f.module+":"+k,p[k]===f.pin[k],{expected:f.pin[k],actual:p[k]});
 }
 const all=[...api.own,...api.direct_called,...api.supporting_declarations];
 for(const r of all){
  const f=files.find(x=>x.pin.git_blob===r.source.git_blob);
  add("api-source:"+r.name,!!f,{source:r.source,module:r.module});
  add("api-module:"+r.name,f&&f.module===r.module,{physical_module:f&&f.module,declared_module:r.module});
  add("api-split:"+r.name,r.type+r.separator+r.body===r.full,{full:r.full_pin});
  for(const [field,pin] of [["full","full_pin"],["type","type_pin"],["body","body_pin"]]) add("api-pin:"+r.name+":"+field,eq(H.pin(r[field]),r[pin]),r[pin]);
  const utf=f&&H.utf8(f.text),slice=utf&&utf.slice(r.start_utf8,r.end_utf8);
  add("api-interval:"+r.name,!!slice&&slice.length===H.utf8(r.full).length&&slice.every((v,i)=>v===H.utf8(r.full)[i]),{start_utf8:r.start_utf8,end_utf8:r.end_utf8});
 }
 const subject=files[0].text, own=api.own, get=n=>all.find(r=>r.name.endsWith("."+n));
 const imports=[...subject.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 add("exact-two-imports",eq(imports,index.subject.imports),imports);
 add("physical-subject-module",files[0].module===index.subject.module,index.subject.module);
 add("subject-index-pin",eq(files[0].pin,index.subject.source),index.subject.source);
 add("exact-three-declarations",eq([...subject.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),own.map(r=>r.name.split(".").at(-1))),own.map(r=>r.name));
 const ns="W20ScalarT240.Terminal22Selected16Fresh18CompactObstruction";
 add("exact-three-prints",eq([...subject.matchAll(/^#print axioms (\S+)$/gm)].map(m=>ns+"."+m[1]),index.subject.axiom_commands),index.subject.axiom_commands);
 add("exact-namespace",subject.includes("namespace "+ns+"\n")&&subject.trimEnd().endsWith("end "+ns),ns);
 add("no-proof-escape",!/(\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b|^axiom\s)/m.test(subject),"no subject escape tokens");
 add("no-direct-DAG-import",!imports.some(x=>x.includes("Fresh18Through58")),"only compact actual and existing Fresh43 context imported");
 const rows=JSON.parse(get("residual53").body.trim());
 add("exact18-list",rows.length===18,{length:rows.length});
 add("literal-author-table-exact",eq(rows,index.literal_only_comparison.rows.map(x=>x.row)),"ordered complete literal table");
 rows.forEach((q,i)=>{
  add("literal:"+i+":length",q.length===5,{row:q});
  add("literal:"+i+":first3",eq(q.slice(0,3),[12,10,7]),{prefix:q.slice(0,3)});
  add("literal:"+i+":fourth-lower",q[3]>=10,{fourth:q[3],bound:10});
  add("literal:"+i+":fourth-upper",q[3]<=18,{fourth:q[3],bound:18});
 });
 const prefix=get("residual53_prefix_ge10"), local=get("caps_residual53_compact_excluded"), final=get("caps_residual24_compact_excluded"), parent=get("caps_residual24_cover18");
 add("literal-proof-ordinary-decide",prefix.body.trim()==="by decide",prefix.body);
 add("literal-prop-exact",compact(prefix.type).includes("q.take4=[12,10,7,q.getD30]∧10≤q.getD30∧q.getD30≤18"),prefix.type);
 const binders=r=>r.type.slice(r.type.indexOf("(width"),r.type.lastIndexOf(") :")+1);
 add("all-original-final-binders-exact",compact(binders(final))===compact(binders(parent)),{current:binders(final),prior:binders(parent)});
 add("actual-final-no-new-premise",compact(final.type).endsWith("):False"),final.type);
 add("actual-parent-call-all-same-arguments",compact(final.body).includes("caps_residual24_cover18widthrowshcbhbhw15h27h36codehcodehremaininghsrc).2"),final.body);
 add("actual-final-width-from15",compact(final.body).includes("caps_residual53_compact_excludedwidthrowshcbhb(byomega)h53"),final.body);
 add("actual-entry-phase53",compact(local.type).includes("(rows.getD(b+53)[]).take5∈Terminal22Selected16Fresh43Through53.residual53"),local.type);
 add("actual-local-width4",compact(local.type).includes("(hw4:4≤width)"),local.type);
 add("actual-local-list-membership",compact(local.body).includes("List.all_eq_true.mpresidual53_prefix_ge10_hentry"),local.body);
 add("actual-local-take-composition",local.body.includes("simpa only [List.take_take] using h.1"),"take4(take5 Q)=take4 Q by List.take_take and numeric reduction");
 add("actual-local-boundedNat-call",compact(local.body).includes("caps_prefix53_nat_ge10_excludedwidthrowshcbhbhw4(((rows.getD(b+53)[]).take5).getD30)h.2.1h.2.2hp"),local.body);
 add("capsB-definition-bound",get("capsB").module==="P196.W20ScalarT240.Spec",get("capsB").source);
 add("actual-highCarry-physical-module",get("highCarry").module==="P196.W20ScalarT240.JointPhysical",get("highCarry").source);
 add("imported-SAME-cap-cover",compact(parent.body).includes("caps_residual24_unmatched45widthrowshcbhbhw15h27h36codehcodehremaininghsrc"),parent.body);
 add("compact-width4-supplier",compact(get("caps_prefix53_nat_ge10_excluded").type).includes("(hw4:4≤width)"),get("caps_prefix53_nat_ge10_excluded").type);
 for(const d of index.dependencies){
  add("imported-source-pin:"+d.module,files.some(f=>f.module===d.module&&eq(f.pin,d.source)),d.source);
  add("imported-status-not-native:"+d.module,d.status.endsWith("NATIVE_PENDING"),d.status);
 }
 return {schema:"p196-fresh18-compact-context-independent-comparison-v1",status:checks.every(c=>c.pass)?"CLOSED_SOURCE_ONLY_NATIVE_PENDING":"REVIEW_FAILED",counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length,whole_sources:files.length,own:api.own.length,direct_called:api.direct_called.length,supporting:api.supporting_declarations.length,literal_rows:rows.length,prints:index.subject.axiom_commands.length},subject:index.subject.source,checks,execution:{source_generator:0,physical_predicates:0,evaluators:0,Lean:0,native:0,old_queries:0}};
}

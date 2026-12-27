function reviewCompactSplit(x,H) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const canon=v=>JSON.stringify(v,(_k,w)=>w&&typeof w==="object"&&!Array.isArray(w)?Object.fromEntries(Object.keys(w).sort().map(k=>[k,w[k]])):w),eq=(a,b)=>canon(a)===canon(b);
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),occ=(s,t)=>s.split(t).length-1;
 const f=x.files,d=f.delta.value,a=f.api.value,oa=f.old_api.value,c=f.cone.value,repair=f.repair.value;
 for(const [k,v] of Object.entries(f))add("file:"+k,eq(H.pin(v.text),pin(v.pin)));
 add("delta-original-fresh43",eq(d.originals.fresh43,f.old_fresh43.pin));add("delta-original-compact",eq(d.originals.compact,f.old_compact.pin));
 const current=[f.data,f.fresh43,f.residual,f.compact],table=new Map(current.map(s=>[s.pin.git_blob,s]));
 for(const s of [f.old_fresh43,f.old_compact,f.compact_actual,f.old_residual])table.set(s.pin.git_blob,s);
 add("original-split-four-pins",eq(Object.values(d.new_sources),[f.data.pin,f.fresh43.pin,f.old_residual.pin,f.compact.pin]));
 for(const [kind,old] of [["definitions",f.old_fresh43],["theorems",f.old_compact]]){
  const b=d[kind],i=old.text.indexOf(b.text);
  add(kind+":whole-pin",eq(H.pin(b.text),b.pin));add(kind+":once",occ(old.text,b.text)===1);
  add(kind+":start",H.utf8(old.text.slice(0,i)).length===b.old_start_byte);
  add(kind+":end",H.utf8(old.text.slice(0,i+b.text.length)).length===b.old_end_byte);
 }
 add("fresh43-whole-forward",d.fresh43_import_insertion+f.old_fresh43.text.replace(d.definitions.text,"")===f.fresh43.text);
 const ip=f.fresh43.text.indexOf("theorem initial45_eq_unmatched"),reverseFresh=f.fresh43.text.slice(0,ip)+d.definitions.text+f.fresh43.text.slice(ip);
 add("fresh43-whole-reverse",reverseFresh.replace(d.fresh43_import_insertion,"")===f.old_fresh43.text);
 add("compact-context-whole-forward",f.old_compact.text.replace(d.compact_import_replacement.before,d.compact_import_replacement.after).replace(d.theorems.text,"").replace(d.moved_prints,"")===f.compact.text);
 const anchor="/-- Close the original residual24 context";
 const reverseCompact=f.compact.text.replace(anchor,d.theorems.text+anchor).replace("#print axioms caps_residual24_compact_excluded",d.moved_prints+"#print axioms caps_residual24_compact_excluded").replace(d.compact_import_replacement.after,d.compact_import_replacement.before);
 add("compact-context-whole-reverse",reverseCompact===f.old_compact.text);
 const freshNS="W20ScalarT240.Terminal22Selected16Fresh43Through53",compactNS="W20ScalarT240.Terminal22Selected16Fresh18CompactObstruction";
 const opts=t=>[...t.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
 add("new-data-exact-whole","import Std\n\nnamespace "+freshNS+"\n"+opts(f.old_fresh43.text).join("\n")+"\n\n"+d.definitions.text+"end "+freshNS+"\n"===f.data.text);
 const residualPrefix=f.old_compact.text.slice(0,f.old_compact.text.indexOf(d.theorems.text)).replace("import P196.W20ScalarT240.Terminal22Selected16Fresh43Through53Context\n","import "+d.data_module+"\n");
 add("new-residual-pre-repair-exact-whole",residualPrefix+d.theorems.text+d.moved_prints+"end "+compactNS+"\n"===f.old_residual.text);
 add("repair-old-pin",eq(repair.original,f.old_residual.pin));add("repair-new-pin",eq(repair.current,f.residual.pin));
 add("repair19bytes",f.old_residual.pin.bytes-f.residual.pin.bytes===19&&repair.removed_bytes===19);
 add("repair-exact-line",repair.before==="open ExceptionalPrefix JointChargeSupport\n"&&repair.after==="open ExceptionalPrefix\n");
 add("repair-unique",occ(f.old_residual.text,repair.before)===1&&occ(f.residual.text,repair.after)===1);
 add("repair-start",H.utf8(f.old_residual.text.slice(0,f.old_residual.text.indexOf(repair.before))).length===repair.start_byte);
 add("repair-whole-forward",f.old_residual.text.replace(repair.before,repair.after)===f.residual.text);
 add("repair-whole-reverse",f.residual.text.replace(repair.after,repair.before)===f.old_residual.text);
 const publics=t=>[...t.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z0-9_']+)\b/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1]}));
 const ch=current.flatMap(s=>publics(s.text)),oh=[f.old_fresh43,f.old_compact].flatMap(s=>publics(s.text));
 add("complete11-public-declarations",ch.length===11&&oh.length===11&&eq(ch,oh));
 add("API-complete-current-order",eq(ch,a.own.map(r=>({name:r.name,kind:r.kind,private:r.private}))));
 add("API-complete-original-order",eq(oh,a.original.map(r=>({name:r.name,kind:r.kind,private:r.private}))));
 for(const [i,r] of [...a.own,...a.original,...a.selected_called].entries()){
  const s=table.get(r.source.git_blob);if(!s)throw Error("missing declaration source "+r.name);
  const raw=H.utf8(s.text),decl=H.utf8(r.full),slice=raw.slice(r.start_byte,r.end_byte);
  add("API:"+i+":source",eq(r.source,s.pin));
  add("API:"+i+":full-span",slice.length===decl.length&&slice.every((v,j)=>v===decl[j]));
  add("API:"+i+":full-pin",eq(H.pin(r.full),r.full_pin));
  add("API:"+i+":type-pin",eq(H.pin(r.type),r.type_pin));
  add("API:"+i+":body-pin",eq(H.pin(r.body),r.body_pin));
  add("API:"+i+":assembly",r.type+r.separator+r.body===r.full&&r.separator===":=");
  add("API:"+i+":global-name",r.qualified_name===r.namespace+"."+r.name&&s.text.includes("namespace "+r.namespace+"\n"));
  add("API:"+i+":privacy",r.private===false&&r.full.startsWith(r.kind+" "+r.name));
 }
 for(const r of a.own){
  const old=a.original.find(q=>q.qualified_name===r.qualified_name);
  add("whole-unchanged:"+r.qualified_name,!!old&&r.full===old.full&&r.type===old.type&&r.body===old.body&&r.kind===old.kind&&r.private===old.private);
 }
 add("unique-global-names",new Set(a.own.map(r=>r.qualified_name)).size===11);
 add("exact-four-relocations",eq(a.own.filter(r=>a.original.find(q=>q.qualified_name===r.qualified_name).module!==r.module).map(r=>r.name),["matched53","residual53","residual53_prefix_ge10","caps_residual53_compact_excluded"]));
 const prints=s=>{const ns=[...s.text.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]);return[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>ns[0]+"."+m[1]);};
 add("exact9-qualified-prints",eq(current.flatMap(prints),[f.old_fresh43,f.old_compact].flatMap(prints))&&current.flatMap(prints).length===9);
 for(const [i,s] of current.entries()){
  const row=a.source_map[i];
  add("source-map:"+i+":pin",eq(row.pin,s.pin));
  add("source-map:"+i+":imports",eq(row.imports,[...s.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1])));
  add("source-map:"+i+":prints",eq(row.prints,[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1])));
  add("source-map:"+i+":own-members",eq(a.own.filter(r=>r.source.git_blob===s.pin.git_blob).map(r=>r.name),publics(s.text).map(r=>r.name)));
  add("source-map:"+i+":options",eq(opts(s.text),opts(i<2?f.old_fresh43.text:f.old_compact.text)));
 }
 const apiReverse=JSON.parse(f.api.text);delete apiReverse.observed_import_repair;apiReverse.source_map[2].pin=f.old_residual.pin;
 for(const r of apiReverse.own)if(r.source.git_blob===f.residual.pin.git_blob){r.source=f.old_residual.pin;r.start_byte+=19;r.end_byte+=19;}
 add("API-repair-exact-whole",eq(apiReverse,oa)&&JSON.stringify(apiReverse,null,2)+"\n"===f.old_api.text);
 add("API-repair-locator",eq(a.observed_import_repair,f.repair.pin));
 const oldMap=new Map(f.old_graph.value.records.map(r=>[r.module,r]));
 add("cone-source-map-pin",eq(c.source_map,f.old_graph.pin));
 for(const r of c.existing_modules)add("cone-inherited-record:"+r.module,eq(r,oldMap.get(r.module)));
 const graph=new Map(c.existing_modules.map(r=>[r.module,r.imports]));for(const s of c.subjects)graph.set(s.module,s.imports);
 const seen=new Set(),missing=new Set(),order=[];
 function visit(m){if(m==="Std"||m==="Lean.Elab.ElabRules"||seen.has(m))return;seen.add(m);if(!graph.has(m)){missing.add(m);return;}graph.get(m).forEach(visit);order.push(m);}
 c.subjects.forEach(s=>visit(s.module));
 add("cone31-no-missing",seen.size===31&&missing.size===0&&graph.size===31);
 add("cone29-existing2-subjects",c.existing_modules.length===29&&c.subjects.length===2&&eq(c.subjects,[a.source_map[0],a.source_map[2]]));
 add("cone-counts",eq(c.counts,{subjects:2,existing_module_closure:29,combined_modules:31,subject_prints:2}));
 add("thin-contexts-absent",![...seen].some(m=>/Fresh43Through53Context$|Fresh18CompactContext$/.test(m)));
 add("joint-namespace-provider-known",f.joint_source.text.includes("namespace W20ScalarT240.JointChargeSupport\n"));
 add("observed-original-unused-open-blocker",f.old_residual.text.includes(repair.before)&&!seen.has("P196.W20ScalarT240.JointPhysical")&&occ(f.old_residual.text,"JointChargeSupport")===1&&!f.old_residual.text.includes("highCarry"));
 add("current-thin-unused-open-removed",!f.residual.text.includes("JointChargeSupport")&&f.residual.text.includes("open ExceptionalPrefix\n"));
 add("compatibility-highcarry-open-retained",f.compact.text.includes("open ExceptionalPrefix JointChargeSupport")&&f.compact.text.includes("highCarry"));
 const coneReverse=JSON.parse(f.cone.text);delete coneReverse.observed_unused_namespace_repair;coneReverse.subjects[1].pin=f.old_residual.pin;
 add("cone-repair-exact-whole",eq(coneReverse,f.old_cone.value)&&JSON.stringify(coneReverse,null,2)+"\n"===f.old_cone.text);
 add("cone-repair-locator",eq(c.observed_unused_namespace_repair,f.repair.pin));
 const result=f.small11_result.value,auth=f.small11_auth.value,actualName="P196.W20ScalarT240.Terminal22Selected16Fresh18CompactObstructionActual";
 const rs=result.subjects.find(s=>s.module===actualName),as=auth.success.find(s=>s.module===actualName);
 add("accepted-actual-source-binding",eq(c.accepted_compact_actual_source,f.compact_actual.pin)&&eq(rs.source,f.compact_actual.pin)&&eq(as.source,f.compact_actual.pin));
 add("accepted-result-compile-pass",rs.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&rs.execution.returncode===0);
 add("accepted-authenticated-row",as.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&eq(as.object,rs.object)&&eq(as.execution,rs.execution)&&eq(as.printed_axioms,rs.axioms));
 add("accepted-mandatory-raw-gate",as.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_NEW_INSTALL"&&as.canonical_acceptance===false&&as.ledger_adoption===false);
 add("accepted-whole-result-failures-retained",result.status==="SUBJECT_FAILURES_PRESERVED"&&auth.counts.successful===3&&auth.counts.failed===1&&auth.counts.blocked===7);
 add("accepted-metadata-locators",c.accepted_small11.result===f.small11_result.pin.git_blob&&c.accepted_small11.authentication===f.small11_auth.pin.git_blob);
 const body=a.own.find(r=>r.name==="caps_residual53_compact_excluded"),call=a.selected_called[0];
 add("moved-actual-preserves-width4",body.type.includes("(hw4 : 4≤width)")&&call.type.includes("(hw4 : 4≤width)"));
 add("moved-actual-preserves-same-row",body.type.includes("(hc : capsB width rows=true)")&&body.type.includes("(b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)")&&body.type.includes("(rows.getD (b+53) []).take 5∈"));
 add("moved-actual-preserves-take-take-call",body.body.includes("simpa only [List.take_take] using h.1")&&body.body.includes("exact caps_prefix53_nat_ge10_excluded width rows hc b hb hw4"));
 add("context-preserves-code-premises",a.own.find(r=>r.name==="caps_residual24_compact_excluded").type===a.original.find(r=>r.name==="caps_residual24_compact_excluded").type);
 return {schema:"p196-compact-residual53-independent-split-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",counts:{checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,current_sources:4,original_sources:2,own_declarations:11,original_declarations:11,called_declarations:1,prints:9,small_subjects:2,existing_modules:29,small_closure:31},failed:checks.filter(c=>!c.pass),checks,small_topological_order:order,execution:{lean:0,finite_predicate:0,physical_predicate:0,original_endpoint:0,raw_object:0},qualification:"Exact source placement, API, import closure and observed one-line repair only. Prior proofs reused; no native release."};
}
function reviewPackedCodeComposition(subject,api,basisSources,priorAPIs){
 const H=eval("("+load("semantic_hashing_source")+")")(),checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 const extract=eval("("+load("semantic_residual27_decl_extractor_source")+")");
 const pool=new Map(basisSources.map(r=>[r.pin.git_blob,r])),records=[],own=extract(subject.text,"P196.W20ScalarT240.Terminal22Selected16ResidualActualNoCode","source/Terminal22Selected16ResidualActualNoCode.lean.txt",ck);
 ck("four_complete_own_declarations",own.length===4&&api.own.length===4);ck("seven_complete_called_interfaces",api.called.length===7);
 for(const r of [...api.own,...api.called]){
  const s=pool.get(r.source.git_blob);ck("whole_source_present."+r.qualified_name,!!s);
  ck("whole_source_pin."+r.qualified_name,JSON.stringify(H.pin(s.text))===JSON.stringify({git_blob:r.source.git_blob,bytes:r.source.bytes,sha256:r.source.sha256}));
  const at=s.text.indexOf(r.full);ck("unique_full_interval."+r.qualified_name,at>=0&&s.text.indexOf(r.full,at+1)===-1);
  ck("full_pin."+r.qualified_name,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  ck("type_pin."+r.qualified_name,JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  ck("body_pin."+r.qualified_name,JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
  ck("complete_reconstruction."+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("start_byte."+r.qualified_name,H.utf8(s.text.slice(0,at)).length===r.start_byte);
  ck("end_byte."+r.qualified_name,H.utf8(s.text.slice(0,at+r.full.length)).length===r.end_byte);
  const ex=extract(s.text,r.module,r.source_file,ck).find(x=>x.qualified_name===r.qualified_name);ck("independent_declaration_boundary."+r.qualified_name,ex?.full===r.full&&(ex?.type+ex?.separator)===(r.type+r.separator)&&ex?.type.trimEnd()===r.type.trimEnd()&&ex?.body===r.body);
  const inherited=priorAPIs.flatMap(a=>[...(a.own||[]),...(a.called||[])]).find(x=>x.qualified_name===r.qualified_name&&x.source.git_blob===r.source.git_blob);
  if(inherited)ck("inherited_full_API_unchanged."+r.qualified_name,inherited.full===r.full&&inherited.type===r.type&&inherited.body===r.body);
  records.push({qualified_name:r.qualified_name,source:r.source,full:r.full,type:r.type,separator:r.separator,body:r.body,full_pin:r.full_pin,type_pin:r.type_pin,body_pin:r.body_pin});
 }
 const t=subject.text;
 ck("exact_imports",JSON.stringify([...t.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal22Selected16ResidualThrough36Consequences","P196.W20ScalarT240.ThreeColumnFiveRowCarrySupport"]));
 ck("explicit_carry_namespace",t.includes("open JointChargeSupport ThreeColumnFiveRowCarrySupport"));
 const witness=own.find(r=>r.name==="caps_packed_code_exists");
 ck("witness_only_caps_base_width",!/\bh27\b|\bh36\b|\bhhead\b|\(code\b/.test(witness.type));
 for(const s of [22,23,24]){
  ck("same_actual_rowfacts_"+s,witness.body.includes("caps_three_column_row_facts width rows hc b hb "+s+" (by decide) 12 hw15"));
  ck("same_actual_bound_"+s,witness.body.includes("highCarry (b+"+s+") (rows.getD (b+"+s+") []) 12≤1"));
  ck("same_projected_identity_"+s,witness.body.includes("rw [f"+s+".projected_eq]")&&witness.body.includes("exact f"+s+".projected_le"));
 }
 ck("weighted_sum_finite_bound",witness.body.includes("have hlt : packedCarries rows b<8")&&witness.body.includes("exact ⟨⟨packedCarries rows b,hlt⟩,rfl⟩"));
 const packed=own.find(r=>r.name==="packedCarries");
 ck("exact_actual_weights",packed.body.trim()==="highCarry (b+22) (rows.getD (b+22) []) 12+\n    2*highCarry (b+23) (rows.getD (b+23) []) 12+\n    4*highCarry (b+24) (rows.getD (b+24) []) 12");
 for(const name of ["caps_residual_actual_restrictions","caps_original_odd_head_impossible"]){
  const r=own.find(x=>x.name===name);ck("no_supplied_code."+name,!/\(code\s*:|\(hcode\s*:/.test(r.type));
  for(const v of ["width","rows","hc","b","hb","hw15","h27","h36"])ck("retained_actual_premise."+name+"."+v,new RegExp("\\("+v+"\\s*:").test(r.type));
  ck("derived_same_code."+name,r.body.includes("obtain ⟨code,hcode⟩ := caps_packed_code_exists width rows hc b hb hw15"));
 }
 const restriction=own.find(r=>r.name==="caps_residual_actual_restrictions");
 ck("exact_head_alternatives",restriction.type.includes("seed (⟨0,by decide⟩")&&restriction.type.includes("seed (⟨2,by decide⟩")&&restriction.type.includes("seed (⟨4,by decide⟩")&&!restriction.type.includes("seed (⟨1,by decide⟩"));
 ck("same_code_substitution",restriction.body.includes("simpa only [hcode] using choices"));
 ck("two_actual_endpoints",restriction.type.includes("(rows.getD (b+27) []).take 12=")&&restriction.type.includes("(rows.getD (b+36) []).take 10∈"));
 ck("direct_existing_odd_exclusion",own.find(r=>r.name==="caps_original_odd_head_impossible").body.includes("width rows hc b hb hw15 h27 h36 code hcode i hi hseed"));
 ck("three_exact_prints",JSON.stringify([...t.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]))===JSON.stringify(["caps_packed_code_exists","caps_residual_actual_restrictions","caps_original_odd_head_impossible"]));
 ck("no_holes_or_new_axioms",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(t));
 return {schema:"p196-packed-code-independent-comparison-v1",status:"ALL_COMPLETE_SOURCE_API_AND_COMPOSITION_CHECKS_PASS_NATIVE_PENDING",subject:subject.pin,counts:{checks:checks.length,own:4,called:7,whole_sources:basisSources.length,prints:3},records,whole_source_map:basisSources.map(r=>({module:r.module,pin:r.pin})),checks,mathematical_verdict:{witness:"Three bounds on the same actual phase22/23/24 high carries give a weighted sum at most7. Fin8 uses that exact sum.",composition:"All existing guards, rows, base, width and seed assumptions are retained. Only the auxiliary supplied code is replaced by the internally derived identical actual value.",limits:"No cap existence, root-wide conclusion, finite predicate execution or native acceptance is asserted."},actions:{source_executions:0,finite_or_recurrence_evaluations:0,Lean_invocations:0,old_attempt_reads:0}};
}

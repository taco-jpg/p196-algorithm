function check(x,H){
 const checks=[];const ok=(name,c,e=null)=>checks.push({name,pass:!!c,evidence:e});
 const files=new Map(x.files.map(f=>[f.pin.git_blob,f]));
 for(const f of x.files)ok("source_identity:"+f.module,JSON.stringify(H.pin(f.text))===JSON.stringify(f.pin),f.pin);
 for(const d of [...x.api.own,...x.api.called]){
   const f=files.get(d.source.git_blob);ok("source_present:"+d.qualified_name,!!f);
   const got=f?H.utf8(f.text).slice(d.start_byte,d.end_byte):[],want=H.utf8(d.full);
   ok("full_interval:"+d.qualified_name,got.length===want.length&&want.every((v,i)=>got[i]===v),[d.start_byte,d.end_byte]);
   ok("reconstruct:"+d.qualified_name,d.type+d.separator+d.body===d.full);
   for(const k of ["full","type","body"])ok(k+"_pin:"+d.qualified_name,JSON.stringify(H.pin(d[k]))===JSON.stringify(d[k+"_pin"]));
 }
 ok("own13",x.api.own.length===13);
 ok("called13",x.api.called.length===13);
 ok("prints8",[...x.source.text.matchAll(/^#print axioms /gm)].length===8);
 const body=n=>x.api.own.find(d=>d.name===n)?.full??"";
 ok("exact_three_from_five","(q.getD 3 0 + (q.getD 4 0 + c) / 10) / 10"===x.api.own.find(d=>d.name==="depth3Of5").body.trim());
 ok("same_row_high_step",body("high_step").includes("highCarry t Q j = (Q.getD j 0 + highCarry t Q (j+1)) / 10"));
 ok("source_initial_z4_z7",body("sourceInlet53B").includes("q.getD 2 0 = 4 → depth3Of5 q c = 1")&&body("sourceInlet53B").includes("q.getD 2 0 = 7 → depth3Of5 q c = 0"));
 ok("third5_unfixed_initial",!body("sourceInlet53B").includes("q.getD 2 0 = 5"));
 for(const name of ["caps_sourceInlet53B","caps_history55B","caps_history56B","caps_nine_nine_inlet"]){
   const d=x.api.own.find(d=>d.name===name);
   ok("actual_caps_base_width:"+name,d.type.includes("hc : capsB width rows = true")&&d.type.includes("hb : b = 0 ∨ b = 80 ∨ b = 160")&&d.type.includes("hw5 : 5 ≤ width"),d.type);
 }
 ok("source_depth5",body("caps_sourceInlet53B").includes("(highCarry (b+53) (rows.getD (b+53) []) 5)"));
 for(const phase of [55,56]){
   const d=x.api.own.find(d=>d.name==="caps_history"+phase+"B");
   ok("phase_context_"+phase,d.type.includes("(((rows.getD (b+53) []).take 5).getD 2 0)")&&d.type.includes("highCarry (b+53)")&&d.type.includes("highCarry (b+"+phase+")"),d.type);
   ok("both_bridges_"+phase,d.body.includes("caps_depth3Of5_eq width rows hc (b+53)")&&d.body.includes("caps_depth3Of5_eq width rows hc (b+"+phase+")"));
 }
 ok("boundary_cap_prefix",body("caps_nine_nine_inlet").includes("take 5 = [12,10,4,9,9]"));
 ok("boundary_actual_bit_bound",body("caps_nine_nine_inlet").includes("highCarry (b+53) (rows.getD (b+53) []) 5 ≤ 1"));
 for(const r of x.api.native_custody.selected_records)ok("accepted_source:"+r.module,r.source.sha256===r.original.source_sha256,r);
 ok("no_holes_native_or_finite_enumeration",!/\\b(?:sorry|admit|native_decide|decide \\+kernel)\\b/.test(x.source.text));
 ok("fixed21_97_unchanged",x.api.fixed21_97_packet.mutated===false);
 return{schema:"p196-phase53-actual-carry-guard-author-comparison-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAIL",checks_total:checks.length,checks,subject_invocations:0,physical_evaluations:0,query_invocations:0};
}

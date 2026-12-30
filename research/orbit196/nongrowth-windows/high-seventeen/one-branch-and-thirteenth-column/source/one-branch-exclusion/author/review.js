function reviewHigh17OneExclusion(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")(),checks=[];
 const ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});},by=r=>input.files.find(x=>x.role===r).raw;
 for(const f of input.files)U.exactPin(f.raw,f.pin,f.role);
 for(const role of["older","tail","small","forward","physical","actual"]){
  const src=by(role+"_source"),audit=by(role+"_audit"),m=JSON.parse(by(role+"_metadata")),bi=JSON.parse(by(role+"_input"));
  ok(H.textPin(src).git_blob===m.source.git_blob,role+" complete source metadata");
  ok(H.textPin(audit).git_blob===m.audit.git_blob,role+" complete audit metadata");
  for(const e of m.endpoints){const s=U.signature(src,e.name);ok(s.names.length===e.arity,role+" endpoint arity "+e.name);ok(audit.includes(m.module+"."+e.name+" "+s.names.join(" ")),role+" full imported application "+e.name);}
  ok(!/\b(sorry|admit|axiom|native_decide)\b/.test(src),role+" no unchecked proof mechanism");
  const opened=src.split("\n").filter(l=>l.startsWith("open ")).join(" "); for(const ns of["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"])ok(opened.split(/\s+/).includes(ns),role+" opened namespace "+ns);
  if(bi.parentSource){ok(src.replace("\n"+bi.declaration+"\n#print axioms "+bi.endpoint+"\n","")===bi.parentSource.raw,role+" complete parent source retained");ok(audit.startsWith(bi.parentAudit.raw),role+" whole parent audit retained");}
 }
 const t=U.signature(by("tail_source"),"high_seventeen_one_high_twelfth_tail");
 ok(t.names.length===28,"tail exact28");
 ok(!t.binderText.includes("hF :"),"tail does not assume output coefficient restriction");
 for(const x of["m (i-1)=4","m i=9","k i=14","j i=9","c i=9","b i=0","(f i=0 ∨ f i=1)","backCarry b (N+1) i=0"])ok(t.returnType.includes(x),"tail exact conclusion "+x);
 const small=U.decl(by("small_source"),"high_seventeen_one_twelfth_small"),ss=U.signature(by("small_source"),"high_seventeen_one_twelfth_small");
 ok(ss.names.length===33,"composition exact33");
 for(const x of["(hRoom : i+4<N)","(hThird : f (i+2)=1)","(hFifth : 4≤f (i+4))"])ok(ss.binderText.includes(x),"composition required premise "+x);
 for(const x of["high_seventeen_double_zero_matched_third_column","high_seventeen_one_twelfth_matched","high_seventeen_one_high_twelfth_tail","hTail.2.2.2.2.2.2.1"])ok(small.includes(x),"composition actual supplier "+x);
 ok(ss.returnType.endsWith("(f (i+3)=3 ∨ f (i+3)=4)"),"composition eliminates both high fourth-column arms");
 const phys=U.decl(by("physical_source"),"high_seventeen_double_zero_thirteenth_one_corridor");
 for(const x of["(hF11One : f 11=1)","(Or.inl hF11One)","hOld.2.2.1 hF11One","hCorridor.2.2.2.2.2.2.1 hF11One","have hFBack12Bit := back_bit f L 12 hf","three_growing_one_branch_next_corridor"])ok(phys.includes(x),"physical one-arm binding "+x);
 const actual=U.signature(by("actual_source"),"actual_high_seventeen_double_zero_thirteenth_one_corridor"),ad=U.decl(by("actual_source"),"actual_high_seventeen_double_zero_thirteenth_one_corridor");
 ok(actual.names.join(",")==="t,W,f,ht,hf,hRoom,hPrefix","canonical original7 unchanged");
 ok(actual.returnType.includes("columnSum f W 11=1 →"),"canonical F11one conclusion-side");
 for(const j of[7,8,10,11,13])ok(ad.includes("(hGuards "+j+" (by omega))"),"same future guard"+j);
 for(const x of["ff 13=4 ∨ ff 13=5 ∨ ff 13=6","ff 13=13 ∨ ff 13=14 ∨ ff 13=15","ff 13=4 ∨ ff 13=5 ∨ ff 13=13 ∨ ff 13=14"])ok(actual.returnType.includes(x),"exact one-arm F13 set "+x);
 const older=JSON.parse(by("older_data")).rows,tail=JSON.parse(by("tail_data")).rows,growing=JSON.parse(by("growing_data")).rows,intersection=JSON.parse(by("intersection_data")).rows;
 ok(older.length===32&&older.every(r=>r.k===12&&(r.m===4||r.m===13)),"supporting older32 rows retain both M phases");
 ok(tail.length===2&&tail.every(r=>r.mp===4&&r.m===9&&r.k===14&&r.j===9&&r.c===9&&r.b===0&&(r.f===0||r.f===1)),"supporting tail2 rows exact");
 ok(growing.length===128&&growing.every(r=>r.f>=4),"supporting forward128 rows all nextF>=4");
 for(const mode of[3,4,12,13]){const s=[...new Set(growing.filter(r=>r.mode===mode).map(r=>r.f))].sort((a,b)=>a-b).join(",");ok(s===((mode===3||mode===12)?"4,5,6,13,14,15":"4,5,13,14"),"exact growing image "+mode);}
 ok(intersection.length===80&&intersection.every(r=>r.f12===3||r.f12===4),"supporting next intersection retains only small F12");
 return{schema:"p196-high17-one-exclusion-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:10,findings_detail:["The same four older nongrowing maps fix K12=12; both M12 phases4/13 remain.","The next common reflected111 inlet forces F13zero/one without any F13-value assumption.","The forced M12four/M13nine phase is retained, not replaced by a free carry choice.","The full33 composition reuses matched31 and the exact new29/28 suppliers.","The actual F13 lower bound is an explicit generic premise, supplied by the original7 canonical forward result.","The forward20 covers all four F12 values with both reflected F12 phases.","Physical carries and all five guards are derived from the same retained future history.","All earlier public sources and complete audits remain literal parents.","Supporting DATA_ONLY rows are not orbit witnesses; the Lean proof is symbolic.","Actual24 integration remains Direct386-owned; no native acceptance or P196 resolution is inferred."],native:0,global_conclusion:false};
}
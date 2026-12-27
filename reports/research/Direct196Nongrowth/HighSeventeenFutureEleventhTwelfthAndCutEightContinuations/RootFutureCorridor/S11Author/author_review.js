function reviewHigh17S11(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[],ok=(p,n)=>{if(!p)throw Error(n);checks.push({name:n,pass:true});};
 for(const f of input.files)U.exactPin(f.raw,f.pin,f.role);
 const by=n=>input.files.find(f=>f.role===n).raw;
 const lexical=raw=>{const opened=raw.split("\n").filter(x=>x.startsWith("open ")).flatMap(x=>x.slice(5).trim().split(/\s+/));return ["DecimalDigits","FoldedDecimal","DecimalZeroGap","OverflowCarryNormalization"].every(x=>opened.includes(x));};
 const names={point:"high_seventeen_third_future_ports",physical:"high_seventeen_double_zero_third_future_profiles",actual:"actual_high_seventeen_double_zero_third_future_profiles"};
 for(const role of["point","physical","actual"]){
  const src=by(role+"_source"),audit=by(role+"_audit"),meta=JSON.parse(by(role+"_metadata")),ns=[...src.matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]);
  const expected=role==="point"?[32]:role==="physical"?[7,8,8,10]:[7,7,7,7,7];
  ok(JSON.stringify(ns.map(n=>U.signature(src,n).names.length))===JSON.stringify(expected),role+" complete public arities");
  ok(lexical(src),role+" source lexical open command");
  ok(lexical(audit),role+" audit lexical open command");
  ok(!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra)\b/.test(src.replace(/^#print axioms.*$/gm,"")),role+" no proof escape");
  for(let k=0;k<ns.length;k++){
   const s=U.signature(src,ns[k]);ok(audit.includes(ns[k]+" "+s.names.join(" ")),role+" full audit "+ns[k]);ok(meta.endpoints[k].header===s.header,role+" exact full statement metadata "+ns[k]);
  }
 }
 const point=by("point_source"),ps=U.signature(point,names.point);
 ok(point.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","point Foundation-only");
 for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"])ok(U.decl(point,n)===U.decl(by("helper_parent"),n),"literal Foundation helper "+n);
 ok(ps.names.length===32&&ps.names.slice(-4).join(",")==="hLow,hBack,hGuardPrev,hResidue","point exact explicit port and guard premises");
 ok(ps.returnType.includes("u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=14 ∧ v i=9"),"point exact five-row result");
 for(const role of["physical","actual"]){
  const bi=JSON.parse(by(role+"_input")),src=by(role+"_source"),audit=by(role+"_audit"),add="\n"+bi.declaration+"\n#print axioms "+names[role]+"\n",pre=(bi.extraImports||[]).map(x=>"import "+x+"\n").join("");
  ok(src===pre+bi.parentSource.raw.replace("\nend "+bi.module+"\n",add+"\nend "+bi.module+"\n"),role+" exact whole parent source inverse");
  ok(audit.startsWith(bi.parentAudit.raw),role+" exact whole parent audit prefix");
 }
 const old=U.decl(by("doublezero_parent"),"high_seventeen_double_zero_following_restrictions"),ob=old.slice(old.indexOf(" := by\n")+7),physical=U.decl(by("physical_source"),names.physical);
 const oldPrefix=ob.slice(ob.indexOf("  have hParent"),ob.indexOf("  have hA10Eq")).replace("intro hGuard7 hGuard8 hGuard10","intro hGuard7 hGuard8 hGuard10 hGuard11");
 ok(physical.includes(oldPrefix),"physical exact previous doublezero proof prefix through D11Small");
 ok(physical.includes("ThreeGrowingNineSmallFollowing.three_growing_nine_small_following")&&physical.includes("hF10Nine hD10 hD11Small"),"physical same-row full26 discharge");
 ok(physical.includes("HighSeventeenThirdFuturePorts.high_seventeen_third_future_ports"),"physical exact full32 application");
 ok(physical.includes("hMirror10 : N+1-1-10=N+1-11")&&physical.includes("hMirror11 : N+1-1-11=N+1-12"),"physical both reflected guard indices explicit");
 ok(physical.includes("hV9 : v 9=11")&&physical.includes("hVLow10 : carry v 10=1"),"physical preceding V low port actually derived");
 const actual=U.decl(by("actual_source"),names.actual),as=U.signature(by("actual_source"),names.actual);
 ok(JSON.stringify(as.names)==='["t","W","f","ht","hf","hRoom","hPrefix"]',"actual original seven callers retained");
 ok(actual.includes("have hRoom13 : 13≤W := hNextProfiles.1"),"actual internal width from existing next profiles");
 for(const k of[7,8,10,11])ok(actual.includes("(hGuards "+k+" (by omega))"),"same actual future guard "+k);
 ok(U.decl(by("actual_source"),"actual_seven_step_guards")===U.decl(JSON.parse(by("actual_input")).parentSource.raw,"actual_seven_step_guards"),"actual transport helper unchanged");
 const delta=JSON.parse(by("open_delta"));ok(delta.native_failure===false&&delta.public_statement_and_proof_unchanged,"open repair correctly qualified");
 const before=by("point_original_source"),beforeAudit=by("point_original_audit"),line="DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization";
 ok(before.replace("\n"+line+"\n","\nopen "+line+"\n")===point,"exact source open-command inverse");
 ok(beforeAudit.replace("\n"+line+"\n","\nopen "+line+"\n")===by("point_audit"),"exact audit open-command inverse");
 const data=JSON.parse(by("local_data"));
 ok(data.status==="COMPUTATIONAL_LOCAL_RELAXATION_ONLY"&&data.count===2,"saved local data qualified");
 ok(data.rows.every(x=>[x.u,x.r,x.q,x.s,x.v].join(",")==="3,7,15,14,9"&&[x.db,x.ub,x.rb,x.sb,x.vb].join(",")==="0,1,0,0,0"),"both saved local records match all result ports");
 ok(data.rows.some(x=>x.qb===0)&&data.rows.some(x=>x.qb===1),"unforced Q-after reflected bit remains free");
 return {schema:"p196-high17-S11-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,checks_detail:checks,findings:8,findings_detail:["Foundation32 states every row, map, carry and arithmetic guard premise.","The physical full10 derives those premises from the same original three guards and one following guard.","The complete original doublezero proof prefix is reused literally.","The physical result is connected to the actual orbit by the unchanged seven-step transport.","The actual endpoint retains exactly seven original callers and derives width internally.","All prior public source and audit statements are preserved.","The lexical open-command correction is exact and predates native compilation.","The free Q-after bit is not silently selected; local records are not an orbit witness."],native:0,global_conclusion:false};
}
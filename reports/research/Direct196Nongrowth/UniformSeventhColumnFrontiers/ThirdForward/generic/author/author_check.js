return function checkForwardSeventh(input) {
 const H=new Function(input.hash_source)();
 const P=new Function(input.parser_source+";return {declaration,firstConj,compact};")();
 const checks=[];function check(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);}
 for(const [name,raw]of Object.entries(input.bodies))check("exact input "+name,JSON.stringify(H.textPin(raw))===JSON.stringify(input.pins[name]),input.pins[name]);
 const s=input.bodies.source,a=input.bodies.audit,parent=input.bodies.parent_source;
 const d=P.declaration(s,"theorem residual_third_forward_seventh_frontier"),old=P.declaration(parent,"theorem residual_third_column_seven"),ad=P.declaration(a,"example");
 check("one public endpoint",(s.match(/\ntheorem /g)||[]).length===1);
 check("full34",d.args.length===34,d.args);
 check("original26 binders retained",JSON.stringify(d.groups.slice(0,old.groups.length))===JSON.stringify(old.groups));
 check("original26 arguments retained",JSON.stringify(d.args.slice(0,26))===JSON.stringify(old.args));
 check("exact eight added arguments",JSON.stringify(d.args.slice(26))===JSON.stringify(["k","hm","hk","hMGrow","hMK7","hMLow6","hMChoice","hKBack7"]));
 check("full audit binders literal",JSON.stringify(d.groups)===JSON.stringify(ad.groups));
 check("full audit conclusion literal",d.result===ad.result);
 check("full audit application",a.includes("residual_third_forward_seventh_frontier "+d.args.join(" ")));
 check("whole original conclusion first",P.compact(P.firstConj(d.result).first)===P.compact(old.result));
 check("parent public application",s.includes("ResidualThirdColumnSeven.residual_third_column_seven\n    "+old.args.join(" ")));
 check("actual M admissibility supplied",d.groups.includes("(hm : Admissible Q m)"));
 check("actual K admissibility supplied",d.groups.includes("(hk : Admissible (Q+1) k)"));
 check("M-to-K seventh equation supplied",d.groups.includes("(hMK7 : nextColumns m Q 7 = k 7)"));
 check("both M6 alternatives",d.groups.includes("(hMChoice : m 6 = 8 ∨ m 6 = 17)"));
 check("no selected M-back6 caller",!d.groups.some(g=>/backCarry m Q 6/.test(g)));
 check("no J/C or fixed-width caller",!d.groups.slice(old.groups.length).some(g=>/\bj\b|\bc\b|Q = 14|P = 13/.test(g)));
 check("only original parent import",s.match(/^import (.+)$/gm)?.join("\n")==="import P196.Direct196Nongrowth.ResidualThirdColumnSeven");
 check("no unproved proof bypass",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(s));
 check("explicit closed elaboration",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 check("complete axiom audit requested",a.includes("#print axioms P196.Direct196Nongrowth.ResidualThirdForwardSeventhFrontier.residual_third_forward_seventh_frontier"));
 const helpers=parent.slice(parent.indexOf("private theorem ng_emission"),parent.indexOf("theorem residual_third_column_seven"));
 check("twelve original private helpers literal",s.includes(helpers),(helpers.match(/private theorem /g)||[]).length);
 const oldStart=parent.indexOf(" := by",parent.indexOf("theorem residual_third_column_seven"))+7;
 const prelude=parent.slice(oldStart,parent.indexOf("  have hNotNine",oldStart)).replace(/^\n/,"");
 check("original bounds and balances prelude literal",s.includes(prelude));
 check("original X14 theorem used for M17",s.includes("have hm18 := (hOld.2.2.2.2 hx14).1"));
 check("M7 growing balance exact",s.includes("k 7 + 10 * (carry m 8 + backCarry m Q 6) =\n      m 7 + carry m 7 + m 6 + backCarry m Q 7 := by omega"));
 check("K reflected bound exact",s.includes("have hkUpper : k 7 ≤ 9 := by omega"));
 const made=new Function(input.bodies.builder)()(JSON.parse(input.bodies.build_inputs));
 check("builder reproduces whole source",made.source===s);
 check("builder reproduces whole audit",made.audit===a);
 const meta=JSON.parse(input.bodies.endpoints);
 check("endpoint metadata complete",meta.public_arguments===34&&JSON.stringify(meta.arguments)===JSON.stringify(d.args)&&meta.result===d.result);
 check("old source review reused",input.parent_review.report==="c0d654a2bebf9e5157f1d50c0ff56b40fcd0e3f3"&&input.parent_review.checks===935&&!input.parent_review.rerun);
 const dataRaw=JSON.stringify(input.column_data,null,2)+"\n";
 check("old column DATA exact",H.textPin(dataRaw).git_blob==="82e8b7435855b453290ac086300f1a5c221cb0bf");
 const local=new Function(input.bodies.minimal_program)()(input.column_data);
 check("minimal producer whole report",JSON.stringify(local,null,2)+"\n"===input.bodies.minimal_report);
 const independent=[];
 for(let index=0;index<input.column_data.column7.rows.length;index++){
  const r=input.column_data.column7.rows[index],m6=r.six.M6,m7=r.M7;
  if(m6!==8&&m6!==17)continue;
  const low7=m6===8?0:1,back6=m6===8?0:1;
  for(let back8=0;back8<=1;back8++)for(let back7=0;back7<=1;back7++)for(let low8=0;low8<=1;low8++){
   if(!(10*back7<=m7+back8&&m7+back8<=10*back7+9))continue;
   if(!(10*low8<=m7+low7&&m7+low7<=10*low8+9))continue;
   if(!(10*back6<=m6+back7&&m6+back7<=10*back6+9))continue;
   for(let k7=0;k7<=18;k7++)for(let kb8=0;kb8<=1;kb8++){
    if(k7+kb8>9||k7+10*(low8+back6)!==m7+low7+m6+back7)continue;
    independent.push([index,low7,back8,back7,back6,k7,kb8]);
   }
  }
 }
 const actual=local.rows.map(a=>[a.index,a.lowM7,a.backM8,a.backM7,a.backM6,a.K7,a.backK8]);
 check("independent balance-first set equals modulo set",JSON.stringify(independent.map(JSON.stringify).sort())===JSON.stringify(actual.map(JSON.stringify).sort()));
 check("minimal36 and both16/20 branches",local.counts.all===36&&local.counts.M8===16&&local.counts.M17===20,local.counts);
 for(let i=0;i<local.rows.length;i++){
  const a=local.rows[i],r=a.prior,six=r.six;
  let good;
  if(six.M6===8){
   good=six.X6===12&&six.W6===2&&six.V6===6&&six.S6===13&&r.W7===9&&r.V7===9&&r.S7===9&&r.M7===0&&a.K7===8&&r.X7===6+9*six.back7.X&&r.low8.X===six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1&&a.backM6===0&&a.lowM7===0&&a.backM7===0&&Math.floor((r.M7+a.lowM7)/10)===0;
  }else{
   const common=six.X6===9&&six.W6===9&&six.V6===9&&six.S6===18&&six.back7.X===1&&six.low7.X===0&&six.low7.W===1&&six.low7.V===0&&six.low7.S===1&&six.back7.W===0&&six.back7.V===0&&six.back7.S===0&&a.backM6===1&&a.lowM7===1&&r.low8.X===1&&r.low8.W===0&&r.low8.V===0;
   const first=r.X7===10&&r.W7===0&&r.V7===2&&r.S7===4&&r.back8.W===1&&r.back8.V===0&&r.low8.S===0&&((r.M7===9&&r.back8.S===0)||(r.M7===10&&r.back8.S===1));
   const second=r.X7===11&&r.W7===1&&r.V7===4&&r.S7===9&&r.M7===9&&r.back8.W===1&&r.back8.V===1&&r.back8.S===0&&r.low8.S===1;
   good=common&&(first||second)&&(r.M7!==9||a.K7===7+a.backM8)&&(r.M7!==10||(a.K7===9&&a.backK8===0));
  }
  check("complete literal frontier row "+i,good,{index:a.index,M6:six.M6,M7:r.M7,K7:a.K7});
 }
 check("both M reflected8 ports survive",new Set(local.rows.map(r=>r.backM8)).size===2);
 check("both X reflected8 ports survive",new Set(local.rows.map(r=>r.prior.back8.X)).size===2);
 check("both K reflected8 ports survive",new Set(local.rows.map(r=>r.backK8)).size===2);
 check("failed M17 elimination remains separate",input.failure_history==="3a3f43d6e59dca758d1199e23006b126ec2b270b");
 const findings=[
 "Full34 extends original26 by exactly eight explicit admissibility/edge/carry premises; original parent conclusion retained.",
 "M6 remains8 or17; no M reflected-six caller hypothesis or fixed width is introduced.",
 "M8 forces X12/W2/V6/S13 followed by W/V/S nine, M0 and K8.",
 "M8 retains both reflected X7/X8 possibilities and exact X7=6+9*backX7.",
 "M17 uses old X14=>M18, then X9/W9/V9/S18.",
 "Nongrowing balances bound W7<=1,V7<=4,S7<=9.",
 "S7=9 gives X11/W1/V4/S9/M9 with reflected W/V8=1,S8=0.",
 "S7<=8 and the K cut force M7=9 or10 and X10/W0/V2/S4.",
 "M7=9 gives K7=7+backM8; M7=10 gives K7=9 and reflected K8=0.",
 "Balance-first arithmetic equals the modulo producer on all36 local states; no whole-word realization follows.",
 "Parent935 review reused without rerunning its earlier certificate.",
 "All new source uncompiled; native0, provider0, admission0, P196 UNDECIDED."
 ];
 return {schema:"p196-uniform-third-forward-seventh-author-report-v1",status:"PASS_SOURCE_API_DATA_NATIVE_PENDING",checks_passed:checks.length,checks,findings_count:findings.length,findings,source:input.pins.source,audit:input.pins.audit,full_public_arguments:34,whole_type:{groups:d.groups,result:d.result},parent:input.parent_review,data_counts:local.counts,independent_local_rows:independent,native:0,global_P196:"UNDECIDED"};
};

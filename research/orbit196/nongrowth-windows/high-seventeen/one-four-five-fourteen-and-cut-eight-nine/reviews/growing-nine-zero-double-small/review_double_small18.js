function reviewDoubleSmall18(input){
 const{H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const checks=[],findings=[];
 function ck(name,ok){if(!ok)throw Error(name);checks.push({name,ok:true});}
 for(const[name,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(name+" complete identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 const s=input.files.source.raw,a=input.files.audit.raw,t=input.files.helper_template.raw,f=input.files.foundation.raw;
 const name="growing_nine_zero_double_small_impossible",sig=U.signature(s,name);
 ck("sole Foundation import",JSON.stringify(s.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 ck("one public theorem",(s.match(/^theorem /gm)||[]).length===1);
 ck("full eighteen explicit arguments",sig.names.join(" ")==="e d u N i he hd hu hi hEGrow hDNG hED hDU hENine hEBack hDLow hDBack hUBack");
 ck("literal full conclusion False",sig.returnType.trim()==="False");
 ck("admissibility same E/D/U rows",sig.groups.includes("(he : Admissible N e)")&&sig.groups.includes("(hd : Admissible (N+1) d)")&&sig.groups.includes("(hu : Admissible (N+1) u)"));
 ck("strict next E interior",sig.groups.includes("(hi : i+1<N)"));
 ck("same exact growing E point",sig.groups.includes("(hED : nextColumns e N (i+1)=d (i+1))"));
 ck("same exact nongrowing D point",sig.groups.includes("(hDU : nextColumns d (N+1) (i+1)=u (i+1))"));
 ck("E prior nine and zero back",sig.groups.includes("(hENine : e i=9)")&&sig.groups.includes("(hEBack : backCarry e N i=0)"));
 ck("D low and reflected zero; U reflected zero",sig.groups.includes("(hDLow : carry d (i+1)=0)")&&sig.groups.includes("(hDBack : backCarry d (N+1) (i+1)=0)")&&sig.groups.includes("(hUBack : backCarry u (N+1) (i+1)=0)"));
 for(const n of["ng_emission","ng_relation","low_bounds","back_bounds","growth_identity"])ck("literal existing helper "+n,U.decl(s,n)===U.decl(t,n));
 const ex="example"+sig.binderText+": False := by\n  exact @P196.Direct196Nongrowth.GrowingNineZeroDoubleSmall."+name+" "+sig.names.join(" ");
 ck("literal fully applied imported audit",a.includes(ex));
 ck("audit reports exact public axioms",a.includes("#print axioms P196.Direct196Nongrowth.GrowingNineZeroDoubleSmall."+name));
 ck("source has zero axiom reports",(s.match(/^#print axioms /gm)||[]).length===0);
 ck("audit exactly one axiom report",(a.match(/^#print axioms /gm)||[]).length===1);
 for(const n of["next_column_overflow_interior","column_equation","back_column_equation","output_bounded"])ck("Foundation interface present "+n,!!U.signature(f,n).header);
 const body=U.decl(s,name);
 for(const txt of[
 "have hEBackNext : backCarry e N (i+1)=0",
 "have hPreviousIndex : i+1-1=i",
 "have hNextIndex : i+1+1=i+2",
 "rw [hPreviousIndex,hED] at hGrowth",
 "have hDLower : 9≤d (i+1)",
 "have hDNine : d (i+1)=9",
 "have hDBackNext : backCarry d (N+1) (i+2)=0",
 "have hDLowNext : carry d (i+2)=0",
 "rw [hDU] at hNG",
 "have hUEighteen : u (i+1)=18",
 "simpa only [hNextIndex] using (back_bounds u (N+1) (i+1) hu (by omega))"
 ])ck("exact proof step "+txt,body.includes(txt));
 ck("no proof escape",!/\b(sorry|admit|native_decide|unsafe)\b|\baxiom\s/.test(s+a));
 const counts={previous_reflection:0,growing_next:0,d_reflection:0,d_low:0,nongrowing_output:0,contradiction:0};
 for(let eb=0;eb<=1;eb++)if(9+eb<=9){if(eb!==0)throw Error("E next");counts.previous_reflection++;}
 for(let output=0;output<=9;output++){const d=output+9;if(d<9)throw Error("D lower");counts.growing_next++;for(let db=0;db<=1;db++)if(d+db<=9){if(d!==9||db!==0)throw Error("D exact");counts.d_reflection++;}}
 for(let dl=0;dl<=1;dl++)if(10*dl<=9&&9<=10*dl+9){if(dl!==0)throw Error("D low");counts.d_low++;}
 for(let u=0;u<=18;u++)if(u+10*(0+0)===2*9+0+0){if(u!==18)throw Error("U eighteen");counts.nongrowing_output++;for(let ub=0;ub<=1;ub++){if(u+ub<=9)throw Error("impossible reflected U");counts.contradiction++;}}
 for(const[k,v]of Object.entries(counts))ck("nonvacuous independent scalar stage "+k,v>0);
 findings.push("Strict i+1<N supplies both E positions and all D/U positions at width N+1.");
 findings.push("E_i=9 with zero reflected carry forces E_back_(i+1)=0.");
 findings.push("The exact growing E equation gives D_(i+1)=outputE_(i+1)+9, hence D>=9.");
 findings.push("D reflected zero forces D=9 and its following reflected carry0.");
 findings.push("D low0 then forces following low0.");
 findings.push("The SAME D→U nongrowing equation forces U=18; U reflected zero forces U<=9.");
 findings.push("All five arithmetic-interface helpers are literal prior source copies; existing Foundation interfaces are used, not independently reproved.");
 findings.push("No tail, phase, guard, actual196-membership or two-input-history assumption is added.");
 findings.push("Only point18 is reviewed here. Generic7/canonical7 consumers remain outside scope.");
 findings.push("Compile source expects zero #print reports; the separate imported audit expects one. Native preparation must preserve this distinction.");
 findings.push("Bounded scalar checks supplement source inspection and are not Lean compilation or kernel admission.");
 return{schema:"p196-independent-double-small18-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks,check_count:checks.length,findings,stage_samples:counts,source:input.files.source.pin,audit:input.files.audit.pin,full_arity:18,expected_reports:{compile:0,imported_audit:1},native_calls:0,old_producer_replays:0};
}
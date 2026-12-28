function reviewThreeGrowing15(input){
 const {H,U,bareDecl}=new Function(input.utilities+"return{H,U,bareDecl};")(),checks=[];
 const check=(label,pass,detail)=>{checks.push({label,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(label);};
 const ws=s=>s.replace(/\s+/g,""),name="three_growing_following_four_D_profiles",module="P196.Direct196Nongrowth.ThreeGrowingFollowingFourD";
 const sig=U.signature(input.source,name),aud=U.signature(input.audit,"audit_"+name),body=U.decl(input.source,name);
 check("frozen source",H.textPin(input.source).git_blob==="b840c3c9660d445e8727e1b9c9d664677d220847");
 check("frozen applied audit",H.textPin(input.audit).git_blob==="cd04b9360d829ae91e15d20837f3fd5fe08ac53f");
 check("frozen donor",H.textPin(input.donor).git_blob==="4d074a92bc0ef718e8a1d958c028fbea37d5e43c");
 const names=["f","a","e","d","N","i","hf","ha","he","hRoom","hGrowth","hMaps","hDOptions","hPreviousBackA","hPrevious"];
 check("full fifteen ordered arguments",JSON.stringify(sig.names)===JSON.stringify(names));
 check("exact original inlet",ws(sig.binderText)===ws(input.header.slice(input.header.indexOf("("),input.header.lastIndexOf(":"))));
 check("complete applied audit type",ws(sig.source_type)===ws(aud.source_type));
 check("metadata complete type",ws(sig.source_type)===ws(input.metadata.complete_type));
 check("Foundation sole import",(input.source.match(/^import /gm)||[]).length===1&&input.source.startsWith("import P196.Foundations.LychrelDigitSums\n"));
 check("no placeholders or new axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(input.source+"\n"+input.audit));
 for(const h of["back_bit","growing_balance","column_constraints"])check("literal donor "+h,bareDecl(input.source,h)===bareDecl(input.donor,h));
 check("helper full arities",U.signature(input.donor,"column_constraints").names.length===5&&U.signature(input.donor,"growing_balance").names.length===7);
 const columnCalls=["column_constraints f N i hf hRoom.2","column_constraints a (N+1) i ha (by omega)","column_constraints e (N+2) i he (by omega)"];
 const balanceCalls=["growing_balance f N i hf hRoom.1 hRoom.2 hGrowth.1","growing_balance a (N+1) i ha hRoom.1 (by omega) hGrowth.2.1","growing_balance e (N+2) i he hRoom.1 (by omega) hGrowth.2.2"];
 for(const call of [...columnCalls,...balanceCalls])check("supplier call "+call,ws(body).includes(ws(call)));
 check("complete applied fifteen",ws(input.audit).includes(ws("exact "+module+"."+name+" "+names.join(" "))));
 check("source and audit axiom queries",[input.source,input.audit].every(s=>s.includes("#print axioms "+module+"."+name)));
 check("three exact rewrites",["rw [hMaps.1] at hFA","rw [hMaps.2.1,hPreviousBackA] at hAE","rw [hMaps.2.2] at hED"].every(x=>ws(body).includes(ws(x))));
 check("no Q S V W caller",!/\b[qsvw]\b/.test(sig.binderText));
 check("four F partitions",(body.match(/have hFValues :/g)||[]).length===4);
 const expectedF=Array.from({length:19},(_,i)=>i);
 for(const [k,m]of [...body.matchAll(/have hFValues :([\s\S]*?) := by omega/g)].entries())check("exhaustive F partition "+k,JSON.stringify([...m[1].matchAll(/f i=(\d+)/g)].map(x=>+x[1]))===JSON.stringify(expectedF));
 const phases=[5,14,6,15],planned=[];
 for(const phase of phases)for(const f of expectedF){
   const matches=input.groups.map((g,k)=>({g,k})).filter(({g})=>g.tuple[0]===f&&g.phases.includes(phase));
   planned.push({phase,f,rows:matches.map(x=>x.k),requires_following_F_bit:matches.length===2});
 }
 check("seventy six proof alternatives",planned.length===76);
 check("single ambiguous following F split",planned.filter(x=>x.requires_following_F_bit).length===1&&planned.some(x=>x.phase===14&&x.f===9&&JSON.stringify(x.rows)==="[9,10]"));
 check("single split present",(body.match(/have hFNextBack :/g)||[]).length===1);
 check("thirteen correlated rows",input.groups.length===13&&input.rows.length===13);
 for(const [k,g]of input.groups.entries()){
   check("row "+k+" E outputs",g.tuple[8]===1&&g.tuple[9]===1);
   check("row "+k+" phase retained",g.phases.every(p=>ws(input.rows[k]).includes("f(i-1)="+p)));
   check("row "+k+" following A E free",[2,3].every(j=>new Set(g.free_ports.map(x=>x[j])).size===2));
   const bits=[...new Set(g.free_ports.map(x=>x[1]))];
   check("row "+k+" following F correlation",bits.length===1?ws(input.rows[k]).includes("backCarryfN(i+1)="+bits[0]):!ws(input.rows[k]).includes("backCarryfN(i+1)="));
 }
 check("retained enumeration identity",H.textPin(input.enumeration_raw).git_blob==="3e0feb796304a750cc2fe887b31f017dd0ba0ff1");
 const en=JSON.parse(input.enumeration_raw);check("retained enumeration groups exact",JSON.stringify(en.groups)===JSON.stringify(input.groups));
 check("enumeration not reused as Lean axiom",!/\b(?:native_decide|of_decide_eq_true|Lean\.ofReduceBool)\b/.test(body));
 check("common E result matches all rows",ws(sig.returnType).startsWith("carrye(i+1)=1∧backCarrye(N+2)i=1∧"));
 const manual=[
  {topic:"Family 5/14 lower E",argument:"If next lower E is zero then E<=8. If next lower A is zero, AE gives E>=8 and ED then D>=10; if next lower A is one, A>=10, reflected A=1 and AE gives E>=9. Both contradict D<=9 or E<=8."},
  {topic:"Family 5/14 reflected E",argument:"After next lower E=1, reflected E=0 forces E<=9. ED then D<=1, contradicting D>=4. Thus reflected E=1 and E=D+7."},
  {topic:"Family 5/14 A relation",argument:"A=9 would give E=17 or18, hence D=10 or11. For A!=9 the exact ordinary/reflected column bounds give next lower A=reflected A. AE reduces to A+1=D+9*reflected A."},
  {topic:"Both F5/F14 phases",argument:"Substituting their previous F values, current lower carries and previous reflected carries in FA yields A+10*nextLowerF=F+5+currentBackF in both cases."},
  {topic:"Family 6/15 A bound",argument:"Current reflected A=0 gives A<=9. A=9 gives next lower A=1 and E=9, then ED gives D>=11. Thus A<=8, next lower A=0 and E=A+10."},
  {topic:"Family 6/15 E relation",argument:"E>=10 gives next lower E=current reflected E=1. ED reduces to E=D+7, so A+3=D."},
  {topic:"Family 6/15 D9",argument:"FA reduces to A+10*nextLowerF=F+6+currentBackF. If nextLowerF=0 then A>=6. If nextLowerF=1 then ordinary F gives F>=9 and hence A>=5. Thus D>=8; the four allowed D values leave D=9 and A=6."},
  {topic:"Exhaustive F cases",argument:"Admissibility gives 0<=F<=18. Each of the four retained phases is split into all nineteen exact F values; impossible alternatives use omega, retained alternatives prove one literal correlated row."},
  {topic:"Exceptional F9",argument:"Phase14/F9 is separated by its following reflected F bit: zero gives A4/D5/currentBackF0, one gives A5/D6/currentBackF1. The two rows are not independently recombined."},
  {topic:"Phase restricted rows",argument:"Phase5/F9 gives nextLowerF0/currentBackF0/followingBackF0. Phase15/F9 gives nextLowerF1/currentBackF1/followingBackF1. Phase6/F9 is excluded."},
  {topic:"Output E common ports",argument:"Every listed row has E>=11. The exact column bounds then yield nextLowerE=currentBackE=1; no separate guard or larger index is assumed."},
  {topic:"Verification status",argument:"This source/interface review is not Lean elaboration or kernel verification. Existing computational preparation is referenced once, never rerun; native and independent review remain pending."}
 ];
 return{schema:"p196-three-growing-following-four-D-author-v1",status:"PASS_SOURCE_AUTHOR_NATIVE_PENDING",checks,check_count:checks.length,manual_findings:manual,manual_count:manual.length,planned_cases:planned,source:H.textPin(input.source),audit:H.textPin(input.audit),full_arity:15,supplier_operands:36,audit_arguments:15,enumeration_replays:0,source_audit_corrections:0,native:null};
}
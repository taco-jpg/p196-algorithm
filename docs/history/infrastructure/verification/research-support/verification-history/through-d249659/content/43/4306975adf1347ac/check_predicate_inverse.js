function check(I){
 const checks=[],add=(id,pass)=>checks.push({id,pass:!!pass});
 function one(s,a,b){if(s.split(a).length!==2)throw Error("nonunique inverse anchor");return s.replace(a,b);}
 let f=I.coreBuilt.selected;
 f=one(f,"ThirteenFiveNineFifteenSixthAt","ThirteenFiveNineFifteenFirstBitAt");
 f=one(f,"    (\n","");f=one(f,"\n    ) ∧ (u=0 → columnSum w W 5≠15)","");
 add("firstbit.complete_definition_inverse",f===I.coreBuilt.originalFirst);
 let x=I.coreBuilt.xSelected;
 x=one(x,"FourNineFifteenFiveElevenSixthAt","FourNineFifteenFiveElevenEarlierAt");
 x=one(x,"    (\n","");x=one(x,"\n    ) ∧ ThirteenFiveNineFifteenSixthAt (t-1) R u r","");
 add("X.complete_definition_inverse",x===I.coreBuilt.originalX);
 let t=I.thinBuilt.def;
 t=one(t,"LateOneCaseSixthFifteenAt","LateOneCaseLowBranchAt");
 t=one(t,"      (\n","");t=one(t,"\n      ) ∧\n      _root_.Direct196Overflow.BCase100SixthFifteenReturn.FourNineFifteenFiveElevenSixthAt (t-7) J x","");
 add("late.complete_definition_inverse",t===I.thinBuilt.original);
 add("firstbit.rfl_body_expanded",I.coreAudit.includes(I.coreBuilt.selected.slice(I.coreBuilt.selected.indexOf(": Prop :=")+9).trim()));
 add("X.rfl_body_expanded",I.coreAudit.includes(I.coreBuilt.xSelected.slice(I.coreBuilt.xSelected.indexOf(": Prop :=")+9).trim()));
 add("late.rfl_body_expanded",I.thinAudit.includes(I.thinBuilt.def.slice(I.thinBuilt.def.indexOf(": Prop :=")+9).trim()));
 return {schema:"p196.case100.sixth15.predicate-inverse.v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,author_check_only:true,native_actions:0};
}return check;
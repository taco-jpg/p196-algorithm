function build(i) {
 const s=i.lateOne,a=s.indexOf("def LateOneCaseLowBranchAt"),b=s.indexOf("\ntheorem actual_sixteen_eight_four_zero_late_one_case",a);
 if(a<0||b<0)throw Error("late definition");
 const original=s.slice(a,b).trimEnd(),marker="    ∃ (x : Nat → Nat) (e : Nat),\n",p=original.indexOf(marker);
 if(p<0)throw Error("late inner body");
 const body=original.slice(p+marker.length),def=original.slice(0,p+marker.length).replace("LateOneCaseLowBranchAt","LateOneCaseSixthFifteenAt")+
 "      (\n"+body+"\n      ) ∧\n"+
 "      _root_.Direct196Overflow.BCase100SixthFifteenReturn.FourNineFifteenFiveElevenSixthAt (t-7) J x";
 const opens=s.slice(s.indexOf("open Lychrel196"),s.indexOf("\n\ndef LateOneCaseLowBranchAt")).trim();
 const header="import P196.Direct196Overflow.BSixteenEightFourZeroLateOneCase\nimport P196.Direct196Overflow.BCase100SixthFifteenReturn\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED.\nRetain the original late-one-case tuple, including the same X. Its existing\nb=1, e=0, h=0 fields supply X's reflected fifth carry. The appended history\nuses this X and preserves its same D/Y/Z/W witnesses. No first-hit premise,\nnew clock bound, selected fifth domain, or future transition is added.\n-/\n"+
 "namespace Direct196Overflow.BSixteenEightFourZeroCase100SixthFifteen\n"+opens+"\n\n";
 const proof=i.proof.replaceAll("__OUTER__",i.outer).replace("__INNER__",i.inner);
 return {thin:header+def+"\n\n"+i.type+proof+"\nend Direct196Overflow.BSixteenEightFourZeroCase100SixthFifteen\n"+i.prints,def,original,body,opens};
}
return build;
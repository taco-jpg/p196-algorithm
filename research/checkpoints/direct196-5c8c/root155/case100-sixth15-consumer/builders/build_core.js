function build(i){
 function def(s,n,next){const a=s.indexOf("def "+n+"\n"),b=s.indexOf("\ntheorem "+next+"\n",a);if(a<0||b<0)throw Error("definition "+n);return s.slice(a,b).trimEnd();}
 function split(s,m){const a=s.indexOf(m);if(a<0||s.indexOf(m,a+1)>=0)throw Error("body marker");return {before:s.slice(0,a+m.length),body:s.slice(a+m.length)};}
 const F=def(i.firstbit,"ThirteenFiveNineFifteenFirstBitAt","previous_thirteen_five_nine_fifteen_first_bit"),FP=split(F,"      (w : Nat → Nat) (W a k : Nat),\n");
 const X=def(i.oldX,"FourNineFifteenFiveElevenEarlierAt","previous_four_nine_fifteen_five_eleven"),XP=split(X,"  ∃ (r : Nat → Nat) (R u f : Nat),\n");
 const selected=FP.before.replace("ThirteenFiveNineFifteenFirstBitAt","ThirteenFiveNineFifteenSixthAt")+"    (\n"+FP.body+"\n    ) ∧ (u=0 → columnSum w W 5≠15)";
 const xSelected=XP.before.replace("FourNineFifteenFiveElevenEarlierAt","FourNineFifteenFiveElevenSixthAt")+"    (\n"+XP.body+"\n    ) ∧ ThirteenFiveNineFifteenSixthAt (t-1) R u r";
 const opens="open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\nopen CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization\nopen Agent107.FoldedTransducer\nopen SevenColumn (NoOverflow OverflowTail)\n";
 const coreHeader="import P196.Direct196Overflow.BFourNineFifteenFiveElevenReturn\nimport P196.Direct196Overflow.BThirteenFiveNineFifteenFirstBit\nimport P196.Direct196Overflow.BCase100SixthFifteenPhysical\n\n/-! SOURCE_ONLY_UNCOMPILED.\nThe original X return and complete first-bit history stay on the same rows.\nThe extra reverse fifth carry belongs to the original case100 caller; it is\nnot asserted for an arbitrary [4,9,15,5,11] prefix. Root supplied the scalar\nand four-map physical obstruction. This module attaches that pending result\nto actual history without a new clock, future-map, or selected687 premise.\n-/\nnamespace Direct196Overflow.BCase100SixthFifteenReturn\n"+opens+"set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 1500000\n\n";
 const fields=Array.from({length:86},(_,j)=>"f"+String(j).padStart(2,"0")).reduce((a,x,j)=>a+(j?(j%8===0?",\n    ":","):"")+x,"");
 const core=coreHeader+selected+"\n\n"+xSelected+"\n\n"+i.coreType+i.coreProof.replace("__FIELDS__",fields)+"\nend Direct196Overflow.BCase100SixthFifteenReturn\n"+i.corePrints;
 return {core,selected,xSelected,originalFirst:F,originalX:X,firstBody:FP.body,xBody:XP.body,coreOpens:opens};
}
return build;
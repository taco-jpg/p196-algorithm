function build(I){
 function fullType(type,name){const c=type.lastIndexOf(" :\n");return "example : ∀\n"+type.slice(type.indexOf("\n")+1,c)+",\n"+type.slice(c+3)+" := @"+name+"\n";}
 function fullDef(def,name,args,call){const p=def.indexOf(": Prop :=");if(p<0)throw Error("definition body");return "example "+args+" : "+name+" "+call+" = (\n"+def.slice(p+9).trim()+"\n) := rfl\n";}
 const coreImport="import P196.Direct196Overflow.BCase100SixthFifteenReturn\n";
 const thinImport="import P196.Direct196Overflow.BSixteenEightFourZeroCase100SixthFifteen\n";
 return {
 coreAudit:coreImport+I.coreOpens+"open _root_.Direct196Overflow.BCase100SixthFifteenReturn\nset_option autoImplicit false\n\n"+
 fullType(I.coreType,"previous_four_nine_fifteen_five_eleven_sixth")+"\n"+
 fullDef(I.firstDef,"ThirteenFiveNineFifteenSixthAt","(t n u : Nat) (d : Nat → Nat)","t n u d")+"\n"+
 fullDef(I.xDef,"FourNineFifteenFiveElevenSixthAt","(t n : Nat) (d : Nat → Nat)","t n d")+"\n"+I.corePrints,
 thinAudit:thinImport+I.thinOpens+"\nopen _root_.Direct196Overflow.BSixteenEightFourZeroCase100SixthFifteen\n\n"+
 fullType(I.thinType,"actual_sixteen_eight_four_zero_late_sixth_fifteen")+"\n"+
 fullDef(I.thinDef,"LateOneCaseSixthFifteenAt","(t n : Nat) (d : Nat → Nat)","t n d")+"\n"+I.thinPrints,
 coreImported:coreImport+I.corePrints,thinImported:thinImport+I.thinPrints
 };
}return build;
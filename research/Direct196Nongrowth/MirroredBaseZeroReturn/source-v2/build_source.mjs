function buildBaseZeroPair(input){
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroReturn",endpoint="physical_base_zero_nine_pair";
 const imports=["P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming"];
 const argumentsText=input.baseTwoArguments.replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=0+9*carry a (A-k))");
 const goal="    ("+input.baseZeroBuilt.goal+") ∧\n    ("+input.pairGoal+") ∧\n"+input.terminalGoal;
 const fullGoal="    ("+input.baseZeroBuilt.fullGoal+") ∧\n    ("+input.pairGoal+") ∧\n"+input.terminalGoal;
 const opens="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const declaration="theorem "+endpoint+"\n"+argumentsText+" :\n"+goal+" := by\n";
 const header=imports.map(x=>"import "+x+"\n").join("")+"\n"+
  "/-! Guarded matched-base-zero pair. Both complete supplier conclusions survive; second E8 has matched A-base7 or A18/base9. No successor-U9 premise is added. -/\n"+
  "namespace "+module+"\n"+opens+options+"\n";
 const source=header+input.copyNames.map(n=>input.copies[n].trimEnd()+"\n").join("\n")+"\n"+
  input.newHelpers+"\n"+declaration+input.proof+"\nend "+module+"\n\n#print axioms "+module+"."+endpoint+"\n";
 const call=input.call;
 const auditHeader="import "+module+"\n"+opens+options+"\n";
 const example="example\n"+argumentsText+" :\n"+fullGoal+" := by\n"+
  "  simpa only [MirroredInletFourRows, P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseZeroIncoming.BaseZeroIncomingCases] using\n"+
  "    ("+module+"."+endpoint+" "+call+")\n";
 const audit=auditHeader+example+"\n#print axioms "+module+"."+endpoint+"\n";
 return {module,endpoint,imports,argumentsText,goal,fullGoal,declaration,source,audit,auditHeader,example,call,proof:input.proof,copies:input.copies,copyNames:input.copyNames,newHelpers:input.newHelpers,terminalGoal:input.terminalGoal,baseZeroGoal:input.baseZeroBuilt.goal,baseZeroFullGoal:input.baseZeroBuilt.fullGoal,pairGoal:input.pairGoal};
}

function buildImmediateZeroAudit(source, parentAudit) {
  function matched(i,b) {
    return "(P ("+i+") = ("+b+") + 9 * carry P (W - ("+i+")) ∧ carry P (("+i+") + 1) = carry P (W - ("+i+")))";
  }
  function lower(i) {
    return "(P ("+i+") = 9 ∧ carry P (("+i+") + 1) = 1 ∧ carry P (W - ("+i+")) = 0)";
  }
  function upper(i) {
    return "(P ("+i+") = 9 ∧ carry P (("+i+") + 1) = 0 ∧ carry P (W - ("+i+")) = 1)";
  }
  function transient(i) { return "("+lower(i)+" ∨ "+matched(i,"0")+" ∨ "+upper(i)+")"; }
  function transientStep(i) {
    const n="("+i+")+1";
    return "(("+lower(i)+" ∧ "+lower(n)+" ∧ U ("+n+")=9) ∨\n"+
      "      ("+lower(i)+" ∧ "+matched(n,"0")+" ∧ U ("+n+")=10) ∨\n"+
      "      ("+matched(i,"0")+" ∧ "+matched(n,"0")+" ∧ U ("+n+")=0) ∨\n"+
      "      ("+matched(i,"0")+" ∧ "+upper(n)+" ∧ U ("+n+")=10) ∨\n"+
      "      ("+upper(i)+" ∧ "+upper(n)+" ∧ U ("+n+")=9))";
  }
  function firstExit(start) {
    const f="positiveFinish", n="positiveFinish+1";
    return "(∃ positiveFinish, ("+start+")≤positiveFinish ∧ positiveFinish+1<W ∧\n"+
      "    (∃ positiveBase, 1≤positiveBase ∧ positiveBase≤9 ∧ "+matched(n,"positiveBase")+" ∧\n"+
      "      (("+lower(f)+" ∧ positiveBase≤8 ∧ U ("+n+")=positiveBase+10) ∨\n"+
      "       ("+matched(f,"0")+" ∧ U ("+n+")=positiveBase) ∨\n"+
      "       ("+upper(f)+" ∧ U ("+n+")+1=positiveBase))) ∧\n"+
      "    (∀ transientIndex, ("+start+")≤transientIndex → transientIndex≤positiveFinish → "+transient("transientIndex")+") ∧\n"+
      "    (∀ edgeIndex, ("+start+")≤edgeIndex → edgeIndex<positiveFinish → "+transientStep("edgeIndex")+"))";
  }
  const T="(nextColumns U L)", R="(nextColumns (nextColumns U L) L)", Q="(nextColumns (nextColumns (nextColumns U L) L) L)";
  function ports(j) {
    const n="("+j+")+1", a="carry U (L-("+n+"))", b="carry "+T+" (L-("+n+"))", c="carry "+R+" (L-("+n+"))";
    return "(("+n+")<W ∧\n"+
      "  carry U ("+n+")=0 ∧ carry "+T+" ("+n+")=1 ∧ carry "+R+" ("+n+")=1 ∧\n"+
      "  "+a+"≤1 ∧ "+b+"≤1 ∧ "+c+"≤1 ∧\n"+
      "  "+T+" ("+j+")=15+"+a+" ∧\n"+
      "  "+R+" ("+j+")=11+2*"+a+"+"+b+" ∧\n"+
      "  "+Q+" ("+j+")=2+4*"+a+"+2*"+b+"+"+c+" ∧\n"+
      "  2≤"+Q+" ("+j+") ∧ "+Q+" ("+j+")≤8 ∧ U ("+n+")≤10 ∧\n"+
      "  ((∃ zeroNextBase, zeroNextBase≤9 ∧ "+matched(n,"zeroNextBase")+" ∧ U ("+n+")=zeroNextBase) ∨\n"+
      "   ("+upper(n)+" ∧ U ("+n+")=10)) ∧\n"+
      "  "+firstExit(j)+")";
  }
  function immediate(k) {
    const j="("+k+")+1";
    return "(U ("+j+")=7 ∧ "+T+" ("+k+")=14 ∧ "+R+" ("+k+")=9 ∧ "+Q+" ("+k+")=9 ∧\n"+
      "  carry U ("+j+")=1 ∧ carry "+T+" ("+j+")=1 ∧ carry "+R+" ("+j+")=0 ∧\n"+
      "  carry U (L-("+j+"))=0 ∧ carry "+T+" (L-("+j+"))=1 ∧ carry "+R+" (L-("+j+"))=1 ∧\n"+
      "  "+ports(j)+")";
  }
  const genericName="same_matched_zero_seven_successor_ports";
  const begin=source.indexOf("theorem "+genericName);
  const split=source.indexOf(" :\n    MatchedZeroSevenPorts",begin);
  if(begin<0||split<0) throw Error("Generic header boundary");
  const originalHeader=source.slice(begin+("theorem "+genericName).length,split);
  const needle="(matched : Matched P W j 0)";
  if(originalHeader.split(needle).length!==2) throw Error("Matched header occurrence");
  const genericHeader=originalHeader.replace(needle,"(matched : "+matched("j","0")+")");
  const parentName="literal_same_seventeen_filtered_successor";
  const pbegin=parentAudit.indexOf("theorem "+parentName);
  const psplit=parentAudit.indexOf(" :\n",pbegin);
  const pproof=parentAudit.indexOf(" := by",psplit);
  if(pbegin<0||psplit<0||pproof<0) throw Error("Parent full literal boundaries");
  const wrapperHeader=parentAudit.slice(pbegin+("theorem "+parentName).length,psplit);
  const parentConclusion=parentAudit.slice(psplit+3,pproof).trim();
  const genericConclusion=ports("j");
  const wrapperConclusion=parentConclusion+" ∧\n    ("+matched("k+1","0")+" → "+immediate("k")+")";
  const prefix="import OneEightLow111SeventeenImmediateZero\n\nnamespace P196.Research.OneEightLow111SeventeenImmediateZeroLiteralAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n";
  const generic="theorem literal_"+genericName+genericHeader+" :\n    "+genericConclusion+" := by\n  exact P196.Research.OneEightLow111SeventeenImmediateZero."+genericName+"\n    P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hj matched uSeven ul tl rl\n\n";
  const wrapper="theorem literal_same_seventeen_immediate_zero_ports"+wrapperHeader+" :\n    "+wrapperConclusion+" := by\n  exact P196.Research.OneEightLow111SeventeenImmediateZero.same_seventeen_immediate_zero_ports\n    P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry\n\n";
  const queries="#check literal_"+genericName+"\n#print axioms literal_"+genericName+"\n#check literal_same_seventeen_immediate_zero_ports\n#print axioms literal_same_seventeen_immediate_zero_ports\nend P196.Research.OneEightLow111SeventeenImmediateZeroLiteralAudit\n";
  return {audit:prefix+generic+wrapper+queries, genericHeader,wrapperHeader,parentConclusion,genericConclusion,wrapperConclusion,expansions:{matched,lower,upper,transient,transientStep,firstExit,ports,immediate}};
}

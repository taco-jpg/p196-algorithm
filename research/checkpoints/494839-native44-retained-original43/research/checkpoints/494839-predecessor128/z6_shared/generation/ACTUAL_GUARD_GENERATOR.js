function z6ActualGuard(s,k,late){
 const q="((Q "+s+").take "+k+")",guard=late?"lateGuard":"shortGuard";
 let t="  have head"+s+" : headDigit "+q+"∈headDomain "+s+" :=\n    actualHead "+s+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n  have guard"+s+" : "+guard+" "+s+" "+q+"=true := by\n";
 const ex=["decide (headDigit "+q+"∈headDomain "+s+")"],pr=["head"+s];
 if(s===27){t+="    have seventh : "+q+".getD 6 0≠10 := by\n      rw [crop 27 "+k+" 6 (by decide) hw"+k+" (by decide)]\n      exact h27\n";ex.push("decide ("+q+".getD 6 0≠10)");pr.push("seventh");}else ex.push("true");
 if(s===36){for(const[n,j,h]of[["fifth",4,"h36"],["sixth",5,"h3615"],["seventh",6,"h360"]])t+="    have "+n+" : "+q+".getD "+j+" 0="+(j===6?0:15)+" := by\n      rw [crop 36 "+k+" "+j+" (by decide) hw"+k+" (by decide)]\n      exact "+h+"\n";ex.push("((decide ("+q+".getD 4 0=15) && decide ("+q+".getD 5 0=15)) && decide ("+q+".getD 6 0=0))");pr.push("(And.intro (And.intro fifth sixth) seventh)");}else ex.push("true");
 if(late){
  for(const[at,n,row]of[[37,6,"[12,11,4,7,12,6]"],[45,4,"[4,5,12,14]"]]){
   if(s===at){t+="    have fixedPrefix : "+q+".take "+n+"="+row+" := by\n      rw [List.take_take]\n      exact h"+s+"\n";ex.push("decide ("+q+".take "+n+"="+row+")");pr.push("fixedPrefix");}else ex.push("true");
  }
  if(s===49){t+="    have fixed49 : "+q+".take 3∈[[10,8,8],[10,8,9]] := by\n      rw [List.take_take]\n      exact h49\n";ex.push("decide ("+q+".take 3∈[[10,8,8],[10,8,9]])");pr.push("fixed49");}else ex.push("true");
  if(s===53){t+="    have notSix : "+q+".getD 2 0≠6 := by\n      rw [crop 53 "+k+" 2 (by decide) hw"+k+" (by decide)]\n      exact h536\n";ex.push("decide ("+q+".getD 2 0≠6)");pr.push("notSix");}else ex.push("true");
  if(s>=45){const n=s<=48?4:s<=52?3:2;t+="    have terminalPrefix : "+q+".take "+n+"∈Terminal53.terminalDomain "+s+" := by\n      rw [List.take_take]\n      exact terminal "+s+" (by decide) (by decide)\n";ex.push("decide ("+q+".take "+n+"∈Terminal53.terminalDomain "+s+")");pr.push("terminalPrefix");}else ex.push("true");
  if(s===53){t+="    have actualPair : ("+q+".getD 1 0,"+q+".getD 2 0)∈Terminal53CarryDomain.pairDomain := by\n      rw [crop 53 "+k+" 1 (by decide) hw"+k+" (by decide),\n        crop 53 "+k+" 2 (by decide) hw"+k+" (by decide)]\n      exact pair53\n    have physicalFive : CyclicPrefixPhysical.cyclicPrefixChainB 12 53 ("+q+".take 5)=true := by\n      rw [List.take_take]\n      exact cyclic53\n";ex.push("decide (("+q+".getD 1 0,"+q+".getD 2 0)∈Terminal53CarryDomain.pairDomain)","decide (CyclicPrefixPhysical.cyclicPrefixChainB 12 53 ("+q+".take 5)=true)");pr.push("actualPair","physicalFive");}else ex.push("true","true");
 }
 const expr=ex.slice(1).reduce((a,b)=>"("+a+" && "+b+")",ex[0]),proof=pr.slice(1).reduce((a,b)=>"(And.intro "+a+" "+b+")",pr[0]);
 return t+"    change ("+expr+")=true\n    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using "+proof+"\n";
}

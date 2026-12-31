function checkLateAttachment(source,full,imported,oldWidth,getDecl,plan,oldPlan,earlyTarget){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const substitutions={NeutralSeventhWidthAt:"NeutralSeventhLateAt",TwoFourteenFourteenSeventeenNineSeventhWidthAt:"TwoFourteenFourteenSeventeenNineSeventhLateAt",FiveNineTenFifteenNineNineSeventhWidthAt:"FiveNineTenFifteenNineNineSeventhLateAt"};
 for(const [a,b]of Object.entries(substitutions)){
  let old=getDecl(oldWidth,a).trim();for(const[x,y]of Object.entries(substitutions))old=old.replaceAll(x,y);
  if(a==="NeutralSeventhWidthAt")old+="\n      ∧ 100≤t-1 ∧ 28≤K ∧ 29≤n";
  const fresh=getDecl(source,b).trim();
  check("literal complete predicate "+b,old===fresh);
  check("full audit whole body "+b,full.includes(fresh.slice(fresh.indexOf(":=")+2).trim()));
 }
 const ns="Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate";
 const names=["five_nine_ten_fifteen_nine_nine_seventh_late_of_history","actual_five_nine_ten_fifteen_nine_nine_seventh_late"],args=["t n d history","t n d room can head"];
 names.forEach((n,i)=>{const d=getDecl(source,n),header=d.slice(d.indexOf("\n"),d.indexOf(":="));check("complete public header "+n,full.includes("example"+header+":="));check("ordered caller "+n,full.includes(ns+"."+n+" "+args[i]));check("imported endpoint "+n,imported.includes("#print axioms "+ns+"."+n));});
 check("source zero audit queries",(source.match(/#print axioms/g)||[]).length===0);
 check("full two audit queries",(full.match(/#print axioms/g)||[]).length===2);
 check("imported two audit queries",(imported.match(/#print axioms/g)||[]).length===2);
 check("three full definition equalities",(full.match(/:= rfl/g)||[]).length===3);
 check("no excluded proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/).test(source));
 check("old accepted 101510 public cap directly reused",source.includes("HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible\n          (t-1) K e canE sourceThree"));
 check("SAME source canonical and clock",source.includes("actual_ten_nonfourteen_third_late (t-1) K e canE sourceOuter sourceThird"));
 check("SAME source original first coefficient",source.includes("have sourceOuter : columnSum e K 0=10")&&source.includes("congrArg (fun xs : List Nat => xs.getD 0 0) source5"));
 check("SAME source original third coefficient",source.includes("have sourceThirdValue : columnSum e K 2=1+9*a")&&source.includes("congrArg (fun xs : List Nat => xs.getD 2 0) source5"));
 check("third inequality uses original bit",source.includes("pbit,abit,rbit")&&source.includes("have sourceThird : columnSum e K 2≠14 := by omega"));
 check("new facts packed inside same source",source.includes("nine,firstPorts,physicalWidth,sourceLate,sourceWide,currentWide⟩"));
 check("parent upgrades only inherited neutral arm",source.includes("intro c0 a0\n  exact late_neutral_history (t-1) n e d currentDigits (neutral c0 a0)"));
 check("actual theorem uses original projection",source.includes("(actual_five_nine_ten_fifteen_nine_nine_seventh_projection t n d room can head)"));
 check("no Width or physical-core import",!source.includes("import P196.Direct196Overflow.BNeutralSeventhPhysicalWidth")&&!source.includes("import P196.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhWidth"));
 check("original accepted provider rows literal",JSON.stringify(plan.providers)===JSON.stringify(oldPlan.providers));
 const physical="P196.Direct196Overflow.BNeutralSeventhPhysicalWidth";
 const expected={...oldPlan.pending_providers};delete expected[physical];expected[earlyTarget.module]=earlyTarget;
 check("pending rows only exchange physical core for early bridge",JSON.stringify(plan.pending_providers)===JSON.stringify(expected));
 check("new module graph matches literal imports",JSON.stringify(plan.graph["P196."+ns])===JSON.stringify(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7))));
 check("provider/pending/node/edge counts exact",plan.provider_count===154&&plan.pending_provider_count===14&&plan.node_count===169&&plan.project_import_edges===257);
 check("same one inherited unreachable provider",JSON.stringify(plan.minimal_closure.retained_unreachable_providers)===JSON.stringify(["P196.Actual196FiveFamilyFinalFReuse"]));
 return{schema:"p196-same-neutral-late-author-check-v1",status:"SOURCE_API_CHECKS_NOT_NATIVE",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,native_invocations:0,accepted_provider_replays:0};
}
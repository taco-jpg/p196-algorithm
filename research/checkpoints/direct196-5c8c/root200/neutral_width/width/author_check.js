function checkWidthAttachment(source, full, imported, oldSource, getDecl, plan, oldPlan) {
 const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
 const renames={NeutralSeventhProjectionAt:"NeutralSeventhWidthAt",TwoFourteenFourteenSeventeenNineSeventhProjectionAt:"TwoFourteenFourteenSeventeenNineSeventhWidthAt",FiveNineTenFifteenNineNineSeventhProjectionAt:"FiveNineTenFifteenNineNineSeventhWidthAt"};
 for(const [oldName,newName]of Object.entries(renames)){
   let old=getDecl(oldSource,oldName).trim(),fresh=getDecl(source,newName).trim();
   for(const[a,b]of Object.entries(renames))old=old.replaceAll(a,b);
   if(oldName==="NeutralSeventhProjectionAt")old+="\n      ∧ p+a≤1\n      ∧ (columnSum currentDigits n 6=9 → 17≤K ∧ 18≤n)";
   check("literal whole predicate "+newName,old===fresh);
   const body=fresh.slice(fresh.indexOf(":=")+2).trim();
   check("full audit retains literal body "+newName,full.includes(body));
 }
 const publicNames=["five_nine_ten_fifteen_nine_nine_seventh_width_of_history","actual_five_nine_ten_fifteen_nine_nine_seventh_width"];
 const namespace="Direct196Overflow.BFiveNineTenFifteenNineNineSeventhWidth";
 const arguments_=["t n d history","t n d room can head"];
 publicNames.forEach((n,i)=>{
   const d=getDecl(source,n),header=d.slice(d.indexOf("\n"),d.indexOf(":="));
   check("full public header "+n,full.includes("example"+header+":="));
   check("full ordered caller "+n,full.includes(namespace+"."+n+" "+arguments_[i]));
   check("imported query "+n,imported.includes("#print axioms "+namespace+"."+n));
 });
 check("audit opens target namespace",full.includes("open "+namespace+"\n"));
 check("public2 private2",(source.match(/^theorem /gm)||[]).length===2&&(source.match(/^private theorem /gm)||[]).length===2);
 check("source0 full2 imported2 queries",(source.match(/^#print axioms /gm)||[]).length===0&&(full.match(/^#print axioms /gm)||[]).length===2&&(imported.match(/^#print axioms /gm)||[]).length===2);
 check("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/).test(source));
 check("accepted actual cap on same canonical source",source.includes("HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible\n          (t-1) K e canE sourceThree"));
 check("same source prefix3 from original5",source.includes("congrArg (fun xs : List Nat => xs.take 3) source5"));
 check("no fresh witness construction",!source.includes("previous_columns")&&!source.includes("obtain ⟨e,K")&&!source.includes("Classical.choose"));
 check("same neutral fields retained in constructor",source.includes("currentLower,currentUpper,nine,firstPorts,physicalWidth"));
 check("source13 inherited from old seventh",source.includes("have sourceRoom : 13≤K := (seventh rfl).2.1"));
 check("source low6 inherited from old edge",source.includes("sourceLowSix⟩ := edge rfl"));
 check("same current9 old consequence",source.includes("⟨sourceEleven,middleOne,parentFour,middleFar,parentFar⟩ := nine currentNine"));
 check("P low6 supplied by actual c0",source.includes("(lowP6.trans c0)"));
 check("R low6 supplied by actual b1",source.includes("exact low6.trans bOne"));
 check("S R maps retain whole width",source.includes("have sourceMap : ∀ i,i<K+1")&&source.includes("have middleMap : ∀ i,i<K+1"));
 check("all original accepted rows literal",Object.entries(oldPlan.providers).every(([n,r])=>JSON.stringify(plan.providers[n])===JSON.stringify(r)));
 check("all old pending rows literal",Object.entries(oldPlan.pending_providers).every(([n,r])=>JSON.stringify(plan.pending_providers[n])===JSON.stringify(r)));
 check("old projection target retained pending literal",JSON.stringify(plan.pending_providers[oldPlan.targets[0].module])===JSON.stringify(oldPlan.targets[0]));
 check("counts169 154 14 1 257",plan.node_count===169&&plan.provider_count===154&&plan.pending_provider_count===14&&plan.target_count===1&&plan.project_import_edges===257);
 check("new actual family remains uncompiled",plan.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&plan.targets[0].object===null);
 return {schema:"p196-seventh-width-whole-source-author-check-v1",status:"SOURCE_API_CHECK_ONLY_NOT_LEAN",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_invocations:0,provider_replays:0};
}

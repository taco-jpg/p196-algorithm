function checkEarlyBridge(source,full,imported,original,foundation,earlyRows){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const names=["actual_early_head_eq","actual_ten_nonfourteen_third_late"],callers=["t W d earlier can","t W d can outer third"],ns="Direct196Overflow.BTenNonFourteenThirdLate";
 check("onlyLean andaccepted08b3 import",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import Lean","import P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions"]));
 check("two public one private one definition",(source.match(/^theorem /gm)||[]).length===2&&(source.match(/^private theorem /gm)||[]).length===1&&(source.match(/^def /gm)||[]).length===1);
 check("only ordinary new finite lookup",(source.match(/  decide\n/g)||[]).length===1);
 check("no excluded proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(source));
 check("no originaltable/certificate redeclaration",!source.includes("def earlyDigits")&&!source.includes("theorem early_step_checked")&&!source.includes("theorem early_rows_checked"));
 const owner="P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions";
 check("private owner andnamespace exact",source.includes("let supplier := `"+owner)&&source.includes("let space := `"+owner));
 for(const n of ["earlyDigit","earlyWidth","early_canonical","early_number_eq_orbit","early_rows_checked","earlyNumber"]){
  check("original private owner exists "+n,new RegExp("^private (def|theorem) "+n+"\\b","m").test(original));
  check("original owner applied "+n,source.includes("reuseTenEarly["+n+"]"));
 }
 check("generic earlyhead equality",source.includes("wordPrefix (columnSum d W) 3=earlyHead ⟨t,earlier⟩"));
 check("canonical uniqueness reused",source.includes("canonical_unique can earlierCan"));
 check("full current digit/reflection map",source.includes("digits j hj,digits (W-1-j) (reflectedLt j),width"));
 check("generic equality used foractual lateness",source.includes("actual_early_head_eq t W d earlier can"));
 check("exact original width theorem",foundation.includes("theorem numeric196_width_bounds (K : Nat)")&&foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 check("width theorem applied tooriginalclock",source.includes("DecimalWidthGrowth.numeric196_width_bounds t"));
 check("same canonical width supplied",source.includes("(canonical_unique can canE).1"));
 check("publiccaller hasnoextra widthpremise",source.slice(source.indexOf("theorem actual_ten_nonfourteen_third_late")).includes("(third : columnSum d W 2≠14) : 100≤t ∧ 28≤W"));
 names.forEach((n,i)=>{const b=source.indexOf("theorem "+n),end=source.indexOf(":=",b),header=source.slice(b,end).replace("theorem "+n,"example").trim();check("full header "+n,full.includes(header));check("full orderedcaller "+n,full.includes(ns+"."+n+" "+callers[i]));check("importedquery "+n,imported.includes("#print axioms "+ns+"."+n));});
 check("correctedfulldefinition nofollowdocstring",full.includes("wordPrefix\n    (columnSum (reuseTenEarly[earlyDigit] ix) (reuseTenEarly[earlyWidth] ix)) 3) := rfl")&&!full.includes("/-- Generic transport"));
 const matches=earlyRows.flatMap((d,t)=>d[0]+d.at(-1)===10?[{t,width:d.length,third:d[2]+d[d.length-3]}]:[]);
 check("originaltable exactly100rows",earlyRows.length===100);
 check("newlookup exactouter10onlyt8third14",JSON.stringify(matches)===JSON.stringify([{t:8,width:7,third:14}]));
 return{schema:"p196-ten-nonfourteen-late-distinct-peer-v1",status:"SOURCE_API_REVIEW_NOT_NATIVE",checks,matches,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,original_orbit_recomputation:0,accepted_provider_replays:0,native_invocations:0};
}
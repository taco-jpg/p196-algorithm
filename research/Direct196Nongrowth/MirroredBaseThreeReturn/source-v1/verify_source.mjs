function verifyBaseThreeReturn(b,b3,pairSource,tenSource,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name)},P=s=>{const a=H.utf8(s);return{bytes:a.length,sha256:H.sha256(a),git_blob:H.gitBlob(a)}},N=s=>s.replace(/\s+/g," ").trim();
 C("exact module",b.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeReturn");
 C("single full public endpoint",b.endpoint==="physical_base_three_nine_pair"&&(b.source.match(/^theorem /gm)||[]).length===1);
 C("exact three supplier imports",JSON.stringify(b.source.match(/^import .+$/gm))===JSON.stringify(b.imports.map(x=>"import "+x)));
 C("no new private scalar reproof",!/^private theorem /m.test(b.source));
 C("no admitted axiom or bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(b.source+b.audit));
 for(const x of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C("unchanged option "+x,b.source.includes(x)&&b.audit.includes(x));
 const h=b3.declaration.slice(0,b3.declaration.indexOf("\n    let p :="));
 C("exact31argument guarded interface",b.head===h.replace("physical_base_three_incoming_rows",b.endpoint).replace("(hRoom : k+1<A)","(hRoom : k+2<A)").replace("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)","(hUNine : u (k+1)=9)"));
 C("firstU9 and two-columnroom retained",b.head.includes("(hUNine : u (k+1)=9)")&&b.head.includes("(hRoom : k+2<A)"));
 C("no Q9 premise",!b.head.includes("hQ9"));
 C("both preceding E8/E17 modes",b.head.includes("(hEPrevious : e k=8+9*carry e (E-k))")&&b.head.includes("(hELow : carry e (k+1)=carry e (E-k))"));
 C("whole incoming conclusion retained",b.goal.startsWith("    ("+b3.goal+") ∧\n"));
 C("exact complete paired declaration",pairSource.includes(b.pairDeclaration.full+" := by\n"));
 C("whole pair conclusion retained",b.goal.includes("    ("+b.pairDeclaration.goal+") ∧\n"));
 C("exact accepted TenSeven source",P(tenSource).git_blob==="07ed5d7fdb8b7334756437310066c51ef44e88cc");
 C("exact full accepted TenSeven declaration",tenSource.includes(b.terminalDeclaration.full+" := by\n"));
 C("entire terminal result at same second index",b.terminalGoal==="    let m := k+1\n"+b.terminalDeclaration.goal&&b.goal.endsWith(b.terminalGoal));
 C("complete E8/base1 output retained",b.terminalGoal.includes("a k=1+9*carry a (A-k)")&&b.terminalGoal.includes("carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1"));
 C("oppositeA9 correlations retained",b.terminalGoal.includes("a k=9 ∧ carry a (A-k)=1 ∧ carry a (A-(k+1))=1")&&b.terminalGoal.includes("carry a (k+1)=0 ∧ carry a (A-m)=0 ∧ carry a k=0 ∧ a m=7"));
 const calls=[
 ["paired",23,"physical_eight_seventeen_nine_pair","e u E L k he hu hLE heg heu hRoomE hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine"],
 ["incoming",31,"physical_base_three_incoming_rows","a e u A E L k ha he hu hEA hLE hag heg hae heu hpA hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQFirst"],
 ["accepted terminal",18,"physical_ten_seven_incoming","a e A E p ha he hEA hag heg hae hqA hFirst.1 hFirst.2.1 hFirst.2.2.1 hFirst.2.2.2.1 hFirst.2.2.2.2 hSecondUNine"]];
 for(const[name,count,endpoint,call]of calls)C("exact "+count+"argument "+name+" call",call.split(" ").length===count&&N(b.proof).includes(endpoint+" "+call));
 C("firstQ9 derived from original pair",b.proof.includes("hPair.1.2.2.2.1"));
 C("secondU9 uses SAME e-to-u transport",b.proof.includes("(heu (p+1) hqL).trans hPair.2.2.1.1"));
 C("all four non-U9 families eliminated only under first guard",b.proof.includes("rcases hCases with hTen | hFour | hThirteen | hFive | hSix")&&(b.proof.match(/have hOther : u p=/g)||[]).length===4);
 C("whole three proofs returned",b.proof.includes("exact ⟨hIncoming,hPair,hTerminal⟩"));
 C("source contains exact full statement and proof",b.source.includes(b.publicDeclaration+b.proof));
 C("full audit independently expands incoming only",b.fullGoal==="    ("+b3.fullGoal+") ∧\n    ("+b.pairDeclaration.goal+") ∧\n"+b.terminalGoal);
 C("same complete31argument audit application",b.call===b3.call.replace("hQ9","hUNine")&&b.call.split(" ").length===31&&b.audit.includes("("+b.module+"."+b.endpoint+" "+b.call+")"));
 C("full literal audit statement",b.audit.includes(b.head.replace("theorem "+b.endpoint,"example")+"\n"+b.fullGoal+" := by"));
 C("only intended definitions unfolded",b.audit.includes("simpa only [MirroredInletFourRows, ElevenFiveFourMirroredBaseThreeIncoming.BaseThreeIncomingCases] using"));
 const findings=[
 "The original firstU9 and two-columnroom are explicit; both previousE8/E17 modes and matchedA3 remain allowed.",
 "The existing23argument pair supplies firstQ9, secondU9, both full UTRQ points and all E carry identities.",
 "The complete31argument incoming classification remains in the result, including all five families, carry bounds and both balances.",
 "The four non-U9 alternatives are eliminated only under the original firstU9 guard, yielding E10 and matchedA7.",
 "SecondU9 is transported through the SAME e->u equation and passed to the accepted18argument TenSeven endpoint.",
 "The entire accepted6<=E<=17 bound and E8/A-base1 or E17/oppositeA9 result is reused literally.",
 "OppositeA9 retains reflected1/inner1/nextlow0 and priorreflected0/currentlow0/previousA7.",
 "No scalar classification is reproved, no futureU9/Q9 is added, and no third-columnroom is required.",
 "The full imported audit expands the incoming predicates while retaining both other full supplier result types.",
 "This is source-only composition, not recurrence or196entry; paired81c and BaseThree remain native-pending, accepted TenSeven is reused."
 ];
 return{schema:"p196-base-three-return-author-check-v1",status:"PASS_AUTHOR_SOURCE_COMPOSITION_NATIVE_PENDING",module:b.module,endpoints:[b.module+"."+b.endpoint],source:P(b.source),audit:P(b.audit),arguments:31,check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,execution:{scalar_searches:0,lean:0,checker:0,provider_original:0,ref:0},limitations:["Independent source review pending.","Two physical imports remain native-pending.","P196 remains undecided."]};
}

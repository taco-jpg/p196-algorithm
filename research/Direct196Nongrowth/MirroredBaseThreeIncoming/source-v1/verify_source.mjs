function verifyBaseThreeSource(built,baseTwoBuilt,pointExpansion,H){
 const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name)},P=s=>{const b=H.utf8(s);return{bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)}};
 C("exact base-three module",built.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseThreeIncoming");
 C("one public full endpoint",built.endpoint==="physical_base_three_incoming_rows"&&(built.source.match(/^theorem /gm)||[]).length===1);
 C("unchanged original point import",(built.source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming");
 C("no admitted axioms or kernel bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(built.source+built.audit));
 for(const x of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C("unchanged Lean option "+x,built.source.includes(x)&&built.audit.includes(x));
 const oldHead=baseTwoBuilt.declaration.slice(0,baseTwoBuilt.declaration.indexOf("\n    let p :=")),head=built.declaration.slice(0,built.declaration.indexOf("\n    let p :="));
 const expected=oldHead.replace("physical_base_two_incoming_rows","physical_base_three_incoming_rows").replace("(hAPrevious : a k=2+9*carry a (A-k))","(hAPrevious : a k=3+9*carry a (A-k))");
 C("whole31argument interface only changes fixed2 to3 and endpoint",head===expected);
 C("one-column room unchanged",head.includes("(hRoom : k+1<A)"));
 C("both previous E8/E17 modes retained",head.includes("(hEPrevious : e k=8+9*carry e (E-k))")&&head.includes("(hELow : carry e (k+1)=carry e (E-k))"));
 C("original current Q9 remains premise",head.includes("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)"));
 C("no additional current or future U9 premise",!head.includes("hUNine")&&!/u \(k\+1\)=9/.test(head));
 C("same full31argument audit call",built.call===baseTwoBuilt.call&&built.call.split(" ").length===31);
 C("full declaration and proof embedded",built.source.includes(built.declaration+built.proof));
 C("whole full31audit header",built.audit.includes(head.replace("theorem "+built.endpoint,"example")+"\n"+built.fullGoal));
 C("exact endpoint applied with full argument list",built.audit.includes("("+built.module+"."+built.endpoint+" "+built.call+")"));
 C("no abbreviated predicates in full result",!built.fullGoal.includes("MirroredInletFourRows")&&!built.fullGoal.includes("BaseThreeIncomingCases"));
 C("whole original point expansion",built.fullGoal.includes("("+pointExpansion+")"));
 C("all five incoming cases expanded",built.fullGoal.includes("("+built.fullCases+")"));
 C("only intended two definitions unfolded",built.audit.includes("simpa only [MirroredInletFourRows, "+built.module+".BaseThreeIncomingCases] using"));
 for(const name of built.privateNames)C("complete reused helper "+name,built.copiedHelpers[name]===baseTwoBuilt.copiedHelpers[name]&&baseTwoBuilt.source.includes(built.copiedHelpers[name])&&built.source.includes(built.copiedHelpers[name]));
 C("same actual15argument supplier call",built.proof.includes("u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9"));
 C("actual A data specializes base3",built.proof.includes("regular_incoming_data a e A E k 3 ha hEA hag hae"));
 C("actual E data keeps base8",built.proof.includes("regular_incoming_data e u E L k 8 he hLE heg heu"));
 C("physical2to13 bounds retained",built.goal.includes("2≤e p ∧ e p≤13")&&built.proof.includes("(carry a (A-p)) (carry a (p+1)) (e p) 3"));
 C("both actual shifted balances retained",built.goal.includes("a p+beta+3=e p+10*low")&&built.goal.includes("e p+carry e (E-p)+8=u p+10*carry e (p+1)"));
 C("exact five E cases",(built.eCases.match(/ ∨/g)||[]).length===4&&["u=9 ∧ e=10","u=12 ∧ e=4","u=12 ∧ e=13","u=13 ∧ e=5","u=14 ∧ e=6"].every(s=>built.eCases.includes(s)));
 C("E13 full opposite A9 cuts",built.cases.includes("a=9 ∧ back=1 ∧ low=0 ∧ alpha=0 ∧ inner=1"));
 C("regular A bases7,1,2,3",["a=7+9*back","a=1+9*back","a=2+9*back","a=3+9*back"].every(s=>built.cases.includes(s)));
 C("all four regular cases retain matchedcarry",(built.cases.match(/low=back/g)||[]).length===4);
 C("no incorrect A18 branch",!built.cases.includes("a=18"));
 C("bounds exclude only E1,14,15",!/\be=(1|14|15)\b/.test(built.eCases)&&built.source.includes("(hLower : 2≤e) (hUpper : e≤13)"));
 C("E13 boundary uses exact offset10",built.source.includes("(hBalance : a+back+3=13+10*low)"));
 const findings=[
 "The previous matched A base3 and exact growing A->E relation give2<=E<=13 by the reused quotient/remainder bound.",
 "The previous E state is8+9*reflectedcarry with matching lowcarry; both E8 and E17 remain allowed.",
 "The SAME currentQ9 low010/back101 supplier gives the full UTR four-row alternatives; U9 is not assumed.",
 "The complete incoming E classification is U9/E10, U12/E4, U12/E13, U13/E5, U14/E6, with each E reflected/low carry retained.",
 "The regular A families have bases7,1,2,3 and retain matched reflected/nextlow carry.",
 "E13 has offset10 and forces A9/back1/nextlow0/previousback0/inner1. No A18 branch is valid here.",
 "An informal A18 suggestion was corrected before source construction; the A18 offset9 case belongs to the distinct guarded base2 second column.",
 "Seven complete helper bodies are copied literally from the held base2 construction; the existing actual point endpoint is reused with15arguments.",
 "All31 inputs, both shifted balances, carry bounds, complete point output and all five incoming families appear in the full imported audit.",
 "The existing5ab endpoint fixes previousE8/back0/low0; this construction fills the previously unheld E17 input mode without changing the original currentQ9 or room requirements.",
 "This does not claim a U9 invariant, future Q9, recurrence, realizability or entry from196. It is source-only pending independent review and native compilation."
 ];
 return{schema:"p196-base-three-author-source-check-v1",status:"PASS_AUTHOR_SOURCE_CONSTRUCTION_NATIVE_PENDING",module:built.module,endpoints:[built.module+"."+built.endpoint],source:P(built.source),audit:P(built.audit),public_arguments:31,check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,execution:{native:0,checker:0,python:0,scalar_assignment_searches:0,provider_original:0},limitations:["Independent source review pending.","The imported E8 source and this module require native verification.","P196 remains undecided."]};
}

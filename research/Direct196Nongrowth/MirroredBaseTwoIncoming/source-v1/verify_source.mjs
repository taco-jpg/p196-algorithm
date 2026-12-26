function verifyBaseTwoSource(built,referenceBuilt,rangeSource,pointExpansion,H){
const checks=[],C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name)},P=s=>{const v=H.utf8(s);return{bytes:v.length,sha256:H.sha256(v),git_blob:H.gitBlob(v)}};
C("exact base-two module",built.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseTwoIncoming");
C("single full public endpoint",built.endpoint==="physical_base_two_incoming_rows"&&(built.source.match(/^theorem /gm)||[]).length===1);
C("exact single existing point import",(built.source.match(/^import .+$/gm)||[]).join("\n")==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming");
C("no admitted axioms or kernel bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(built.source+built.audit));
for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])C("unchanged Lean option "+option,built.source.includes(option)&&built.audit.includes(option));
let oldHead=referenceBuilt.declaration.slice(0,referenceBuilt.declaration.indexOf("\n    let p :=")),head=built.declaration.slice(0,built.declaration.indexOf("\n    let p :="));
const expected=oldHead.replace("physical_bounded_base_incoming_rows","physical_base_two_incoming_rows").replace("(A E L k base : Nat)","(A E L k : Nat)").replace("(hRoom : k+1<A) (hBase : 4≤base ∧ base≤9)","(hRoom : k+1<A)").replace("(hAPrevious : a k=base+9*carry a (A-k))","(hAPrevious : a k=2+9*carry a (A-k))");
C("whole33to31 interface exact fixed-base specialization",head===expected);
C("room unchanged",head.includes("(hRoom : k+1<A)"));
C("both previous E8/E17 reflected cuts retained",head.includes("(hEPrevious : e k=8+9*carry e (E-k))")&&head.includes("(hELow : carry e (k+1)=carry e (E-k))"));
C("current Q9 remains original premise",head.includes("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)"));
C("no current U9 premise",!head.includes("hUNine")&&!/u \(k\+1\)=9/.test(head));
const oldCall=referenceBuilt.call.split(" ").filter(x=>!["base","hBase"].includes(x)).join(" ");
C("full31argument audit call exact",built.call===oldCall&&built.call.split(" ").length===31);
C("whole public statement and proof embedded",built.source.includes(built.declaration+built.proof));
C("literal full31audit header",built.audit.includes(head.replace("theorem "+built.endpoint,"example")+"\n"+built.fullGoal));
C("audit contains exact full endpoint application",built.audit.includes("("+built.module+"."+built.endpoint+" "+built.call+")"));
C("full expanded audit predicates",!built.fullGoal.includes("MirroredInletFourRows")&&!built.fullGoal.includes("BaseTwoIncomingCases"));
C("whole original four-row point expansion",built.fullGoal.includes("("+pointExpansion+")"));
C("whole five-family expansion",built.fullGoal.includes("("+built.fullCases+")"));
C("only two intended definitions unfolded",built.audit.includes("simpa only [MirroredInletFourRows, "+built.module+".BaseTwoIncomingCases] using"));
for(const name of built.privateNames){const h=built.copiedHelpers[name];const ref=name==="incoming_a_base"?rangeSource:referenceBuilt.source;C("complete literal reused helper "+name,ref.includes(h)&&built.source.includes(h));}
C("same actual15argument point call",built.proof.includes("u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9"));
C("actual A incoming data at fixed2",built.proof.includes("regular_incoming_data a e A E k 2 ha hEA hag hae"));
C("actual E incoming data at regular8",built.proof.includes("regular_incoming_data e u E L k 8 he hLE heg heu"));
C("exact physical lower and upper retained",built.goal.includes("1≤e p ∧ e p≤12"));
C("both exact shifted balances retained",built.goal.includes("a p+beta+2=e p+10*low")&&built.goal.includes("e p+carry e (E-p)+8=u p+10*carry e (p+1)"));
C("five and only five declared E families",(built.eCases.match(/ ∨/g)||[]).length===4&&["u=9 ∧ e=1","u=9 ∧ e=10","u=12 ∧ e=4","u=13 ∧ e=5","u=14 ∧ e=6"].every(s=>built.eCases.includes(s)));
C("opposite A9 cuts retained",built.cases.includes("a=9 ∧ back=0 ∧ low=1 ∧ alpha=1 ∧ inner=0"));
C("four regular A offsets retained",["a=8+9*back","a=2+9*back","a=3+9*back","a=4+9*back"].every(s=>built.cases.includes(s)));
C("all regular A rows preserve matching low/back",(built.cases.match(/low=back/g)||[]).length===4);
C("higher13/14/15 E rows absent only after bound12",!/\be=(13|14|15)\b/.test(built.eCases)&&built.source.includes("(hUpper : e≤12)"));
C("current Q9 alternatives not mistaken for U9",built.goal.includes("BaseTwoIncomingCases")&&!built.goal.includes("u p=9 →"));
const findings=[
"Previous A base2 with matched low/back and actual growing A->E gives2<=E+1 and E<=12 through the existing remainder identity.",
"Both preceding E8/back0 and E17/back1 are retained as Eprevious=8+9*Eback with matched low/back.",
"The SAME current Q9 and original low010/back101 point supplies the complete four-row UTR/carry profile; no currentU9 premise is added.",
"The E quotient equations and bound1<=E<=12 leave exactly U9/E1, U9/E10, U12/E4, U13/E5 and U14/E6.",
"E13/E14/E15 are excluded by the actual A-derived upper bound12, without an A3-specific bound.",
"E1 forces A9 with current reflected0/nextlow1, previous reflected1 and inner reflected0. These opposite A9 cuts are retained.",
"The four remaining families give A bases8,2,3,4 respectively, each with matching nextlow/current reflected carry.",
"Seven complete existing carry and scalar helper proofs are reused literally; the actual four-row supplier is imported and called with15arguments.",
"The full audit retains all31 specialized arguments and expands both the complete point predicate and every incoming family.",
"This source connects the even bounded-base descent to its terminal base2 alternatives. It does not assert recurrence, entry from196, realizability or a nextQ9/U9 guarantee.",
"New scalar assignment searches0; exact proof text exists but its import and this new module remain native-pending."
];
return{schema:"p196-base-two-author-source-check-v1",status:"PASS_AUTHOR_SOURCE_CONSTRUCTION_NATIVE_PENDING",module:built.module,endpoints:[built.module+"."+built.endpoint],source:P(built.source),audit:P(built.audit),public_arguments:31,check_count:checks.length,checks,all_checks_pass:true,findings_count:findings.length,findings,execution:{native:0,checker:0,python:0,scalar_assignment_searches:0,provider_original:0},limitations:["Independent review pending.","Existing imported E8 source and this module need native verification.","P196 remains undecided."]};
}

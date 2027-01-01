function(input,H){
const checks=[],ck=(n,x)=>checks.push({name:n,pass:!!x}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const[k,f]of Object.entries(input.files))ck("whole-pin-"+k,same(H.pin(f.body),f.pin));
const s=input.files.source.body,f=input.files.full.body,i=input.files.imported.body,p=JSON.parse(input.files.plan.body),o=input.files.old_source.body,op=JSON.parse(input.files.old_plan.body),t=p.targets[0],ot=op.targets[0],h=t.contracts[0].header,oh=ot.contracts[0].header,pos=oh.indexOf("      Canonical");
ck("complete-old-result-first-conjunct",h.startsWith(oh.slice(0,pos)+oh.slice(pos).replace(/^      /,"      (")+") ∧\n"));
ck("exact-public-arguments",t.contracts[0].arguments===ot.contracts[0].arguments);
ck("source-full-header",s.includes("theorem actual_live_parent_next_step\n    "+h+" := by")&&f.includes("example "+h+" :=\n  "+t.contracts[0].name+" "+t.contracts[0].arguments));
const oldStart=o.indexOf(" := by",o.indexOf("theorem actual_live_parent_four_nines"))+7,newStart=s.indexOf(" := by",s.indexOf("theorem actual_live_parent_next_step"))+7;
ck("literal-actual-five-proof-backbone",o.slice(oldStart,o.indexOf("  have four :="))===s.slice(newStart,s.indexOf("  have advanced :=")));
const call=(b,token,end)=>b.slice(b.indexOf(token)+token.length,b.indexOf(end,b.indexOf(token)));
ck("literal-uniform-argument-vector",call(o,"two_growth_four_nines","  rcases four with")===call(s,"two_growth_next_step","  rcases advanced with"));
ck("same-J-H-G-application",s.includes("two_growth_next_step B 7\n    (columnSum b B) (columnSum a A) (columnSum d n) r p current"));
ck("derived-width-room",s.includes("have widthG : B+1=n := by omega")&&s.includes("have widthR : B+2=n+1 := by omega")&&s.includes("(by decide) (by omega) adB"));
ck("same-all-five-witnesses",s.includes("a,A,b,B,c,C,e,E,f,F,?_,?_,?_")&&s.includes("canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,\n      mapA,mapB,mapC,mapE,mapF"));
ck("earlier-cut-exact-fields",h.includes("columnSum b B 8=17 ∧ columnSum b B 9=9 ∧\n       columnSum a A 9=7 ∧ columnSum d n 9=16"));
ck("correct-own-width-carries",h.includes("carry (columnSum a A) (A-11)=0 ∧ carry (columnSum d n) (n-10)=0")&&h.includes("carry (columnSum a A) (A-11)=1 ∧ carry (columnSum d n) (n-10)=1"));
ck("correct-next-split",h.includes("columnSum b B 10=1 ∧ columnSum a A 10=11 ∧ columnSum d n 10=2")&&h.includes("columnSum b B 10=5 ∧ columnSum a A 10=15 ∧ columnSum d n 10=11"));
ck("correct-positive-R11",h.includes("1≤r 11 ∧ (r 11≤4 ∨ r 11=9)")&&h.includes("(columnSum b B 10=1 → r 11=3 ∨ r 11=4 ∨ r 11=9)")&&h.includes("((r 11=1 ∨ r 11=2) → columnSum b B 10=5)"));
ck("literal85-qualified",Object.keys(p.providers).length===85&&same(p.providers,op.providers));
ck("literal-old-pending-with-exact-closed-peer-overlay",Object.entries(op.pending_providers).every(([k,v])=>{if(k!=="P196.Direct196Overflow.COneAOneTwoGrowthFourNines")return same(v,p.pending_providers[k]);const expected=JSON.parse(JSON.stringify(v));expected.peer_status="CLOSED_SOURCE_API_UNCOMPILED";expected.peer_packet=input.files.uniform_peer.pin.git_blob;const actual=p.pending_providers[k];return Object.keys(expected).length===Object.keys(actual).length&&Object.keys(expected).every(f=>same(expected[f],actual[f]));}));
ck("exact-two-extra-pending",Object.keys(p.pending_providers).length===7&&Object.keys(p.pending_providers).filter(k=>!(k in op.pending_providers)).sort().join("|")==="P196.Direct196Overflow.COneAOneEarlierCut|P196.Direct196Overflow.COneAOneNextStep");
ck("93nodes159edges",p.node_count===93&&Object.keys(p.graph).length===93&&p.project_import_edges===159&&Object.values(p.graph).reduce((n,a)=>n+a.filter(x=>x.startsWith("P196.")).length,0)===159);
ck("one-zero-two-one-events",same(p.ordered_native_events,[1,0,2,1])&&(s.match(/^#print axioms /gm)||[]).length===1&&(f.match(/^#print axioms /gm)||[]).length===1&&(i.match(/^#check /gm)||[]).length===1&&(i.match(/^#print axioms /gm)||[]).length===1);
ck("no-new-search-or-escapes",!/\b(sorry|admit|axiom|unsafe|native_decide|fastPrefixPredecessors)\b/.test(s)&&!s.includes("decide +kernel"));
ck("pending-failed-supplier-not-promoted",p.pending_providers["P196.Direct196Overflow.COneOnePairedNine"].source.git_blob==="e30d2edb784e27ee9a662bd16328ef557ff004ac"&&p.pending_providers["P196.Direct196Overflow.COneOnePairedNine"].object===null);
ck("source-only",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
return{schema:"P196_ACTUAL_NEXT_STEP_ROOT_DISTINCT_PEER_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_REVIEW_ONLY":"FAIL_SOURCE_REVIEW",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_calls:0};
}

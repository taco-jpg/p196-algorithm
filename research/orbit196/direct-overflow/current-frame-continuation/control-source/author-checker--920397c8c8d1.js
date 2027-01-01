function(input,H){
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const[k,v]of Object.entries(input.files))ck("whole-pin-"+k,same(H.pin(v.body),v.pin));
 const s=input.files.source.body,f=input.files.full.body,im=input.files.imported.body,p=JSON.parse(input.files.plan.body),t=p.targets[0],q=JSON.parse(input.files.reference_plan.body),old=input.original_header,at=old.indexOf("    14≤n ∧ 21≤t ∧"),r=old.slice(at),idx=r.indexOf("      Canonical"),inner=r.slice(idx);
 ck("full-old-history-retained",t.contracts[1].header.includes(r.slice(0,idx)+inner.replace(/^      /,"      (")+") ∧"));
 ck("complete-literal-public-type",s.includes("theorem actual_c1a1_paired_parent_selection\n    "+t.contracts[1].header+" := by")&&f.includes("example "+t.contracts[1].header+" :=\n  "+t.contracts[1].name+" "+t.contracts[1].arguments));
 ck("definition-body-literal",s.includes("def FourPairedParentHeads : List (List Nat) :=\n  "+t.contracts[0].body)&&f.includes("example : FourPairedParentHeads =\n  "+t.contracts[0].body+" := rfl"));
 ck("four-exact-retained-heads",same(JSON.parse(t.contracts[0].body),[[10,6,10,7,7,7,11],[10,15,1,16,7,16,2],[10,15,1,16,16,7,11],[10,15,1,16,16,16,11]]));
 ck("85-literal-qualified",Object.keys(p.providers).length===85&&same(p.providers,q.providers));
 ck("five-new-reviewed-pending",same(Object.values(p.pending_providers).map(x=>x.source.git_blob).sort(),["ffb9d481a4a38ec010b4ca9f1a6ea017118062f0","46a77e061a42c14181f8bfd274cd1867e0cb42eb","a060844dafb2edd2fb85ed079c0d6a38896c7f85","a438961c93d4b40707a4db81402d78d895d1c56c","e8c50b0b492e8eb9828aad391840e3f7094bd819"].sort())&&Object.values(p.pending_providers).every(x=>x.object===null&&x.peer_packet&&x.peer_status==="CLOSED_SOURCE_API_ONLY"));
 ck("graph-counts",p.node_count===91&&Object.keys(p.graph).length===91&&p.project_import_edges===162&&Object.values(p.graph).reduce((n,a)=>n+a.filter(x=>x.startsWith("P196.")).length,0)===162);
 const visited=new Set();function visit(m){if(!m.startsWith("P196.")||visited.has(m))return;visited.add(m);(p.graph[m]||[]).forEach(visit);}visit(t.module);ck("complete-reachability",visited.size===91&&p.topological_order.length===91);
 ck("target-source-audit-pins",same(t.source,input.files.source.pin)&&same(t.audit,input.files.full.pin)&&same(t.imported_audit,input.files.imported.pin));
 ck("one-actual-predecessor-selector",(s.match(/\.actual_c1a1_five_parents/g)||[]).length===1&&!s.includes("previous_columns")&&!s.includes("actual_c1a1_nine_pair"));
 ck("same-five-witness-final",s.includes("exact ⟨room,clock,a,A,b,B,c,C,e,E,f,F,\n    ⟨canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,\n      mapA,mapB,mapC,mapE,mapF,live,oneA,widthA⟩"));
 ck("same-paired-G-and-R",s.includes("growing_paired_nine_advance A 7\n    (columnSum a A) (columnSum d n) p current"));
 ck("derived-room",s.includes("(by decide) (by omega) (canonical_admissible _ _ _ canA)")&&!t.contracts[1].header.split(" :\n")[0].includes("(room"));
 ck("all-five-G6-branches",s.includes("rcases alternatives with h17 | h42 | h45 | h46 | h47")&&(s.match(/congrArg \(fun w : List Nat => w.getD 6 0\) h/g)||[]).length===5);
 ck("same-maps-reindexed-only-width",["adR","adP","zeroR","zeroP","mapA","mapR","mapP","cut"].every(n=>s.includes("simpa only [widthA] using "+n)));
 ck("G46-bound-on-same-row",s.includes(".actual_g46_eighth_bound\n        (t-1) A a canA h46"));
 ck("G42-G47-bounds-on-same-row",s.includes(".actual_g42_eighth_lower\n          (t-1) A a canA h42")&&s.includes(".actual_g47_eighth_lower\n          (t-1) A a canA h47"));
 ck("exact-R8-P7-P8-cut9",t.contracts[1].header.includes("columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9 ∧\n      OneZeroCut n 9 (columnSum d n) p"));
 ck("paired-G7-G8-retained",t.contracts[1].header.includes("(columnSum a A 7=7 ∨ columnSum a A 7=16) ∧\n      (columnSum a A 8=2 ∨ columnSum a A 8=11)"));
 ck("no-finite-evaluation",!/decide \+kernel|fastPrefixPredecessors|lookupC|native_decide/.test(s));
 ck("no-proof-escape",!/\b(sorry|admit|axiom|unsafe)\b/.test(s));
 ck("exact-query-counts",same(p.ordered_native_events,[2,0,4,2])&&(s.match(/^#print axioms /gm)||[]).length===2&&(f.match(/^#print axioms /gm)||[]).length===2&&(im.match(/^#check /gm)||[]).length===2&&(im.match(/^#print axioms /gm)||[]).length===2);
 ck("honest-uncompiled",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0&&p.provider_replays===0&&t.object===null);
 return{schema:"P196_ACTUAL_PAIRED_PARENT_SELECTION_AUTHOR_RESULT_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_AUTHOR_CHECKS_ONLY":"FAIL_AUTHOR_CHECKS",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_calls:0};
}

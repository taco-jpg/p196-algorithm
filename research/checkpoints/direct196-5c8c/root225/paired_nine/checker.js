const H=new Function(X.integrity)(),checks=[];
function check(name,value){checks.push({name,pass:!!value});}
const P=X.plan,T=P.targets[0],S=X.source,F=X.full,I=X.imported;
const C=X.contracts,ns="Direct196Overflow.COneOnePairedNine",module="P196.Direct196Overflow.COneOnePairedNine";
check("source pin",JSON.stringify(H.pin(S))===JSON.stringify(T.source));
check("full pin",JSON.stringify(H.pin(F))===JSON.stringify(T.audit));
check("imported pin",JSON.stringify(H.pin(I))===JSON.stringify(T.imported_audit));
check("module",T.module===module&&S.includes("namespace "+ns)&&S.trimEnd().endsWith("end "+ns));
check("no unverified proof escape",!(/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S)));
check("no measured missing tactic",!S.includes("by_contra"));
check("source only",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
check("public definitions",(S.match(/^def /gm)||[]).length===1);
check("public theorems",(S.match(/^theorem /gm)||[]).length===2);
check("source query count",(S.match(/^#print axioms /gm)||[]).length===3);
check("full query count",(F.match(/^#print axioms /gm)||[]).length===3);
check("imported check count",(I.match(/^#check /gm)||[]).length===3);
check("imported axioms count",(I.match(/^#print axioms /gm)||[]).length===3);
check("literal full applications",(F.match(/^example /gm)||[]).length===3);
check("events",JSON.stringify(P.ordered_native_events)==="[3,0,6,3]");
check("declaration counts",T.full_theorem_count===2&&T.predicate_bodies===1&&T.full_literal_declarations===3);
check("cut exact source body",S.includes("def OneZeroCut "+C[0].header+" :=\n  "+C[0].body));
check("cut defining full equality",F.includes(ns+".OneZeroCut n i r p =\n      (carry r i=1 ∧ carry r (n-i)=0 ∧\n        carry p i=1 ∧ carry p (n-i)=0) := rfl"));
for(const c of C){
 check("query source "+c.name,S.includes("#print axioms "+c.name.slice(ns.length+1)+"\n"));
 check("query full "+c.name,F.includes("#print axioms "+c.name+"\n"));
 check("query imported "+c.name,I.includes("#check "+c.name+"\n")&&I.includes("#print axioms "+c.name+"\n"));
 if(c.kind==="theorem"){
  check("source full header "+c.name,S.includes("theorem "+c.name.slice(ns.length+1)+"\n    "+c.header+" := by"));
  check("literal typed application "+c.name,F.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments+"\n"));
 }
}
check("literal original3",Object.keys(X.trace_plan.providers).every(m=>JSON.stringify(P.providers[m])===JSON.stringify(X.trace_plan.providers[m])));
check("literal accepted24c",JSON.stringify(P.providers["P196.Direct196Overflow.EighthBoundaryLift"])===JSON.stringify(X.accepted_lift_row));
check("accepted24c whole source pin",H.pin(X.accepted_lift_source).git_blob===X.accepted_lift_row.source.git_blob);
check("private growing helper actual supplier",X.accepted_lift_source.includes("private theorem growing_emission")&&S.includes("let supplier := `P196.Direct196Overflow.EighthBoundaryLift"));
check("private growing helper actual namespace",S.includes("let space := `Direct196Overflow.EighthBoundaryLift"));
check("prior3359 read but not imported",H.pin(X.prior_fixed_source).git_blob==="3359ff2fd413f03f493ef086f646502a17b6da5a"&&!S.includes("import P196.Direct196Overflow.BCOneOneEighthTransfer"));
check("four provider count",Object.keys(P.providers).length===4&&P.provider_count===4);
check("no pending provider",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
check("five graph nodes",Object.keys(P.graph).length===5&&P.node_count===5&&P.reachable_node_count===5);
const seen=new Set();let edges=0;for(const m of P.topological_order){check("topological "+m,(P.graph[m]||[]).every(q=>!q.startsWith("P196.")||seen.has(q)));seen.add(m);edges+=(P.graph[m]||[]).filter(q=>q.startsWith("P196.")).length;}
check("all graph nodes ordered",seen.size===5);
check("four project edges",edges===4&&P.project_import_edges===4);
const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const q of P.graph[m]||[])if(q.startsWith("P196."))visit(q);}visit(module);
check("all five reachable",reached.size===5);
check("native not run",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);
check("full width G R",S.includes("(adG : Admissible K g)")&&S.includes("(adR : Admissible (K+1) r) (adP : Admissible (K+1) p)"));
check("all maps preserved",["mapG : ∀ j,j<K+1 → nextColumns g K j=r j","mapR : ∀ j,j<K+1 → nextColumns r (K+1) j=p j","mapP : ∀ j,j<K+1 → nextColumns p (K+1) j=d j"].every(q=>S.includes(q)));
check("uniform index explicit",S.includes("(positive : 0<i) (room : i+1<K)"));
check("preceding G premise explicit",S.includes("(previous : g (i-1)=2 ∨ g (i-1)=11)"));
check("no unqualified all-nine conclusion",S.includes("No value for r(i+2) is asserted."));
check("both advances exact same rows",S.includes("one_zero_cut_advance (K+1) i r p d")&&S.includes("one_zero_cut_advance (K+1) (i+1) r p d"));
check("scalar source bound",JSON.stringify(X.scalar.source)===JSON.stringify(T.source));
check("scalar enumeration count",X.scalar.enumerated===2888&&X.scalar.rows.length===304&&X.scalar.ri_nine_cases===304);
check("scalar controlled count",X.scalar.rows.filter(r=>r[10]).length===32&&X.scalar.next_control_cases===32);
check("scalar no counterexample",X.scalar.failures.length===0&&X.scalar.rows.every(r=>r[8]&&r[9]&&r[11]));
const failed=checks.filter(c=>!c.pass);
return{schema:"P196_UNIFORM_PAIRED_NINE_AUTHOR_RESULT_V1",status:failed.length?"FAIL":"PASS_SOURCE_API_UNCOMPILED",checks:checks.length,failed,comparisons:checks,native_calls:0,Lean_status:"NOT_RUN"};

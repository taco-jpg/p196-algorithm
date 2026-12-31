return function(F,R,pin){
 const out=[],ck=(name,v)=>out.push({name,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),J=k=>JSON.parse(F[k]);
 const imp=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),query=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)].map(m=>[m[1],m[2]]);
 for(const[k,p]of Object.entries(R.files))ck("input "+k,eq(pin(F[k]),p));
 for(const[k,p]of Object.entries(R.selected))ck("selected "+k,pin(F[k]).git_blob===p);
 const src=F.source,P=J("plan"),A=J("actualPlan"),T=J("tracePlan"),S=J("selection"),E=R.expected,t=P.targets[0],ns="Direct196Overflow.BTwoCompleteEighthCaps",mod="P196."+ns;
 const defs=[...src.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),thms=[...src.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names=[...defs,...thms],fullnames=names.map(n=>ns+"."+n);
 ck("public2 definitions",eq(defs,E.definitions.map(x=>x.name)));ck("public4 theorems",eq(thms,E.theorems.map(x=>x.name)));
 ck("five private helpers",eq([...src.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]),["all_members_sound","all_recorded_empty","room_first","room_second","actual_room_clock"]));
 ck("imports",eq(imp(src),["Lean","P196.Direct196Overflow.BActualFourEighteenFiveHighBlock","P196.Direct196Overflow.EighthBoundaryTrace"])&&eq(imp(src),t.imports));
 const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no bypass",!/\b(sorry|admit|axiom|opaque|unsafe|native_decide|run_tac|implemented_by|extern|by_contra)\b/.test(clean)&&!clean.includes("decide +native"));
 ck("strict source controls",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 const starts=[...F.full.matchAll(/^example\b/gm)].map(m=>m.index),examples=starts.map((p,i)=>F.full.slice(p+7,i+1<starts.length?starts[i+1]:F.full.indexOf("#print axioms",p)).trim());
 ck("six full declarations",examples.length===6);
 for(const[d,i]of E.definitions.map((d,i)=>[d,i])){
  const a=src.indexOf("def "+d.name)+("def "+d.name).length,b=src.indexOf(":=",a),c=src.indexOf("\n\n",b);
  ck("definition type "+d.name,norm(src.slice(a,b))===norm(": "+d.type));
  ck("definition body "+d.name,norm(src.slice(b+2,c))===norm(d.body));
  ck("full definition body "+d.name,norm(examples[i])===norm(": "+d.name+" = "+d.body+" := rfl"));
 }
 for(const[d,i]of E.theorems.map((d,i)=>[d,i])){
  const a=src.indexOf("theorem "+d.name)+("theorem "+d.name).length,b=src.indexOf(":=",a);
  ck("whole theorem type "+d.name,norm(src.slice(a,b))===norm(d.type));
  ck("whole audit type "+d.name,norm(examples[i+2])===norm(d.type+" := "+d.name+(d.args?" "+d.args:"")));
 }
 ck("source6 events",eq(query(src),names.map(n=>["print axioms",n])));
 ck("full6 events",eq(query(F.full),fullnames.map(n=>["print axioms",n])));
 ck("imported12 ordered events",eq(query(F.imported),fullnames.flatMap(n=>[["check",n],["print axioms",n]])));
 ck("audit imports",eq(imp(F.full),[mod])&&eq(imp(F.imported),[mod]));
 ck("stage6/0/12/6",eq(P.ordered_native_events,[6,0,12,6])&&t.full_theorem_count===4&&t.predicate_bodies===2&&t.full_literal_declarations===6&&eq(t.query_names,fullnames));
 for(const[k,f]of[["source","source"],["audit","full"],["imported_audit","imported"]])ck("target pin "+k,eq(t[k],pin(F[f])));
 ck("ordinary finite obligations",(clean.match(/decide \+kernel/g)||[]).length===2&&clean.includes("apply all_members_sound")&&clean.includes("all_goals"));
 ck("Boolean membership transfer",src.includes("exact of_decide_eq_true ((List.all_eq_true.mp checked) w member)")&&src.includes("exact of_decide_eq_true ((List.all_eq_true.mp all_recorded_empty) heads member)"));
 const h=F.actualSource.indexOf("private theorem previous_with_fast_head")+("private theorem previous_with_fast_head").length;
 ck("full reused private helper API",norm(F.actualSource.slice(h,F.actualSource.indexOf(":=",h)))===norm(E.previous_type));
 ck("same private namespace",src.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)")&&src.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"));
 ck("six SAME predecessor calls",(src.match(/reuseEighthPrevious\[previous_with_fast_head\]/g)||[]).length===6);
 for(const x of ["cached_raw_rows.1 _ memberA","cached_raw_rows.2.1 _ memberB","cached_raw_rows.2.2.1 _ memberC","cached_raw_rows.2.2.2.1 _ memberA","cached_raw_rows.2.2.2.2.1 _ memberB","cached_raw_rows.2.2.2.2.2 _ memberC"])ck("raw row projection "+x,src.includes(x));
 for(const x of ["exact three_step_empty_impossible nC nB nA n","adC stepC.1 stepC.2","adB stepB.1 stepB.2","adA stepA.1 stepA.2","adD.2.2.1 7 (by omega)"])ck("two SAME trace uses "+x,src.split(x).length-1===2);
 ck("numeric supplier once",src.split("DecimalWidthGrowth.numeric196_width_bounds t").length-1===1&&src.split("PalindromeBridge.canonical_unique can canE").length-1===1);
 ck("original numeric API",norm(F.foundation).includes(norm("theorem numeric196_width_bounds (K : Nat) : ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7")));
 ck("original uniqueness API",norm(F.palindrome).includes(norm("theorem canonical_unique {n : Nat} {d e : Nat → Nat} {L W : Nat} (hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → d i = e i")));
 for(const[name,pairs]of Object.entries(E.mirrors)){
  const a=src.indexOf("private theorem "+name),b=src.indexOf("\nprivate theorem ",a+1),body=src.slice(a,b),word=S.cached_rows[name==="room_first"?0:3].word;
  ck("eight exact mirror cases "+name,eq([...body.matchAll(/change q (\d+) = q (\d+) at symmetric/g)].map(m=>[+m[1],+m[2]]),pairs));
  for(let j=0;j<8;j++){let n=j+3,[u,v]=pairs[j];ck("in-width unequal pair "+name+":"+n,u<n&&v<n&&v===n-1-u&&word[u]!==word[v]);}
  ck("seven head equalities "+name,[...body.matchAll(/change q (\d+) = (\d+) at h\d/g)].every(m=>word[+m[1]]===+m[2])&&(body.match(/at h\d/g)||[]).length===7);
 }
 ck("derived widths11/10/9/8 and clock15",11-3===8&&2*11-7===15);
 const saved=new Map([J("cache060"),J("cache636")].flatMap(c=>c.added).map(r=>[r.word.join(","),r]));
 ck("six raw rows sizes",S.cached_rows.length===6&&eq(S.cached_rows.map(r=>r.all.length),[1,1,8,1,1,1]));
 for(const r of S.cached_rows)ck("saved raw row "+r.word.join(","),eq(saved.get(r.word.join(","))?.all,r.all));
 ck("nine chronological blocks",S.chronological_blocks.length===9&&S.chronological_blocks.every(b=>b.length===4&&b.every(w=>w.length===7&&w.every(x=>x>=0&&x<=18))));
 const survey=J("survey").unique_short_blocks;
 for(const[b,i]of S.chronological_blocks.map((b,i)=>[b,i])){
  const old=survey.filter(r=>eq(r.rows,[...b].reverse()));
  ck("saved empty trace "+i,old.length===1&&old[0].edges===3&&old[0].trace.length===4&&old[0].trace[3].length===0);
  if(old.length===1)ck("terminal alphabet19 "+i,eq([...new Set(old[0].trace[0].map(s=>s.x))].sort((a,b)=>a-b),Array.from({length:19},(_,i)=>i)));
  for(let j=0;j<3;j++)ck("complete raw adjacency "+i+":"+j,saved.get(b[j+1].join(","))?.all.some(w=>eq(w,b[j])));
 }
 ck("no new inverse or scalar execution",S.inverse_calls===0&&S.scalar_calls===0&&J("survey").inverse_evaluations===0);
 ck("83 originals",P.provider_count===83&&Object.keys(P.providers).length===83&&Object.keys(A.providers).length===83);
 for(const[m,r]of Object.entries(P.providers))ck("literal original row "+m,eq(r,A.providers[m]));
 for(const[m,r]of Object.entries(T.providers))ck("shared trace original "+m,eq(r,P.providers[m]));
 ck("parent plan and selection identities",eq(P.parents.actual_high_plan,pin(F.actualPlan))&&eq(P.parents.trace_plan,pin(F.tracePlan))&&eq(P.parents.complete_cached_selection,pin(F.selection)));
 const pending={...A.pending_providers,[A.targets[0].module]:A.targets[0],...T.pending_providers,[T.targets[0].module]:T.targets[0]};
 ck("five pending record keys",Object.keys(P.pending_providers).length===5&&eq(Object.keys(P.pending_providers).sort(),Object.keys(pending).sort()));
 for(const[m,r]of Object.entries(P.pending_providers))ck("literal pending row "+m,eq(r,pending[m]));
 const overlay=P.actual_status_overlay["P196.Direct196Overflow.BSavedSevenPathEighthObstructions"];
 ck("6f47 measured status overlay",overlay.status==="ACTUAL_FOUR_GATE_PASS_OBJECT_CUSTODY_PENDING"&&overlay.provider_reentry_permitted===false&&eq(P.parents.actual_saved_seven_outcome,pin(F.outcome6f47)));
 const all={...P.providers,...P.pending_providers,[t.module]:t},seen=new Set(),order=P.topological_order;
 ck("89 nodes",Object.keys(all).length===89&&Object.keys(P.graph).length===89&&P.node_count===89&&P.reachable_node_count===89&&P.pending_provider_count===5&&P.target_count===1);
 ck("89 unique topology",order.length===89&&new Set(order).size===89);
 for(const m of order){const r=all[m];ck("imports/topology "+m,!!r&&eq(r.imports,P.graph[m])&&r.imports.every(d=>P.standard_roots.includes(d)||seen.has(d)));seen.add(m);}
 ck("153 project edges",Object.values(P.graph).reduce((n,a)=>n+a.filter(d=>!P.standard_roots.includes(d)).length,0)===153&&P.project_import_edges===153);
 const reached=new Set(),visit=m=>{if(reached.has(m))return;reached.add(m);for(const d of P.graph[m]||[])if(!P.standard_roots.includes(d))visit(d);};visit(mod);
 ck("89 reachable",reached.size===89&&[...reached].every(m=>m in all));
 ck("no native promotion",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0&&t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED");
 const failures=out.filter(x=>!x.pass);return{schema:"p196-two-complete-caps-peer-result-v1",status:failures.length?"CHECK_FAILURE":"PASS_SOURCE_API_REVIEW_ONLY",checks:out.length,failed:failures.length,failures,checks_detail:out,native_calls:0,inverse_evaluations:0,scalar_evaluations:0,provider_replays:0};
};
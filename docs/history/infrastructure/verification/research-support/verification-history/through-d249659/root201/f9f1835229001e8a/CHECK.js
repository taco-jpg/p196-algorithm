function checkRequestedConsumer(source,full,imported,original,getDecl,forward,early,plan,earlyPlan,earlyTarget,rows,data0,data1,tree){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 for(const n of ["requested_present","requested_absent"])check("unchanged original lookup theorem "+n,getDecl(source,n).trim()===getDecl(original,n).trim());
 const ns="Direct196Overflow.BRequestedInvariantLookups",names=["requested_present","requested_absent","actual_requested_head_impossible","actual_twelve_fifteen_six_family_impossible","actual_three_three_sixteen_eighteen_impossible"],args=["","","t W d can word","t W r d bit can word","t W r d bit can word"];
 names.forEach((n,i)=>{const d=getDecl(source,n),header=d.slice(d.indexOf(n)+n.length,d.indexOf(":="));check("complete public header "+n,full.includes("example"+header+":="));check("ordered caller "+n,full.includes(ns+"."+n+(args[i]?" "+args[i]:"")));check("imported query "+n,imported.includes("#print axioms "+ns+"."+n));});
 const def=getDecl(source,"RequestedAbsentHeads").trim(),body=def.slice(def.indexOf(":=")+2).trim();
 check("whole definition audited",full.includes(body)&&full.includes(":= rfl"));
 check("exact four absent heads",body==="[[12,15,6],[12,15,15],[3,3,16],[3,3,18]]");
 check("source zero audit queries",(source.match(/#print axioms/g)||[]).length===0);
 check("full five audit queries",(full.match(/#print axioms/g)||[]).length===5);
 check("imported five audit queries",(imported.match(/#print axioms/g)||[]).length===5);
 check("no excluded proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(source));
 check("no reserved cases binder",!source.includes("have cases :"));
 check("accepted late public API retained",forward.includes("theorem late_prefix_mem (t L : Nat) (d : Nat → Nat)")&&source.includes("(late_prefix_mem t W d can late).2"));
 check("new generic early public API used",early.includes("theorem actual_early_head_eq")&&source.includes("actual_early_head_eq t W d earlier can"));
 check("late contradiction follows original Bool route",source.includes("unfold Agent124.Forward.Mem at member\n    rw [missing] at member\n    exact Bool.false_ne_true member"));
 check("early contradiction uses same supplied word",source.includes("rw [same] at word\n    exact original_early_requested_absent ⟨t,earlier⟩ word"));
 check("actual public caller adds no width guard",!getDecl(source,"actual_requested_head_impossible").split(":=")[0].includes("≤W"));
 check("both exact bit families preserved",source.includes("3=[12,15,6+9*r]")&&source.includes("3=[3,3,16+2*r]")&&(source.match(/have bitCases : r=0 ∨ r=1 := by omega/g)||[]).length===2);
 const words=[[12,15,6],[12,15,15],[3,3,16],[3,3,18]],keys=new Map([...data0.matchAll(/\.node (\d+) (\d+)/g),...data1.matchAll(/\.node (\d+) (\d+)/g),...tree.matchAll(/\.node (\d+) (\d+)/g)].map(m=>[Number(m[1]),Number(m[2])]));
 check("original invariant has4194 literal unique keys",keys.size===4194);
 check("all four exact original keys absent",words.every(w=>!keys.has(w.reduce((a,b)=>19*a+b,1))));
 check("original early rows have no requested head",rows.length===100&&rows.every(d=>!words.some(w=>w.every((v,i)=>v===d[i]+d[d.length-1-i]))));
 check("original27 provider rows literal",JSON.stringify(plan.providers)===JSON.stringify(earlyPlan.providers));
 check("only new early helper is pending",JSON.stringify(plan.pending_providers)===JSON.stringify({[earlyTarget.module]:earlyTarget}));
 check("exact graph counts",plan.provider_count===27&&plan.pending_provider_count===1&&plan.node_count===29&&plan.project_import_edges===45);
 return{schema:"p196-requested-invariant-actual-consumer-author-v1",status:"SOURCE_API_CHECKS_NOT_NATIVE",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,original_orbit_recomputation:0,accepted_provider_replays:0,native_invocations:0};
}
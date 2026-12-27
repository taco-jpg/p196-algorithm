function checkTerminal73ThreeCellSaved(ctx,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const s=ctx.finite.text,a=ctx.actual.text,r=ctx.result.value,b=ctx.bindings.value;
 const literal=name=>{const m=new RegExp("^def "+name+" : List \\(List Nat\\) :=\\n  (\\[.*\\])$","m").exec(s);if(!m)throw Error("Missing literal "+name);return JSON.parse(m[1]);};
 const dead=new Set(r.root_summaries.filter(x=>x.status==="DEAD").map(x=>x.root_id)),live=new Set(r.root_summaries.filter(x=>x.status==="SURVIVING").map(x=>x.root_id)),nodes=new Map(r.nodes.map(x=>[x.id,x]));
 const rows={};for(let p=73;p<=76;p++)rows[p]=b.bindings.filter(x=>x.phase===p).flatMap(x=>x.rows);rows[77]=literal("dead77");
 add("original_complete",r.status==="COMPLETE"&&r.failure===null);
 add("root_counts",r.roots.length===38&&dead.size===23&&live.size===15);
 add("original_identity",eq(H.pin(ctx.result.text),b.result));
 add("source38_exact_saved_roots",eq(literal("source73"),r.roots.map(x=>x.prefix)));
 add("surviving15_exact_saved_roots",eq(literal("surviving73"),r.roots.filter(x=>live.has(x.id)).map(x=>x.prefix)));
 add("dead23_exact_saved_roots",eq(rows[73],r.roots.filter(x=>dead.has(x.id)).map(x=>x.prefix)));
 add("source_disjoint_union",literal("source73").every(q=>rows[73].some(x=>eq(x,q))!==literal("surviving73").some(x=>eq(x,q))));
 add("dead77_literal_empty",eq(rows[77],[]));
 for(const x of b.bindings){
  add(x.name+":literal_exact",eq(literal(x.name),x.rows));add(x.name+":at_most16",x.rows.length<=16);
  add(x.name+":node_count",x.rows.length===x.node_ids.length);add(x.name+":bit_count",x.source_edge_ids.length===x.rows.length*2);
  const expected=[];
  x.node_ids.forEach((id,i)=>{
   const n=nodes.get(id);add(x.name+":node:"+id,!!n&&n.phase===x.phase&&eq(n.prefix,x.rows[i]));
   add(x.name+":dead_context:"+id,!!n&&n.roots.some(t=>dead.has(t)));
   const pair=r.edges.filter(e=>e.source===id);expected.push(...pair.map(e=>e.id));
   add(x.name+":both_bits:"+id,pair.length===2&&eq(pair.map(e=>e.eta).sort(),[0,1]));
   for(const e of pair){
    add("edge:"+e.id+":phase",e.phase===x.phase&&e.checker_phase===x.phase);
    add("edge:"+e.id+":recorded_conjunction",e.carried===(e.partial_edge.value&&e.target_guard_value));
    add("edge:"+e.id+":guard_phase",e.target_guard.phase===x.phase+1);
    if(e.carried){const t=nodes.get(e.target);add("edge:"+e.id+":join",!!t&&t.phase===x.phase+1&&eq(t.prefix,e.destination));add("edge:"+e.id+":target_covered",rows[x.phase+1].some(q=>eq(q,e.destination)));add("edge:"+e.id+":contexts",!!t&&n.roots.every(z=>t.roots.includes(z)));}
    else{add("edge:"+e.id+":false_saved_antecedent",!e.partial_edge.value||!e.target_guard_value);add("edge:"+e.id+":no_target",e.target===null);}
   }
  });
  add(x.name+":exact_edge_ids",eq(expected,x.source_edge_ids));
  add(x.name+":kernel_leaf",s.includes("theorem "+x.name.replace("dead","deadPart")+" : stepClaim "+x.phase+" "+x.name+" dead"+(x.phase+1)+" := by\n  unfold stepClaim\n  decide +kernel"));
 }
 for(let p=73;p<=76;p++){
  const expected=r.nodes.filter(n=>n.phase===p&&n.roots.some(id=>dead.has(id)));
  add("phase:"+p+":complete_dead_support",eq(rows[p],expected.map(n=>n.prefix)));
  const names=b.partsByPhase[p];let term=names.at(-1);for(let i=names.length-2;i>=0;i--)term="("+names[i]+" ++ "+term+")";
  add("phase:"+p+":aggregate",s.includes("def dead"+p+" : List (List Nat) :=\n  "+term));add("phase:"+p+":depth3",rows[p].every(q=>q.length===3));
  add("phase:"+p+":actual_step",a.includes("caps_step width rows hc b hb "+p+" (by decide) (by decide)\n      3 (by decide) hw (by decide) dead"+p+" dead"+(p+1)));
  add("phase:"+p+":aggregate_theorem",s.includes("theorem deadStep"+p+" : stepClaim "+p+" dead"+p+" dead"+(p+1)));
 }
 add("all23_dead_by77",r.nodes.filter(n=>n.phase===77&&n.roots.some(id=>dead.has(id))).length===0);
 add("135rows270bits",b.bindings.reduce((z,x)=>z+x.rows.length,0)===135&&b.bindings.reduce((z,x)=>z+x.source_edge_ids.length,0)===270);
 add("finite_import",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.LatePrefixTransport"]));
 add("actual_imports",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.Terminal73ThreeCellFinite","P196.W20ScalarT240.Terminal73TwoCell"]));
 const patterns=[["full_edge",s,"partialEdgeB s q (nextPrefix s q c.val) c.val = true →"],["full_guard",s,"headGuard (s+1) (nextPrefix s q c.val) = true →"],["all_Fin2",s,"∀ c : Fin 2, srcs.all"],["third_bound",a,"have hx : x ≤ 18 := hb x (by simp)"],["Fin19",a,"let finx : Fin 19 := ⟨x, Nat.lt_succ_of_le hx⟩"],["same_pair_supplier",a,"Terminal73TwoCell.caps_pair73_exact width rows hc b hb (by omega)"],["same_late_transport",a,"apply caps_late_guarded_forward_mem width rows hc b hb s hs0 hs1 k hk0 hkw"],["positive_guard_depth",a,"(hkn : 0 < k - advance s)"],["target77_depth2",a,"have h77 : (rows.getD (b+77) []).take 2 ∈ dead77"],["empty_contradiction",a,"simpa only [dead77, List.not_mem_nil] using h77"],["actual_partition",a,"initial_partition _ (caps_source73 width rows hc b hb hw)"],["actual_exclusion",a,"False.elim (caps_dead73_excluded width rows hc b hb hw hd)"]];
 for(const[id,t,p]of patterns)add(id,t.includes(p));
 add("no_wrap_dependency",!/(LatePrefixBoundary|PrefixNextBaseTransport|caps_phase79|caps_next_base)/.test(s+a));add("no_depth2_inlet_substitution",!a.includes("actualInlet"));
 add("axiom_clean",!/(?:^|\s)(sorry|admit|axiom|unsafe|native_decide)(?:\s|$)/m.test(s+a));
 add("no_stored_status_proof",!a.includes("root_summaries")&&!a.includes("witnesses"));
 add("uninvoked_author",b.native_invocations===0&&b.physical_predicate_calls===0);
 return{schema:"p196-terminal73-threecell-independent-saved-source-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",sources:{finite:ctx.finite.pin,actual:ctx.actual.pin},original:ctx.result.pin,binding:ctx.bindings.pin,checks,summary:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},scope:{roots:38,dead:23,surviving:15,literal_rows:135,recorded_bits:270,parts:10,actual_steps:4,first_empty_dead_phase:77},physical_evaluations:0,query_calls:0,native_invocations:0,limitation:"Numeric predicate values are original stored records only; finite Lean claims remain pending native/kernel verification."};
}

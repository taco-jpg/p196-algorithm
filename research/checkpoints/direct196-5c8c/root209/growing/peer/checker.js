
// Bounded source/API peer for selected e64db4cf / a6d35dc3.
// Input map contains exact immutable Git-blob contents, never compiled outputs.
// No inverse, orbit, original invariant, Lean compiler, or object checker is invoked.
const checks=[]; const ck=(name,ok)=>checks.push({name,pass:!!ok});
const norm=x=>String(x).replace(/\s+/g," ").trim();
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const pinEq=(x,y)=>!!x&&!!y&&["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
const decl=(s,n)=>{const m=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:theorem|def|abbrev)\\s+"+n+"\\b","m").exec(s);if(!m)throw Error("missing "+n);const z=s.slice(m.index),e=/\n(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|abbrev|lemma|macro|end|#print)\b/.exec(z.slice(1));return(e?z.slice(0,e.index+1):z).trim();};
const header=(s,n)=>decl(s,n).split(":=")[0].trim();
const body=(s,n)=>decl(s,n).slice(decl(s,n).indexOf(":=")+2).trim();
const has=(s,t)=>norm(s).includes(norm(t));
const cp=JSON.parse(I.corePlan),sp=JSON.parse(I.consumerPlan),pp=JSON.parse(I.parentPlan),iv=JSON.parse(I.inverse);
for(const [k,v]of Object.entries(I)) ck("input:"+k,pinEq(H.pin(v),pins[k]));
for(const stem of ["core","consumer"]){
 const source=I[stem],full=I[stem+"Full"],im=I[stem+"Imported"],c=JSON.parse(I[stem+"Contracts"]),p=JSON.parse(I[stem+"Plan"]),t=p.targets[0];
 ck(stem+":status",p.status==="SOURCE_ONLY_UNCOMPILED"&&c.status===p.status&&t.status===p.status&&t.object===null);
 ck(stem+":source pin",pinEq(c.source,pins[stem])&&pinEq(t.source,pins[stem]));
 for(const [key,suffix]of [["audit","Full"],["imported_audit","Imported"],["contracts","Contracts"]])ck(stem+":"+key+" pin",pinEq(t[key],pins[stem+suffix]));
 ck(stem+":imports",same(imports(source),t.imports)&&same(imports(source),p.graph[t.module]));
 ck(stem+":audit imports",imports(full)[0]===t.module&&same(imports(im),[t.module]));
 ck(stem+":public definitions",same([...source.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),c.definitions.map(d=>d.short_name)));
 ck(stem+":public theorems",same([...source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),c.theorems.map(d=>d.short_name)));
 for(const d of c.definitions){
  ck(stem+":definition "+d.short_name,norm(decl(source,d.short_name))===norm(d.declaration)&&norm(body(source,d.short_name))===norm(d.body));
  ck(stem+":full rfl "+d.short_name,has(full,"example "+d.binders+" : "+d.name+" "+d.arguments.join(" ")+" = ("+d.body+") := rfl"));
 }
 for(const d of c.theorems){
  ck(stem+":header "+d.short_name,norm(header(source,d.short_name))===norm(d.header));
  ck(stem+":full application "+d.short_name,has(full,"example "+d.type+" := "+d.name+" "+d.arguments.join(" ")));
 }
 ck(stem+":query order",same(queries(source),c.query_order.map(n=>n.split(".").pop()))&&same(queries(full),c.query_order)&&same(queries(im),c.query_order));
 ck(stem+":query vectors",same(c.query_counts,stem==="core"?[2,0,2,2]:[5,0,5,5])&&same(t.source_stage_query_contract,c.query_counts)&&same(t.query_names,c.query_order));
 ck(stem+":no added command holes",![source,full,im].some(s=>/\b(?:sorry|admit|unsafe|native_decide)\b|^\s*axiom\s/m.test(s)));
 ck(stem+":no evaluation commands",![source,full,im].some(s=>/^#(?:eval|reduce|synth)\b/m.test(s)));
 const rows={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(r=>[r.module,r]))},names=Object.keys(rows),ord=p.topological_order,project=m=>m.startsWith("P196.");
 ck(stem+":counts",p.provider_count===Object.keys(p.providers).length&&p.pending_provider_count===Object.keys(p.pending_providers).length&&p.target_count===p.targets.length&&p.node_count===names.length&&same([p.provider_count,p.pending_provider_count,p.node_count,p.project_import_edges],stem==="core"?[125,2,128,197]:[153,26,180,282]));
 ck(stem+":graph exact keys",same(Object.keys(p.graph).sort(),names.slice().sort()));
 ck(stem+":graph rows",names.every(n=>same(p.graph[n],rows[n].imports)));
 ck(stem+":project references",Object.values(p.graph).flat().filter(project).every(n=>names.includes(n)));
 ck(stem+":edge count",Object.values(p.graph).flat().filter(project).length===p.project_import_edges);
 ck(stem+":topological permutation",new Set(ord).size===names.length&&ord.length===names.length&&names.every(n=>ord.includes(n)));
 ck(stem+":topological edges",Object.entries(p.graph).every(([n,ds])=>ds.filter(project).every(d=>ord.indexOf(d)<ord.indexOf(n))));
 const seen=new Set(),visit=n=>{if(seen.has(n))return;seen.add(n);for(const d of p.graph[n]||[])if(project(d))visit(d);};p.targets.forEach(t=>visit(t.module));
 ck(stem+":reachable closure",seen.size===names.length&&p.reachable_node_count===seen.size);
 ck(stem+":no native actions",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0&&p.ref_actions===0);
 for(const[n,r]of Object.entries(p.providers))ck(stem+":literal original "+n,same(r,pp.providers[n]));
}
for(const[n,r]of Object.entries(cp.pending_providers))ck("core:literal pending "+n,same(r,pp.pending_providers[n])&&r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);
for(const[n,r]of Object.entries(pp.pending_providers))ck("consumer:retained pending "+n,same(r,sp.pending_providers[n]));
ck("consumer:old parent target retained",same(sp.pending_providers[pp.targets[0].module],pp.targets[0]));
ck("consumer:new core target retained",same(sp.pending_providers[cp.targets[0].module],cp.targets[0]));
ck("core:pending exact set",same(Object.keys(cp.pending_providers).sort(),["P196.Direct196Overflow.BOneSevenSevenEightNineSixthBound","P196.Direct196Overflow.BTenNonFourteenThirdLate"].sort()));
ck("inverse:original and selected pin",pinEq(iv.original_source,pins.parent)&&pinEq(iv.selected_source,pins.consumer));
ck("inverse:inner literal",decl(I.consumer,iv.inner.new_name).replace(iv.inner.new_name,iv.inner.old_name).replace(iv.inner.appended_suffix.trimEnd(),"")===decl(I.parent,iv.inner.old_name));
ck("inverse:outer literal",decl(I.consumer,iv.outer.new_name).replace(iv.outer.new_name,iv.outer.old_name).replace(iv.outer.inner_name_replacement[1],iv.outer.inner_name_replacement[0])===decl(I.parent,iv.outer.old_name));
ck("consumer:actual caller premises",norm(header(I.consumer,"actual_five_nine_ten_fifteen_nine_nine_neutral_cone_growing").replaceAll("Growing","Pruned").replaceAll("_growing","_pruned"))===norm(header(I.parent,"actual_five_nine_ten_fifteen_nine_nine_neutral_cone_pruned")));
ck("consumer:SAME appended indices",has(I.consumer,"∧ (c=1 → OneSevenSevenEightDiagonalGrowingAt (t-1) n a (columnSum e n 6) e)"));
ck("consumer:SAME witness projection",has(I.consumer,"parent_original (t-1) n c e d earlier")&&has(I.consumer,"refine_parent (t-1) n c e d earlier"));
ck("consumer:diagonal equality",has(I.consumer,"obtain ⟨same,oneNine⟩ := pruned cOne")&&has(I.consumer,"simpa only [← same] using source7"));
ck("consumer:range uses same R",has(I.consumer,"actual_one_seven_seven_eight_diagonal_growing (t-1) n a (columnSum e n 6) e (by omega) canE abit range.1 range.2 diagonal"));
ck("core:a0 prior classifier only",has(I.core,"BOneSevenSevenEightNineSixthBound.actual_one_seven_seven_eight_nine_growing_history t n 9 d (by omega) can head0"));
ck("core:actual predecessor map reused",has(I.core,"Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor t n d clock (by omega) can current0"));
ck("core:late SAME predecessor",has(I.core,"BTenNonFourteenThirdLate.actual_ten_nonfourteen_third_late (t-1) K e canE q0 (by change q 2≠14; omega)"));
ck("core:H exclusion SAME predecessor",has(I.core,"P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible (t-1) K e canE excluded"));
ck("core:source clock and width",has(I.core,"100≤t-1 ∧ 28≤K ∧ K+1=n")&&has(I.core,"101≤t ∧ 29≤n"));
ck("core:seven column source",has(I.core,"[10,6+9*p,1+9*h,7+9*r,2+5*a+9*s,7+9*z,v-7+9*k]"));
ck("core:column5 actual balance",has(I.core,"growing_actual_interior_balance q K 5 (2+5*a) 7 s ad"));
ck("core:column6 actual balance",has(I.core,"growing_actual_interior_balance q K 6 7 (v-7) z ad"));
ck("core:actual far7",has(I.core,"let f := carry q (K-7)")&&has(I.core,"carry (columnSum e K) (K-7)=f"));
ck("core:terminal reflected recurrence",has(I.core,"folded_carry_transition q K 6 (by omega) ad.2.2.2.1")&&has(I.core,"k=(v-7+9*k+f)/10"));
ck("core:seven actual cut applications",(I.core.match(/have cut[1-7] := reuse1778DiagTen\[growing_next_cut\]/g)||[]).length===7);
ck("core:private helper exact module",has(I.core,"let supplier := \x60P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&has(I.core,"let space := \x60Direct196Overflow.BTenEighteenZeroNineReturn"));
const growHeader=norm(header(I.slice3,"growing_actual_interior_balance"));
ck("original:balance B-only range",growHeader.includes("(hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2)")&&!/\(hA/.test(growHeader));
ck("original:balance reflected port",growHeader.includes("(hupper : DecimalDigits.carry q (K-i+1) = p)")&&growHeader.includes("q i = B+9*DecimalDigits.carry q (K-i)"));
ck("original:head-one actual contract",has(header(I.headOne,"actual_head_one_growing_predecessor"),"∃ e K, Canonical (orbit 196 (t-1)) e K")&&has(header(I.headOne,"actual_head_one_growing_predecessor"),"DecimalDigits.carry (columnSum e K) K = 1"));
ck("original:H cap actual contract",has(header(I.hdesc,"actual_ten_fifteen_ten_impossible"),"(word : wordPrefix (columnSum d W) 3=[10,15,10]) : False"));
ck("pending:late contract",has(header(I.late,"actual_ten_nonfourteen_third_late"),"(third : columnSum d W 2≠14) : 100≤t ∧ 28≤W"));
ck("pending:d980 first-five contract",has(header(I.d980,"actual_one_seven_seven_eight_nine_growing_history"),"wordPrefix (columnSum e K) 5=[10,6+9*p,1+9*a,7+9*r,2+9*s]"));
ck("original:cut contract",has(header(I.ten,"growing_next_cut"),"(high : carry q (n-(i+1))=hi)")&&has(header(I.ten,"growing_next_cut"),"actualState n q (i+1)=⟨1,lo,hi,Int.ofNat delay,true⟩"));
for(const [key,module]of [["foundation","P196.Foundations.LychrelDigitSums"],["headOne","P196.Actual196BSecondNongrowingRootOneLowFourStepMode"],["hdesc","P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions"],["slice1","P196.Actual196FourteenSourceNineReturnSlice01"],["slice3","P196.Actual196FourteenSourceNineReturnSlice03"],["ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]])ck("provider:exact source "+key,pinEq(cp.providers[module].source,pins[key]));
return {schema:"p196-c1-diagonal-growing-distinct-source-peer-result-v1",status:"SOURCE_API_REVIEW_ONLY",checked:checks.length,failed:checks.filter(x=>!x.pass),checks,lean_compiler_invoked:false,object_checker_invoked:false,original_enumerations_replayed:0,source_mutations:0};

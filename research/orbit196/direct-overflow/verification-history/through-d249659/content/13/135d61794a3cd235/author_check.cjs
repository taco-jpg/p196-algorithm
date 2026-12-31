"use strict";
module.exports=function verify(I){
 const H=new Function(I.utilities.hash.body)(),D=new Function("return "+I.utilities.declaration.body)(),checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
 const check=(name,pass)=>checks.push({name,pass:!!pass}),imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),queries=s=>[...s.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(m=>m[1].trim());
 function pin(name,x){check(name+" exact body/Git/SHA/length",same(H.pin(x.body),x.pin));}
 function header(s,n){const d=D(s,n);return d.slice(0,d.indexOf(":=")).replace(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev)\s+\S+/,"").trim();}
 function value(s,n){const d=D(s,n);return d.slice(d.indexOf(":=")+2).trim();}
 for(const[k,x]of Object.entries(I.selected))pin("selected "+k,x);
 for(const group of ["api","origin","official","utilities"])for(const[k,x]of Object.entries(I[group]))pin(group+" "+k,x);
 const s=I.selected.source.body,p=JSON.parse(I.selected.plan.body),c=JSON.parse(I.selected.contracts.body),inv=JSON.parse(I.selected.inverse.body),base=JSON.parse(I.origin.basePlan.body);
 check("selected source exact",I.selected.source.pin.git_blob==="fa116b4f75e64a1895eeed74e864957feb3a9c71");
 check("no unchecked proof escape",!/\b(?:sorry|admit|native_decide|run_meta|unsafe)\b|^\s*axiom\s/m.test(s));
 check("explicit source-only status",s.includes("SOURCE_ONLY_UNCOMPILED")&&p.status==="SOURCE_ONLY_UNCOMPILED");
 check("definition exact arbitrary bad list",compact(value(s,"ExcludedPrefixEdge"))===compact("LongCompatible p q ∧ q.take 3∉bad"));
 const expectedHeader="(bad : List (List Nat)) (excluded : ∀ (s W : Nat) (e : Nat → Nat), Canonical (orbit 196 s) e W → wordPrefix (columnSum e W) 3∈bad → False) (k : Nat) (atLeastThree : 3≤k) (steps t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (clock : steps≤t) (room : steps+k≤n) : ∃ z, BackPath (ExcludedPrefixEdge bad) steps (wordPrefix (columnSum d n) k) z";
 check("complete quantified public type",compact(header(s,"actual_excluded_prefix_path"))===compact(expectedHeader));
 check("same original induction structure",s.includes("induction steps generalizing t n d with")&&s.includes("exact ⟨wordPrefix (columnSum d n) k,BackPath.refl _⟩"));
 check("one actual predecessor call", (s.match(/previous_columns/g)||[]).length===1&&compact(s).includes(compact("ZeroGapASecondActual.previous_columns t n d (by omega) can")));
 check("same q and admissible row",compact(s).includes(compact("let q := columnSum e K have ad : Admissible K q := canonical_admissible _ _ _ canE")));
 check("exact predecessor width and both modes",compact(s).includes(compact("change nextWidth q K=n at next have widthBound : nextWidth q K≤K+1 := by unfold nextWidth split <;> omega have roomK : steps+k≤K := by omega")));
 check("generic in-width map uses only bounded indices",compact(s).includes(compact("simp only [wordPrefix_eq_range_map] apply List.map_congr_left intro i hi have inPrefix : i<k := List.mem_range.mp hi exact maps i (by omega)")));
 check("original actual compatibility guards preserved",compact(s).includes(compact("actual_longCompatible q K k ad (by omega) (by omega)")));
 check("take3 reduction uses explicit lower bound",compact(s).includes(compact("have firstThree : (wordPrefix q k).take 3=wordPrefix q 3 := by have length : k=(k-3)+3 := by omega rw [length] rfl")));
 check("all-clock exclusion applied to same predecessor",compact(s).includes(compact("change wordPrefix (columnSum e K) 3∈bad at forbidden exact excluded (t-1) K e canE forbidden")));
 check("same predecessor path recursion",compact(s).includes(compact("ih (t-1) K e canE (by omega) roomK"))&&s.includes("exact ⟨z,BackPath.step edge path⟩"));
 check("List.map_congr_left actual Lean4.19 signature",I.official.ListLemmas.body.includes("theorem map_congr_left (h : ∀ a ∈ l, f a = g a) : map f l = map g l :="));
 check("List.mem_range actual Lean4.19 signature",I.official.NatRange.body.includes("theorem mem_range {m n : Nat} : m ∈ range n ↔ m < n :="));
 check("original wordPrefix range-map API",compact(header(I.api.ActualPrefix.body,"wordPrefix_eq_range_map"))===compact("(q : Nat → Nat) (k : Nat) : wordPrefix q k = (List.range k).map q"));
 check("actual compatibility requires no disjointness",compact(header(I.api.ActualPrefix.body,"actual_longCompatible"))===compact("(q : Nat → Nat) (L k : Nat) (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k)"));
 check("original canonical admissibility API",compact(header(I.api.Foundation.body,"canonical_admissible"))===compact("(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)"));
 check("same original predecessor API",I.api.Previous.body.includes("Canonical (orbit 196 (t - 1)) e K ∧")&&I.api.Previous.body.includes("∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"));
 check("no fixed head set or pending theorem dependency",!s.includes("BFixedZeroInvariantHeads")&&!s.includes("BThirdOneInvariantHeads")&&Object.keys(p.pending_providers).length===0);
 let forward=inv.original_private;for(const e of inv.edits){check("unique forward edit "+e.label,forward.split(e.from).length===2);forward=forward.replace(e.from,e.to);}
 let reverse=forward;for(const e of [...inv.edits].reverse()){check("unique reverse edit "+e.label,reverse.split(e.to).length===2);reverse=reverse.replace(e.to,e.from);}
 check("whole declaration forward and inverse",forward===D(s,"actual_excluded_prefix_path")&&reverse===D(I.origin.originalSource.body,"actual_filtered_backward_path")&&inv.forward_exact&&inv.inverse_exact);

 const target=p.targets[0];
 check("single target exact sources/audits",p.targets.length===1&&same(target.source,I.selected.source.pin)&&same(target.audit,I.selected.full.pin)&&same(target.imported_audit,I.selected.imported.pin));
 check("exact target imports",same(target.imports,imports(s))&&same(target.imports,["Lean","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Overflow.ZeroGapASecondActual"]));
 check("contracts wholly bound",same(c.contracts,target.contracts));
 for(const contract of c.contracts){
  const simple=contract.name.split(".").at(-1);
  check("literal header "+simple,compact(header(s,simple))===compact(contract.header));
  if(contract.kind==="definition")check("entire predicate audited",value(s,simple)===contract.body&&compact(I.selected.full.body).includes(compact("ExcludedPrefixEdge bad p q = ("+contract.body+") := rfl")));
  else check("full theorem type and ordered application",compact(I.selected.full.body).includes(compact("example "+contract.header+" :="))&&compact(I.selected.full.body).includes(compact(contract.name+" "+contract.arguments)));
 }
 check("full/imported exact module imports",same(imports(I.selected.full.body),[target.module])&&same(imports(I.selected.imported.body),[target.module]));
 check("ordered source/full/imported query contracts",["source","full","imported"].every(k=>same(queries(I.selected[k].body),target.query_names))&&same(target.source_stage_query_contract,[2,0,2,2]));
 check("83 original providers only",Object.keys(p.providers).length===83&&p.provider_count===83&&p.pending_provider_count===0&&p.target_count===1);
 for(const[m,row]of Object.entries(p.providers))check("unchanged original row "+m,same(row,base.providers[m]));
 const all={...p.providers,[target.module]:target},edges=Object.values(p.graph).reduce((n,a)=>n+a.filter(x=>x.startsWith("P196.")).length,0);
 check("84 nodes147 project edges",Object.keys(all).length===84&&Object.keys(p.graph).length===84&&p.node_count===84&&edges===147&&p.project_import_edges===147);
 check("graph rows retain literal imports",Object.entries(all).every(([m,r])=>same(r.imports,p.graph[m])));
 const order=p.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 check("complete acyclic order",order.length===84&&pos.size===84&&Object.keys(all).every(m=>pos.has(m))&&Object.entries(p.graph).every(([m,im])=>im.filter(x=>x.startsWith("P196.")).every(x=>x in all&&pos.get(x)<pos.get(m))));
 const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const x of p.graph[m]||[])if(x.startsWith("P196."))visit(x);}visit(target.module);
 check("minimal all84 reachable",seen.size===84&&p.reachable_node_count===84&&same(p.minimal_target_closures[target.module],order));
 check("new target has no invented object",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
 for(const name of ["ActualPrefix","Previous","Foundation","PrefixCertificate"]){const a=I.api[name];check("whole defining source pin "+name,Object.values(p.providers).some(r=>r.source.git_blob===a.pin.git_blob&&r.source.sha256===a.pin.sha256&&r.source.bytes===a.pin.bytes));}
 check("original Root attribution and source kept",s.includes("cad256884f5993f08cc015cc35712730d5d3b24e")&&I.origin.originalSource.pin.git_blob==="cad256884f5993f08cc015cc35712730d5d3b24e");
 return{schema:"p196-actual-excluded-prefix-path-author-result-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_API_CONSISTENCY_SOURCE_ONLY":"CHECK_FAILURE",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,operations:{native:0,graph_regeneration:0,provider_replay:0,object_acquisition:0,ref_actions:0}};
};

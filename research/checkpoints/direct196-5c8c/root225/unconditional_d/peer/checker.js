function(F,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=F.source,p=JSON.parse(F.plan),parent=JSON.parse(F.parentPlan),contract=JSON.parse(F.contracts),name="actual_four_eighteen_five_high_block_impossible",ns="Direct196Overflow.BActualFourEighteenFiveHighBlockAll",module="P196."+ns;
 const expected="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 7=[4,18,5,12,5,12,7]) : False";
 const a=s.indexOf("theorem "+name),b=s.indexOf(":= by",a);test("unconditional_public_type",norm(s.slice(a+("theorem "+name).length,b))===norm(expected));test("single_public_theorem",[...s.matchAll(/^theorem /gm)].length===1);
 const fa=F.full.indexOf("example"),fb=F.full.indexOf(":=",fa);test("full_literal_same_type",norm(F.full.slice(fa+7,fb))===norm(expected));
 test("full_same_arguments",F.full.includes(ns+"."+name+" t n d can head"));
 test("contract_type",norm(contract.public[0].header)===norm(expected)&&contract.public[0].arguments==="t n d can head"&&eq(contract.events,[1,0,2,1]));
 test("same_row_width_source",s.includes("numeric196_width_bounds t")&&s.includes("canonical_unique can canE")&&s.includes("have three : 3≤n := by omega")&&s.includes("canonical_admissible _ _ _ can"));
 test("same_row_width_target",s.includes("ten_columns_of_head (columnSum d n) n three ad head"));
 test("same_row_guarded_cap",s.includes("t n d clock room can head"));
 const coeff=[4,18,5,12,5,12,7],cases=[[3,0,2],[4,0,3],[5,0,4],[6,0,5],[7,0,6],[8,1,6],[9,2,6]];
 for(const[n,i,j]of cases){test("inside_symmetric_contradiction:"+n,i<n&&j<n&&n-1-i===j&&coeff[i]!==coeff[j]);test("source_exact_mirror:"+n,s.includes("show n-1-"+i+"="+j+" by omega,v"+i+",v"+j));}
 test("exhaustive_small_widths",s.includes("10≤n ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9"));
 test("clock_from_original_bound",s.includes("have clock : 3≤t := by omega")&&F.parentSource.includes("(clock : 3≤t)")&&F.parentSource.includes("(room : 10≤n)"));
 test("no_forbidden_terms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-![\s\S]*?-\//g,"").replace(/\/--[\s\S]*?-\//g,"")));
 test("no_outside_support_premise",!s.includes("support")||s.includes("no outside-support claim"));
 test("target_source_pin",p.targets[0].source.git_blob===H.pin(s).git_blob&&p.targets[0].module===module&&eq(p.targets[0].source_stage_query_contract,[1,0,2,1]));
 test("audit_pin",p.targets[0].audit.git_blob===H.pin(F.full).git_blob&&p.targets[0].imported_audit.git_blob===H.pin(F.imported).git_blob);
 test("original83_literal",Object.keys(p.providers).length===83&&eq(p.providers,parent.providers));
 for(const[k,v]of Object.entries(parent.pending_providers))test("inherited_pending_literal:"+k,eq(p.pending_providers[k],v));
 const supplier=p.pending_providers["P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"];test("exact_parent_source",supplier.source.git_blob===H.pin(F.parentSource).git_blob);
 test("graph_counts",p.node_count===87&&p.project_import_edges===150&&p.targets.length===1);
 const order=p.topological_order,pos=new Map(order.map((v,i)=>[v,i]));let edges=0;for(const[k,deps]of Object.entries(p.graph))for(const d of deps)if(pos.has(d)){edges++;test("dependency_order:"+k+"->"+d,pos.get(d)<pos.get(k));}test("counted_project_edges",edges===150);
 const reachable=new Set();function visit(k){if(reachable.has(k)||!pos.has(k))return;reachable.add(k);for(const d of p.graph[k]||[])visit(d);}visit(module);test("complete_reachability",reachable.size===87);
 return {schema:"p196.unconditional-d-root-distinct-peer-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,inverse_evaluations:0,formal_status:"SOURCE_ONLY_UNCOMPILED"};
}
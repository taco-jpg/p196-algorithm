export function run(I){
 const c=[],add=(name,pass)=>c.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const P=JSON.parse(I.combined_plan_text),B=JSON.parse(I.provider_basis);
 for(const [label,S,A,names] of [
 ["small",I.small_source.body,I.small_audit.body,["actual_one_eight_small_third_impossible","actual_two_sixteen_small_third_impossible"]],
 ["neutral",I.neutral_source.body,I.neutral_audit.body,["neutral_nine_one_zero_source_cases","neutral_nine_one_zero_both_sources"]]]){
  const publics=[...S.matchAll(/^theorem (\w+)([\s\S]*?):= by/gm)];
  add(label+" exact public names",eq(publics.map(x=>x[1]),names));
  const audits=[...A.matchAll(/^example([\s\S]*?):=/gm)].map(x=>x[1].replace(/\s+/g,""));
  add(label+" both complete public types",eq(publics.map(x=>x[2].replace(/\s+/g,"")),audits));
  add(label+" full applications and axiom endpoints",names.every(n=>A.includes("."+n)&&A.includes("#print axioms Direct196Overflow.")&&S.includes("#print axioms Direct196Overflow."))&&(A.match(/^#print axioms /gm)||[]).length===2);
  add(label+" no proof escape",!(/\b(sorry|admit|native_decide|axiom)\b/.test((S+"\n"+A).replace(/#print axioms/g,""))));
 }
 add("selected symbolic-zero simplification",I.small_source.body.includes("simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at h2")&&!I.small_source.body.includes("change q 2 = v/2 at h2"));
 add("124 provider rows literal",eq(P.providers,B.providers)&&Object.keys(P.providers).length===124);
 add("all four selected source/audit pins",P.targets[0].source.git_blob===I.small_source.sha&&P.targets[0].audit.git_blob===I.small_audit.sha&&P.targets[1].source.git_blob===I.neutral_source.sha&&P.targets[1].audit.git_blob===I.neutral_audit.sha);
 const order=new Map(P.topological_order.map((m,i)=>[m,i]));
 add("126 nodes194 project edges topological",Object.keys(P.graph).length===126&&P.node_count===126&&P.topological_order.length===126&&new Set(P.topological_order).size===126&&Object.values(P.graph).reduce((n,ds)=>n+ds.filter(d=>d.startsWith("P196.")).length,0)===194&&Object.entries(P.graph).every(([m,ds])=>ds.every(d=>d==="Lean"||d==="Std"||(order.has(d)&&order.get(d)<order.get(m)))));
 add("clock derives from each actual row width",I.small_source.body.includes("actual_width_four_positive t L d room can")&&I.small_source.body.includes("(t-1) K (v/2) x (by omega) small canX headX"));
 add("same canonical predecessor and maps retained",I.small_source.body.includes("⟨x,K,canX,next,maps⟩")&&I.small_source.body.includes("rw [maps 0 (by omega),maps 1 (by omega),maps 2 (by omega)]"));
 add("accepted NgCell defining source present",I.accepted_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].includes("private def NgCell"));
 add("accepted balances reused",I.small_source.body.includes("growing_source_balance 1 7 1")&&I.small_source.body.includes("growing_output_bounds 7 z v"));
 const cells=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let z=0;z<=1;z++)if(a===Math.floor((x+1)/10)&&Math.floor((x+z)/10)===0&&9+10*a===2*x+1+z)cells.push([x,a,z]);
 add("neutral9 both actual local cell alternatives",eq(cells,[[4,0,0],[9,1,0]]));
 return{schema:"p196.actual216_neutral9.author_checks.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass).length,checks:c,local_cells:cells,qualification:"Complete source/API and bounded new-cell checks only; local cells do not assert orbit occurrence. No Lean compiler or kernel invoked.",native_actions:0};
}

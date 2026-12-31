export function run(I) {
  const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
  const S=I.source.body,A=I.audit.body,P=JSON.parse(I.plan_text),Q=JSON.parse(I.parent_plan_text),C=JSON.parse(I.core_plan_text);
  const module="P196.Direct196Overflow.BSixteenEightFourZeroSeventh";
  const space="Direct196Overflow.BSixteenEightFourZeroSeventh.";
  const theorem="actual_sixteen_eight_four_zero_seventh_history",predicate="LowBranchSeventhAt";
  const pub=[...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  const defs=[...S.matchAll(/^def ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
  add("one complete public theorem",JSON.stringify(pub)===JSON.stringify([theorem]));
  add("one retained-history definition",JSON.stringify(defs)===JSON.stringify([predicate]));
  add("two explicit audit type checks",(A.match(/^#check \(@/gm)||[]).length===2);
  const d=S.split("def "+predicate+" (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n\ntheorem ")[0];
  const old=I.parent_source.body.split("def ExactLowBranchFifthsAt (t n : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n\ntheorem actual_")[0];
  add("whole parent predicate retained",d.startsWith("  ExactLowBranchFifthsAt t n d ∧"));
  add("entire same U/V/W existential retained",d.includes(old.slice(old.indexOf("  ∃"))));
  add("whole new predicate rfl expansion literal",A.includes("("+d+") := rfl"));
  add("both source and audit axiom endpoints",[theorem,predicate].every(n=>S.includes("#print axioms "+space+n)&&A.includes("#print axioms "+space+n)));
  add("no deferred proof or unchecked axiom",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S+"\n"+A));
  add("no unavailable by_contra tactic",!/\bby_contra\b/.test(S));
  add("no extra public entrance premise",S.includes("(can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) :\n    LowBranchSeventhAt t n d := by"));
  add("exact public parents used on same actual W",S.includes("actual_sixteen_eight_four_zero_exact_fifths t n d can head")&&S.includes("(t-6) J b w bbit canW headW"));
  add("same canonical seventh time only rewritten",S.includes("simpa only [Nat.sub_sub,Nat.reduceAdd] using canX"));
  add("accepted cell inverse and cut used",["ng_cell","ng_old_inverse","nongrowing_next_cut"].every(n=>S.includes("acceptedSeventh16840Ten["+n+"]")));
  add("all139 accepted records literal",Object.keys(P.providers).length===139&&JSON.stringify(P.providers)===JSON.stringify(Q.providers));
  add("all124 standalone core provider records literal",Object.entries(C.providers).length===124&&Object.entries(C.providers).every(([k,v])=>JSON.stringify(P.providers[k])===JSON.stringify(v)));
  const pending={...Q.pending_providers,[Q.targets[0].module]:Q.targets[0],[C.targets[0].module]:C.targets[0]};
  add("all4 pending rows literal",Object.keys(P.pending_providers).length===4&&JSON.stringify(P.pending_providers)===JSON.stringify(pending));
  add("144nodes217projectedges",Object.keys(P.graph).length===144&&Object.values(P.graph).reduce((n,vs)=>n+vs.filter(x=>x.startsWith("P196.")).length,0)===217);
  const at=new Map(P.topological_order.map((x,i)=>[x,i]));
  add("complete acyclic topological order",at.size===144&&Object.entries(P.graph).every(([m,ds])=>ds.filter(d=>d.startsWith("P196.")).every(d=>at.has(d)&&at.get(d)<at.get(m))));
  add("selected source audit bound",P.targets[0].module===module&&P.targets[0].source.git_blob===I.source.sha&&P.targets[0].audit.git_blob===I.audit.sha);
  const scalar=[];
  for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++){
    const y=[9,9,10,3+9*b,3+9*h];
    const r=(3+9*h-e)%2,x=[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor((3+9*h-e)/2)];
    const low=[0,0,e,1,e,b],far=[0,1,1,e,b,r];
    const cells=x.map((v,i)=>({i,x:v,y:y[i],low_in:low[i],low_out:low[i+1],far_in:far[i],far_out:far[i+1],valid:v<=18&&low[i+1]===Math.floor((v+low[i])/10)&&far[i]===Math.floor((v+far[i+1])/10)&&y[i]===((v+low[i])%10)+((v+far[i+1])%10)}));
    scalar.push({b,e,h,x,y,low,far,cells});
  }
  add("all8 full five-cell scalar profiles physically consistent",scalar.length===8&&scalar.every(x=>x.cells.every(c=>c.valid)));
  add("all original b/e/h cases retained",scalar.every(x=>x.far[5]===(x.e===x.h?1:0)));
  return {schema:"p196.low16840.seventh_history.author_checks.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scalar_profiles:scalar,qualification:"Static source/interface/dependency checks and bounded scalar arithmetic only; not Lean parsing, elaboration, proof acceptance or actual occurrence.",native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0};
}

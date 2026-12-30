return function checkSavedIntake(E,P,C,U){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=r=>[r.h,r.b,r.c,r.r].join(",");
 const checks=[],need=(v,n)=>checks.push({name:n,pass:!!v});
 const active=E.results.filter(r=>r.layers.length>12&&r.layers[12].length>0);
 need(eq(active.map(key).sort(),P.results.map(r=>r.key.join(",")).sort()),"exact three live depth12 families; no fourth family omitted");
 for(const r of E.results){
  need(r.layers.length===r.counts.length&&r.layers.every((x,i)=>x.length===r.counts[i]),"all original complete counts "+key(r));
  need(r.status==="EMPTY"?r.layers.at(-1).length===0:r.layers.length===13,"no original truncated/capped family "+key(r));
  need(r.status==="EMPTY"||P.results.some(p=>p.key.join(",")===key(r)),"every nonempty original family retained "+key(r));
 }
 for(const r of C.results){
  need(r.status==="EMPTY"&&r.capEncounter===null&&r.completed_depth===30,"actual complete EMPTY30 "+r.key.join(","));
  need(eq(r.new_layers.map(x=>x.depth),Array.from({length:18},(_,i)=>i+13)),"all18 consecutive new layers "+r.key.join(","));
  need(r.counts.length===19&&r.counts[0]===r.initial_kept.length&&r.new_layers.every((x,i)=>x.kept.length===r.counts[i+1]),"all continuation counts exact "+r.key.join(","));
 }
 const initial=new Set(E.results.flatMap(r=>r.initial_prefixes).map(JSON.stringify));
 need(initial.size===220&&U.layers[0].length===220&&U.layers[0].every(p=>initial.has(JSON.stringify(p))),"initial union equals all fourteen saved input families");
 need(U.layers.length===31&&U.layers[30].length===0,"final union depth30 is empty");
 return{schema:"p196.010011.saved-computation-intake-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,inverse_evaluations:0,qualification:"Only saved complete records and their partitions/counts were inspected; no prefix inverse or prior accepted relation was executed."};
};

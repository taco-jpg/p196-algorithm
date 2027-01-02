function rejectAcceptedFiveTransportMutants(plan,bases,receipts,adoptions,H,builder,checker){
 const clone=x=>JSON.parse(JSON.stringify(x)),cases=[];
 for(let i=0;i<plan.length;i++){
  for(const[label,change]of [["foreign artifact",r=>r.artifact_id+=1],["foreign original run",r=>r.original_run-=1],["wrong exact object SHA256",r=>r.object.sha256="0".repeat(64)]]){
   const p=clone(plan);change(p[i]);const generated=builder(p,bases,H),r=checker(p,generated,bases,receipts,adoptions,H);
   cases.push({role:p[i].role,mutation:label,rejected:r.failures.length>0,failed_predicates:r.failures.map(x=>x.name)});
  }
 }
 for(const mode of ["raw","zlib"]){
  const generated=builder(plan,bases,H),g=generated.find(x=>x.row.mode===mode);
  g.controller=g.controller.replace("if not test:","if False:");
  const r=checker(plan,generated,bases,receipts,adoptions,H);
  cases.push({role:g.row.role,mutation:"weaken require helper",rejected:r.failures.length>0,failed_predicates:r.failures.map(x=>x.name)});
  const mg=builder(plan,bases,H),mm=mg.find(x=>x.row.mode===mode),m=JSON.parse(mm.manifest);
  m.distinct_root_review={git_blob:"0".repeat(40),bytes:1,sha256:"0".repeat(64)};mm.manifest=JSON.stringify(m,null,2)+"\n";
  const r2=checker(plan,mg,bases,receipts,adoptions,H);
  cases.push({role:mm.row.role,mutation:"fabricate prepared distinct review",rejected:r2.failures.length>0,failed_predicates:r2.failures.map(x=>x.name)});
 }
 return{schema:"P196_ACCEPTED_FIVE_TRANSPORT_PARAMETER_NEGATIVES_V1",negative_cases:cases,rejected:cases.filter(x=>x.rejected).length,qualification:"Parameters changed coherently in generated controller and manifest; immutable actual receipts remain the independent authority. No runtime execution."};
}

function checkGrowthRepair(A,old,delta,H){
 const checks=[],findings=[];const ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)findings.push(name);};
 const S=A.subject.full_source,D=A.complete_public_type_driver.full_source;
 ok("exact fresh source identity",H.equal(H.textPin(S),A.subject.source));
 ok("exact driver bytes unchanged",D===old.complete_public_type_driver.full_source);
 ok("two-line full forward reconstruction",delta.whole_after===S);
 let inverse=S;for(const c of delta.changes)inverse=inverse.replace(c.after,c.before);
 ok("two-line full inverse reconstruction",inverse===delta.whole_before&&inverse===old.subject.full_source);
 ok("public type order unchanged",H.equal(A.public_type_order,old.public_type_order));
 ok("eleven named source audits unchanged",H.equal(A.ordered_audits,old.ordered_audits)&&A.ordered_audits.length===11);
 ok("imports unchanged",H.equal(A.imports,old.imports));
 ok("fifteen declarations",A.own_declarations.length===15);
 let changed=0;
 for(let i=0;i<A.own_declarations.length;i++){const d=A.own_declarations[i],p=old.own_declarations[i];if(d.full_declaration!==p.full_declaration)changed++;
  ok("header literal "+d.name,d.full_header===p.full_header);
  ok("full type literal "+d.name,d.full_type===p.full_type);
  ok("full source span "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ok("full declaration digest "+d.name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ok("source header digest "+d.name,H.equal(H.textPin(d.full_header),d.header_identity));
  ok("only measured body may change "+d.name,d.name==="center_length"||d.full_declaration===p.full_declaration);
  if(d.visibility==="public"){ok("driver full example literal "+d.name,d.imported_example===p.imported_example);ok("driver full example span "+d.name,D.slice(d.driver_start_utf16,d.driver_end_utf16)===d.imported_example);}
 }
 ok("exactly one private proof body changed",changed===1);
 ok("no proof escape",!/(^|\W)(sorry|admit|native_decide)(\W|$)/m.test(S)&&!/^\s*(axiom|unsafe|opaque|partial)\s/m.test(S));
 return{schema:"P196_GUARD31_GROWTH_REPAIR_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_SOURCE_DELTA_AND_COMPLETE_TYPES_NATIVE_PENDING",comparisons:checks.length,findings,checks,source_execution:0};
}
function focusPublicContracts(I){
 const s=I.bodies.source,a=I.bodies.audit,norm=x=>x.replace(/\s+/g," ").trim();
 const rows=I.names.map(d=>{
  const st=s.indexOf("theorem "+d.name),end=s.indexOf(":= by",st);
  const header=s.slice(st+("theorem "+d.name).length,end).trim(),call=d.name+" "+d.args;
  const header_present=norm(a).includes(norm("example "+header));
  const exact_application=norm(a).includes(norm("example "+header+" := "+call))||norm(a).includes(norm("example "+header+" := by exact "+call));
  return{name:d.name,full:d.full,header_present,exact_application,actual_call_arguments:d.args.split(/\s+/).length,passed:st>=0&&end>=0&&header_present&&exact_application&&d.args.split(/\s+/).length===d.full};
 });
 return{schema:"p196-root483-focused-public-contract-comparison",scope:I.prefix,observation:"complete_public_contracts_and_applications",rows,passed:rows.every(x=>x.passed)?1:0,failed:rows.every(x=>x.passed)?0:1,prior_passed_groups_repeated:0,source_changes:0,corrected_whole_invoked:false,native:0};
}

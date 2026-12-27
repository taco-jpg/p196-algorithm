return function buildNewNegativePrograms(s,input,H) {
 "use strict";
 const c=input.config,seven=input.seven,c21=input.c21,J=x=>JSON.stringify(x,null,2)+"\n";
 const pin=H.pinText,short=c.target.short_name,ns=c.target.namespace,eps=c.target.endpoints,source=c.target.source;
 function put(path,raw){s.raw[path]=raw;s.files[path]={path,mode:"100644",...pin(raw)};}
 function work(path,donor,run){
   if(s.program_derivations.some(x=>x.path===path))return;
   const old=(donor==="SevenCell"?seven:c21)[path];
   if(typeof old!=="string")throw new Error("missing donor program "+path);
   let text=old;const ops=[];
   function swap(before,after,label,expected){
    if(before===after)return;
    const positions=[];let p=0;
    while((p=text.indexOf(before,p))>=0){positions.push(p);p+=before.length;}
    if(expected!==undefined&&positions.length!==expected)throw new Error(path+" "+label+" expected "+expected+" got "+positions.length);
    if(!positions.length)throw new Error(path+" missing "+label);
    text=text.split(before).join(after);
    ops.push({label,before,after,count:positions.length,before_offsets:positions});
   }
   function maybe(before,after,label){if(text.includes(before))swap(before,after,label);}
   function rename(){
    if(donor==="SevenCell"){
     maybe("reproduction/actual196_candidate110_seven_cell_41ada/hosted_first_compile",c.new_prefix,"current package");
     maybe("reproduction/actual196_candidate110_seven_cell_41ada/source_0001",c.target.source_prefix,"current source prefix");
     maybe("Agent104.DFASafety.NativeRefinements.Candidate110SevenCellObstruction",ns,"qualified namespace");
     maybe("Candidate110SevenCellObstruction",short,"target module name");
     maybe("candidate110_seven_cell","candidate110_new_negative22","runtime and staging name");
     maybe("candidate110-seven-cell","candidate110-new-negative22","protocol and schema name");
     maybe("CANDIDATE110_SEVEN_CELL_OBSTRUCTION","CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","status names");
    } else {
     maybe("reproduction/actual196_candidate110_split21_41ada/hosted_concrete21_first_compile",c.new_prefix,"current package");
     maybe("Agent104.DFASafety.NativeRefinements.Candidate110Concrete21Checkpoint",ns,"qualified namespace");
     maybe("Candidate110Concrete21Checkpoint",short,"target module name");
     maybe("candidate110_concrete21_checkpoint","candidate110_new_negative22","runtime and staging name");
     maybe("candidate110-concrete21-checkpoint","candidate110-new-negative22","protocol and schema name");
     maybe("candidate110-concrete21","candidate110-new-negative22","workflow and artifact name");
     maybe("CANDIDATE110_CONCRETE21_CHECKPOINT","CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS","status names");
    }
   }
   run({swap,maybe,rename,get:()=>text});
   let inv=text;
   for(const op of [...ops].reverse()){
    for(let i=op.before_offsets.length-1;i>=0;i--){
     const p=op.before_offsets[i]+i*(op.after.length-op.before.length);
     if(inv.slice(p,p+op.after.length)!==op.after)throw new Error("inverse offset "+path);
     inv=inv.slice(0,p)+op.before+inv.slice(p+op.after.length);
    }
   }
   if(inv!==old)throw new Error("inverse body "+path);
   put(path,text);s.program_derivations.push({path,donor,donor_commit:donor==="SevenCell"?c.donor.commit:c.combined_donor.commit,before:pin(old),after:pin(text),operations:ops,operation_count:ops.length,substitution_count:ops.reduce((n,o)=>n+o.count,0),forward_exact:true,inverse_exact:true,source_evaluations:0});
 }

 work("run_first_compile.py","Concrete21",({swap,maybe,rename})=>{
   const oldEndpoints=JSON.parse(c21["plan.json"]).endpoints;
   swap(JSON.stringify(oldEndpoints),JSON.stringify(eps),"three exact namespace-qualified endpoints",1);
   rename();
   swap("fresh five-endpoint audit","fresh three-endpoint audit","three-endpoint docstring",1);
   swap("PLAN_SHA = 'f0d231fa1990b70debc27957408bdc1a8a039585ceedc7ea119adb5dea050dab'","PLAN_SHA = '"+s.files["plan.json"].sha256+"'","final current plan digest",1);
   swap("PROTECTED_COUNT = int('51')","PROTECTED_COUNT = int('35')","complete current input count",1);
   const fields=[
    ["inventory['required_dependency_modules'] == 19","inventory['required_dependency_modules'] == 13"],
    ["inventory['accepted_dependency_modules'] == 19","inventory['accepted_dependency_modules'] == 13"],
    ["inventory['prospective_total_module_closure'] == 20","inventory['prospective_total_module_closure'] == 14"],
    ["review['accepted_dependencies'] == 19","review['accepted_dependencies'] == 13"],
    ["review['endpoint_count'] == 5","review['endpoint_count'] == 3"],
    ["review['target_closure'] == 20","review['target_closure'] == 14"],
    ["review['required_dependencies'] == 19","review['required_dependencies'] == 13"],
    ["len(new_closure) == 20","len(new_closure) == 14"],
    ["'accepted_dependencies': 19","'accepted_dependencies': 13"],
    ["'target_axiom_print_commands': 5","'target_axiom_print_commands': 3"],
    ["plan['endpoint_count'] == 5","plan['endpoint_count'] == 3"],
    ["plan['accepted_dependencies'] == plan['required_dependencies'] == 19","plan['accepted_dependencies'] == plan['required_dependencies'] == 13"],
    ["plan['target_closure'] == 20","plan['target_closure'] == 14"],
    ["dependency_readback['accepted_dependency_modules'] == 19","dependency_readback['accepted_dependency_modules'] == 13"],
    ["dependency_readback['complete_target_closure'] == 20","dependency_readback['complete_target_closure'] == 14"],
    ["official['fresh_endpoint_audits'] == 5","official['fresh_endpoint_audits'] == 3"],
    ["'fresh_endpoint_audits': 5","'fresh_endpoint_audits': 3"],
    ["plan['source_bytes'] == 21139","plan['source_bytes'] == 124099"],
    ["official['source_bytes'] == 21139","official['source_bytes'] == 124099"],
    ["len(parent_inventory['files']) == 3","len(parent_inventory['files']) == 5"],
   ];
   for(const [before,after]of fields)swap(before,after,"field-specific current scalar: "+before,1);
   swap(", 21139)",", 124099)","exact source byte guards",3);
   swap("Actual 19-pair inventory with the exact accepted Mixed FULL subset","Actual13-pair accepted Core dependency inventory","inventory caption",1);
   swap('["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core","P196.FoldedDFAMonitor.SafetyRows"]','["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]',"only actual direct import",1);
   swap("Three exact published mathematical-source custody inputs","Five exact published current mathematical-source custody inputs","current source custody caption",1);
   swap("audit of the five exact endpoints","audit of the three exact endpoints","actual receipt caption",1);
   swap("Installed pairs equal all 19 actual accepted pairs","Installed pairs equal all13 actual accepted pairs","installed pair caption",1);
   swap("BOUND_19_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","current plan status",1);
   swap("plan['first_timeout_seconds'] == plan['official_timeout_per_step'] == 60","plan['first_timeout_seconds'] == 600 and plan['official_timeout_per_step'] == 180","distinct finite compile and official bounds",1);
   swap("cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 600","actual compile receipt timeout",1);
   swap("d63f4ddf923616c99c1a8970b06600aab4a33dd99d26b3ba12fa10785e10b033",c.independent_source_API.record.sha256,"genuine current independent source peer",1);
   swap("648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0",source.sha256,"exact current mathematical source",1);
   swap("concrete21_current_accepted_dependencies","new_negative22_current_accepted_dependencies","current guard import namespace",1);
   swap("PASS_EXACT_ACCEPTED_19_IMPORT_CONCRETE21_SOURCE_BINDING","PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING","exact accepted Core guard result",1);
   for(const [before,after]of [
     ["accepted_donor_FULL_sha256","accepted_native_cnf_verification_sha256"],
     ["accepted_donor_inventory_sha256","accepted_import_source_inventory_sha256"],
     ["accepted_donor_requirements_sha256","dependency_binding_sha256"],
     ["dependency_projection_sha256","acceptance_contracts_sha256"]])swap(before,after,"current dependency dispatch field "+after,2);
   swap("'--group', GROUP, '--seconds', '60'","'--group', GROUP, '--seconds', '600'","exact current compiler command",1);
   swap("child(plan['compiler_command'], STATE / 'compile_helper.log', 180, sanitized_environment())","child(plan['compiler_command'], STATE / 'compile_helper.log', 660, sanitized_environment())","outer first-compile receipt allowance",1);
   swap("child(command, STATE / 'official_wrapper.log', 180, sanitized_environment())","child(command, STATE / 'official_wrapper.log', 420, sanitized_environment())","outer combined same-object allowance",1);
 });
 return s;
};
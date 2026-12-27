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
 work("compile_source/harness/compile_new_module.py","SevenCell",({swap,maybe,rename})=>{
  rename();
  swap("p196-candidate110-new-negative22-accepted-imports-v1","p196-candidate110-seven-cell-accepted-imports-v1","preserved accepted receipt schema",1);
  swap("1006363e8ad60e1b3d4318accacba5cc3d46ca6fc9a3f86c2e15ba8400c98176",s.files["compile_source/harness/execution_inputs.json"].sha256,"current protected fixture",1);
  swap('ap.add_argument("--seconds",type=int,default=60)','ap.add_argument("--seconds",type=int,default=600)',"reviewed first-attempt default",1);
 });
 work("restore_inputs.py","SevenCell",({swap,maybe,rename})=>{
  rename();
  swap("85da53f9e14fa5c60e25a8f42c1170e45d0102931e9c45376695128d3abb8fec",s.files["requirements.json"].sha256,"current requirements digests",2);
  swap("3d11f4f2716553c0354830582906c8fafc43eaff1bf2151ee072a6813abce575",s.files["checkout_payload_index.json"].sha256,"current checkout index digest",1);
  swap("CHECKOUT_INDEX_BYTES = 4521","CHECKOUT_INDEX_BYTES = "+s.files["checkout_payload_index.json"].bytes,"current checkout index bytes",1);
  swap("786a68a33a31d4876b2acee22cbd8db93948b907",s.counts.checkout_tree,"current checkout tree",1);
  swap("== 1233791","== "+s.counts.checkout_bytes,"current checkout payload total",1);
 });
 work("require_actual_dependencies.py","SevenCell",({swap,maybe,rename})=>{
  rename();
  maybe("'p196-candidate110-new-negative22-accepted-imports-v1'","'p196-candidate110-seven-cell-accepted-imports-v1'","preserved accepted receipt schema");
  swap("PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_SOURCE_API","PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_BOOL_PROJECTION_REPAIR_SOURCE_API","current source API status",1);
  swap("== 3410","== 124099","current exact source bytes",2);
  swap("root_review['independent_review']","root_review['independent']","actual Root independent descriptor",2);
  swap("root_review['source_compiler_calls']","root_review['compiler_calls']","actual Root compiler counter",1);
 });
 work("official/replay_owned_module.py","Concrete21",({swap})=>{
  swap("'timeout_per_step':60","'timeout_per_step':180","reviewed same-object stage timeout receipt",1);
  swap("timeout=60","timeout=180","reviewed same-object subprocess timeout",1);
 });
 work("official/run_same_object.py","Concrete21",({swap,maybe,rename})=>{
  rename();
  swap("648858228ce4aec9353ba9310aa1efb1abe4605022df2134a2198ed6ccf1def0",source.sha256,"current target source digest",1);
  swap("SOURCE_BYTES = 21139","SOURCE_BYTES = 124099","current target source bytes",1);
  swap("6c889587ee2ab50e08bf5a0e40249e0259f8ad77f25a1861578933e1c9027de0",s.files["official/replay_owned_module.py"].sha256,"current bounded helper digest",1);
  swap('["safe", "finite_sample_check", "new_physical_edges_checked", "accepts_actual196_seed", "not_closed"]','["physical_edges_checked", "new_negative_words_rejected", "bounded_prefixes_nonbad"]',"current three ordered endpoint suffixes",2);
  swap("('NativeRefinements.Candidate110NewNegativeConstraints',","('NativeRefinements.NewNegativeConstraints0001',","actual theorem namespace differs from module basename",1);
  swap("endpoint['endpoint_count'] == 5","endpoint['endpoint_count'] == 3","current endpoint plan count",1);
  swap("review['endpoint_count'] == 5","review['endpoint_count'] == 3","current peer endpoint count",1);
  swap("inventory['accepted_dependency_modules'] == 19","inventory['accepted_dependency_modules'] == 13","accepted Core dependency count",1);
  swap("inventory['required_dependency_modules'] == 19","inventory['required_dependency_modules'] == 13","required Core dependency count",1);
  swap("inventory['prospective_total_module_closure'] == 20","inventory['prospective_total_module_closure'] == 14","current total closure count",1);
  swap("len(inventory['modules']) == 19","len(inventory['modules']) == 13","current inventory row count",1);
  swap("len(imported) == 19","len(imported) == 13","unique current imports",1);
  swap("len(closure) == 20","len(closure) == 14","actual same-object closure",1);
  swap("plan['accepted_dependencies'] == 19","plan['accepted_dependencies'] == 13","plan import count",1);
  swap("plan['target_closure'] == 20","plan['target_closure'] == 14","plan total closure",1);
  swap("int('51')","int('35')","actual input protection count",1);
  swap("int('52')","int('36')","actual compile protection count",1);
  swap("int('74')","int('58')","same-object protection count",2);
  swap("cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 600","actual first compile timeout",1);
  swap("'timeout_seconds': 60","'timeout_seconds': 180","separate official step timeout",1);
  swap("plan['official_timeout_per_step'] == 60","plan['official_timeout_per_step'] == 180","reviewed official budget",1);
  swap("rec['timeout_per_step'] == 60","rec['timeout_per_step'] == 180","returned official budget",1);
  swap("fresh_endpoint_audits=5","fresh_endpoint_audits=3","actual invocation endpoint count",1);
  swap("'fresh_endpoint_audits': 5","'fresh_endpoint_audits': 3","final report endpoint count",1);
  maybe("five endpoints","three endpoints","current endpoint caption");
  maybe("accepted five endpoint statements","accepted three endpoint statements","current endpoint caption");
  maybe("accepted 19 imports and additive 20-module closure","accepted 13 imports and additive 14-module closure","current closure caption");
 });
 work("print_retained_diagnostics.py","Concrete21",({rename})=>rename());
 work("owned_decoder/decode_owned_original.js","Concrete21",({rename})=>rename());
 return s;
}

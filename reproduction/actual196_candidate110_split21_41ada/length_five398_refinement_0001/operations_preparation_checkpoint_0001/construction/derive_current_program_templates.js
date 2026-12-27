function deriveLengthFiveProgramTemplates(donor,c,old,guard,H,resume=null){
 const templates=resume?JSON.parse(JSON.stringify(resume.templates)):{},records=resume?JSON.parse(JSON.stringify(resume.derivations)):[];
 const compact=v=>JSON.stringify(v),spaced=v=>"["+v.map(x=>JSON.stringify(x)).join(", ")+"]";
 const map=[
 [compact(old.endpoints),compact(c.endpoints)],[spaced(old.endpoints),spaced(c.endpoints)],
 [compact(old.short_endpoints),compact(c.short_endpoints)],[spaced(old.short_endpoints),spaced(c.short_endpoints)],
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.protocol,c.protocol],[old.decoder_function,c.decoder_function],
 ["p196-generic-length-modulo-memory-0001-first-compile","p196-length-five398-refinement-0001-first-compile"],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],
 [old.source_API_status,c.source_API_status],[old.source_commit,c.source_commit],[old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],
 [old.name,c.name]
 ];
 function derive(path,custom){
  if(templates[path])return;
  let raw=donor[path].raw,operations=[];
  function edit(label,from,to,count=null){
   const n=raw.split(from).length-1;
   if(count!==null&&n!==count){const e=new Error(path+" "+label+": "+n+" != "+count);e.progress={templates,records,path,raw,operations};throw e;}
   if(n===0||from===to)return;
   const before=H.pinText(raw),p=raw.split(from),offsets=[];let next=p[0];
   for(let i=1;i<p.length;i++){offsets.push(next.length);next+=to+p[i];}
   let inv=next;for(let i=offsets.length-1;i>=0;i--)inv=inv.slice(0,offsets[i])+from+inv.slice(offsets[i]+to.length);
   if(inv!==raw)throw Error("inverse "+path+" "+label);
   raw=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(raw)});
  }
  for(const [from,to] of map)edit("current exact literal binding",from,to);
  custom?.(edit,()=>raw);
  templates[path]={raw,pin:H.pinText(raw)};
  records.push({path,donor:donor[path].pin,result:templates[path].pin,operations,operation_count:operations.length,substitutions:operations.reduce((n,o)=>n+o.count,0),exact_inverse:true,subject_executed:false});
 }
 derive("compile_source/harness/compile_new_module.py",(edit)=>{
  edit("operative current import receipt digest",old.accepted_import_receipt_sha256??JSON.parse(donor["plan.json"].raw).accepted_import_receipt_sha256,"__LENGTHFIVE_ACCEPTED_IMPORT_RECEIPT_SHA256__",1);
  edit("operative current execution inputs digest",JSON.parse(donor["plan.json"].raw).execution_inputs_sha256,"__LENGTHFIVE_EXECUTION_INPUTS_SHA256__",1);
  edit("import receipt module and closure scope",'data["accepted_dependency_modules"]!=13 or data["target_closure_modules"]!=14','data["accepted_dependency_modules"]!=14 or data["target_closure_modules"]!=15',1);
  edit("28 physical accepted import paths",'len(rows)!=26 or len({row["path"] for row in rows})!=26','len(rows)!=28 or len({row["path"] for row in rows})!=28',1);
  edit("execution inputs module and closure scope",'extra["dependency_count"]!=13 or extra["complete_closure_count"]!=14','extra["dependency_count"]!=14 or extra["complete_closure_count"]!=15',1);
  edit("38 protected input paths",'len(rows)!=35 or len({row["path"] for row in rows})!=35','len(rows)!=38 or len({row["path"] for row in rows})!=38',1);
 });
 derive("restore_inputs.py",(edit)=>{
  const p=JSON.parse(donor["plan.json"].raw);
  edit("current requirements including origin",p.requirements_sha256,"__LENGTHFIVE_REQUIREMENTS_SHA256__",2);
  edit("current checkout index digest",p.checkout_payload_index_sha256,"__LENGTHFIVE_CHECKOUT_INDEX_SHA256__",1);
  edit("current checkout tree",p.checkout_payload_tree,"__LENGTHFIVE_CHECKOUT_TREE__",1);
  edit("current checkout index bytes","CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = __LENGTHFIVE_CHECKOUT_INDEX_BYTES__",1);
  edit("checkout entry count slots","== 19","== __LENGTHFIVE_CHECKOUT_COUNT__",2);
  edit("checkout total bytes","== "+old.checkout.bytes+" and","== __LENGTHFIVE_CHECKOUT_BYTES__ and",1);
  edit("checkout maximum bound","<= "+old.checkout.maximum,"<= __LENGTHFIVE_CHECKOUT_MAX_BYTES__",3);
  edit("checkout exact maximum","== "+old.checkout.maximum+",","== __LENGTHFIVE_CHECKOUT_MAX_BYTES__,",1);
  edit("38 restoration paths","int('35')","int('38')",2);
  edit("38 distinct content locators","int('34')","int('38')",1);
  edit("14 restored source-object pairs","'source_object_import_pairs': 13","'source_object_import_pairs': 14",1);
  edit("14 imports and 15 closure","requirements['accepted_dependencies'] == 13 and requirements['target_closure'] == 14","requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15",1);
 });
 derive("official/replay_owned_module.py");
 derive("official/run_same_object.py",(edit)=>{
  edit("six endpoints descriptive","five endpoints","six endpoints",1);
  edit("six endpoint statements descriptive","five endpoint statements","six endpoint statements",1);
  edit("current source byte size","SOURCE_BYTES = 6869","SOURCE_BYTES = 4159",1);
  edit("six endpoint count gates","['endpoint_count'] == 5","['endpoint_count'] == 6",2);
  edit("15 module closure gates","== 14","== 15",3);
  edit("14 dependency gates","== 13","== 14",5);
  edit("current closure description","accepted 13 imports and additive 14-module closure","accepted 14 imports and additive 15-module closure",1);
  edit("38 original protections","int('35')","int('38')",1);
  edit("39 compile protections","int('36')","int('39')",1);
  edit("61 official protections","int('58')","int('61')",2);
  edit("six actual invocation endpoint audits","fresh_endpoint_audits=5","fresh_endpoint_audits=6",1);
  edit("six actual report endpoint audits","'fresh_endpoint_audits': 5","'fresh_endpoint_audits': 6",1);
 });
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft");
 derive("install_new_source.py",(edit)=>{
  edit("current compile contract digest",JSON.parse(donor["plan.json"].raw).compile_contract_sha256,"__LENGTHFIVE_COMPILE_CONTRACT_SHA256__",1);
  edit("14 accepted imports status","BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",1);
  edit("38 installer protected paths","contract['protected_paths']==35","contract['protected_paths']==38",1);
 });
 derive("run_first_compile.py",(edit)=>{
  edit("current plan digest",JSON.parse(donor["plan.json"].raw)&&/PLAN_SHA = '([^']+)'/.exec(donor["run_first_compile.py"].raw)[1],"__LENGTHFIVE_PLAN_SHA256__",1);
  edit("current peer source API digest",old.source_API.sha256,c.source_API.sha256,1);
  edit("six endpoint description","five-endpoint","six-endpoint",1);
  edit("six endpoint statement description","five exact endpoints","six exact endpoints",1);
  edit("38 protected input paths","PROTECTED_COUNT = int('35')","PROTECTED_COUNT = int('38')",1);
  edit("15 closure gates","== 14","== 15",5);
  edit("14 dependency gates","== 13","== 14",6);
  edit("six endpoint gates","['endpoint_count'] == 5","['endpoint_count'] == 6",2);
  edit("sole direct GenericLength import",'["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"], \'Exact new direct imports\'','["'+c.direct_import+'"], \'Exact new direct imports\'',1);
  edit("current dependency description","Actual13-pair accepted Core dependency inventory","Actual14-pair accepted Core plus GenericLength dependency inventory",1);
  edit("six exact canonical parent files","len(parent_inventory['files']) == 9","len(parent_inventory['files']) == 6",1);
  edit("six parent label","Nine exact published current mathematical-source custody inputs","Six exact published current mathematical-source custody inputs",1);
  edit("current target source snapshot sizes",", 6869)",", 4159)",3);
  edit("current target byte gates","== 6869","== 4159",2);
  edit("compiled report accepted dependency count","'accepted_dependencies': 13","'accepted_dependencies': 14",1);
  edit("six target axiom prints","'target_axiom_print_commands': 5","'target_axiom_print_commands': 6",1);
  edit("14 imports status","BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",1);
  edit("additional FULL guard status","PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING","PASS_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_IMPORT_BINDING",1);
  edit("14 installed pairs description","all13 actual accepted pairs","all14 actual accepted pairs",1);
  edit("six actual endpoint gate","official['fresh_endpoint_audits'] == 5","official['fresh_endpoint_audits'] == 6",1);
  edit("six final actual endpoint count","'fresh_endpoint_audits': 5","'fresh_endpoint_audits': 6",1);
 });
 templates["require_actual_dependencies.py"]={raw:guard.raw,pin:guard.pin};
 records.push({path:"require_actual_dependencies.py",...guard,raw:undefined});
 return{templates,derivations:records,program_count:records.length,source_program_evaluations:0,status:"INERT_TEMPLATES_GENERIC_LENGTH_FULL_PENDING"};
}
return deriveLengthFiveProgramTemplates;

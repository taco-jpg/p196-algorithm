function buildFixtureCandidates(roots,sourceMap){
 const get=(o,path)=>path.reduce((a,k)=>{if(a===null||typeof a!=="object"||!Object.hasOwn(a,k))throw Error("missing actual field "+JSON.stringify(path));return a[k]},o);
 const typ=v=>v===null?"null":Array.isArray(v)?"array":typeof v==="boolean"?"bool":typeof v==="number"?(Number.isInteger(v)?"int":"float"):typeof v==="string"?"str":"object";
 const clone=v=>JSON.parse(JSON.stringify(v));
 const change=v=>{if(typeof v==="boolean")return !v;if(typeof v==="number")return v+1;if(typeof v==="string")return v+"__fixture_reject";if(Array.isArray(v))return v.length?v.slice(0,-1):["__fixture_reject"];throw Error("No scalar/array mutation for "+typ(v));};
 const cases=[],seen=new Set();
 const add=(domain,container,path,label)=>{const before=get(roots[container],path),kind=typ(before);if(kind==="null"||kind==="object")return;const key=container+":"+JSON.stringify(path);if(seen.has(key))return;seen.add(key);const after=change(before);cases.push({id:"j3_"+String(cases.length+1).padStart(4,"0"),domain,container,path,label,before:clone(before),before_type:kind,after:clone(after),after_type:typ(after),positive_baseline_before_negative:true,expected_exception:"ValueError",validator_binding:"PENDING_FROZEN_RESTORER_API"});};
 const fields=(domain,container,path,exclude=[])=>{const value=get(roots[container],path);for(const k of Object.keys(value))if(!exclude.includes(k))add(domain,container,[...path,k],path.join(".")+"."+k);};
 fields("original_contract","records",["execution.json"],["traceback","error"]);
 fields("original_contract","records",["runtime.json"],["checker_bootstrap"]);
 for(let i=0;i<3;i++){
  const mod=roots.descriptor.completed_modules[i],short=mod.split(".").pop(),node="targets/"+String(i).padStart(2,"0")+"_"+short,leaf=node+"/target-0.json",local=node+"/execution.json";
  fields("original_contract","records",[leaf]);
  for(const action of ["build","replay","endpoint_audit"])fields("original_contract","records",[leaf,action]);
  fields("original_contract","records",[local],["actions"]);
  fields("original_contract","records",[local,"full_type_audit"]);
  fields("original_contract","records",["execution.json","targets",mod]);
  for(const end of roots.records[leaf].endpoints)add("original_contract","records",[leaf,"axioms",end],"Original endpoint axiom list");
  fields("original_origin","descriptor",["original_contract_origins",mod]);
  fields("original_origin","descriptor",["original_contract_origins",mod,"object"]);
  for(const route of ["materialization","source_materialization","audit_materialization","object_materialization"])fields("original_origin","descriptor",["original_contract_origins",mod,route]);
  fields("derived_binding","descriptor",["accepted338","original_j_three_bindings",mod]);
 }
 fields("original_context","records",["intake.json"]);
 fields("original_context","records",["accepted_input_origin_receipt.json"]);
 for(const name of ["original_i","original_three"])fields("original_context","records",[name+"/restoration.json"]);
 for(const dir of ["original_i","original_three","original_two","original_one","original_eight"]){
  for(const kind of ["artifact","run","job"]){
   const path=dir+"/"+kind+".current.json",keys=kind==="artifact"?["id","name","size_in_bytes","expired"]:kind==="run"?["id","run_attempt","status","conclusion","head_sha","head_branch","event"]:["id","run_id","run_attempt","status","conclusion","head_sha","head_branch"];
   for(const key of keys)add("original_API","records",[path,key],"Original nested API "+key);
   if(kind==="artifact")for(const key of ["id","head_sha","head_branch"])add("original_API","records",[path,"workflow_run",key],"Original nested artifact workflow identity");
  }
 }
 fields("descriptor_scope","descriptor",["counts"]);
 fields("descriptor_scope","descriptor",["future_use"]);
 for(const name of ["preserve_current_I_plan","preserve_current_child_three_plan"])fields("descriptor_scope","descriptor",["future_use",name]);
 for(const mod of ["P196.Agent107FoldedTransducer.Agent107TransducerDefs","P196.Direct196Overflow.BFiveMinimalGapParity","P196.Direct196Overflow.BFiveMFourReturnUpperCut"]){
  for(const key of ["source_sha256","object_sha256","new_compilation","new_replay"])add("original335_join","original335",[mod,key],"Exact reused input binding");
 }
 const corruption=sourceMap.texts.map((t,i)=>({id:"j3_text_"+String(i+1).padStart(2,"0"),domain:"original_text_bytes",path:t.member,before:{bytes:t.bytes,sha256:t.sha256},mutation:"append one LF byte without changing descriptor pins",positive_baseline_before_negative:true,expected_exception:"ValueError",validator_binding:"PENDING_FROZEN_RESTORER_API"}));
 return{schema:"p196.b-odd-gap-eleven.original-j-three-fixture-candidate-catalog.v1",status:"AUTHORED_UNEXECUTED_API_BINDINGS_PENDING",source_authority:sourceMap.authority,counts:{typed_candidate_mutations:cases.length,text_corruption_cases:corruption.length,current_envelope_mutations:0,executable_cases_claimed:0},original_mutation_candidates:cases,text_corruptions:corruption,current_envelope_mutations:[],scope:["Typed before-values are derived from exact saved original data.","No fixture was executed. Candidates require an explicit frozen validator binding before promotion to the executable catalog.","Current envelope cases will use the real admitted environment and preserved historical child contexts.","Acquisition, ordering, copying, and branch admission remain separate owner-main coverage."]};
}

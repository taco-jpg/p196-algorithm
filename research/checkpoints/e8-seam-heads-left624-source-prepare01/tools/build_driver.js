function buildSeamDriver(X,parse,G){
 const c=X.config.json,C=X.data_values.constants,old=X.repair_constants.values,F=X.repair_functions;
 function py(v){if(v===null)return"None";if(v===true)return"True";if(v===false)return"False";if(Array.isArray(v))return"["+v.map(py).join(", ")+"]";if(typeof v==="object")return"{"+Object.entries(v).map(([k,x])=>JSON.stringify(k)+": "+py(x)).join(", ")+"}";return JSON.stringify(v);}
 let t=X.repair_driver.text;const groups=[],changes=[];
 function apply(label,before,after){if(before===after)return;const first=t.indexOf(before);if(first<0||t.indexOf(before,first+before.length)>=0)throw Error("Nonunique driver region "+label);groups.push({label,before,after,offset_before_utf16:first,occurrences:1});t=t.slice(0,first)+after+t.slice(first+before.length);}
 for(const [k,span]of Object.entries(X.repair_constants.spans).sort((a,b)=>b[1].start-a[1].start)){
  if(k==="DEADLINE"||JSON.stringify(C[k])===JSON.stringify(old[k]))continue;
  const raw=py(C[k]);apply("constant "+k,k+" = "+span.text,k+" = "+raw);
 }
 const repl=[["e8-postseven-late-foundation624","e8-seam-heads-left624"],["postseven_late_foundation624","seam_heads_left624"],
  ["POSTSEVEN_LATE_FOUNDATION624","SEAM_HEADS_LEFT624"],["accepted_foundation624","accepted_left624"],
  ["unchanged_df79_foundation624","unchanged_df79_left624"],["Foundation624","LEFT624"],["FOUNDATION624","LEFT624"],
  ["ORIGINAL_FOUNDATION_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN","ORIGINAL_LEFT_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN"],["accepted_Foundation","accepted_LEFT"],["accepted Foundation","accepted LEFT"],["PostSeven then Late","Seam then Heads"],["PostSeven and Late","Seam and Heads"]];
 for(const f of F){
  let n=f.text;
  for(const [a,b]of repl)n=n.split(a).join(b);
  if(f.name==="validate_primitive_plan")n=X.guard.text;
  if(f.name==="validate_static")n=n.replace('len(manifest["bundle_files"]) == 21','len(manifest["bundle_files"]) == 19');
  if(f.name==="build_actual_specification")n=n.replace("Exact 21-input","Exact 19-input");
  if(f.name==="prepare")n=n.replace('}) == 24,','}) == 22,').replace('STAGING["fresh_write_count"] == 32','STAGING["fresh_write_count"] == 30');
  if(["prepare","checked_staging","freeze"].includes(f.name)){
    n=n.replaceAll('"selected_endpoint_count": 4','"selected_endpoint_count": 6')
       .replaceAll('["selected_endpoint_count"] == 4','["selected_endpoint_count"] == 6')
       .replaceAll('"printed_endpoints": 4','"printed_endpoints": 6')
       .replaceAll('"required_project_dependencies": 102','"required_project_dependencies": 101')
       .replaceAll('["accepted_dependency_count"] == 102','["accepted_dependency_count"] == 101');
  }
  if(n!==f.text){changes.push(f.name);apply("function "+f.name,f.text,n);}
 }
 const before=X.repair_driver.text.slice(0,X.repair_driver.text.indexOf("\nREPO ="));
 let after=before;for(const[a,b]of repl)after=after.split(a).join(b);apply("module documentation",before,after);
 const constants=parse(t);
 if(JSON.stringify(constants.values)!==JSON.stringify(C))throw Error("Current driver constants differ");
 const outer=JSON.parse(JSON.stringify(X.repair_outer.json));Object.assign(outer,{
  schema:C.SCHEMA,branch:C.BRANCH,workflow_path:C.WORKFLOW,
  runner:{path:c.CI+"/hosted_primitive_two_prepare.py",sha256:G.textPin(t).sha256,bytes:G.textPin(t).bytes},
  helpers:C.HELPERS,artifacts:C.ARTIFACTS,source:C.SOURCE_BINDING,original_intake:C.ORIGINAL_INTAKE,
  accepted_input:C.ACCEPTED,staging:C.STAGING,limits:C.LIMITS});
 return {driver:t,driverPin:G.textPin(t),outer,outer_text:JSON.stringify(outer,null,2)+"\n",groups,changed_functions:changes};
}

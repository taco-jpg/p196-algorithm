function(checker,input,policy,providers,currentManifest,H,casePaths){
 const originalIds=new Map(Object.values(input).map(s=>[s,H.id(s)])),fastH={id:s=>originalIds.get(s)||H.id(s)},results=[],recipes=[];
 for(const path of casePaths){
  const pieces=path.split("."),doc=pieces.shift(),value=JSON.parse(input[doc]);let owner=value;
  for(const k of pieces.slice(0,-1))owner=owner[k];
  const key=pieces.at(-1),before=owner[key];let after;
  if(path==="creation.arguments.sha")after="0000000000000000000000000000000000000000";
  else if(path.endsWith(".content"))after="{}";
  else if(/(?:run_id|job_id|run_attempt|original_run|current_run|transport_run)$/.test(path))after=typeof before==="number"?String(before):Number(before);
  else if(Array.isArray(before))after=["MUTANT"];
  else if(before===null||before===undefined)after={unexpected:true};
  else if(typeof before==="boolean")after=!before;
  else if(typeof before==="number")after=before+1;
  else if(typeof before==="string")after="MUTANT";
  else after={unexpected:true};
  owner[key]=after;
  const changed={...input,[doc]:JSON.stringify(value,null,2)+"\n"};
  const r=checker(changed,policy,providers,currentManifest,fastH);
  const semantic=r.failed.filter(x=>!x.name.startsWith("pinned_input_")).map(x=>x.name);
  results.push({case:path,rejected:semantic.length>0,semantic_failures:semantic});
  recipes.push({case:path,before_present:before!==undefined,before:before===undefined?null:before,after});
 }
 return {schema:"B537_D434_REPRODUCIBLE_NEGATIVE_FIXTURES_V1",cases:results.length,failed:results.filter(x=>!x.rejected),results,recipes,qualification:"Each mutation is applied to one complete original JSON text; success requires at least one substantive non-hash predicate to reject it. The checker is the explicit JavaScript translation, not execution of Python."};
}

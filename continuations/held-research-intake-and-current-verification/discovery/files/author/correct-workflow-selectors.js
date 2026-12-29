return function(H,E,old,current){
 const currentFiles=Object.fromEntries(current.records.map(r=>[r.path,r])),before=currentFiles["workflow/infrastructure-probe.yml"].complete_utf8;
 const oldFiles=Object.fromEntries(old.records.map(r=>[r.path,r]));let raw=before;const forward=[];
 const pinJSON=p=>JSON.stringify({bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256});
 for(const [env,path]of [["MANIFEST","controller/manifest.json"],["RUNNER","controller/run.py"],["PUBLISHER","controller/publish.py"]]){
  const a=pinJSON(oldFiles[path].identity),b=pinJSON(currentFiles[path].identity);
  const oldLine="P196_"+env+"_PIN: '"+a+"'";
  E.ck("one old YAML selector "+env,raw.split(oldLine).length===2);
  const at=raw.indexOf(oldLine)+oldLine.indexOf(a);
  forward.push({path:"/env/P196_"+env+"_PIN",offset_utf8:H.utf8(raw.slice(0,at)).length,before:a,after:b});
  raw=raw.slice(0,at)+b+raw.slice(at+a.length);
 }
 const workflow=E.verifyPair({role:"workflow/infrastructure-probe.yml",unit:"UTF8 bytes; exactly three operative YAML pin triples",before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(raw),complete_utf8:raw},forward,inverse:[...forward].reverse().map(x=>({...x,before:x.after,after:x.before}))});
 const c=E.edit(currentFiles["contracts/runtime-contract.json"].complete_utf8,"contracts/runtime-contract.json");c.replace(["workflow"],workflow.after.identity);const contract=c.finish();
 const originalRecipe=JSON.parse(currentFiles["reproduction/recipe.json"].complete_utf8),layout=E.clone(originalRecipe.layout);
 E.ck("one workflow layout entry",layout.filter(x=>x.source_path===workflow.role).length===1);
 layout.find(x=>x.source_path===workflow.role).identity=workflow.after.identity;
 const r=E.edit(currentFiles["reproduction/recipe.json"].complete_utf8,"reproduction/recipe.json");r.replace(["dependencies","contract"],contract.after.identity);r.replace(["layout"],layout);const recipe=r.finish();
 const pairs=[workflow,contract,recipe],selected={...current.selection};
 for(const p of pairs)selected[p.role]=p.after.identity;
 const canonical=x=>JSON.stringify(x,Object.keys(x).sort());
 for(const [env,path]of [["MANIFEST","controller/manifest.json"],["RUNNER","controller/run.py"],["PUBLISHER","controller/publish.py"]]){
  const expression=new RegExp("P196_"+env+"_PIN: '([^']+)'"),value=JSON.parse(raw.match(expression)[1]);E.ck("current operative selector "+env,canonical(value)===canonical(currentFiles[path].identity));
 }
 const newContract=JSON.parse(contract.after.complete_utf8),newRecipe=JSON.parse(recipe.after.complete_utf8);
 E.ck("current contract workflow",canonical(newContract.workflow)===canonical(workflow.after.identity));
 E.ck("current recipe contract",canonical(newRecipe.dependencies.contract)===canonical(contract.after.identity));
 E.ck("no executable subject change",Object.entries(current.selection).filter(([path])=>!pairs.some(p=>p.role===path)).every(([path,pin])=>canonical(pin)===canonical(selected[path])));
 for(const token of ["__ROOT_SOURCE_PIN_JSON__","__ROOT_INPUT_PIN_JSON__","__ROOT_AUTHORITY_PIN_JSON__","__ROOT_SNAPSHOT_COMMIT__"])E.ck("unchanged render token "+token,raw.split(token).length===2);
 return {schema:"p196.test-discovery.workflow-selector-correction.v1",pairs,selected,checks:E.checks,forward_spans:pairs.reduce((n,p)=>n+p.forward.length,0),inverse_spans:pairs.reduce((n,p)=>n+p.inverse.length,0),original_programs_changed:false,runner_changed:false,publisher_changed:false,methods_changed:false,manifest_changed:false,resource_caps_changed:false,controller_granted:null,actual_python:null};
};
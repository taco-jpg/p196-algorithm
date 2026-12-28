return (function(records){
 const by=Object.fromEntries(records.map(r=>[r.path,r]));
 function body(path){const r=by[path];if(!r)throw Error("Missing complete input "+path);return{raw:r.complete_utf8,identity:r.identity};}
 const H=new Function(body("evidence/hash-helper.js").raw)();
 const verify=new Function(body("evidence/author-checker.js").raw)();
 const names=[
 ["failed_bootstrap","history/failed-bootstrap-9fb.py"],["current_bootstrap","controls/account-and-render.bootstrap.fixed.py"],
 ["failed_workflow","history/failed-workflow-d504.yml"],["workflow",".github/workflows/union-accounting.template.yml"],
 ["old_tests","history/ec986-test_preparation_mode.py"],["current_tests","tests/test_preparation_mode.py"],
 ["old_contract","history/ec986-runtime-contract.json"],["current_contract","runtime-contract.json"],
 ["current_recipe","templates/instantiation.recipe.json"],["current_manifest","source-manifest.json"],
 ["worker_packet","reused/worker.complete-packet.json"],["fixed_data","data/fixed-input.json"],["fixed_plan","data/fixed-plan.json"],
 ["bounds","evidence/inventory-bound.json"],["activation","controls/activation.template.json"]];
 const bodies=Object.fromEntries(names.map(([key,path])=>[key,body(path)]));
 const cp=body("evidence/source-correspondence.json");
 const current=JSON.parse(bodies.current_contract.raw);
 const fileNames=[".github/workflows/union-accounting.template.yml","controls/activation.template.json",
 "templates/bootstrap-source-review.template.json","templates/input-review.template.json",
 "controls/account-and-render.bootstrap.fixed.py","tests/test_preparation_mode.py","runtime-contract.json",
 "templates/instantiation.recipe.json","evidence/inventory-bound.json"];
 return verify({bodies,fixed:current.focused_capture_retention_successor.fixed,
   accepted_workflow:body(".github/workflows/union-accounting.template.yml").identity,
   correspondence:{...cp,value:JSON.parse(cp.raw)},
   active_file_pins:Object.fromEntries(fileNames.map(p=>[p,body(p).identity]))},H);
});

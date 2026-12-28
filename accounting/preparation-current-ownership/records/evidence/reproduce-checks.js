return (function reproduceOwnership(H,packet){
 const R=Object.fromEntries(packet.records.map(r=>[r.path,r]));
 const body=p=>R[p].complete_utf8,record=p=>({raw:body(p),identity:R[p].identity,value:JSON.parse(body(p))});
 const corr=JSON.parse(body("correspondence/current-ownership.json"));
 const before=Object.fromEntries(corr.pairs.slice(1).map(p=>[p.label,JSON.parse(p.before.complete_utf8)]));
 const input={
 before_bootstrap:corr.pairs[0].before.complete_utf8,after_bootstrap:body("controls/account-and-render.bootstrap.fixed.py"),
 correspondence:corr,before_metadata:{contract:before["runtime-contract.json"],recipe:before["templates/instantiation.recipe.json"],manifest:before["source-manifest.json"]},
 after_metadata:{contract:record("runtime-contract.json"),recipe:record("templates/instantiation.recipe.json"),manifest:record("source-manifest.json")},
 fixtures:body("tests/test_preparation_mode.py"),workflow:body(".github/workflows/union-accounting.template.yml"),
 templates:Object.fromEntries(["controls/activation.template.json","templates/bootstrap-source-review.template.json","templates/input-review.template.json"].map(p=>[p,{raw:body(p),identity:R[p].identity}])),
 worker:body("reused/worker.complete-packet.json")
 };
 const evidence=new Function(body("evidence/check-ownership.js"))()(H,input);
 return {qualification:"Pure static reconstruction; no Python, worker, native, original or ref action.",evidence};
});

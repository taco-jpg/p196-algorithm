return function reproduceC51PhysicalBinding(H,records){
 const J=JSON.stringify,checks=[],byPath=new Map(),byGit=new Map();
 const ck=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Error(check);};
 const same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 for(const r of records){
  ck("complete record/"+r.path,typeof r.complete_utf8==="string"&&same(H.pin(r.complete_utf8),r.identity)&&!byPath.has(r.path));
  byPath.set(r.path,r);
  if(byGit.has(r.identity.git_blob))ck("duplicate identity literal/"+r.path,byGit.get(r.identity.git_blob).complete_utf8===r.complete_utf8);
  else byGit.set(r.identity.git_blob,r);
 }
 const raw=path=>{const r=byPath.get(path);if(!r)throw Error("Missing complete record "+path);return r.complete_utf8;};
 const descriptor=JSON.parse(raw("reproduction/binder-inputs.json")),I={};
 for(const[k,p]of Object.entries(descriptor.inputs)){const r=byGit.get(p.git_blob);ck("descriptor complete join/"+k,r&&same(r.identity,p));I[k]=r.complete_utf8;}
 const editor=raw("reproduction/compact-json-editor.js"),binder=raw("reproduction/bind-physical-adoption.js");
 const B=new Function(binder)()(H,new Function(editor)()(H),I),oldBuilder=JSON.parse(raw("verification/builder-result.json"));
 ck("all757 binder checks literal",J(B.checks)===J(oldBuilder.checks)&&B.checks.length===757);
 ck("exact measured fit literal",J(B.measurement)===J(oldBuilder.measurement));
 for(const[name,p]of [["component",B.component],["plan",B.plan],["DATA",B.data],["fit",B.fit]])ck("current output literal/"+name,p.after.complete_utf8===raw("current/"+name+".json"));
 ck("core correspondence literal",J(B.correspondence,null,2)+"\n"===raw("correspondence/core.json"));
 const C=new Function(raw("reproduction/check-binding.js"))()(H,new Function(editor)()(H),I,B,binder,editor);
 ck("all checker and model results literal",J(C,null,2)+"\n"===raw("verification/checker-result.json")&&C.passed===2801&&C.pair_checks.length===60&&C.qualified_JS_models.length===5);
 const md=JSON.parse(raw("reproduction/metadata-inputs.json"));
 const M=new Function(raw("reproduction/bind-metadata.js"))()(H,new Function(editor)()(H),{manifest:raw("predecessor/manifest.json"),recipe:raw("predecessor/recipe.json")},B,md.refs);
 const MR=JSON.parse(raw("verification/metadata-result.json"));
 ck("all74 metadata checks literal",J(M.checks)===J(MR.checks)&&M.checks.length===74);
 ck("manifest literal",M.manifest.after.complete_utf8===raw("current/manifest.json"));
 ck("recipe literal",M.recipe.after.complete_utf8===raw("current/recipe.json"));
 const pairs=[...B.pairs,...M.pairs];
 const complete={schema:"p196.accounting.C51.complete-physical-adoption-correspondence.v1",accepted_predecessor:byPath.get("predecessor/SOURCE.json").identity,binding_guidance:byPath.get("evidence/guidance.json").identity,physical_evidence:B.evidence,pairs,forward_spans:pairs.reduce((n,p)=>n+p.forward.length,0),inverse_spans:pairs.reduce((n,p)=>n+p.inverse.length,0)};
 ck("all six pairs and33spans literal",J(complete,null,2)+"\n"===raw("correspondence/complete.json")&&pairs.length===6&&complete.forward_spans===33&&complete.inverse_spans===33);
 return{schema:"p196.C51.physical-adoption-complete-reproduction.v1",passed:checks.length,failed:0,checks,binder_conditions:757,checker_conditions:2801,additional_pair_conditions:60,metadata_conditions:74,total_recorded_source_conditions:3692,qualified_JS_models:5,all_current_bodies_and_correspondence_literal:true,actual_worker_execution:false,authority:null};
};
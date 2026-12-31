function check(I,H){
 const c=[];const need=(name,ok)=>c.push({name,pass:!!ok});const at=p=>I.files.find(r=>r.path===p).body;const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const f of I.files)need("whole identity "+f.path,eq(H.pin(f.body),f.pin));
 const p=JSON.parse(at("SELECTED_DEPENDENCY_PLAN.json")),b=JSON.parse(at("input/OLD124_PLAN.json")),t=p.targets[0],core=JSON.parse(at("input/core/SELECTED_DEPENDENCY_PLAN.json")).targets[0];
 for(const [m,row]of Object.entries(b.providers)){need("whole124 row "+m,eq(p.providers[m],row));need("whole inherited graph "+m,eq(p.graph[m],b.graph[m]));}
 need("124 inherited/1pending/126nodes",Object.keys(p.providers).length===124&&Object.keys(p.pending_providers).length===1&&Object.keys(p.graph).length===126);
 need("194 project edges",Object.values(p.graph).reduce((s,x)=>s+x.filter(m=>m.startsWith("P196.")).length,0)===194);
 for(const key of Object.keys(core))need("pending core literal "+key,eq(p.pending_providers[core.module][key],core[key]));
 const seen=new Set;function dfs(m){if(seen.has(m))return;seen.add(m);for(const x of p.graph[m]||[])if(x.startsWith("P196."))dfs(x);}dfs(t.module);need("minimal126closure",seen.size===126);
 const src=at("source/P196/Direct196Overflow/BOneSevenSevenEightNineTwelveWidth.lean.txt"),full=at("audits/BOneSevenSevenEightNineTwelveWidthFullAudit.lean.txt"),imp=at("audits/BOneSevenSevenEightNineTwelveWidthImportedAxioms.lean.txt");
 need("source pin",eq(H.pin(src),t.source));need("full pin",eq(H.pin(full),t.audit));need("imported pin",eq(H.pin(imp),t.imported_audit));
 const n="actual_one_seven_seven_eight_nine_twelve_width",i=src.indexOf("theorem "+n+"\n"),j=src.indexOf(" :=",i);need("whole literal public type",full.includes(src.slice(i,j).replace("theorem "+n,"example")+" :="));
 need("no extra age/width assumption",src.includes("(room : 6≤n)")&&!src.includes("(late :"));
 need("uses actual prior history once",(src.match(/:=\n    actual_one_seven_seven_eight_nine_growing_history/g)||[]).length===1);
 need("explicit local-q folding",src.includes("change Admissible K q at ad")&&src.includes("change carry q (K-6)=k at far6")&&src.includes("change carry q 6=0 at low6"));
 need("no bypass",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s/m.test(src));
 const old=JSON.parse(at("input/core/ORIGINAL_SIX_CELL_PROFILES.json")).rows.filter(r=>r.v===12);need("eight retained boundary rows",old.length===8);
 for(let a=0;a<old.length;a++){const r=old[a];for(let k=6;k<=10;k++)need("reflection "+a+"/"+k,r.source[k-6]!==r.source[5]);need("odd center "+a,r.source[5]%2===1);need("width12 same carry conflict "+a,r.low[6]===0&&r.far[6]===1);}
 const data=JSON.parse(at("arithmetic/ACTUAL_FULL_SYMMETRIC_MODELS.json")),models=new Function(at("arithmetic/check_full_symmetric_models.js"))();
 need("new full models reproduce exactly",eq(models,data.models)&&models.length===40);
 for(let i=0;i<models.length;i++){const r=models[i];need("model admissible "+i,r.S.length===13&&r.S[0]>0&&r.S.every((v,j)=>v<=18&&v===r.S[12-j])&&r.S[6]%2===0);need("model G/NG SAME ports "+i,r.stepS.overflow===1&&r.stepR.overflow===0&&r.stepS.carry[6]===0&&r.stepS.carry[7]===1&&r.stepR.carry[5]===0&&r.stepR.carry[6]===1&&r.stepR.carry[8]===0);need("model exact successive heads "+i,eq(r.R.slice(0,6),[1,7,7,8,9,12])&&eq(r.P.slice(0,6),[2,14,14,17,9,4]));}
 need("24 current59101599 models retained",models.filter(r=>r.root59101599).length===24);
 need("no actual orbit occurrence claim",data.actual_orbit_claim===false);
 return {schema:"p196-width-author-result-v1",status:c.every(x=>x.pass)?"PASS_SOURCE_METADATA_AND_BOUNDED_MODEL_ONLY":"AUTHOR_CHECK_FAILURE",passed:c.filter(x=>x.pass).length,failed:c.filter(x=>!x.pass).length,checks:c,native_actions:0,accepted_proof_replay:0,object_reads:0,python_execution:false,lean_execution:false};
}
return check;

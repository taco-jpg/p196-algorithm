function validateNative655FinalBindings(ctx,H) {
 const checks=[],ck=(label,ok)=>checks.push({label,pass:!!ok});
 const {texts,rows,oldRows,construction,plan,runtimeManifest,providerRows}=ctx;
 const by=new Map(rows.map(r=>[r.path,r])),oldBy=new Map(oldRows.map(r=>[r.path,r])),pby=new Map(providerRows.map(r=>[r.path,r]));
 ck("All current control paths unique",by.size===rows.length);
 for(const r of rows){if(typeof texts[r.path]==="string"){const id=H.id(texts[r.path]);ck("Current full text "+r.path,["bytes","sha256","git_blob"].every(k=>id[k]===r[k])&&r.mode==="100644"&&r.type==="blob");}else{const pfx="author_evidence/native654_complete_predecessor/",p=r.path.startsWith(pfx)?r.path.slice(pfx.length):r.path,o=oldBy.get(p);ck("Actual654 reuse route "+r.path,!!o&&["bytes","sha256","git_blob","mode","type"].every(k=>o[k]===r[k]));}}
 for(const o of oldRows){const direct=by.get(o.path),kept=direct?.git_blob===o.git_blob?direct:by.get("author_evidence/native654_complete_predecessor/"+o.path);ck("Whole1289 inverse "+o.path,!!kept&&["bytes","sha256","git_blob","mode","type"].every(k=>kept[k]===o[k]));}
 const man=JSON.parse(texts["MANIFEST.json"]),binding=JSON.parse(texts["BINDING.json"]);
 ck("Global manifest self exclusions",man.files.length===rows.length-2&&!man.files.some(r=>["MANIFEST.json","BINDING.json"].includes(r.path)));
 for(const r of man.files){const a=by.get(r.path);ck("Global manifest "+r.path,!!a&&["bytes","sha256","git_blob","mode","type"].every(k=>r[k]===a[k]));}
 ck("Outer binding self exclusion",binding.files.length===rows.length-1&&!binding.files.some(r=>r.path==="BINDING.json"));
 for(const r of binding.files){const a=by.get(r.path);ck("Outer binding "+r.path,!!a&&["bytes","sha256","git_blob","mode","type"].every(k=>r[k]===a[k]));}
 const oldRuntime=new Set(ctx.oldRuntimeManifest.files.map(r=>r.path));
 for(const r of runtimeManifest.files){const a=by.get(r.path);ck("Runtime input "+r.path,!!a&&["bytes","sha256","git_blob"].every(k=>r[k]===a[k]));oldRuntime.delete(r.path);}
 ck("All prior runtime paths still pinned",oldRuntime.size===0);
 ck("Six literal Python AST inputs",JSON.stringify(runtimeManifest.python_asts)===JSON.stringify(ctx.oldRuntimeManifest.python_asts));
 ck("Exactly current provider input manifest",JSON.stringify(runtimeManifest.provider_input_manifests)===JSON.stringify(["provider_inputs/original652.json"]));
 const pv=plan.providers[0],pi=JSON.parse(texts[pv.input_manifest_file]);
 ck("Exactly original652 selected367 provider",plan.providers.length===1&&pv.id==="original652"&&pv.pairs===367);
 ck("Current provider input wrapper hash",H.id(texts[pv.input_manifest_file]).sha256===pv.input_manifest_sha256);
 ck("Provider rows unique",pby.size===providerRows.length);
 for(const r of pi.files){const a=pby.get(r.path);ck("Executable provider input "+r.path,!!a&&["bytes","sha256","git_blob"].every(k=>r[k]===a[k]));}
 ck("Raw logs excluded from provider executable inputs",pi.raw_original_logs_excluded===true&&pi.files.every(r=>!/original\.log|console\.log|raw_original/i.test(r.path)));
 const cp="research/checkpoints/ffba-left-tail-verified52/native655-middle-fifteen-runtime-controls-20261223",pp="research/checkpoints/ffba-left-tail-verified52/original652-selected367-byte-provider-20261223",wp=".github/workflows/ffba-middle-fifteen-native655.yml";
 ck("All construction destinations unique",new Set(construction.entries.map(r=>r.path)).size===construction.entries.length);
 ck("Exact construction section count",construction.entries.length===rows.length+providerRows.length+1);
 for(const e of construction.entries){if(e.section==="controls"){const r=by.get(e.relative_path);ck("Control destination "+e.path,e.path===cp+"/"+e.relative_path&&!!r&&["bytes","sha256","git_blob","mode","type"].every(k=>e[k]===r[k]));}else if(e.section==="provider"){const r=pby.get(e.relative_path);ck("Provider destination "+e.path,e.path===pp+"/"+e.relative_path&&!!r&&["bytes","sha256","git_blob","mode","type"].every(k=>e[k]===r[k]));}else{const id=H.id(texts["workflow.template.yml.txt"]);ck("Sole workflow destination",e.section==="workflow"&&e.path===wp&&["bytes","sha256","git_blob"].every(k=>e[k]===id[k]));}}
 const ph=H.id(texts["target_plan.json"]).sha256,mh=H.id(texts["controls_manifest.json"]).sha256;
 for(const p of ["run_new_targets.py","restore_runtime36.py"])ck("Exact reviewed655 template "+p,texts[p]===ctx.templates[p].replace("__NATIVE655_PLAN_SHA_PENDING_FINAL_BINDINGS__",ph));
 ck("Preflight exact reviewed655 template",texts["validate_static.py"]===ctx.templates["validate_static.py"]);
 ck("Workflow exact reviewed655 template",texts["workflow.template.yml.txt"]===ctx.templates["workflow.template.yml.txt"].replace("__NATIVE655_MANIFEST_SHA_PENDING_FINAL_BINDINGS__",mh));
 ck("Root2092 full current control peer adopted",plan.current_control_logic_review.checks_adopted_not_rerun===2092&&plan.current_control_logic_review.report.git_blob==="7a9f53033a65a40282335620b8113aab3ed1a21a");
 ck("Final plan in both runtime controls",["run_new_targets.py","restore_runtime36.py"].every(p=>texts[p].includes('PLAN_SHA = "'+ph+'"')));
 ck("Final manifest in exact workflow",texts["workflow.template.yml.txt"].includes("--manifest-sha "+mh));
 ck("Root169 immutable base",construction.base_commit==="dc55467e98afba21fce0177d9244c69000b53e91"&&construction.base_tree==="6d200f0fbd2f7e8f0645a474c657723a90238779");
 return {schema:"p196-native655-final-binding-validation/v1",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},checks,subject_executions:0,candidate_actions:0,ref_actions:0};
}
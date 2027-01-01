function reproduceHistoryContinuation(context,texts,hash){
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 function full(pin){const s=texts[pin.git_blob];if(typeof s!=="string"||!eq(hash(s),pin))throw Error("Complete exact text missing "+pin.git_blob);return s;}
 const text=k=>full(context.pins[k]),json=k=>JSON.parse(text(k)),evaluate=k=>Function("return ("+text(k)+")")();
 const catalog=json("catalog"),providers=json("providers"),manifest=json("manifest"),baseManifest=json("baseManifest"),policy=json("policy"),copyPolicy=json("copyPolicy");
 const renderer=Function(text("renderer")+";return renderOriginal196HistoryDomainClosureAuthority;")(),typedChecker=Function(text("typedChecker")+";return checkHistoryContinuationTypedAuthority;")();
 const typed=typedChecker(manifest,catalog,providers,renderer,hash);
 const coreInput={base:text("base"),controller:text("controller"),delta:json("delta"),mixedBasis:text("mixedBasis"),helper:text("helper"),copyValidator:text("copyValidator"),providers,originalProviders:json("originalProviders"),catalog,copyPolicy,copyPolicyText:text("copyPolicy"),baseManifest,manifest,policy,catalogText:text("catalog"),providerText:text("providers"),originalCatalog:json("originalCatalog"),budget:json("budget"),baseBudget:json("baseBudget"),typed};
 const core=evaluate("coreChecker")(coreInput,hash);if(core.failures!==0||core.checks!==context.expected.core_comparisons)throw Error("Core result differs");
 const generated=evaluate("budgetGenerator")(context.pins.controller,coreInput.baseBudget,providers,catalog,policy,copyPolicy,baseManifest.audit_probe);if(!eq(generated,coreInput.budget))throw Error("Budget generation differs");
 const pi={policy:copyPolicy,policy_identity:context.pins.copyPolicy,providers,texts:Object.fromEntries(Object.values(copyPolicy.pins).map(p=>[p.git_blob,full(p)])),pinned_runtime:baseManifest.runtime,pinned_checker:baseManifest.checker,pinned_limits:baseManifest.limits};
 const pa=evaluate("copyAuditor"),copy=pa(pi,hash);if(copy.failures.length||copy.checks!==context.expected.copy_comparisons)throw Error("Copy authority differs");
 const copyNegative=[];
 for(const f of json("copyNegatives").fixtures){const v={...pi,texts:{...pi.texts}},pin=copyPolicy.pins[f.role],r=JSON.parse(v.texts[pin.git_blob]);let o=r;for(const k of f.path.slice(0,-1))o=o[k];o[f.path.at(-1)]=f.value;v.texts[pin.git_blob]=JSON.stringify(r,null,2)+"\n";const q=pa(v,hash),semantic=q.failures.filter(x=>!x.name.startsWith("full identity"));if(!semantic.some(x=>x.name===f.expect||x.name.includes(f.expect)))throw Error("Copy negative accepted "+f.label);copyNegative.push({label:f.label,rejected:true,semantic_failures:semantic.map(x=>x.name)});}
 const ht={},hv={};for(const[n,p]of Object.entries(policy.pins)){ht[n]=full(p);hv[n]=n==="original_controller"?ht[n]:JSON.parse(ht[n]);}
 const hi={policy,catalog,providers,catalogText:text("catalog"),providerText:text("providers"),texts:ht,values:hv,helper:text("helper"),priorHelper:text("priorHelper"),copyValidated:true,excludedSources:manifest.excluded_prior_source_ids};
 const ha=evaluate("helperAuditor"),helper=ha(hi,hash);if(helper.failed.length||helper.comparisons!==context.expected.helper_comparisons)throw Error("Original zero helper differs");
 const helperNegative=[];
 for(const f of json("helperNegatives").fixtures){const v=JSON.parse(JSON.stringify(hi));let p=v;for(const k of f.path.slice(0,-1))p=p[k];p[f.path.at(-1)]=f.value;let r;try{r=ha(v,hash);}catch(e){r={failed:[{label:String(e.message)}]};}if(!r.failed.length)throw Error("Zero helper negative accepted "+f.label);helperNegative.push({label:f.label,rejected:true,failed_labels:r.failed.map(x=>x.label)});}
 const hd=json("helperDelta"),positions=[];let s=hi.priorHelper;
 for(const f of hd.spans){const p=s.indexOf(f.before);if(p<0||s.split(f.before).length!==2||hash(s.slice(0,p)).bytes!==f.stage_start_utf8||!eq(hash(f.before),f.before_identity)||!eq(hash(f.after),f.after_identity))throw Error("Helper span differs");positions.push(p);s=s.slice(0,p)+f.after+s.slice(p+f.before.length);}
 if(s!==hi.helper)throw Error("Helper forward differs");
 for(let i=hd.spans.length-1;i>=0;i--){const f=hd.spans[i],p=positions[i];if(s.slice(p,p+f.after.length)!==f.after)throw Error("Helper inverse span differs");s=s.slice(0,p)+f.before+s.slice(p+f.after.length);}
 if(s!==hi.priorHelper)throw Error("Helper inverse differs");
 const totals={comparisons:core.checks+copy.checks+helper.comparisons,negatives:typed.negative.length+copyNegative.length+helperNegative.length};
 if(totals.comparisons!==context.expected.total_comparisons||totals.negatives!==context.expected.total_negatives)throw Error("Final totals differ");
 return{schema:"ORIGINAL196_HISTORY_DOMAIN_CLOSURE_REPRODUCED_VALIDATION_V1",status:"ALL_STATIC_CHECKS_PASS",totals,core,copy,helper,typed,copyNegative,helperNegative,helper_delta:{spans:hd.spans.length,forward:true,inverse:true},no_native_execution:true,no_external_tool_calls:true};
}
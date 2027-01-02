function runWeightedMixedStaticReview(texts,context,identityOf){
 const memo=new Map(),hash=s=>{if(!memo.has(s))memo.set(s,identityOf(s));return memo.get(s);};
 const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const get=pin=>{const text=texts[pin.git_blob];if(typeof text!=="string"||!same(hash(text),pin))throw Error("Missing or changed complete text "+pin.git_blob);return text;};
 const ctx={};for(const[k,b]of Object.entries(context.bindings)){const text=get(b.pin);ctx[k]=b.parse==="json"?JSON.parse(text):text;}
 ctx.evidenceTexts={};const values={};for(const[k,p]of Object.entries(context.evidenceTexts)){ctx.evidenceTexts[k]=get(p);if(k!=="original_controller")values[k]=JSON.parse(ctx.evidenceTexts[k]);}
 const core=Function("return "+get(context.checker))()(ctx,hash);
 const declarations=t=>{const a=[...t.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[(:]/gm)];return Object.fromEntries(a.map((v,i)=>[v[1],t.slice(v.index,i+1<a.length?a[i+1].index:t.length)]));};
 const helper=Function("return "+get(context.helper_auditor))()({policy:ctx.policy,values,texts:ctx.evidenceTexts,catalog:ctx.catalog,catalogText:ctx.catalogText,helper:ctx.helper,priorDefinitions:declarations(ctx.oldMixed)},hash);
 const render=Function(get(context.typed_renderer)+";return renderOriginal196RepairedCorrelatedContinuationAuthority;")();
 const check=Function(get(context.typed_checker)+";return checkWeightedContinuationTypedAuthority;")();
 const typed=check(ctx.manifest,ctx.catalog,ctx.providers,render,hash);
 if(core.failed.length||helper.failed.length||core.comparisons!==context.expected.core||helper.comparisons!==context.expected.helper||typed.negative.length!==context.expected.typed_negatives||typed.negative.some(x=>!x.rejected))throw Error("Static weighted mixed review mismatch");
 return{core,helper,typed,total_recomputed:core.comparisons+helper.comparisons,native_processes:0,repository_mutations:0};
}

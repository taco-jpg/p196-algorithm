function replayCausalFour(bank,ctx,identityOf){
 const Hcache=new Map(),H=s=>{if(!Hcache.has(s))Hcache.set(s,identityOf(s));return Hcache.get(s);},J=x=>JSON.stringify(x,null,2)+"\n";
 const get=p=>{const sha=typeof p==="string"?p:p.git_blob,t=bank[sha];if(typeof t!=="string")throw Error("Missing complete text "+sha);const h=H(t);if(h.git_blob!==sha||(typeof p==="object"&&(h.bytes!==p.bytes||h.sha256!==p.sha256)))throw Error("Text identity "+sha);return t;};
 const evalFn=(pin,name)=>Function(get(pin)+";return "+name)();
 const L=ctx.current_files,raw=Object.fromEntries(Object.entries(ctx.initializer_input_ids).map(([n,s])=>{const text=get(s);return[n,{text,identity:H(text)}];}));
 const a=evalFn(L["DATA_BUILDER.js"],"assembleCausalFourData")(raw,ctx.comment_peer,H);
 if(J(a.catalog)!==get(L["SOURCE_CATALOG.json"])||a.built.code!==get(L["controller.py"])||J(a.delta)!==get(L["CONTROLLER_DELTA.json"])||a.renderer!==get(L["render_root_authority.js"]))throw Error("Full current reconstruction");
 const code=a.built.code,marker="MOD11_COPY_POLICY = json.loads(r'''",b=code.indexOf(marker),e=code.indexOf("''')",b+marker.length),policy=JSON.parse(code.slice(b+marker.length,e));
 const B=evalFn(L["BUDGET_GENERATOR.js"],"buildCausalFourFiniteBudget")(L["controller.py"],a.providers,a.catalog,policy);
 if(J(B)!==get(L["FINITE_BUDGET.json"]))throw Error("Finite budget replay");
 const x={a,base:raw.base.text,history:raw.history.text,oldP:JSON.parse(get(ctx.base_provider_catalog)),historyP:JSON.parse(get(ctx.history_provider_catalog)),M:JSON.parse(get(L["MANIFEST.json"])),B,baseM:JSON.parse(get(ctx.base_manifest)),mod11Texts:Object.fromEntries(Object.entries(ctx.mod11_original_inputs).map(([n,p])=>[n,get(p)])),oldComment:JSON.parse(raw.oldCatalog.text).sources[0].full_source_utf8};
 const checks=evalFn(L["AUTHOR_CHECKER.js"],"checkCausalFourCore")(x,H);
 if(checks.status!=="ALL_STATIC_CHECKS_PASS"||checks.comparison_count!==ctx.expected_comparisons||J(checks)!==get(L["AUTHOR_CHECKS.json"]))throw Error("Author comparison replay");
 const render=evalFn(L["render_root_authority.js"],"renderOriginal196CausalAncestryCurrent12Authority"),typed=evalFn(L["TYPED_FIXTURE_CHECKER.js"],"checkCausalFourCurrent12TypedAuthority")(x.M,a.catalog,a.providers,render,H);
 if(typed.negative.length!==ctx.expected_typed_rejections||J(typed)!==get(L["TYPED_FIXTURES.json"]))throw Error("Typed fixture replay");
 return{status:"EXACT_STATIC_REPLAY_PASS",comparisons:checks.comparison_count,typed_rejections:typed.negative.length,outcomes:B.outcome_masks.length,stage_patterns:B.stage_patterns.length,normal_GETs:B.normal_all_PASS_GETs,maximum_GETs:B.conservative_all_entered_GETs,native_processes:0,connector_mutations:0};
}

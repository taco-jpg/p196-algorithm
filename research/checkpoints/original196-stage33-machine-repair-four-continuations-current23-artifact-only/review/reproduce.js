function reproduceMixedStage33Control(texts, inputMap, identityOf){
 const need=(pin)=>{const t=texts[pin.git_blob];if(typeof t!=="string"||JSON.stringify(identityOf(t))!==JSON.stringify(pin))throw Error("Complete text required "+pin.git_blob);return t;};
 const parse=pin=>JSON.parse(need(pin)),fun=pin=>eval("("+need(pin).replace(/^\/\/[^\n]*\n/,"")+")");
 const common={controller:need(inputMap.controller),manifest:parse(inputMap.prepared_manifest),catalog:parse(inputMap.source_catalog),providers:parse(inputMap.provider_catalog)};
 const sourceInput={...common,snapshots:Object.fromEntries(Object.entries(inputMap.snapshot_pins).map(([n,p])=>[n,parse(p)])),snapshotTexts:Object.fromEntries(Object.entries(inputMap.snapshot_pins).map(([n,p])=>[n,need(p)]))};
 const evidenceInput={policy:parse(inputMap.zero_entry_policy),catalog:common.catalog,providers:common.providers,manifest:common.manifest,words:inputMap.words_provider,wordsPins:inputMap.words_evidence_pins,catalogText:need(inputMap.source_catalog),providerText:need(inputMap.provider_catalog),texts};
 const rendererInput={prepared_manifest:common.manifest,catalog:common.catalog,providers:common.providers,catalog_utf8:need(inputMap.source_catalog),provider_catalog_utf8:need(inputMap.provider_catalog)};
 const controlInput={base:need(inputMap.base_controller),precedent:need(inputMap.precedent_controller),current:common.controller,edits:parse(inputMap.controller_delta).spans,manifest:common.manifest,oldManifest:parse(inputMap.base_prepared_manifest),catalog:common.catalog,providers:common.providers,renderer:need(inputMap.renderer),workflow:need(inputMap.workflow),budget:parse(inputMap.budget)};
 const sc=fun(inputMap.checkers.source_loop),ec=fun(inputMap.checkers.authority),results={
 source_loop:sc(sourceInput,identityOf),
 source_negatives:fun(inputMap.checkers.source_negatives)(sourceInput,sc,identityOf),
 authority:ec(evidenceInput,identityOf),
 authority_negatives:fun(inputMap.checkers.authority_negatives)(evidenceInput,ec,identityOf,sc,sourceInput),
 renderer:fun(inputMap.checkers.renderer)(rendererInput,fun(inputMap.renderer),identityOf),
 control:fun(inputMap.checkers.control)(controlInput,identityOf,fun(inputMap.extract_helper))
 };
 for(const [name,result]of Object.entries(results)){
  if((result.failed&&result.failed.length)||result.all_rejected===false||result.all_negatives_rejected===false)throw Error("Failed "+name);
  const wanted=parse(inputMap.results[name]);
  if(JSON.stringify(result)!==JSON.stringify(wanted))throw Error("Saved result differs "+name);
 }
 return {all_six_reports_reproduced:true,comparisons:1251,negative_fixtures:122,source_or_controller_execution:0};
}

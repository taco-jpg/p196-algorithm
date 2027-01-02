function current8RepairNegativeChecks(base,H,check,fixtureFactory) {
 const cases=[
 ["stale current7 uploader",x=>x.controller=x.controller.replace('name = "'+x.namespace.slug+'-"','name = "original196-prebadge-fixed-correlation-three-source-current7-artifact-only-"')],
 ["stale failed-current8 uploader",x=>x.controller=x.controller.replace('name = "'+x.namespace.slug+'-"','name = "original196-prebadge-geometry-observation-two-source-current8-continuation01-artifact-only-"')],
 ["stale strict renderer prefix",x=>x.renderer=x.renderer.replace('artifact.name==="'+x.namespace.slug+'-"','artifact.name==="original196-prebadge-geometry-observation-two-source-current8-continuation01-artifact-only-"')],
 ["stale fallback prefix",x=>x.workflow=x.workflow.replace("name: "+x.namespace.slug+"-","name: old-current8-")],
 ["stale temporary ROOT",x=>x.controller=x.controller.replace('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+x.namespace.slug+'-"','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("old-current8-"')],
 ["stale owner marker",x=>x.controller=x.controller.replace('CLAIM_MARKER = "'+x.namespace.marker+'"','CLAIM_MARKER = "OLD_MARKER"')],
 ["wrong live admission delimiter",x=>x.controller=x.controller.replace('ROOT_ADMISSION_BEGIN = "<!-- '+x.namespace.admission+' -->"','ROOT_ADMISSION_BEGIN = "<!-- OLD_ADMISSION -->"')],
 ["historical original workflow rewritten",x=>x.controller=x.controller.replace('"original_workflow_path": ".github/workflows/original196-prebadge-fixed-correlation-three-source-current7-artifact-only.yml"','"original_workflow_path": ".github/workflows/changed-history.yml"')],
 ["extended finite wait",x=>x.controller=x.controller.replace("time.monotonic() + 600","time.monotonic() + 601")],
 ["source catalogue substituted",x=>{const m=JSON.parse(x.manifest);m.source_catalog.git_blob="0".repeat(40);x.manifest=JSON.stringify(m,null,2)+"\n";}],
 ["provider catalogue substituted",x=>{const m=JSON.parse(x.manifest);m.provider_catalog.git_blob="0".repeat(40);x.manifest=JSON.stringify(m,null,2)+"\n";}],
 ["environment evidence replaces original e24 authority",x=>{const m=JSON.parse(x.manifest);m.zero_entry_continuation_policy.pins.adoption=H(x.zero_adoption);x.manifest=JSON.stringify(m,null,2)+"\n";}],
 ["environment target entered",x=>{const s=JSON.parse(x.zero_summary);s.targets[0].invocations=1;x.zero_summary=JSON.stringify(s,null,2)+"\n";}],
 ["environment current claim falsely present",x=>{const s=JSON.parse(x.zero_summary);s.root_bindings={unexpected:true};x.zero_summary=JSON.stringify(s,null,2)+"\n";}],
 ["environment statuses conflated",x=>{const s=JSON.parse(x.zero_summary);s.targets[0].status="UNENTERED_BLOCKED";x.zero_summary=JSON.stringify(s,null,2)+"\n";}],
 ["numeric budget increased",x=>{const b=JSON.parse(x.budget);b.limits.per_process_seconds=1201;x.budget=JSON.stringify(b,null,2)+"\n";}],
 ["c056 uploader stale prefix",x=>x.L33_controller=x.L33_controller.replace('name = "original196-stage33-literal-entry-one-source-current4-artifact-only-"','name = "old-current26-"')],
 ["c056 fallback stale prefix",x=>x.L33_workflow=x.L33_workflow.replace("name: original196-stage33-literal-entry-one-source-current4-artifact-only-","name: old-current26-")]
 ];
 const results=cases.map(([name,mutate])=>{const x={...base};mutate(x);let failed=false;try{failed=check(x,H).failures.length>0;}catch(e){failed=true;}return{name,rejected:failed};});
 const render=Function(base.renderer+";return renderOriginal196PrebadgeGeometryObservationCurrent8Authority;")();
 const fixture=fixtureFactory({prepared_manifest:JSON.parse(base.manifest),catalog:JSON.parse(base.catalog),catalog_utf8:base.catalog,providers:JSON.parse(base.providers),provider_catalog_utf8:base.providers,stem:base.namespace.slug},H);
 for(const field of["probe","context"]){
  const suffix=field==="probe"?"audit-probe":"initial-context-metadata";
  for(const stem of["original196-prebadge-fixed-correlation-three-source-current7-artifact-only","original196-prebadge-geometry-observation-two-source-current8-continuation01-artifact-only"]){
   const x=JSON.parse(JSON.stringify(fixture));x[field].name=stem+"-"+fixture.run.id+"-"+suffix;
   let rejected=false;try{render(x,H);}catch(e){rejected=true;}results.push({name:field+" rejects stale "+stem,rejected});
  }
 }
 return{schema:"CURRENT8_ENVIRONMENT_REPAIR_NEGATIVES_V1",negative_count:results.length,all_rejected:results.every(r=>r.rejected),cases:results,synthetic_static_only:true,Python_executed:false,native_actions:0};
}

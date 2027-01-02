function buildCurrent8EnvironmentRepair(inputs,H) {
 const ns={slug:"original196-prebadge-geometry-observation-two-source-current8-environment-repair01-artifact-only",prefix:"research/checkpoints/original196-prebadge-geometry-observation-two-source-current8-environment-repair01-artifact-only",owner:8297535583,marker:"ORIGINAL196_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_ENVIRONMENT_REPAIR01_HOSTED_RESERVED",admission:"FFBA_ROOT_PREBADGE_CURRENT8_ENVIRONMENT_REPAIR01_ADMISSIONS_V1",job:"Original196 Geometry and Observation current8 environment repair01 artifact-only"};
 const oldSlug="original196-prebadge-geometry-observation-two-source-current8-continuation01-artifact-only";
 const historicalSlug="original196-prebadge-fixed-correlation-three-source-current7-artifact-only";
 const oldMarker="ORIGINAL196_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_CONTINUATION01_HOSTED_RESERVED";
 const oldAdmission="FFBA_ROOT_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_ADMISSIONS_V1";
 const oldJob="Original196 fresh Geometry and held Observation current8 artifact-only";
 const spans=[];
 function replaceExactly(text,before,after,name) {
  if(text.split(before).length!==2)throw Error(name+": exact unique predecessor required");
  spans.push({name,before,after});
  return text.replace(before,after);
 }
 let controller=inputs.controller;
 for(const [name,before,after]of [
  ["live bundle prefix",'PREFIX = "research/checkpoints/'+oldSlug+'"','PREFIX = "'+ns.prefix+'"'],
  ["live temporary root",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldSlug+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+ns.slug+'-" + RUN)'],
  ["live owner reservation marker",'CLAIM_MARKER = "'+oldMarker+'"','CLAIM_MARKER = "'+ns.marker+'"'],
  ["live admission begin",'ROOT_ADMISSION_BEGIN = "<!-- '+oldAdmission+' -->"','ROOT_ADMISSION_BEGIN = "<!-- '+ns.admission+' -->"'],
  ["live admission end",'ROOT_ADMISSION_END = "<!-- /'+oldAdmission+' -->"','ROOT_ADMISSION_END = "<!-- /'+ns.admission+' -->"'],
  ["live artifact uploader namespace",'    name = "'+historicalSlug+'-" + RUN + "-" + label','    name = "'+ns.slug+'-" + RUN + "-" + label']
 ])controller=replaceExactly(controller,before,after,name);
 const controllerSpans=spans.splice(0);
 let inverse=controller;for(const s of [...controllerSpans].reverse()){if(inverse.split(s.after).length!==2)throw Error("nonunique inverse");inverse=inverse.replace(s.after,s.before);}
 if(inverse!==inputs.controller)throw Error("controller inverse differs");
 let renderer=inputs.renderer;
 for(const [name,before,after]of [
  ["typed artifact prefix", 'artifact.name==="'+oldSlug+'-"+String(run.id)+"-"+suffix','artifact.name==="'+ns.slug+'-"+String(run.id)+"-"+suffix'],
  ["typed admission begin","<!-- "+oldAdmission+" -->","<!-- "+ns.admission+" -->"],
  ["typed admission end","<!-- /"+oldAdmission+" -->","<!-- /"+ns.admission+" -->"]
 ])renderer=replaceExactly(renderer,before,after,name);
 const rendererSpans=spans.splice(0);
 let workflow=inputs.workflow.split(oldSlug).join(ns.slug).split(oldJob).join(ns.job);
 if(workflow===inputs.workflow||workflow.includes(oldSlug)||workflow.includes(oldJob))throw Error("workflow namespace replacement failed");
 return {namespace:ns,controller,renderer,workflow,controller_delta:{schema:"CURRENT8_ENVIRONMENT_REPAIR_EXACT_CONTROLLER_DELTA_V1",basis:H(inputs.controller),successor:H(controller),spans:controllerSpans,forward_inverse_exact:true,original_binding_policy_unchanged:true,source_provider_helper_bytes_unchanged:true,namespace_only_except_measured_live_uploader_correction:true},renderer_delta:{schema:"CURRENT8_ENVIRONMENT_REPAIR_EXACT_RENDERER_DELTA_V1",basis:H(inputs.renderer),successor:H(renderer),spans:rendererSpans,admission_schema_unchanged:oldAdmission},workflow_delta:{basis:H(inputs.workflow),successor:H(workflow),replacements:[{before:oldSlug,after:ns.slug,occurrences:inputs.workflow.split(oldSlug).length-1},{before:oldJob,after:ns.job,occurrences:inputs.workflow.split(oldJob).length-1}],all_other_bytes_literal:true}};
}

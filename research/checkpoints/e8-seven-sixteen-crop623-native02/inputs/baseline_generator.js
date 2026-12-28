function generateLeading716(config, baseline, G) {
  const clone = x => JSON.parse(JSON.stringify(x));
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const groups = [];
  function replaceGroups(role, text, items) {
    for (const item of items) {
      if (!item.before || item.before === item.after) throw Error("invalid literal group " + item.name);
      const offsets = []; let cursor = 0;
      while ((cursor = text.indexOf(item.before, cursor)) >= 0) { offsets.push(cursor); cursor += item.before.length; }
      if (!offsets.length) throw Error("missing literal " + item.name);
      groups.push({role, ...item, count: offsets.length, offsets_utf16_before_group: offsets});
      text = text.split(item.before).join(item.after);
    }
    return text;
  }
  const wrapper = replaceGroups("wrapper", baseline.wrapper, config.wrapper_groups);
  const wrapperPin = G.textPin(wrapper);
  const outer = clone(JSON.parse(baseline.outer));
  outer.branch = config.branch; outer.workflow_path = config.workflow;
  outer.schema = config.schema_current; outer.cohort_id = config.cohort_id;
  outer.wrapper = {path: config.ci + "/run_native.py", sha256: wrapperPin.sha256, bytes: wrapperPin.bytes};
  const oldCI = "research/ci/e8_prefix_clock_crop623_native01_v1";
  for (const helper of Object.values(outer.helpers)) if (helper.path.startsWith(oldCI + "/")) helper.path = config.ci + helper.path.slice(oldCI.length);
  Object.assign(outer.proof, clone(config.proof_updates));
  Object.assign(outer.scope, clone(config.scope_updates));
  const outerText = json(outer), outerPin = G.textPin(outerText);
  const workflow = replaceGroups("workflow", baseline.workflow, [
    {name:"workflow title",before:"E8 PrefixClock single endpoint on admitted Crop623 strict verification",after:"E8 Leading7/16 two endpoints on admitted Crop623 strict verification"},
    {name:"branch workflow and output identity",before:"prefix-clock-crop623",after:"seven-sixteen-crop623"},
    {name:"current control directory",before:"e8_prefix_clock_crop623_native01_v1",after:"e8_seven_sixteen_crop623_native01_v1"},
    {name:"exact source bundle alias",before:"prefix_clock_crop623_source.bundle",after:"seven_sixteen_crop623_source.bundle"},
    {name:"strict gate stage description",before:"One PrefixClock endpoint through the unchanged strict gate",after:"Two Leading7/16 endpoints through the unchanged strict gate"},
    {name:"current outer plan hash",before:G.textPin(baseline.outer).sha256,after:outerPin.sha256},
    {name:"current wrapper hash",before:G.textPin(baseline.wrapper).sha256,after:wrapperPin.sha256},
    {name:"current wrapper byte count",before:"plan['wrapper']['bytes']=="+G.textPin(baseline.wrapper).bytes,after:"plan['wrapper']['bytes']=="+wrapperPin.bytes}
  ].filter(x=>x.before!==x.after));
  const beforeOuter = JSON.parse(baseline.outer);
  const jsonGroups=[];
  function diff(a,b,path) {
    if(JSON.stringify(a)===JSON.stringify(b))return;
    if(a && b && typeof a==="object" && typeof b==="object" && !Array.isArray(a) && !Array.isArray(b) && JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b))) {
      for(const k of Object.keys(a))diff(a[k],b[k],path.concat(k));
    } else jsonGroups.push({path,before:clone(a),after:clone(b)});
  }
  diff(beforeOuter,outer,[]);
  const inverse={schema:"p196.e8.leading716.native01.exact-inverses.v1",text_groups:groups,json_groups:jsonGroups,
    baseline:{wrapper:G.textPin(baseline.wrapper),outer:G.textPin(baseline.outer),workflow:G.textPin(baseline.workflow)},
    current:{wrapper:wrapperPin,outer:outerPin,workflow:G.textPin(workflow)},serialization:"JSON.stringify(value,null,2)+LF"};
  return {wrapper,outer:outerText,workflow,inverse};
}

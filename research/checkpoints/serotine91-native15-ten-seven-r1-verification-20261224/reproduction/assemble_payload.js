function assembleNative15Payload(H,base,built,oldRawByPath,oldSources,sourceSpec,oldSpec,extras) {
  const files = Object.assign({}, built.files), checks = [], baselineMap = [], oldSourceMap = [];
  const need = (ok,name) => { if(!ok) throw Error(name); checks.push(name); };
  const pin = raw => H.pinText(raw), serial = x => JSON.stringify(x,null,2)+"\n";
  const add = (path,raw) => { need(typeof raw==="string","Exact text supplied: "+path); need(!Object.hasOwn(files,path)||files[path]===raw,"No conflicting payload path: "+path); files[path]=raw; };
  need(Object.keys(oldRawByPath).length===216 && Object.keys(oldSpec.evidence).length===216,"Exactly216 original evidence bodies");
  for(const [path,descriptor] of Object.entries(oldSpec.evidence)) {
    const raw=oldRawByPath[path],actual=pin(raw);
    need(actual.bytes===descriptor.bytes&&actual.sha256===descriptor.sha256&&actual.git_blob===descriptor.git_blob,"Exact original evidence: "+path);
    add(path,raw);
  }
  for(let index=0;index<oldSpec.semantic_order.length;index++) {
    const module=oldSpec.semantic_order[index],raw=oldSources[module].raw,expected=oldSpec.materials[module].material[".lean"],actual=pin(raw);
    need(actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===expected.git_blob,"Exact copied-source context: "+module);
    const path="accepted-source-context/"+String(index).padStart(2,"0")+"-"+module.split(".").pop()+".lean.txt";
    add(path,raw);oldSourceMap.push({module,path,pin:actual,current_execution_role:"Review-only text copy; hosted preparation fetches the same pinned original Git source/object/optional trace and executes zero old native stages."});
  }
  for(const [path,raw] of Object.entries(base)) {
    const retained=files[path]===raw ? path : "history/baseline-a6/"+path;
    add(retained,raw);baselineMap.push({original_path:path,current_path:retained,pin:pin(raw),retention:retained===path?"unchanged-current":"exact-history"});
  }
  need(baselineMap.length===168,"Complete168-file A6 controller retained");
  add("export_console_evidence.py",extras.exporter);
  add("workflow.template.yml",extras.workflow_template);
  add("ACCEPTED_SOURCE_CONTEXT_MAP.json",serial({schema:"p196-r91-accepted-source-context-map-v1",old_native_processes:0,files:oldSourceMap}));
  add("BASELINE_RETENTION.json",serial({schema:"p196-r91-native15-a6-baseline-retention-v1",baseline_blob:"9d21002361f7cec96d9f076310cf336e46ec4bc4",retained_payload_files:168,files:baselineMap}));
  const recipes=built.recipes.map(x=>({...x}));
  const record=(path,label,before,after)=>{need(before!==after,"Nonempty exact recipe: "+label);recipes.push({path,label,before,after,occurrences:1,before_pin:pin(before),after_pin:pin(after)});};
  const baseExporter=base["export_console_evidence.py"],currentExporter=extras.exporter;
  const head=s=>s.slice(0,s.indexOf("\ndef "));
  record("export_console_evidence.py","literal fifteen-target allowlist, namespace and bounded-footer header",head(baseExporter),head(currentExporter));
  record("export_console_evidence.py","explicit old accepted body exclusion in exporter summary",
         '"old_foundation_bodies_exported": False,\n',
         '"old_foundation_bodies_exported": False,\n        "old_accepted_source_object_bodies_exported": False,\n');
  record("workflow.template.yml","exact read-only fifteen-target workflow retarget",base["workflow.template.yml"],extras.workflow_template);
  const renamed={"whole_parent_fifteen_gate.py":"eight_six_incoming_gate.py","prepare_whole_parent_fifteen.py":"prepare_eight_six.py"};
  for(const path of [...new Set(recipes.map(x=>x.path))]) {
    const start=base[renamed[path]??path],steps=recipes.filter(x=>x.path===path);
    let current=start;
    for(const step of steps) {
      need(current.split(step.before).length-1===step.occurrences,"Exact forward occurrence: "+step.label);
      need(JSON.stringify(pin(step.before))===JSON.stringify(step.before_pin)&&JSON.stringify(pin(step.after))===JSON.stringify(step.after_pin),"Exact recipe identities: "+step.label);
      current=current.replace(step.before,step.after);
    }
    need(current===files[path],"Whole current control reconstructs: "+path);
    for(const step of [...steps].reverse()) {
      need(current.split(step.after).length-1===step.occurrences,"Exact reverse occurrence: "+step.label);
      current=current.replace(step.after,step.before);
    }
    need(current===start,"Whole accepted baseline reconstructs: "+path);
  }
  for(const [path,raw] of Object.entries(extras.review_files)) add(path,raw);
  add("CONTROLLER_DELTA.json",serial({
    schema:"p196-r91-native15-controller-delta-v1",baseline_blob:"9d21002361f7cec96d9f076310cf336e46ec4bc4",
    renamed_controls:renamed,recipes,new_data_helpers:built.new_helper_files,
    data_helpers_executed_as_python:false,unchanged_native_stage_policy:true,
    source_modifications:0,old_native_processes:0,new_scope:{modules:15,full_endpoints:19,native_stages:45,old_modules:43,closure:58},
    exporter_complete_archive_remains_authoritative:true
  }));
  need(sourceSpec.module_order.length===15&&sourceSpec.endpoint_counts.reduce((a,b)=>a+b,0)===19,"Fifteen/full19 exact authority retained");
  return {files,baseline_map:baselineMap,old_source_map:oldSourceMap,recipes,assembly_checks:checks};
}

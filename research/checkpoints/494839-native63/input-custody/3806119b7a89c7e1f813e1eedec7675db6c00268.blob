function checkNative62BoundData(c,H){
 const out=[];const check=(name,ok)=>out.push({name,ok:!!ok});
 const eq=(a,b)=>H.equal(a,b);
 let recovered=c.bound_raw;
 for(const o of [...c.binding_operations].reverse()){
  check("inverse current region "+o.name,recovered.slice(o.offset_chars,o.offset_chars+o.new.length)===o.new);
  recovered=recovered.slice(0,o.offset_chars)+o.old+recovered.slice(o.offset_chars+o.new.length);
 }
 check("whole author data inverse",recovered===c.structural_raw);
 check("11 data assignments only",c.binding_operations.length===11);
 check("bound controller full identity",eq(H.textPin(c.bound_raw),c.interface.controller));
 for(const [name,value]of Object.entries(c.bound_globals)){
  if(!Object.hasOwn(c.new_globals,name))continue;
  const m=c.bound_raw.match(new RegExp("^"+name+"\\s*=\\s*(.+)$","m"));
  check("new assignment present "+name,!!m);
  if(m)check("new assignment exact "+name,eq(JSON.parse(JSON.parse(m[1].slice(11,-1))),value));
 }
 for(const o of c.interface.root_freeze_assignments)check("Root freeze held "+o.name,eq(c.bound_globals[o.name],o.before));
 check("71 source count",c.subjects.length===71);
 check("542 ordered audits",c.subjects.reduce((a,x)=>a+x.audits.length,0)===542);
 check("1131729 source bytes",c.subjects.reduce((a,x)=>a+x.source.bytes,0)===1131729);
 check("exact manifest subjects",eq(c.manifest.subjects,c.subjects));
 check("exact selection subjects",eq(c.selection.subjects,c.subjects));
 check("exact inventory subjects",eq(c.inventory.subjects,c.subjects));
 check("exact1073 provider rows",eq(c.manifest.providers,c.registry)&&c.registry.length===1073);
 check("738961256 object bytes",c.registry.reduce((a,x)=>a+x.object.bytes,0)===c.manifest.provider_raw_bytes&&c.manifest.provider_raw_bytes===738961256);
 for(const key of ["runtime","partial_artifact","stdlib_provider","limits","retained_foundation","legacy_checkout_archive","source_revision_qualification","native_owner","execution_order","activation_owner"])
  check("literal inherited manifest "+key,eq(c.manifest[key],c.old_manifest[key]));
 check("unaltered limits",eq(c.manifest.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 const ids=c.subjects.map(x=>x.source.git_blob);
 check("unique selected identities",new Set(ids).size===71);
 for(const [i,s]of c.subjects.entries()){
  check("ordered target identity "+i,c.bound_globals.NATIVE62_TARGETS[i]===s.source.git_blob);
  check("source pin matches whole source "+i,eq(H.textPin(c.source_text[i].full_source),s.source));
  for(const key of ["module","relative_source","imports","audits"])check("whole-source metadata "+i+" "+key,eq(c.source_text[i][key],s[key]));
 }
 check("all76 original dispositions",c.plan.original61_targets.length===76);
 for(const [i,r]of c.record.dispositions.entries()){
  const p=c.plan.original61_targets[i],s=c.old_manifest.subjects[i];
  check("original identity "+i,eq(p.original_source,s.source)&&p.module===s.module);
  check("original classification "+i,p.original_classification===r.classification&&p.original_status===r.raw_status);
  check("original invocation "+i,p.source_invocations===(r.classification==="EXPLICIT_UNINVOKED"?0:1));
  if(r.classification==="CONSUMED_COMPLETE_PASS")check("restore-only PASS "+i,p.disposition==="ADOPTED_PROVIDER"&&p.current_source===null&&p.revision_pin===null);
  else if(r.classification==="CONSUMED_COMPLETE_REJECTED"){
   const current=c.subjects[c.facts.revision_positions[i]];
   check("fresh repaired source "+i,p.disposition==="MEASURED_REPAIR"&&eq(p.current_source,current.source)&&p.current_source.git_blob!==p.original_source.git_blob);
  }else check("unchanged first entry "+i,p.disposition==="UNCHANGED_UNENTERED"&&eq(p.current_source,p.original_source)&&eq(p.original_uninvoked,c.file_index.files.find(x=>x.path==="originals/source_"+i+"/UNINVOKED.json")&&Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,c.file_index.files.find(x=>x.path==="originals/source_"+i+"/UNINVOKED.json")[k]]))));
 }
 for(const key of Object.keys(c.old_authority).filter(k=>/^original(4[4-9]|5[0-9]|60)_/.test(k)))check("authority historical field "+key,eq(c.authority[key],c.old_authority[key]));
 for(const key of Object.keys(c.old_observation).filter(k=>/^(archived_native|native(4[3-9]|5[0-9]|60)_|separate_)/.test(k)))check("observation historical field "+key,eq(c.observation[key],c.old_observation[key]));
 check("all60 old workflow rows retained",eq(c.history.workflow_runs.slice(0,60),c.old_history.workflow_runs));
 check("only exact original61 appended",c.history.total_count===61&&c.history.workflow_runs.length===61&&eq(c.history.workflow_runs[60],c.original61_run));
 check("616 current prefix",c.ancestry.records.length===616&&c.ancestry.prefix_record_count===616);
 check("570 old prefix retained",eq(c.ancestry.records.slice(-570),c.old_ancestry.records));
 check("119 old suffix binding",c.ancestry.suffix_record_count===119&&eq(c.ancestry.original47_ancestry,c.old_ancestry.original47_ancestry));
 check("735 full links bounded",c.ancestry.full_record_count===735&&616<=640&&119<=128&&735<=768);
 const rebound=JSON.parse(JSON.stringify(c.raw_root_ancestry));rebound.current_execution_authority=c.interface.authority;
 check("sole ancestry authority rebind",eq(rebound,c.ancestry));
 check("manifest inspected capture",c.manifest.inspected_head===c.ancestry.checkpoint_parent);
 check("current observation manifest hash",c.observation.manifest_sha256===c.interface.manifest.sha256);
 check("current observation controller twice",eq(c.observation.controller,c.interface.controller)&&eq(c.observation.preparation.controller,c.interface.controller));
 check("current observation exact history",eq(c.observation.authenticated_history_snapshot,c.interface.history));
 check("no history collection",c.observation.history_collection_attempt_count===0&&c.observation.history_collection_retry_count===0&&c.observation.history_collection_attempted===false);
 check("no current retry",c.observation.api_retry_performed===false&&c.observation.ancestry_metadata_retry_performed===false&&c.observation.history_api_retry_performed===false);
 check("Root source approval exact",eq(c.plan.root_source_scope_review,c.interface.root_source_approval)&&eq(c.facts.root_source_approval,c.interface.root_source_approval));
 check("disabled activation template",c.activation.root_authorized_original===false&&c.activation.expected_plan_parent===null&&c.activation.status==="DISABLED_TEMPLATE_ROOT_FREEZE_AND_STAGING_REQUIRED");
 check("no activation path staged",!c.map.entries.some(x=>x.path===c.interface.paths.activation));
 check("unique staged paths",new Set(c.map.entries.map(x=>x.path)).size===c.map.entries.length);
 const physical=new Set(c.map.entries.map(x=>x.sha));
 for(const pin of c.all_old_custody)check("old custody placed "+pin.git_blob,physical.has(pin.git_blob));
 for(const pin of c.new_custody)check("new custody placed "+pin.git_blob,physical.has(pin.git_blob));
 check("675 immediate custody pins",c.new_custody.length===675);
 return {schema:"P196_NATIVE62_BOUND_DATA_STATIC_CHECKS_V1",checks:out,counts:{comparisons:out.length,failures:out.filter(x=>!x.ok).length},failures:out.filter(x=>!x.ok),scope:"Text/data/inverse comparison only; no controller/helper/guard/source/provider execution."};
}
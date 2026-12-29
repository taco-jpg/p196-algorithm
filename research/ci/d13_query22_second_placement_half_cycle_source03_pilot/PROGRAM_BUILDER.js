function deriveHalfCycle03Programs(b,M,H,G){
 const cfg=M.config,oldCfg=b.config,oldPins=Object.fromEntries(Object.entries(b.programs).map(([k,v])=>[k,v.current])),results={};
 const status="BOUND_EXACT_SECOND_PLACEMENT_HALF_CYCLE_SOURCE03_PILOT_CALLER",oldStatus=b.envelope_status;
 const hash=t=>({blob:G(t),...H(t)});
 function make(role,file){
  const base=b.programs[role].text;let text=base;const regions=[];
  const one=(before,after,label)=>{const index=text.indexOf(before);if(index<0||text.indexOf(before,index+before.length)>=0)throw Error(role+": exact-one "+label);regions.push({index,old:before,new:after,label});text=text.slice(0,index)+after+text.slice(index+before.length);};
  const all=(before,after,label)=>{let from=0,count=0;while(true){const index=text.indexOf(before,from);if(index<0)break;regions.push({index,old:before,new:after,label});text=text.slice(0,index)+after+text.slice(index+before.length);from=index+after.length;count++;}return count;};
  const common=()=>{all(oldCfg.package,cfg.package,"current package");all(oldCfg.output_prefix,cfg.output_prefix,"current output/branch prefix");all(oldCfg.guard,cfg.guard,"current native guard");all(oldStatus,status,"current envelope status");};
  const finish=()=>{const current={...hash(text),path:cfg.package+"/"+file};let forward=base;for(const r of regions){if(forward.slice(r.index,r.index+r.old.length)!==r.old)throw Error(role+" forward mismatch");forward=forward.slice(0,r.index)+r.new+forward.slice(r.index+r.old.length);}let inverse=text;for(const r of [...regions].reverse()){if(inverse.slice(r.index,r.index+r.new.length)!==r.new)throw Error(role+" inverse mismatch");inverse=inverse.slice(0,r.index)+r.old+inverse.slice(r.index+r.new.length);}if(forward!==text||inverse!==base)throw Error(role+" whole inverse");const delta={schema:"p196.exact-control-source-delta.v1",role,index_unit:"UTF16_CODE_UNIT_SEQUENTIAL_FORWARD",baseline:oldPins[role],current,regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,body_execution:false};results[role]={baseline:oldPins[role],current,baseline_text:base,text,delta};};
  return{one,all,common,finish};
 }
 let p=make("selected_hosted_helper","copy_selected_hosted_dual2.py");p.one(oldCfg.copy_operation_id,cfg.copy_operation_id,"current dual copy identity");p.finish();
 p=make("selected_adjacent_helper","copy_selected_hosted_adjacent.py");p.one(oldCfg.adjacent_copy_operation_id,cfg.adjacent_copy_operation_id,"current adjacent copy identity");p.one(oldCfg.guard,cfg.guard,"current guard");p.finish();
 p=make("publication_helper","accepted_object_publication1_envelope.py");p.one(oldStatus,status,"current envelope status");p.one(oldCfg.guard,cfg.guard,"current guard");p.one(b.metadata_pins.INVENTORY.blob,M.pins.INVENTORY.blob,"current source03 inventory");p.finish();
 p=make("publication_preflight","publication_preflight.py");p.common();p.one(b.metadata_pins.INVENTORY.blob,M.pins.INVENTORY.blob,"current source03 inventory");p.finish();
 p=make("report","make_report.py");p.common();p.one(oldPins.publication_helper.sha256,results.publication_helper.current.sha256,"current publication helper hash");p.finish();
 p=make("publisher","publish_report.py");p.common();p.one("Record actual HalfCycle source02 one-target verification ","Record actual HalfCycle source03 one-target verification ","current source03 report label");p.finish();
 p=make("wrapper","restore_accepted438.py");
 p.one("DUAL_HELPER_SHA = '"+oldPins.selected_hosted_helper.sha256+"'","DUAL_HELPER_SHA = '"+results.selected_hosted_helper.current.sha256+"'","current dual helper hash");
 p.one("ADJACENT_HELPER_SHA = '"+oldPins.selected_adjacent_helper.sha256+"'","ADJACENT_HELPER_SHA = '"+results.selected_adjacent_helper.current.sha256+"'","current adjacent helper hash");
 p.one('PUBLISHER_SHA = "'+oldPins.publication_helper.sha256+'"','PUBLISHER_SHA = "'+results.publication_helper.current.sha256+'"',"current publication helper hash");p.finish();
 p=make("gate","gate.py");p.common();
 p.one("PUBLICATION_HELPER_SHA = '"+oldPins.publication_helper.sha256+"'","PUBLICATION_HELPER_SHA = '"+results.publication_helper.current.sha256+"'","current publication helper hash");
 p.one(b.records[0].source.sha256,M.source.sha256,"exact repaired SOURCE03 target hash");p.finish();
 return{schema:"p196.halfcycle-source03-eight-program-derivative.v1",config:cfg,envelope_status:status,order_sha256:b.order_sha256,programs:results,region_count:Object.values(results).reduce((n,p)=>n+p.delta.regions.length,0),body_execution:false,scope:"Fixed438/435,one repaired target/one unchanged audit; no accepted group/context/strict-consumer change."};
}
function buildHalfCyclePrograms(){
 const cfg=load("hc1:CONFIG"),oldCfg=load("hc1:baseline_config"),pins=load("hc1:pins"),spec=load("hc1:TARGET_SPEC"),oldSpec=load("minimal2_target_spec"),hash=eval("("+load("row41_bounded_utf8_identity_function")+")"),oldPins=load("hc1:baseline_program_pins"),results={};
 const order=spec.source_order,oldOrder=oldSpec.source_order,orderSha=hash(JSON.stringify(order)).sha256,oldOrderSha=hash(JSON.stringify(oldOrder)).sha256;
 const status="BOUND_EXACT_SECOND_PLACEMENT_HALF_CYCLE_SOURCE02_PILOT_CALLER";
 function make(role,file){let text=load("hc1:baseline_program_"+role+"_text");const base=text,regions=[];
  const one=(before,after,label)=>{const index=text.indexOf(before);if(index<0||text.indexOf(before,index+before.length)>=0)throw Error(role+": expected one "+label);regions.push({index,old:before,new:after,label});text=text.slice(0,index)+after+text.slice(index+before.length);};
  const all=(before,after,label)=>{let from=0,count=0;while(true){const index=text.indexOf(before,from);if(index<0)break;regions.push({index,old:before,new:after,label});text=text.slice(0,index)+after+text.slice(index+before.length);from=index+after.length;count++;}return count;};
  const common=()=>{all(oldCfg.package,cfg.package,"current package");all(oldCfg.output_prefix,cfg.output_prefix,"current output/branch prefix");all(oldCfg.guard,cfg.guard,"current guard");all("BOUND_EXACT_GENERIC76_SOURCE02_PILOT_CALLER",status,"current envelope status");};
  const finish=()=>{const current={...hash(text),path:cfg.package+"/"+file};let f=base;for(const e of regions){if(f.slice(e.index,e.index+e.old.length)!==e.old)throw Error("Forward mismatch");f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}let r=text;for(const e of [...regions].reverse()){if(r.slice(e.index,e.index+e.new.length)!==e.new)throw Error("Inverse mismatch");r=r.slice(0,e.index)+e.old+r.slice(e.index+e.new.length);}if(f!==text||r!==base)throw Error("Whole inverse mismatch");const delta={schema:"p196.exact-control-source-delta.v1",role,index_unit:"UTF16_CODE_UNIT_SEQUENTIAL_FORWARD",baseline:oldPins[role],current,regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,body_execution:false};results[role]={baseline:oldPins[role],current,baseline_text:base,text,delta};};
  return {one,all,common,finish};
 }
 let p=make("selected_hosted_helper","copy_selected_hosted_dual2.py");p.one(oldCfg.copy_operation_id,cfg.copy_operation_id,"current dual copy identity");p.finish();
 p=make("selected_adjacent_helper","copy_selected_hosted_adjacent.py");p.one(oldCfg.adjacent_copy_operation_id,cfg.adjacent_copy_operation_id,"current adjacent copy identity");p.one(oldCfg.guard,cfg.guard,"current guard");p.finish();
 p=make("publication_helper","accepted_object_publication1_envelope.py");
 p.one("BOUND_EXACT_GENERIC76_SOURCE02_PILOT_CALLER",status,"current envelope status");p.one(oldCfg.guard,cfg.guard,"current guard");
 p.one(load("minimal2_concrete_runtime").source_inventory.blob,pins.INVENTORY.blob,"exact current inventory");
 p.one("len(order) == 2 and len(set(order)) == 2","len(order) == 1 and len(set(order)) == 1","one target cap");
 p.one(oldOrderSha,orderSha,"exact compact target order");
 p.one('value["endpoint_audit_count"] == 9, "Generic76 two-target selection envelope mismatch"','value["endpoint_audit_count"] == 1, "HalfCycle one-target selection envelope mismatch"',"one envelope audit");
 p.one('sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 9','sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 1',"one selected audit");
 p.one("Select exactly the externally bound generic76 two-target order","Select exactly the externally bound HalfCycle one-target order","selection description");
 p.one('"selected_count": 2','"selected_count": 1',"producer emits one target");p.finish();
 p=make("publication_preflight","publication_preflight.py");p.common();
 p.one(load("minimal2_concrete_runtime").source_inventory.blob,pins.INVENTORY.blob,"current inventory");
 p.one("len(order) == len(set(order)) == 2","len(order) == len(set(order)) == 1","one target");
 p.one(oldOrderSha,orderSha,"current compact order");
 p.one('envelope["endpoint_audit_count"] == 9','envelope["endpoint_audit_count"] == 1',"one audit");
 p.one("accepted_object_publication2_envelope.py","accepted_object_publication1_envelope.py","current helper basename");p.finish();
 p=make("report","make_report.py");p.common();
 p.one("len(pins['target_order']) == 2","len(pins['target_order']) == 1","one target");
 p.one("envelope['endpoint_audit_count'] == 9","envelope['endpoint_audit_count'] == 1","one envelope audit");
 p.one("sum(len(pins['targets'][name]['endpoints']) for name in pins['target_order']) == 9","sum(len(pins['targets'][name]['endpoints']) for name in pins['target_order']) == 1","one actual audit");
 p.one(oldPins.publication_helper.sha256,results.publication_helper.current.sha256,"current helper hash");p.finish();
 p=make("publisher","publish_report.py");p.common();
 p.one("Record actual generic76 source02 two-target verification ","Record actual HalfCycle source02 one-target verification ","report message");p.finish();
 p=make("wrapper","restore_accepted438.py");
 p.one('"""Copy-only438 after independent byte admission; exactly2 reviewed generic76 sources are new."""','"""Copy-only438 after independent byte admission; exactly1 reviewed HalfCycle source is new."""',"scope description");
 p.one("DUAL_HELPER_SHA = '"+oldPins.selected_hosted_helper.sha256+"'","DUAL_HELPER_SHA = '"+results.selected_hosted_helper.current.sha256+"'","current dual helper");
 p.one("ADJACENT_HELPER_SHA = '"+oldPins.selected_adjacent_helper.sha256+"'","ADJACENT_HELPER_SHA = '"+results.selected_adjacent_helper.current.sha256+"'","current adjacent helper");
 p.one('PUBLISHER_SHA = "'+oldPins.publication_helper.sha256+'"','PUBLISHER_SHA = "'+results.publication_helper.current.sha256+'"',"current PUBLISHER_SHA constant");
 p.one("NEW = "+JSON.stringify(oldOrder,null,2),"NEW = "+JSON.stringify(order,null,2),"single current source");
 p.one("# Stage only the2 reviewed generic76 sources; no accepted source is compiled.","# Stage only the1 reviewed HalfCycle source; no accepted source is compiled.","staging description");
 p.one("assert expected_files == c['files'] and len(expected_files) == 1058","assert expected_files == c['files'] and len(expected_files) == 1057","exact one-source staged map");p.finish();
 p=make("gate","gate.py");p.common();
 p.one('"""Exactly2 reviewed generic76 targets; accepted438 dependencies are restored copy-only."""','"""Exactly1 reviewed HalfCycle target; accepted438 dependencies are restored copy-only."""',"scope description");
 p.one("PUBLICATION_HELPER_SHA = '"+oldPins.publication_helper.sha256+"'","PUBLICATION_HELPER_SHA = '"+results.publication_helper.current.sha256+"'","current publication helper");
 for(const [name,field]of [["TARGET_SOURCE_PINS","source_sha256"],["TARGET_ENDPOINTS","endpoints"],["TARGET_AUDIT_NAMESPACES","audit_namespace"]]){
  const b=Object.fromEntries(oldOrder.map(n=>[n,oldSpec.targets[n][field]])),a=Object.fromEntries(order.map(n=>[n,spec.targets[n][field]]));
  p.one(name+" = "+JSON.stringify(b,null,2),name+" = "+JSON.stringify(a,null,2),"exact "+name);
 }
 p.one("LANE_TARGETS = "+JSON.stringify({chain:oldOrder},null,2),"LANE_TARGETS = "+JSON.stringify({chain:order},null,2),"one-target chain");p.finish();
 return {schema:"p196.halfcycle-one-target-eight-program-draft.v1",config:cfg,order_sha256:orderSha,envelope_status:status,programs:results,region_count:Object.values(results).reduce((n,x)=>n+x.delta.regions.length,0),body_execution:false};
}
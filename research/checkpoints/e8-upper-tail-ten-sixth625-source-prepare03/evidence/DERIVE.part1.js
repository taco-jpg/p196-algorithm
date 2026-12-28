(function deriveUpperTailSource03(I,H,G,utilFactory){
const u=utilFactory(H,G), n=I.names, ns=(v)=>JSON.parse(u.groups(JSON.stringify(v),I.namespace_groups).s), pins=I.pins;
if(!pins.peer_custody||!pins.peer_manifest)throw Error("Final independent source custody is required");
const target=u.clone(I.target), descriptor=ns(I.baseline.descriptor);
descriptor.targets=[target];descriptor.target_order=[n.module];
Object.assign(descriptor,{source_packet:pins.source_packet,source_api:pins.source_api,
source_dependencies:pins.source_dependencies,current_source_review:pins.peer,
current_source_checks:pins.peer_checks,source_author_custody:pins.source_custody,
complete105:pins.complete105,source_peer_final_custody_locator:pins.peer_custody,
source_peer_final_custody_qualification:"Current SOURCE03 full genuine custody and root adoption are sealed separately from the unchanged historical author packet. The complete 3021 genuine checks and 14 root binding checks are preserved in the evidence capsule. The legacy source_author_custody runtime key selects the current genuine peer custody.",
source_peer_manifest:pins.peer_manifest});
const descriptorText=JSON.stringify(descriptor,null,2)+"\n",descriptorPin=G.textPin(descriptorText);
const outer=ns(I.baseline.outer), stage=outer.staging;
const bind=(key,path,pin)=>stage[key]={path,...pin};
bind("source_packet","history/UPPER_TAIL_SOURCE_PACKET.json",pins.source_packet);
bind("source_api","history/UPPER_TAIL_SOURCE_API.json",pins.source_api);
bind("source_dependencies","history/UPPER_TAIL_SOURCE_DEPENDENCIES.json",pins.source_dependencies);
bind("source_review","reviews/UPPER_TAIL_SOURCE_PEER.json",pins.peer);
bind("source_checks","reviews/UPPER_TAIL_SOURCE_CHECKS.json",pins.peer_checks);
bind("source_author_custody","reviews/UPPER_TAIL_AUTHOR_CUSTODY.json",pins.source_custody);
bind("complete105_binding","dependencies/COMPLETE_ACCEPTED105.json",pins.complete105);
bind("input_bindings","component/CURRENT_INPUT_BINDINGS.json",pins.input_bindings);
bind("closed_source_descriptor","specification/UPPER_TAIL_TARGET_DESCRIPTOR.json",descriptorPin);
stage.required_project_dependency_names=I.required_names;
stage.target_order=stage.source_modules=[n.module];
stage.per_source_project_dependency_counts={[n.module]:105};
const evidenceByPath=new Map(Object.values(stage).filter(x=>x&&typeof x==="object"&&!Array.isArray(x)&&x.git_blob&&x.path).map(x=>[x.path,x]));
stage.evidence_copies=stage.evidence_copies.map(x=>{const p=evidenceByPath.get(x.bundle_path);if(!p)throw Error("Missing evidence binding "+x.bundle_path);return{...x,sha256:p.sha256,bytes:p.bytes};});
const plan=ns(I.baseline.plan);
const oldModule=Object.values(plan.modules)[0],targetBinding={};
for(const k of Object.keys(oldModule)){if(!(k in target))throw Error("Target field "+k);targetBinding[k]=target[k];}
plan.target_order=[n.module];plan.modules={[n.module]:targetBinding};
const oldEvidence=I.baseline.plan.evidence.slice(0,465);
plan.evidence=oldEvidence.concat(stage.evidence_copies.concat(stage.actual_metadata).map(({path,sha256,bytes})=>({path,sha256,bytes})));
plan.support_files=I.baseline.plan.support_files.slice(0,21).concat(stage.source_control_bindings.map(({path,sha256,bytes})=>({path,sha256,bytes})));
const stageKey="upper_tail_ten_sixth625_staging",planStage=plan[stageKey];
planStage.current_source_review=stage.source_review;planStage.current_source_checks=stage.source_checks;
planStage.accepted_dependency_names=stage.required_project_dependency_names;
planStage.actual_metadata=stage.actual_metadata;planStage.source_control_installations=stage.source_control_bindings;
plan.scope.per_source_dependency_counts={[n.module]:105};
const planText=JSON.stringify(plan,null,2)+"\n",planPin=G.textPin(planText);
stage.proof_plan={path:n.checkpoint+"/bundle/proof_plan.json",sha256:planPin.sha256,bytes:planPin.bytes};
const st=ns(I.baseline.static), targetBundle="bundle/source/"+n.module.replaceAll(".","/")+".lean";

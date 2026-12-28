function verifyFifth03Continuation(input,H,G){
 const checks=[],check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const b=input.bodies,j=k=>JSON.parse(b[k]),eq=(a,c)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(c));
 const c=j("config"),api=j("api"),o=j("outer"),ad=j("actual_admission"),rt=j("runtime"),old=j("baseline_config");
 const derived=eval("("+b.generator+")")({config:c,outer_text:b.baseline_outer,workflow_text:b.baseline_workflow,frozen_plan:j("frozen_plan")},G);
 check("complete current generator output",derived.outer_text===b.outer&&derived.workflow_text===b.workflow&&eq(derived.inverse,j("inverse")),{generator:input.pins.generator});
 let gen=b.baseline_generator;
 for(const r of j("generator_inverse").groups){check("generator exact substitution precondition",gen.split(r.old).length===2,{old:r.old});gen=gen.replace(r.old,r.new);}
 check("whole generator forward",gen===b.generator,{});
 for(const r of j("generator_inverse").groups.slice().reverse())gen=gen.replace(r.new,r.old);
 check("whole generator inverse",gen===b.baseline_generator,{});
 const make=eval("("+b.metadata_inverse_helper+")");
 for(const unit of j("metadata_inverses").units){const result=make(b[unit.baseline_role],b[unit.role],G);check("metadata whole forward and inverse "+unit.role,eq(result,{before:unit.before,after:unit.after,serialization:unit.serialization,groups:unit.groups,whole_forward_exact:unit.whole_forward_exact,whole_reverse_exact:unit.whole_reverse_exact}),{groups:unit.groups.length,before:unit.before,after:unit.after});}
 check("actual native02 execution tuple",c.baseline.commit==="3f86458ef613025afe4575391294662da221ce57"&&c.baseline.tree==="2e849b4a22effddfef43c399f6826e197500e836"&&c.baseline.run===52223469025&&c.baseline.job===161494560325&&c.baseline.attempt===1,{baseline:c.baseline});
 check("fixed ROOT158 parent",c.fixed_parent.commit==="41adf6fa0ab571c6a529ff80a1a0631ab8198de4"&&c.fixed_parent.tree==="4a3e423127bb5e75d255b607ce9b3c7f84c43aa6",c.fixed_parent);
 check("current third native provenance",api.status==="SOURCE_ONLY_EXECUTED_NATIVE02_ALGORITHMS_UNCHANGED_REPAIRED_SOURCE03_SELECTED"&&api.source_metadata_version==="SOURCE03"&&api.executed_baseline.strict_source02_failed&&!Object.hasOwn(api.executed_baseline,"strict_source01_failed"),{status:api.status});
 check("unchanged whole function API versus corrected native02",eq(api.function_API,j("baseline_api").function_API),{functions:65});
 check("all unchanged runtime helper descriptors",eq(c.current_helpers,old.current_helpers)&&eq(api.gate,j("baseline_api").gate)&&eq(api.resources,j("baseline_api").resources),{helpers:c.current_helpers});
 const producer=j("producer_terminal").run;
 check("actual source03 producer terminal",producer.id===c.original_source.producer.run&&producer.head_sha===c.original_source.producer.head&&producer.run_attempt===1&&producer.status==="completed"&&producer.conclusion==="success",{run:producer.id,head:producer.head_sha});
 check("source03 producer ownlog not misclassified",c.original_source.producer.ownlog==="UNREQUESTED_UNNECESSARY"&&o.scope.original_preparation.own_log==="UNREQUESTED_UNNECESSARY"&&j("call_contract").original_state.source03_producer_log==="UNREQUESTED_UNNECESSARY"&&api.log_custody.source03_producer_log==="UNREQUESTED_UNNECESSARY",{producer_log:"UNREQUESTED_UNNECESSARY"});
 check("source03 originals consumed separately from producer log",eq(c.original_source.producer.artifacts.map(x=>x.id).sort(),[18024193834,18025835669])&&c.original_source.producer.artifacts.every(x=>x.state==="CONSUMED_FOREVER_COMPLETE_RAW_BYTES_PRESERVED")&&c.original_source.collector.ownlog==="CONSUMED_FOREVER",{collector:c.original_source.collector.head});
 check("old failed native logs retained without new requests",c.baseline.saved_original_log_consumed&&j("call_contract").original_state.historical_native02_log==="CONSUMED_FOREVER"&&c.author_actions.original_requests===0,{strict_failure:c.baseline.source_strict_failure});
 check("actual source admission and original bundle binding",eq(c.actual_source.source,ad.source)&&eq(c.actual_source.bundle,ad.bundle)&&eq(c.actual_source.freeze,ad.freeze_pin)&&eq(c.actual_source.source_plan,ad.source_plan),{source:ad.source,bundle:ad.bundle});
 check("source original graft already inherited",j("bindings").actual_source_origins.some(x=>x.path===ad.original.prefix&&x.entry.sha===ad.original.tree&&x.entry.type==="tree"),{graft:ad.original.tree,files:381});
 check("all expected runtime consumers unique",rt.entries.length===98&&new Set(rt.entries.map(x=>x.path)).size===98,{});
 const helpers=new Map(rt.entries.map(x=>[x.path,x]));
 for(const alias of api.direct_source_aliases){const leaf=helpers.get(alias.path);check("exact direct runtime source alias "+alias.path,leaf&&eq(leaf.pin,alias.pin)&&leaf.body_read===!alias.opaque,{origin:alias.origin_path,pin:alias.pin});}
 const ports=["run_native.py","wrapper_plan.json","pack_native.py","restore_carry624.py","reassemble_carry624.py","display_original_failed_target_logs.py","assets/FREEZE_RECEIPT.json","assets/phase_nine_fifth_carry624_source.bundle"];
 for(const f of ports)check("fresh native03 control location "+f,helpers.has(c.control_directory+"/"+f),{path:c.control_directory+"/"+f});
 check("first qualifying push has new workflow and CI files",b.workflow.includes("research/ci/e8_phase_nine_fifth_carry624_native03_v1/**")&&b.workflow.includes(".github/workflows/research-e8-hosted-phase-nine-fifth-carry624-03.yml"),{no_ref_action:true});
 check("no current native outcome or acceptance",c.native_result===null&&api.actual_native_result===null&&o.scope.actual_native_result===null&&c.current_target_compiled===false&&c.current_target_accepted===false,{});
 return {schema:"p196.e8.fifth-native03.continuation-qualification-checks.v1",status:"PASS",checks,passed:checks.length,failed:0,math_reproof:false,runtime_actions:0,original_requests:0,opaque_body_reads:0,LOCAL_remote_GETs:0,ref_writes:0};
}
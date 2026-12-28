function verifyQ14Native02ParentRefresh(I,G){
 const checks=[],serial=x=>JSON.stringify(x,null,2)+"\n",eq=(id,a,b)=>ck(id,JSON.stringify(a)===JSON.stringify(b)),parse=k=>JSON.parse(I.texts[k]),clone=x=>JSON.parse(JSON.stringify(x));
 function ck(id,ok){checks.push({id,pass:!!ok});}
 for(const [role,t]of Object.entries(I.texts)){const p=G.textPin(t),want=I.pins[role];eq("body.git."+role,p.git_blob,want.git_blob);eq("body.sha256."+role,p.sha256,want.sha256);eq("body.bytes."+role,p.bytes,want.bytes);}
 const oldAPI=parse("old_api"),api=parse("api"),oldRT=parse("old_runtime"),rt=parse("runtime"),oldCall=parse("old_call"),call=parse("call"),q=parse("qualification"),pb=parse("parent_binding"),inv=parse("inverse"),oldPacket=parse("old_packet"),cfg=parse("config");
 const parent={commit:"fb8463d7b5b28cd0b57f946a89ed9877b3f957d3",tree:"b4741c7e3a3db75c651e1264aa5c708bb71364fc"};
 eq("fixed_parent",q.fixed_parent,parent);eq("actual_parent_commit",pb.commit.sha,parent.commit);eq("actual_parent_tree",pb.commit.tree.sha,parent.tree);eq("sole_parent_ROOT179",pb.commit.parents.map(p=>p.sha),["5737e222fcb21b9855284d7f7ff775697e8282a0"]);eq("api_parent",api.fixed_parent,parent);eq("call_parent",call.fixed_author_parent,parent);eq("runtime_parent",rt.parent,parent.commit);eq("runtime_parent_tree",rt.parent_tree,parent.tree);eq("config_parent",cfg.fixed_parent,parent);
 const current={api:"api",runtime:"runtime",call_contract:"call"},before={api:"old_api",runtime:"old_runtime",call_contract:"old_call"};
 const allowed={api:["fixed_parent","first_attempt_contract","runtime_consumer_bindings","parent_refresh_qualification"],runtime:["parent","parent_tree","entries","canonical_existing_nodes","exact_original_source_graft","parent_refresh_qualification"],call_contract:["fixed_author_parent","parent_refresh_qualification"]};
 eq("inverse_file_count",inv.files.length,3);
 for(const f of inv.files){
  eq("inverse_before_pin."+f.role,f.before,I.pins[before[f.role]]);eq("inverse_after_pin."+f.role,f.after,I.pins[current[f.role]]);
  eq("inverse_declared_groups."+f.role,f.root_groups.map(x=>x.key),allowed[f.role]);
  const a=parse(before[f.role]),z=parse(current[f.role]),forward=clone(a),reverse=clone(z);
  eq("old_serialization."+f.role,serial(a),I.texts[before[f.role]]);eq("new_serialization."+f.role,serial(z),I.texts[current[f.role]]);
  for(const g of f.root_groups){eq("before_present."+f.role+"."+g.key,Object.hasOwn(a,g.key),g.before_present);eq("after_present."+f.role+"."+g.key,Object.hasOwn(z,g.key),g.after_present);
   if(g.before_present)eq("before_value."+f.role+"."+g.key,a[g.key],g.before);if(g.after_present)eq("after_value."+f.role+"."+g.key,z[g.key],g.after);
   if(g.after_present)forward[g.key]=g.after;else delete forward[g.key];if(g.before_present)reverse[g.key]=g.before;else delete reverse[g.key];
  }
  eq("full_forward."+f.role,serial(forward),I.texts[current[f.role]]);eq("full_reverse."+f.role,serial(reverse),I.texts[before[f.role]]);
 }
 const derive=eval("("+I.texts.generator.trim()+")"),out=derive({parent,qualificationText:I.texts.qualification,parentBinding:pb,oldAPIText:I.texts.old_api,oldRuntimeText:I.texts.old_runtime,oldCallText:I.texts.old_call},G);
 for(const[role,t]of Object.entries(out))eq("complete_generator."+role,t,I.texts[current[role]]);
 eq("api_current_controls_unchanged",api.current,oldAPI.current);eq("all_complete_API_functions_unchanged",api.function_API,oldAPI.function_API);eq("all_workflow_blocks_unchanged",api.workflow_python_blocks,oldAPI.workflow_python_blocks);
 eq("source_contract_exact",I.pins.source_contract,oldAPI.source_contract);eq("source_exact",I.pins.source.git_blob,"12420fca9f1d2c2c77cd579a4f12f3f764048681");
 eq("source_api_exact",api.complete_source_API,oldAPI.complete_source_API);eq("both_public_types_exact",api.complete_public_types,oldAPI.complete_public_types);eq("105_record_body_exact",api.current_required_dependency_closure,oldAPI.current_required_dependency_closure);eq("resource_limits_exact",api.resources,oldAPI.resources);eq("explicit_inlets_exact",api.explicit_q14_hypotheses,oldAPI.explicit_q14_hypotheses);eq("original_log_custody_exact",api.log_custody,oldAPI.log_custody);
 eq("runtime_path_count",rt.entries.length,107);eq("sparse_path_count",rt.sparse_path_count,107);eq("current_alias_count",rt.entries.filter(e=>e.producer==="CURRENT_CANDIDATE").length,9);eq("inherited_count",rt.entries.filter(e=>e.producer==="ROOT180").length,98);
 const nodes=new Map(pb.nodes.map(n=>[n.sha,n]));for(const n of pb.nodes){eq("parent_node_hash."+n.sha,G.treeHash(n.tree),n.sha);ck("parent_node_complete."+n.sha,n.truncated===false);}
 function resolve(root,path){let sha=root;const ps=path.split("/"),chain=[];for(let i=0;i<ps.length;i++){const n=nodes.get(sha);if(!n)return null;chain.push(sha);const e=n.tree.find(e=>e.path===ps[i]);if(!e)return null;if(i===ps.length-1)return{leaf:e,chain};if(e.type!=="tree")return null;sha=e.sha;}return null;}
 for(let i=0;i<rt.entries.length;i++){const a=oldRT.entries[i],z=rt.entries[i],tag=i+"."+z.path;for(const k of ["path","pin","mode","type","kind","opaque"])eq("runtime_preserved."+tag+"."+k,z[k],a[k]);
  const x=clone(z),y=clone(a);if(z.producer==="ROOT180"){for(const k of ["producer","canonical_leaf","canonical_chain"]){delete x[k];delete y[k];}eq("only_parent_provenance_changed."+tag,x,y);const found=resolve(parent.tree,z.path);ck("parent_runtime_present."+tag,!!found);if(found){eq("parent_runtime_sha."+tag,found.leaf.sha,z.pin.git_blob);eq("parent_runtime_size."+tag,found.leaf.size,z.pin.bytes);eq("parent_runtime_mode."+tag,found.leaf.mode,z.mode);eq("parent_runtime_type."+tag,found.leaf.type,z.type);eq("parent_runtime_chain."+tag,found.chain,z.canonical_chain);eq("parent_runtime_full_leaf."+tag,found.leaf,z.canonical_leaf);}}
  else {eq("current_alias_record_exact."+tag,z,a);ck("current_alias_absent_from_parent."+tag,!resolve(parent.tree,z.path));}
 }
 eq("frozen_source_consumers_exact",rt.frozen_source_consumers,oldRT.frozen_source_consumers);eq("virtual_archives_exact",rt.virtual_assembled_archives,oldRT.virtual_assembled_archives);eq("direct_aliases_exact",api.direct_source_aliases,oldAPI.direct_source_aliases);
 const ga=parse("graft_audit"),pub=parse("original_publication"),g=rt.exact_original_source_graft,found=resolve(parent.tree,g.path);ck("source_graft_inherited",!!found&&found.leaf.sha===g.tree&&found.leaf.type==="tree");eq("source_graft_expected",g.tree,"f459a3be0d3efcf76ae87358f7fb90529afa844a");eq("graft_installation",g.installation,"INHERITED_FROM_FIXED_ROOT180");
 const rec=ga.recursive;eq("graft_root",rec.sha,g.tree);eq("graft_untruncated",rec.truncated,false);const dirs=[{path:"",sha:rec.sha},...rec.tree.filter(e=>e.type==="tree")];
 for(const d of dirs){const prefix=d.path?d.path+"/":"",es=rec.tree.filter(e=>e.path.startsWith(prefix)&&!e.path.slice(prefix.length).includes("/")).map(e=>({...e,path:e.path.slice(prefix.length)}));eq("graft_complete_node."+d.path,G.treeHash(es),d.sha);}
 eq("graft_file_count",rec.tree.filter(e=>e.type==="blob").length,378);eq("graft_node_count",dirs.length,36);eq("publication_file_count",pub.files.length,378);
 for(const f of pub.files){const path=f.path.slice(g.path.length+1),e=rec.tree.find(e=>e.path===path);ck("original_graft_member."+path,!!e&&e.sha===f.git_blob_sha&&e.size===f.bytes&&e.mode==="100644"&&e.type==="blob");}
 for(const a of api.direct_source_aliases){const origin=a.origin_path||a.path;ck("alias_origin_under_graft."+a.path,origin.startsWith(g.path+"/"));}
 const controls=[["wrapper","wrapper"],["outer","outer_plan"],["workflow","workflow"],["packer","packer"],["restore","restore"],["assembler","assembler"],["diagnostic","diagnostic"]];
 for(const[role,key]of controls){eq("executable_pin_unchanged."+role,I.pins[role].git_blob,oldAPI.current[key].git_blob);ck("no_historical_parent_field_consumed."+role,!I.texts[role].includes("fixed_author_parent")||role==="outer");}
 const outer=parse("outer");eq("retained_outer_historical_parent",outer.scope.fixed_author_parent,q.historical_parent);eq("uncreated_native_result",api.actual_native_result,null);eq("uncompiled_acceptance",api.native_acceptance,null);
 eq("old_reports_not_recreated",q.historical_obstruction.status,"SOLE_CREATE_FAILED_UNCONFIRMED_NEVER_RECREATE");eq("old_root_never_created",q.historical_obstruction.root_never_created,true);eq("old_reports_never_fetched",q.historical_obstruction.old_reports_tree_fetched_by_refresh,false);
 const baseline=parse("baseline_static"),repro=parse("baseline_reproduction");eq("baseline_passed",baseline.passed,1905);eq("baseline_failed",baseline.failed,0);ck("baseline_exact_reproduction",repro.full_output_byte_equal===true);
 for(const key of["original_requests","ownlog_requests","opaque_body_reads","LOCAL_GET","compiler","replay","ref_writes","new_kernel_credit"])eq("prohibited_action_count."+key,q[key],0);
 return{schema:"p196.e8.q14-native02-parent-refresh180.static-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,baseline_static_reproduced_separately:1905,baseline_generator_outputs_reproduced_separately:7,runtime_paths:107,inherited_original_files:378,source_and_executable_changes:0,compiler:0,replay:0,original_requests:0,opaque_body_reads:0,LOCAL_GET:0};
}

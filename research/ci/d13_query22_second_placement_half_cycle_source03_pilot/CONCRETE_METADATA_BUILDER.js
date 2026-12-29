function buildHalfCycleSource03Metadata(){
 const cp=x=>JSON.parse(JSON.stringify(x)), I=load("hc3:PROGRAM_INPUT"), cfg=I.config, pkg=cfg.package;
 const H=eval("("+load("packet:LOW_MEMORY_SHA256_SOURCE")+")"),G=eval("("+load("packet:LOW_MEMORY_GIT_SHA1_SOURCE")+")");
 const pin=(raw,path)=>({blob:G(raw),...H(raw),path});
 const oldPlan=load("hc3:BASE_NATIVE_PLAN"), oldCaller=load("hc3:BASE_CALLER"),oldRuntime=load("hc1:RUNTIME");
 const scope="Exactly one reviewed HalfCycle SOURCE03 target and one imported endpoint audit on fixed admitted438/canonical435. All438 accepted modules,1056 accepted files and41 historical groups are copied literally. Only the repaired source is compiled. The failed SOURCE02 scope is permanently CLOSED1/0/0 with zero accepted targets; no new copy group is added. CPU1200/wall1210/8GiB/one-thread limits and strict readers remain unchanged. Later global admissions are separate and must be preserved on any eventual additive merge.";
 const peer={...load("hc3:PROGRAM_PEER_pin"),path:pkg+"/review/PROGRAM_PEER.json"};
 const peerHandoff={...load("hc3:PROGRAM_PEER_HANDOFF_pin"),path:pkg+"/review/PROGRAM_PEER_HANDOFF.json"};
 const counts={...cp(oldPlan.counts),old_public_pins:Object.keys(oldCaller.public_files).length};
 const operative={schema:"p196.halfcycle-source03-operative-counts.v1",status:"PREPARED_NATIVE_PENDING",targets:1,audits:1,accepted_modules:438,canonical_modules:435,accepted_files:1056,canonical_files:1050,staged_files:1057,reachable_project_dependencies:143,import_edges:244,toolchain_roots:10,original_copy_groups:41,new_accepted_groups:0,old_public_aliases:counts.old_public_pins,selected_context:cfg.selected_context,canonical_context:cfg.canonical_context,source_records:I.metadata.pins.SOURCE_RECORDS,import_closure:I.metadata.pins.IMPORT_CLOSURE,staged_files_pin:I.metadata.pins.STAGED_FILES,qualification:"Historical baseline counts and the inherited247-element archival import list remain documentary. The current target closure is exactly143; the current producer emits selected_count1.",native_acceptance:false,activation_owner:"/root"};
 const sourceRecipe={schema:"p196.halfcycle-source03-source-recipe.v1",status:"REVIEWED_SOURCE_AND_PROGRAMS_NATIVE_PENDING",baseline_source:I.baseline_source,current_source:I.source,audit:I.audit,source_input:cfg.source_input,source_peer:cfg.source_peer,source_peer_handoff:cfg.source_handoff,program_input:load("hc3:PROGRAM_INPUT_pin"),program_peer:peer,source_records:I.metadata.pins.SOURCE_RECORDS,target_spec:I.metadata.pins.TARGET_SPEC,staged_files:I.metadata.pins.STAGED_FILES,import_closure:I.metadata.pins.IMPORT_CLOSURE,records:cp(I.records),accepted_source_changes:0,new_accepted_copy_groups:0,scope,operations:{source_compilation:0,consumer_execution:0,native:0,original_requests:0}};
 const closedFull=load("hc1:FULL"), seal=load("hc1:FINAL_SEAL");
 const closed={schema:"p196.halfcycle-source02-closed-baseline.v1",status:"PERMANENTLY_CLOSED_ZERO_CREDIT",run:closedFull.run_id,job:closedFull.job_id,attempt:1,candidate:closedFull.candidate,receipt:closedFull.receipt,receipt_tree:cfg.parent_tree,full:load("hc1:FULL_pin"),state:load("hc1:STATE03_pin"),failure_input:load("hc1:FAILURE_INPUT_pin"),handoff:seal.handoff,seal:load("hc1:FINAL_SEAL_pin"),accepted_targets:[],accepted_endpoint_audits:0,failed_target:closedFull.failed_target,counts:{log:1,carrier:0,decode:0},all_slots_closed:true,original_authority:false,full_metadata_validator:cp(closedFull.full_validator),no_context_change:true};
 const chain=[cfg.parent,closedFull.candidate,...oldPlan.checkout.expected_existing_ancestors];
 if(chain.length!==45||chain[2]!=="20642b0dde3b3d90b5704ec5759492fd39f39977")throw Error("Unexpected ancestry");
 const canon=chain.slice(0,2).map(s=>load("hc3:ANCESTRY_CANONICAL:"+s));
 if(canon.some(x=>!x)||canon[0].tree.sha!==cfg.parent_tree||canon[0].parents.length!==1||canon[0].parents[0].sha!==chain[1]||canon[1].parents.length!==1||canon[1].parents[0].sha!==chain[2])throw Error("Canonical links mismatch");
 const ancestry={schema:"p196.halfcycle-source03-ancestry-binding.v1",status:"EXACT_TWO_NEW_LINKS_WITH_LITERAL43_INHERITED_ANCESTORS",candidate_parent:cfg.parent,candidate_parent_tree:cfg.parent_tree,new_links:canon.map(x=>({commit:x.sha,tree:x.tree.sha,parents:x.parents.map(y=>y.sha)})),expected_existing_ancestors:chain,fetch_depth:46,expected_total_commit_count:46,expected_first_parent_count:46,expected_shallow_state:true,baseline_checkout:load("hc3:BASE_CHECKOUT_pin"),baseline_plan:load("hc3:BASE_NATIVE_PLAN_pin"),inherited43_ancestors_requeried:false,original_source_commit:oldCaller.original_source_commit,native_calls:0,ref_actions:0};
 let raw=load("hc3:BASE_CHECKOUT_text");const regions=[];
 function replaceAll(oldText,newText,label){let pos=0,count=0;while(true){let index=raw.indexOf(oldText,pos);if(index<0)break;regions.push({index,old:oldText,new:newText,label});raw=raw.slice(0,index)+newText+raw.slice(index+oldText.length);pos=index+newText.length;count++;}if(!count)throw Error("Missing checkout region "+label);return count;}
 replaceAll(oldRuntime.package,cfg.package,"current package");
 replaceAll(oldRuntime.branch,cfg.branch,"current branch");
 replaceAll(oldRuntime.workflow_path,cfg.workflow,"current workflow path");
 replaceAll(oldRuntime.report_prefix,cfg.report_prefix,"current report prefix");
 replaceAll("--depth=44","--depth=46","exact fetch depth");
 replaceAll('test "$(git rev-list --count HEAD)" = 44','test "$(git rev-list --count HEAD)" = 46',"total commit count");
 replaceAll('test "${#P196_ACTUAL_CHAIN[@]}" = 44','test "${#P196_ACTUAL_CHAIN[@]}" = 46',"first-parent count");
 const oldLines=oldPlan.checkout.expected_existing_ancestors.map((s,i)=>'test "${P196_ACTUAL_CHAIN['+(i+1)+']}" = "'+s+'"').join("\n");
 const newLines=chain.map((s,i)=>'test "${P196_ACTUAL_CHAIN['+(i+1)+']}" = "'+s+'"').join("\n");
 replaceAll(oldLines,newLines,"two new canonical ancestors");
 let inverse=raw;for(const r of regions.slice().reverse()){if(inverse.slice(r.index,r.index+r.new.length)!==r.new)throw Error("Checkout inverse mismatch");inverse=inverse.slice(0,r.index)+r.old+inverse.slice(r.index+r.new.length);}
 if(inverse!==load("hc3:BASE_CHECKOUT_text"))throw Error("Checkout complete inverse mismatch");
 const checkoutPin=pin(raw,pkg+"/CHECKOUT_CANDIDATE.sh");
 const checkoutDelta={schema:"p196.exact-control-source-delta.v1",role:"checkout",index_unit:"UTF16_CODE_UNIT_SEQUENTIAL_FORWARD",baseline:load("hc3:BASE_CHECKOUT_pin"),current:checkoutPin,regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,body_execution:false};
 const dual=cp(load("hc3:BASE_DUAL_PLAN"));dual.copy_operation_id=cfg.copy_operation_id;dual.native_guard=cfg.guard;dual.helper=I.program_pins.selected_hosted_helper;dual.outer_context=cfg.selected_context;
 const adjacent=cp(load("hc3:BASE_ADJACENT_PLAN"));adjacent.copy_operation_id=cfg.adjacent_copy_operation_id;adjacent.native_guard=cfg.guard;adjacent.helper=I.program_pins.selected_adjacent_helper;adjacent.outer_context=cfg.selected_context;
 return {scope,counts,peer,peerHandoff,operative,sourceRecipe,closed,ancestry,checkout_text:raw,checkoutDelta,dual,adjacent};
}

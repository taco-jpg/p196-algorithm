function derivePostSevenWorkflow(old,d,c,inputParts,originalParts,G){
let t=old,groups=[];function rep(name,a,b,count){if(a===b)return;const parts=t.split(a),n=parts.length-1;if(!a||n===0||(count!==undefined&&n!==count))throw Error(name+" "+n);const before=G.textPin(t),regions=[];let off=0;for(let j=0;j<n;j++){off+=parts[j].length;regions.push({before_start_utf16:off,after_start_utf16:off+j*(b.length-a.length)});off+=a.length;}t=parts.join(b);groups.push({name,old:a,new:b,occurrences:n,regions,before,after:G.textPin(t)});}
rep("unit_slug","e8-foundation-after-crop623-intake01",c.branch.slice(9));rep("control_directory",c.old_ci,c.ci);
rep("wrapper_plan_digest","8998c16d3bf734d10427e19c51c5c9991fec82a84b95d9307b70450f5eeecece",G.textPin(d.outer).sha256,1);
rep("original_native_prefix","reports/research/EightSevenFifteenThreeCrop623Native02/52180825476",c.native_prefix);
rep("accepted_target_label","accepted Foundation prefix","accepted PostSeven prefix");
rep("input_step_label","Restore the exact accepted Crop623 forest","Restore the exact accepted Foundation624 forest",1);
rep("workflow_name_input","metadata intake over Crop623","metadata intake over Foundation624",1);
rep("saved_original_label","saved Foundation original","saved PostSeven original");
rep("original_assembler_filename","reassemble_foundation_original.py","reassemble_postseven_original.py");
rep("input_assembler_filename","reassemble_crop623.py","reassemble_foundation624.py");
rep("input_restore_filename","restore_crop623.py","restore_foundation624.py");
rep("accepted_target_approval","accepted_foundation_root.json","accepted_postseven_root.json",1);
rep("input_approval","accepted_crop_root.json","accepted_foundation624_root.json",1);
rep("original_native_guard","original_foundation_native_retried","original_postseven_native_retried",1);
rep("input_runtime_root","accepted623","accepted624");
rep("original_data_id","18005811063",String(c.original_archive.artifact_id));
rep("original_manifest_digest","5697cedc607952ceeaf24026600e4eff99bea4ed2568569477d68b071a56a3b4",c.original_parts.sha256,1);
rep("original_directory_digest","4cd082fe2a261e74f4bbef095bb0a327d9ad13c836d963436e4ef4e04b682fe6",c.directory.sha256,1);
rep("local_original_receipt_filename","foundation-original-reconstruction.json","postseven-original-reconstruction.json",1);
const originalBlock=t.match(/          sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode: false/)[1];
const basePaths=old.match(/          sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode: false/)[1].trim().split("\n").map(x=>x.trim().replace(/^\//,""));
const baseLeaves=basePaths.filter(x=>x.startsWith("research/ci/e8_hosted_native6_wrapper_v1/"));
const paths=[c.workflow,c.input_parts_path,...inputParts.parts.map(x=>x.path),c.input_packed.path.replace(/intake_delta_content.zip$/,"PACK_RECEIPT.json"),c.original_parts_path,...originalParts.parts.map(x=>x.path),c.source_bundle.path,c.native_prefix+"/original_output/result_packet/transport_artifact.json",...Object.values(JSON.parse(d.outer).approvals).map(x=>x.path),c.ci+"/ORIGINAL_ARCHIVE_DIRECTORY.json",c.ci+"/actual_parent/source_pins.json",c.ci+"/actual_result/source_pins.json",c.ci+"/hosted_prefix_intake.py",c.ci+"/intake_after_scalar_moving622_c458_history.py",c.ci+"/intake_after_scalar_moving622_reuse.py",c.ci+"/intake_delta_content_transport_after622_v1.py",c.ci+"/plan.json",c.ci+"/reassemble_postseven_original.py",c.ci+"/reassemble_foundation624.py",c.ci+"/restore_foundation624.py",...baseLeaves].sort();
if(new Set(paths).size!==paths.length)throw Error("duplicate runtime path");rep("complete_exact_runtime_selectors",originalBlock,paths.map(p=>"            /"+p+"\n").join(""),1);
let rev=t;for(const g of [...groups].reverse())for(const x of [...g.regions].reverse()){const p=x.after_start_utf16;if(rev.slice(p,p+g.new.length)!==g.new)throw Error("WF inverse");rev=rev.slice(0,p)+g.old+rev.slice(p+g.new.length);}if(rev!==old)throw Error("WF reverse");
return{text:t,paths,inverse:{before:G.textPin(old),after:G.textPin(t),groups,group_count:groups.length,region_count:groups.reduce((a,g)=>a+g.occurrences,0),complete_forward_and_reverse:true}};
}

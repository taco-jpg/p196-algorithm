function deriveSeventhWorkflow(before,C,oldOuter,newOuter,currentPins,parts,G){
 let text=before;const groups=[];
 const replace=(name,old,newText,expected)=>{const count=text.split(old).length-1;if(count===0||expected!==undefined&&count!==expected)throw Error(name+" occurrence "+count);const regions=[];let cursor=0,shift=0;for(;;){const start=text.indexOf(old,cursor);if(start<0)break;regions.push({before_start_utf16:start,before_end_utf16:start+old.length,after_start_utf16:start+shift,after_end_utf16:start+shift+newText.length});cursor=start+old.length;shift+=newText.length-old.length;}groups.push({name,old,new:newText,count,regions});text=text.split(old).join(newText);};
 const match=before.match(/          sparse-checkout: \|\n((?:            \/.*\n)+)/);
 if(!match)throw Error("Sparse block absent");const oldLines=match[1].trimEnd().split("\n"),oldPaths=oldLines.map(x=>x.trim().slice(1));
 if(oldPaths.length!==98||new Set(oldPaths).size!==98)throw Error("Baseline checkout count");
 const oldPrefix=oldOuter.intake_transport.original_delta_pack_receipt.path.split("/original_output/")[0];
 const newPaths=oldPaths.filter(p=>!p.startsWith(oldPrefix+"/")).map(p=>p
  .replace(oldOuter.workflow_path,C.workflow)
  .replace(oldOuter.wrapper.path.slice(0,oldOuter.wrapper.path.lastIndexOf("/")),C.ci)
  .replace("phase_nine_fifth_carry624_source.bundle","phase_nine_seventh_carry625_source.bundle")
  .replace("reassemble_carry624.py","reassemble_sixth_carry625.py")
  .replace("restore_carry624.py","restore_sixth_carry625.py"));
 newPaths.splice(1,0,C.input_parts_dir+"/PARTS.json",...parts.parts.map(x=>x.path),C.input_original_prefix+"/original_output/packed/PACK_RECEIPT.json");
 if(newPaths.length!==107||new Set(newPaths).size!==107)throw Error("Current checkout count");
 replace("complete_exact_107_path_sparse_checkout",match[1],newPaths.map(p=>"            /"+p+"\n").join(""),1);
 const oldCi=oldOuter.wrapper.path.slice(0,oldOuter.wrapper.path.lastIndexOf("/"));
 replace("control_directory",oldCi,C.ci);
 replace("branch_workflow_job_artifact_identity",oldOuter.branch.replace("research/",""),C.branch.replace("research/",""));
 replace("new_exact_outer_guard",G.textPin(JSON.stringify(oldOuter,null,2)+"\n").sha256,G.textPin(JSON.stringify(newOuter,null,2)+"\n").sha256,1);
 replace("wrapper_digest",oldOuter.wrapper.sha256,currentPins.wrapper.sha256,1);
 replace("wrapper_byte_guard","assert plan['wrapper']['bytes']=="+oldOuter.wrapper.bytes,"assert plan['wrapper']['bytes']=="+currentPins.wrapper.bytes,1);
 replace("packer_digest",oldOuter.helpers.packer.sha256,currentPins.packer.sha256,1);
 replace("current_assembler_filename","reassemble_carry624.py","reassemble_sixth_carry625.py",1);
 replace("current_original_prefix",oldPrefix,C.input_original_prefix);
 replace("current_parts_artifact","/original_member_parts/17990293410/","/original_member_parts/18025342376/",1);
 replace("current_parts_manifest_guard",oldOuter.intake_transport.delta_parts_manifest.sha256,C.parts_manifest.sha256,1);
 replace("target_step_and_title","PhaseNineFifth","PhaseNineSeventh",2);
 replace("accepted_forest_step_and_title","Carry-on-Tail624","Sixth-on-Carry625",2);
 let reverse=text;for(const r of groups.slice().reverse()){for(const p of r.regions.slice().reverse()){if(reverse.slice(p.after_start_utf16,p.after_end_utf16)!==r.new)throw Error("Reverse region "+r.name);reverse=reverse.slice(0,p.after_start_utf16)+r.old+reverse.slice(p.after_end_utf16);}}if(reverse!==before)throw Error("Whole workflow inverse");
 return {text,pin:G.textPin(text),checkout_paths:newPaths,inverse:{before:G.textPin(before),after:G.textPin(text),groups,group_count:groups.length,region_count:groups.reduce((s,x)=>s+x.count,0),whole_forward_exact:true,whole_reverse_exact:true}};
}

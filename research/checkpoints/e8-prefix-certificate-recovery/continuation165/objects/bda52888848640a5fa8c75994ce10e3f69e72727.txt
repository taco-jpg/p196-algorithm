(function derive(i,G){
 function apply(s,groups){const stages=[];for(const g of groups){if(g.from===g.to)throw Error("identity replacement "+g.label);const positions=[];let p=0;while((p=s.indexOf(g.from,p))>=0){positions.push(p);p+=g.from.length;}if(!positions.length)throw Error("missing literal "+g.label);if(g.count!==undefined&&positions.length!==g.count)throw Error("count "+g.label);const before=G.textPin(s),out=s.split(g.from).join(g.to);const current_positions=positions.map((v,k)=>v+k*(g.to.length-g.from.length));stages.push({...g,count:positions.length,before_pin:before,after_pin:G.textPin(out),before_positions_utf16:positions,after_positions_utf16:current_positions});s=out;}return{text:s,pin:G.textPin(s),stages};}
 const ns=[
 {label:"fixed_slug",from:"foundation-after-crop623-intake01",to:"seam-after-left624-intake02"},
 {label:"state_no_semantic_admission_label",from:"distinct_Foundation_on_Crop623_successor624_semantic_admission_performed",to:"distinct_Seam_on_LEFT624_successor625_semantic_admission_performed"}
 ];
 const publisherGroups=[...ns,
 {label:"report_prefix",from:"EightFoundationAfterCrop623Intake01",to:"EightSeamAfterLEFT624Intake02",count:1},
 {label:"original_run",from:"52195700673",to:String(i.producer.run),count:2},
 {label:"original_job",from:"161405521690",to:String(i.producer.job),count:1},
 {label:"original_head",from:"aade2e997597febfd4011619c3a33f4637f6d459",to:i.producer.head,count:1},
 {label:"receipt_id",from:"18012261453",to:String(i.originals.receipt.id),count:3},
 {label:"data_id",from:"18011861910",to:String(i.originals.data.id),count:3},
 {label:"receipt_bytes",from:"(445, \"c7c124",to:"("+i.originals.receipt.bytes+", \"c7c124",count:1},
 {label:"data_bytes",from:"(289189334, ",to:"("+i.originals.data.bytes+", ",count:1},
 {label:"receipt_sha256",from:"c7c124784f79af1ce13a9845d94474d52d4bcfedb6a0cef4e0954797a3245be8",to:i.originals.receipt.sha256,count:1},
 {label:"data_sha256",from:"9c77c014efb0b8334e48304bf42f4dc8dce7c86f9010494fe4e7f16ef62447f0",to:i.originals.data.sha256,count:1},
 {label:"output_packer_sha256",from:"b51dd0cbae426d540a62193ae5aa6e2a11b2aedef7b46258fe2ea918fd8e95d0",to:i.result.packer_sha256,count:1},
 {label:"current_intake_sha256",from:"e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55",to:i.result.intake_sha256,count:1},
 {label:"current_result_plan_sha256",from:"5fc092069eae290a6b003a9ee0cf5f88688d00bf8d603792c316031ca66988af",to:i.result.result_plan.sha256,count:1},
 {label:"packed_pair_count",from:'accepted["pairs"] == 624',to:'accepted["pairs"] == 625',count:1},
 {label:"metadata_pair_count",from:'intake["pairs"] == len(modules) == 624',to:'intake["pairs"] == len(modules) == 625',count:1},
 {label:"semantic_acceptance_false_label",from:'"original624_semantic_acceptance_claimed"',to:'"original625_semantic_acceptance_claimed"',count:1},
 {label:"receipt_retry_field",from:'"original_foundation_native_retried"',to:'"'+i.result.retry_field+'"',count:1},
 {label:"subject_documentation",from:"Foundation-on-Crop623",to:"Seam-on-LEFT624"},
 {label:"parent_documentation",from:"full admitted Crop623",to:"full admitted LEFT624",count:1}
 ];
 const p=apply(i.baseline.publisher.text,publisherGroups);
 const workflowGroups=[...ns,
 {label:"control_directory",from:"e8_foundation_after_crop623_intake01_first_result_collector01_v1",to:"e8_seam_after_left624_intake02_first_result_collector01_v1"},
 {label:"subject_documentation",from:"Foundation-on-Crop623",to:"Seam-on-LEFT624"},
 {label:"publisher_bytes_guard",from:"p.stat().st_size == 34519",to:"p.stat().st_size == "+p.pin.bytes,count:1},
 {label:"publisher_sha256_guard",from:i.baseline.publisher.pin.sha256,to:p.pin.sha256,count:1}
 ];
 const w=apply(i.baseline.workflow.text,workflowGroups);
 return {publisher:p,workflow:w,inverse:{schema:"p196.e8-seam625-intake02-first-result-collector-exact-inverses.v1",method:"Ordered literal groups with complete positional forward/reverse regions; no semantic code transforms",baseline:{publisher:i.baseline.publisher.pin,workflow:i.baseline.workflow.pin},current:{publisher:p.pin,workflow:w.pin},publisher_groups:p.stages,workflow_groups:w.stages}};
})

function generateFifthRecordRepair(input, pin) {
 const copy=x=>JSON.parse(JSON.stringify(x));
 const json=x=>JSON.stringify(x,null,2)+"\n";
 const need=(ok,msg)=>{if(!ok)throw Error(msg);};
 function literal(before,oldText,newText,count){let from=0,at,spans=[];while((at=before.indexOf(oldText,from))>=0){spans.push({before_start_utf16:at,before_end_utf16:at+oldText.length,before:oldText,after:newText});from=at+oldText.length;}need(spans.length===count,"literal occurrence count");let after=before;for(let i=spans.length-1;i>=0;i--)after=after.slice(0,spans[i].before_start_utf16)+newText+after.slice(spans[i].before_end_utf16);let shift=0;for(const s of spans){s.after_start_utf16=s.before_start_utf16+shift;s.after_end_utf16=s.after_start_utf16+newText.length;shift+=newText.length-oldText.length;}let reverse=after;for(let i=spans.length-1;i>=0;i--){const s=spans[i];need(reverse.slice(s.after_start_utf16,s.after_end_utf16)===s.after,"reverse span");reverse=reverse.slice(0,s.after_start_utf16)+s.before+reverse.slice(s.after_end_utf16);}need(reverse===before,"full reverse");return {text:after,spans};}
 const profile=JSON.parse(input.profile_before),oldBase=profile.fifth.expected_complete_record.provenance.native_source_binding.base_commit;
 need(json(profile)===input.profile_before,"exact profile serializer");
 need(oldBase==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d","old expected leaf");
 const nativePacket=JSON.parse(input.native_source_packet),newBase=nativePacket.base_commit;
 need(newBase==="d788998ed6ac44d7ec5c3549ab48990e47ec417d","actual native base");
 const changed=copy(profile);changed.fifth.expected_complete_record.provenance.native_source_binding.base_commit=newBase;
 const profileAfter=json(changed),profileLiteral=literal(input.profile_before,oldBase,newBase,1);
 need(profileLiteral.text===profileAfter,"one profile leaf only");
 const oldProfilePin=pin(input.profile_before),newProfilePin=pin(profileAfter);
 const adapter=literal(input.adapter_before,oldProfilePin.sha256,newProfilePin.sha256,2);
 const oldAdapterPin=pin(input.adapter_before),newAdapterPin=pin(adapter.text);
 const plan=JSON.parse(input.append_plan_before);need(json(plan)===input.append_plan_before,"exact plan serializer");
 need(plan.composition_profile.sha256===oldProfilePin.sha256&&plan.intake_sha256===oldAdapterPin.sha256,"old plan bindings");
 const planAfter=copy(plan);planAfter.composition_profile.sha256=newProfilePin.sha256;planAfter.intake_sha256=newAdapterPin.sha256;
 const planText=json(planAfter),planP=literal(input.append_plan_before,oldProfilePin.sha256,newProfilePin.sha256,1),planA=literal(planP.text,oldAdapterPin.sha256,newAdapterPin.sha256,1);
 need(planA.text===planText,"two plan digest leaves only");
 const packer=literal(input.output_packer_before,oldAdapterPin.sha256,newAdapterPin.sha256,1);
 need(input.output_packer_before.includes('INTAKE_SHA = "'+oldAdapterPin.sha256+'"'),"old packer guard");
 need(packer.text.includes('INTAKE_SHA = "'+newAdapterPin.sha256+'"'),"new packer guard");
 const files={profile_after:profileAfter,adapter_after:adapter.text,append_plan_after:planText,output_packer_after:packer.text};
 const inverse={schema:"p196.e8.fifth-after-sixth625-record-binding-repair02.exact-inverse.v1",groups:[
 {key:"profile",before:oldProfilePin,after:newProfilePin,json_paths:[{path:["fifth","expected_complete_record","provenance","native_source_binding","base_commit"],before:oldBase,after:newBase}],spans:profileLiteral.spans},
 {key:"adapter",before:oldAdapterPin,after:newAdapterPin,semantic_fields:["PROFILE_BINDING.sha256","PLAN_FIXED.composition_profile.sha256"],spans:adapter.spans},
 {key:"append_plan",before:pin(input.append_plan_before),after:pin(planText),json_paths:[{path:["composition_profile","sha256"],before:oldProfilePin.sha256,after:newProfilePin.sha256},{path:["intake_sha256"],before:oldAdapterPin.sha256,after:newAdapterPin.sha256}],spans:[...planP.spans,...planA.spans].sort((a,b)=>a.before_start_utf16-b.before_start_utf16)},
 {key:"output_packer",before:pin(input.output_packer_before),after:pin(packer.text),semantic_fields:["INTAKE_SHA"],spans:packer.spans}
 ],full_forward_reverse_verified:true,algorithm_changes:0,function_body_changes:0,equality_guard_changes:0,source_object_record_changes:0,actual626:null};
 return {files,inverse};
}

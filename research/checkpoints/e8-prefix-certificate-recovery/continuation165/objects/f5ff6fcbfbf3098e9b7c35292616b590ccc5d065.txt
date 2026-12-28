function DerivePostSevenLargeCollector(c,b,bp,bw,G){
 function apply(s,name,before,after,groups){if(!before||before===after)throw Error("empty/identity "+name);const ps=[];let at=0;while((at=s.indexOf(before,at))>=0){ps.push(at);at+=before.length;}if(!ps.length)throw Error("missing "+name);let out="",last=0;const aps=[];for(const x of ps){out+=s.slice(last,x);aps.push(out.length);out+=after;last=x+before.length;}out+=s.slice(last);groups.push({name,before,after,count:ps.length,before_positions_utf16:ps,after_positions_utf16:aps});return out;}
 function inverse(s,groups){for(const g of [...groups].reverse())for(let i=g.count-1;i>=0;i--){const pos=g.after_positions_utf16[i];if(s.slice(pos,pos+g.after.length)!==g.after)throw Error("inverse "+g.name);s=s.slice(0,pos)+g.before+s.slice(pos+g.after.length);}return s;}
 function expected(rows){return"EXPECTED = {\n"+rows.map(a=>"    "+a.id+": ("+a.bytes+', "'+a.sha256+'", "'+(a.label||a.role)+'"),').join("\n")+"\n}";}
 const pg=[],wg=[];let p=bp,w=bw;
 p=apply(p,"description","Preserve complete original Foundation-on-Crop623 intake01 archives and selected authoritative transport metadata.","Preserve complete original PostSeven-on-Foundation624 intake02 archives and selected authoritative transport metadata.",pg);
 p=apply(p,"collector_slug",b.branch.slice(9),c.slug,pg);
 p=apply(p,"producer_slug",b.producer.branch.slice(9),c.producer.branch.slice(9),pg);
 p=apply(p,"original_run","ORIGINAL_RUN = "+b.producer.run,"ORIGINAL_RUN = "+c.producer.run,pg);
 p=apply(p,"original_job","ORIGINAL_JOB = "+b.producer.job,"ORIGINAL_JOB = "+c.producer.job,pg);
 p=apply(p,"original_head",'ORIGINAL_HEAD = "'+b.producer.head+'"','ORIGINAL_HEAD = "'+c.producer.head+'"',pg);
 p=apply(p,"expected_originals",expected(b.selected_originals),expected(c.selected_originals),pg);
 p=apply(p,"output_prefix",'PREFIX = "'+b.output_prefix+'"','PREFIX = "'+c.output_prefix+'"',pg);
 p=apply(p,"packed_artifact","PACKED_ARTIFACT = "+b.selected_originals[1].id,"PACKED_ARTIFACT = "+c.selected_originals[1].id,pg);
 p=apply(p,"output_packer_sha256",'PACKER_SHA = "'+b.planned_result_contract.output_transport_not_invoked.sha256+'"','PACKER_SHA = "'+c.current_transport.packer.sha256+'"',pg);
 p=apply(p,"current_intake_sha256",'INTAKE_SHA = "'+b.planned_result_contract.input_helper_not_invoked.sha256+'"','INTAKE_SHA = "'+c.current_transport.intake.sha256+'"',pg);
 p=apply(p,"current_result_plan_sha256",'INTAKE_PLAN_SHA = "'+b.planned_result_contract.plan.sha256+'"','INTAKE_PLAN_SHA = "'+c.current_transport.plan.sha256+'"',pg);
 p=apply(p,"no_semantic_admission_field","distinct_Foundation_on_Crop623_successor624_semantic_admission_performed",c.current_transport.semantic_admission_field,pg);
 p=apply(p,"accepted_pairs","assert type(accepted[\"pairs\"]) is int and accepted[\"pairs\"] == 624","assert type(accepted[\"pairs\"]) is int and accepted[\"pairs\"] == 625",pg);
 p=apply(p,"scope_comment","    # This preserves original transport custody only; the full admitted Crop623\n    # and distinct Foundation-on-Crop623 successor admission still require independent semantic review.","    # This preserves original transport custody only; the full admitted Foundation624\n    # and distinct PostSeven-on-Foundation624 successor admission still require independent semantic review.",pg);
 p=apply(p,"intake_pairs","assert type(intake[\"pairs\"]) is int and intake[\"pairs\"] == len(modules) == 624","assert type(intake[\"pairs\"]) is int and intake[\"pairs\"] == len(modules) == 625",pg);
 p=apply(p,"observed_semantic_field","original624_semantic_acceptance_claimed",c.current_transport.observed_semantic_field,pg);
 p=apply(p,"receipt_first_order","        for aid in ("+b.download_order.join(", ")+"):","        for aid in ("+c.download_order.join(", ")+"):",pg);
 p=apply(p,"receipt_artifact_guard","assert aid == "+b.selected_originals[0].id+' and set(by_name) == {"ACTUAL_UPLOAD.json"}',"assert aid == "+c.selected_originals[0].id+' and set(by_name) == {"ACTUAL_UPLOAD.json"}',pg);
 p=apply(p,"actual_retry_field","original_foundation_native_retried",c.current_transport.upload_retry_field,pg);
 const pp=G.textPin(p);
 w=apply(w,"description","E8 Foundation-on-Crop623 intake01 original archives and selected transport publication","E8 PostSeven-on-Foundation624 intake02 original archives and selected transport publication",wg);
 w=apply(w,"collector_slug",b.branch.slice(9),c.slug,wg);
 w=apply(w,"control_directory",b.control_directory,c.control_dir,wg);
 w=apply(w,"publisher_size","assert p.stat().st_size == "+G.textPin(bp).bytes,"assert p.stat().st_size == "+pp.bytes,wg);
 w=apply(w,"publisher_digest",G.textPin(bp).sha256,pp.sha256,wg);
 w=apply(w,"no_semantic_admission_field","distinct_Foundation_on_Crop623_successor624_semantic_admission_performed",c.current_transport.semantic_admission_field,wg);
 if(inverse(p,pg)!==bp||inverse(w,wg)!==bw)throw Error("complete inverse");
 return{publisher:p,workflow:w,inverse:{schema:"p196.e8.postseven-foundation625-first-large-collector-exact-inverse.v1",baseline:{publisher:G.textPin(bp),workflow:G.textPin(bw)},current:{publisher:pp,workflow:G.textPin(w)},publisher:pg,workflow:wg,publisher_groups:pg.length,publisher_regions:pg.reduce((n,g)=>n+g.count,0),workflow_groups:wg.length,workflow_regions:wg.reduce((n,g)=>n+g.count,0),forward_and_reverse_exact:true,inverse_method:"Recorded selected occurrence positions, applied in reverse group and reverse occurrence order; unselected new-prefix occurrences are preserved.",algorithm_changes:0,resource_changes:0,archive_processing_body_literal_changes:["receipt_artifact_guard","actual_retry_field"],inactive_journal_branch_unchanged:true}};
}

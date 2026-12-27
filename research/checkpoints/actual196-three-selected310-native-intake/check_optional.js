function checkOptionalFourth(I,hashText){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),J=p=>JSON.parse(I.files[p]),o=J("optional_fourth/OPTIONAL_SELECTION_DELTA.json"),api=J("optional_fourth/API_BINDINGS.json");
 const s=I.files["optional_fourth/sources/SixteenNineSmallClockCompleteProfile.lean.txt"],a=I.files["optional_fourth/sources/ImportedAudit.lean.txt"],p=o.additional_provider,ps=I.files["optional_fourth/accepted-provider/SixteenNineSmallFivePredecessorProfile.lean.txt"],pa=I.files["optional_fourth/accepted-provider/ImportedAudit.lean.txt"];
 const pin=(text,exp)=>{const h=hashText(text);return h.bytes===exp.bytes&&h.sha256===exp.sha256&&h.git_blob===exp.git_blob;};
 C("optional not selected",o.selected===false&&o.status==="OUTSIDE_FIXED_THREE_GENUINE_PENDING"&&o.independent_review===null);
 C("optional author/source actual identities",o.source_origin==="cd5e947bf4592a4da8ba70b796ef8ac37818e740"&&o.author_final==="034ed37a18a250aebf87432e9696d43f56ac4724");
 C("optional full source pin",pin(s,o.source));C("optional full audit pin",pin(a,o.audit));
 C("only Foundation / accepted SixteenNineSmall imports",JSON.stringify(o.imports)===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.SixteenNineSmallFivePredecessorProfile"]));
 C("optional literal import lines",JSON.stringify(s.split(/\r?\n/).filter(x=>/^import /.test(x)).map(x=>x.slice(7).trim()))===JSON.stringify(o.imports));
 C("two endpoints / six and ten callers",api.endpoints.length===2&&api.endpoints[0].explicit_arguments===6&&api.endpoints[1].explicit_arguments===10);
 for(const e of api.endpoints){C("optional complete literal type "+e.name,s.includes(e.raw_public_type)&&a.includes(e.raw_public_type)&&e.raw_public_type===e.raw_expanded_audit_type);C("optional exact raw type pin "+e.name,pin(e.raw_public_type,e.raw_type_pin));C("optional exact callers "+e.name,e.callers.length===e.explicit_arguments);}
 C("accepted provider source exact",pin(ps,p.source)&&hashText(ps).sha256===p.accepted_record.source_sha256);C("accepted provider audit exact",pin(pa,p.audit));
 C("accepted provider imports Foundation only",JSON.stringify(p.imports)===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 C("existing optional object exact accepted pin",p.object.bytes===4081912&&p.object.git_blob==="47332c8dd7f7949d8a8c9019c00dbfc9c8a07075"&&p.object.sha256===p.accepted_record.object.sha256&&p.object.bytes===p.accepted_record.object.bytes);
 C("existing optional object leaf / unread",p.object_metadata.binding.entry.sha===p.object.git_blob&&p.object_metadata.binding.entry.size===p.object.bytes&&p.object.body_read===false&&p.object_metadata.body_read===false);
 C("no optional archive request",o.if_explicitly_selected.additional_original_archives===0);
 C("conditional four scope exact",o.if_explicitly_selected.new_module_count===4&&o.if_explicitly_selected.new_endpoint_count===6&&o.if_explicitly_selected.native_stage_count===12&&o.if_explicitly_selected.provider_count===104&&o.if_explicitly_selected.total_dag_modules===108);
 C("fixed THREE remains three",J("TARGETS.json").targets.length===3&&J("TARGETS.json").new_endpoint_count===4);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196-optional-fourth-intake-check-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Dependency/source metadata only. No genuine mathematical review or selection is inferred."};
}

function finalCustody(manifest, files, helperSource) {
  const {H,P}=Function(helperSource)();
  const rows=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(name,pass,detail)=>rows.push({name,passed:pass===true,...(detail===undefined?{}:{detail})});
  const raw=role=>files[manifest.roles[role].git_blob], js=role=>JSON.parse(raw(role));
  add("helper_exact",eq(H.ident(helperSource),manifest.helper));
  for(const [role,id] of Object.entries(manifest.roles))add("whole_input:"+role,typeof files[id.git_blob]==="string"&&eq(H.ident(files[id.git_blob]),id));
  const complete=js("AUTHOR_COMPLETE"),receipt=js("AUTHOR_RECEIPT"),decision=js("AUTHOR_DECISION"),api=js("API"),parentApi=js("PARENT_API");
  const inverse=js("INVERSE"),oldInverse=js("HISTORICAL_INVERSE"),ns=js("NAMESPACE_INVERSE"),arg=js("ARGUMENT"),oldArg=js("HISTORICAL_ARGUMENT");
  const core=js("CORE_REPORT"),correction=js("CORRECTION_REPORT"),ci=js("CORRECTION_REVIEW"),cr=js("CORRECTION_REPRODUCTION"),math=js("ORIGINAL_MATH_REVIEW");
  const source=raw("SOURCE"),parent=raw("PARENT"),closure=js("CLOSURE"),contracts=js("CONTRACT_INDEX");
  add("author_complete_member_count",complete.member_count===14&&complete.members.length===14);
  add("author_receipt_complete_identity",eq(receipt.complete,manifest.roles.AUTHOR_COMPLETE));
  add("author_receipt_decision_identity",eq(receipt.decision,manifest.roles.AUTHOR_DECISION)&&eq(complete.decision,manifest.roles.AUTHOR_DECISION));
  add("author_receipt_member_table",eq(receipt.members,complete.members.map(m=>({path:m.path,identity:m.identity}))));
  add("author_receipt_whole_flags",receipt.whole_complete_readback===true&&receipt.all_members_rehashed===true);
  for(const m of complete.members){
    add("author_member_rehash:"+m.path,eq(H.ident(m.body),m.identity));
    add("author_member_exact_standalone:"+m.path,files[m.identity.git_blob]===m.body);
  }
  for(const [key,role] of Object.entries({source:"SOURCE",public:"PUBLIC",full:"FULL",API:"API",inverse:"INVERSE",argument:"ARGUMENT"}))add("author_selected:"+key,eq(decision.selection[key],manifest.roles[role]));
  add("author_selected_generator",eq(decision.generator,manifest.roles.GENERATOR));
  add("author_selected_namespace_inverse",eq(decision.source_correction,manifest.roles.NAMESPACE_INVERSE));
  add("current_source_api",eq(api.source,manifest.roles.SOURCE)&&eq(api.public,manifest.roles.PUBLIC)&&eq(api.full,manifest.roles.FULL));
  add("current_parent_source",eq(parentApi.source,manifest.roles.PARENT));
  add("current_inherited_records_literal",eq(api.used_contracts,[...parentApi.declarations,...parentApi.used_contracts]));
  add("current_original20_binders",api.declarations.at(-1).binders===parentApi.declarations.at(-1).binders&&api.declarations.at(-1).arity===20);
  add("current_whole_parent_first",api.declarations.at(-1).type.startsWith("("+parentApi.declarations.at(-1).type+") ∧"));
  add("inverse_source_parent",eq(inverse.source,manifest.roles.SOURCE)&&eq(inverse.parent,manifest.roles.PARENT));
  add("inverse_historical_source_parent",eq(inverse.historical_source,manifest.roles.OLD_SOURCE)&&eq(inverse.historical_parent,manifest.roles.OLD_PARENT));
  add("inverse_exact_original20",eq(inverse.original20,oldInverse.original20));
  add("inverse_exact_audit",eq(inverse.audit,oldInverse.audit));
  const rebuilt=inverse.source_parts.map(p=>p.kind==="literal"?p.text:P.apiDecl(parent,p.name,manifest.roles.PARENT.git_blob,p.name==="Cell"?"def":"theorem").declaration).join("");
  add("selected_inverse_reconstructs_source",rebuilt===source);
  add("selected_full_inverse",inverse.audit.full_prefix+raw("PARENT_FULL")+inverse.audit.full_suffix===raw("FULL"));
  add("three_private_parts",inverse.source_parts.filter(p=>p.kind==="parent_declaration").length===3);
  for(const p of inverse.source_parts.filter(p=>p.kind==="parent_declaration")){
    const d=P.apiDecl(parent,p.name,manifest.roles.PARENT.git_blob,p.name==="Cell"?"def":"theorem");
    add("new_parent_part:"+p.name,p.owner===manifest.roles.PARENT.git_blob&&p.offset===d.offset&&api.declarations.find(x=>x.name===p.name).declaration===d.declaration);
  }
  add("three_namespace_changes",ns.changes.length===3&&ns.literal_mathematical_declarations===23);
  for(const c of ns.changes){
    const old=files[c.before.git_blob],current=files[c.after.git_blob],at=c.offset_utf16;
    add("namespace_forward:"+c.after.git_blob,current===old.slice(0,at)+c.inserted+old.slice(at));
    add("namespace_inverse:"+c.after.git_blob,old===current.slice(0,at)+current.slice(at+c.inserted.length));
    add("namespace_exact_opener:"+c.after.git_blob,c.inserted==="open Direct196Nongrowth.TwoEntryCoupledNineBandCore\n"&&c.inserted_bytes===52&&H.ident(current).bytes-H.ident(old).bytes===52);
    for(const d of c.declarations){
      const oldDecl=P.apiDecl(old,d.name,c.before.git_blob,d.kind),newDecl=P.apiDecl(current,d.name,c.after.git_blob,d.kind);
      add("namespace_record_join:"+c.after.git_blob+"/"+d.name,oldDecl.declaration===newDecl.declaration&&eq(H.ident(newDecl.declaration),d.declaration_identity)&&oldDecl.offset===d.old_offset&&newDecl.offset===d.new_offset);
    }
  }
  add("namespace_current_five_apis",eq(ns.selected_api_ids,[manifest.roles.ANCESTOR_API,manifest.roles.PARENT_API,manifest.roles.FF_API,manifest.roles.ATTACHMENT_API,manifest.roles.API]));
  add("argument_history",arg.historical_argument===manifest.roles.HISTORICAL_ARGUMENT.git_blob&&eq(arg.historical_closed_parent,oldArg.closed_parent));
  add("argument_15_unchanged_topics",arg.topics.length===15&&oldArg.topics.length===15);
  for(let i=0;i<arg.topics.length;i++){
    const a=arg.topics[i],b=oldArg.topics[i],{source_offset_utf16:ao,...ar}=a,{source_offset_utf16:bo,...br}=b;
    add("argument_exact_delta:"+a.topic,eq(ar,br)&&ao===bo+52&&source.slice(ao,ao+a.needle.length)===a.needle);
  }
  add("historical_core_failure_retained",core.passed===874&&core.total===876&&core.failed.length===2);
  add("historical_finding_retained",ci.source_first_review.finding===manifest.roles.FINDING.git_blob&&ci.source_first_review.reopening===manifest.roles.REOPENING.git_blob);
  add("mathematical_inspection_reused",math.topics.length===32&&math.source.git_blob===manifest.roles.OLD_SOURCE.git_blob&&closure.mathematical_reuse.record.git_blob===manifest.roles.ORIGINAL_MATH_REVIEW.git_blob);
  add("correction2201_saved",correction.passed===2201&&correction.total===2201&&correction.failed.length===0&&cr.byte_exact===true&&eq(cr.report,manifest.roles.CORRECTION_REPORT)&&eq(cr.actual,manifest.roles.CORRECTION_REPORT));
  for(const [field,role] of Object.entries({source:"SOURCE",api:"API",parent_source:"PARENT",parent_api:"PARENT_API",ancestor_source:"ANCESTOR",ancestor_api:"ANCESTOR_API",ff325_api:"FF_API",aec8_api:"ATTACHMENT_API"}))add("existing_correction_selection:"+field,ci.selected[field]===manifest.roles[role].git_blob);
  add("current_pending_history_literal",api.namespace_resolution_correction.source_resolution_review==="PENDING390");
  add("final_closure_is_additive",closure.history.includes("Pending-at-construction")&&closure.source_resolution.disposition==="CLOSED_FOR_THE_EXACT_THREE_CORRECTED_SOURCES_AND_FIVE_REBOUND_APIS");
  add("ff325_generator_no_affected_pins",js("GENERATOR_INSPECTION").matches.length===0&&ns.ff325_generator_inspection===manifest.roles.GENERATOR_INSPECTION.git_blob);
  add("fresh_contract_index_literal",eq(contracts.fresh,api.declarations));
  add("inherited_contract_count",contracts.inherited.length===59);
  for(let i=0;i<contracts.inherited.length;i++){
    const d=api.used_contracts[i],r=contracts.inherited[i];
    add("inherited_contract_digest:"+i,r.index===i&&r.qualified===d.qualified&&r.owner===d.owner&&eq(r.record,H.ident(JSON.stringify(d,null,2)+"\n"))&&eq(r.header,H.ident(d.header))&&eq(r.declaration,H.ident(d.declaration)));
  }
  const authorCfg=js("AUTHOR_INPUTS");
  add("author_inputs_21",Object.keys(authorCfg.roles).length===21);
  for(const [role,id] of Object.entries(authorCfg.roles))add("author_input_join:"+role,eq(id,manifest.roles[role]));
  add("author_helper_identity",eq(authorCfg.helper,manifest.roles.AUTHOR_HELPER));
  const replay=Function("helperSource","inputText","files",raw("AUTHOR_CHECKER"))(raw("AUTHOR_HELPER"),raw("AUTHOR_INPUTS"),files);
  const replayText=JSON.stringify(replay,null,2)+"\n";
  add("author_report111_exact",replay.checks===111&&replay.passed===111&&replay.failed===0&&replayText===raw("AUTHOR_REPORT"));
  add("author_saved_reproduction_join",js("AUTHOR_REPRODUCTION").byte_exact===true&&eq(js("AUTHOR_REPRODUCTION").report,manifest.roles.AUTHOR_REPORT)&&eq(js("AUTHOR_REPRODUCTION").reproduced_report,H.ident(replayText)));
  add("public_full_counts",eq(api.counts.public,[5,83,1])&&eq(api.counts.full,[489,5128,273])&&api.counts.terminal_rfl===267&&api.counts.recursive===5&&api.counts.constructor===1);
  add("ending_rfl_count_qualification",authorCfg.expected.full_terminal_rfl===272&&authorCfg.expected.full_definition_assertions===273&&267+5===272&&272+1===273);
  for(const [role,obj] of [["AUTHOR_COMPLETE",complete],["AUTHOR_RECEIPT",receipt],["AUTHOR_DECISION",decision],["NAMESPACE_INVERSE",ns],["INVERSE",inverse],["ARGUMENT",arg],["CLOSURE",closure]]){
    for(const name of ["lean","native","host","provider","ref"])add("required_execution_zero:"+role+"/"+name,Object.prototype.hasOwnProperty.call(obj.execution,name)&&obj.execution[name]===0);
  }
  add("receipt_no_enumeration",Object.prototype.hasOwnProperty.call(receipt.execution,"enumeration")&&receipt.execution.enumeration===0);
  add("closure_no_enumeration",Object.prototype.hasOwnProperty.call(closure.execution,"enumeration")&&closure.execution.enumeration===0);
  return {schema:"p196-one-eight-selected-independent-final-report-v1",status:rows.every(r=>r.passed)?"PASS_SOURCE_API_CUSTODY_ONLY_UNCOMPILED":"CHANGES_REQUESTED",passed:rows.filter(r=>r.passed).length,total:rows.length,failed:rows.filter(r=>!r.passed),checks:rows,reused:{mathematics:32,namespace_checks:[2201,2201],historical_core:[874,876],author_reproduction:[111,111]},selection:{source:manifest.roles.SOURCE,api:manifest.roles.API,public:manifest.roles.PUBLIC,full:manifest.roles.FULL},qualification:"Only final custody, exact code/data reproduction, inverse joins 和 additive selected-source resolution; earlier mathematics and2201 checks are reused, not re-executed as new proof verification.",execution:{lean:0,native:0,host:0,provider:0,ref:0,enumeration:0}};
}
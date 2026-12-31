function verifyTenContinuation(input, H) {
  const checks=[];
  const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const count=(s,needle)=>s.split(needle).length-1;
  const sameId=(s,id)=>{const a=H.ident(s);return ["bytes","sha256","git_blob"].every(k=>a[k]===id[k]);};
  function mask(s) {
    let out="",block=0,line=false,str=false;
    for(let i=0;i<s.length;i++){
      const a=s[i],b=s[i+1];
      if(line){if(a==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(block){if(a==="/"&&b==="-"){block++;out+="  ";i++;}
        else if(a==="-"&&b==="/"){block--;out+="  ";i++;}
        else out+=a==="\n"?"\n":" ";continue;}
      if(str){if(a==="\\"&&b!==undefined){out+="  ";i++;}else if(a==='"'){str=false;out+=" ";}else out+=a==="\n"?"\n":" ";continue;}
      if(a==="-"&&b==="-"){line=true;out+="  ";i++;}
      else if(a==="/"&&b==="-"){block=1;out+="  ";i++;}
      else if(a==='"'){str=true;out+=" ";}
      else out+=a;
    }
    return out;
  }
  function parts(dec) {
    const m=/^(?:(?:private|protected) )?(def|theorem)\s+([A-Za-z0-9_'.]+)\s*/.exec(dec);
    if(!m)throw Error("unsupported declaration");
    const masked=mask(dec);let depth=0,colon=-1,sep=-1;
    for(let i=m[0].length;i<masked.length;i++){
      const c=masked[i];
      if("({[".includes(c))depth++;
      else if(")}]".includes(c))depth--;
      if(c===":"&&depth===0&&masked[i+1]!=="="&&colon<0)colon=i;
      if(c===":"&&masked[i+1]==="="&&depth===0&&colon>=0){
        if(m[1]==="def" || /^\s*by\b/.test(masked.slice(i+2))){sep=i;break;}
      }
    }
    if(colon<0||sep<0)throw Error("missing complete declaration delimiter: "+m[2]);
    const binders=dec.slice(m[0].length,colon).trim();
    const b=mask(binders);const args=[];
    for(let i=0;i<b.length;){
      if(!"({[".includes(b[i])){i++;continue;}
      let start=++i,n=1;
      while(i<b.length&&n){if("({[".includes(b[i]))n++;else if(")}]".includes(b[i]))n--;i++;}
      const inner=b.slice(start,i-1);let d=0,c=-1;
      for(let j=0;j<inner.length;j++){if("({[".includes(inner[j]))d++;else if(")}]".includes(inner[j]))d--;if(inner[j]===":"&&d===0){c=j;break;}}
      if(c<0)throw Error("untyped binder");
      args.push(...inner.slice(0,c).trim().split(/\s+/));
    }
    return {kind:m[1],name:m[2],header:dec.slice(0,sep).trim(),binders,
      type:dec.slice(colon+1,sep).trim(),body:dec.slice(sep+2).trim(),args};
  }
  const component=input.components, api=input.api, inverse=input.inverse;
  add("whole_author_complete_identity",sameId(input.complete,input.complete_identity));
  add("whole_author_receipt_identity",sameId(input.receipt,input.receipt_identity));
  const complete=JSON.parse(input.complete);
  add("author_member_count_17",complete.members.length===17);
  for(const r of complete.members)add("member_identity:"+r.path,sameId(r.body,r.identity));
  add("whole_parent_complete_identity",sameId(input.parent_complete,api.inherited.complete));
  const parent=JSON.parse(input.parent_complete);
  for(const r of parent.members)add("parent_member_identity:"+r.path,sameId(r.body,r.identity));
  add("parent_audit_identity",sameId(input.parent_audit,api.inherited.whole_audit));
  const selected=[...api.new_public,...api.additional_imported];
  const parsed={};
  for(const r of selected){
    const owner=input.owners[r.owner.git_blob];const p=parts(r.declaration);parsed[r.qualified]=p;
    add("owner_identity:"+r.qualified,sameId(owner,r.owner));
    add("literal_complete_declaration:"+r.qualified,owner.includes(r.declaration));
    add("source_header:"+r.qualified,p.header===r.header);
    add("source_binders:"+r.qualified,p.binders===r.binders);
    add("source_result_type:"+r.qualified,p.type===r.type);
    add("ordered_arguments:"+r.qualified,JSON.stringify(p.args)===JSON.stringify(r.args)&&p.args.length===r.arity);
    add("complete_definition_or_proof_body:"+r.qualified,p.body===r.body);
    const audit=api.new_public.includes(r)?component.public:component.additional;
    const bodyCorrection=api.imported_let_delimiters.find(x=>x.qualified===r.qualified);
    const body=bodyCorrection?bodyCorrection.audit_body:p.body;
    const call=r.qualified+" "+r.args.join(" ");
    const want=r.kind==="def"
      ?"example "+p.binders+" : "+call+" ↔ ("+body+") := by exact Iff.rfl"
      :"example "+p.binders+" : "+p.type+" := by exact "+call;
    add("full_audit_application:"+r.qualified,norm(audit).includes(norm(want)));
    add("whole_audit_application:"+r.qualified,norm(component.whole).includes(norm(want)));
    add("single_component_axiom_query:"+r.qualified,count(audit,"#print axioms "+r.qualified+"\n")===1);
    add("single_whole_axiom_query:"+r.qualified,count(component.whole,"#print axioms "+r.qualified+"\n")===1);
  }
  for(const row of api.private_copies){
    add("private_source_copy:"+row.name,input.owners[row.owner.git_blob].includes(row.declaration));
    add("private_target_copy:"+row.name,component.raw.includes(row.declaration));
  }
  add("literal_transport_copy_in_parent",input.owners[api.literal_transport_copy.owner.git_blob].includes(api.literal_transport_copy.body));
  add("literal_transport_copy_in_selected",component.actual.includes(api.literal_transport_copy.body));
  for(const row of inverse.same_predicate_body_joins){
    const old=input.parent_api.new_public.find(x=>x.name===row.parent);
    const now=api.new_public.find(x=>x.name===row.selected);
    add("parent_predicate_exact:"+row.parent,old.body===row.parent_body);
    add("same_existential_body_extension:"+row.selected,now.body===row.prefix+row.parent_body+row.suffix);
    add("inverse_body_reconstruction:"+row.selected,now.body.slice(row.prefix.length,now.body.length-row.suffix.length)===old.body);
  }
  const post=api.additional_imported.find(x=>x.name==="same_post_return");
  const retained=api.new_public.find(x=>x.name==="RetainedPostReturn");
  add("entire_post_return_type_is_definition",post.type===retained.body);
  add("post_return_is_current_7362",post.owner.git_blob==="7362c06975febbc82495338138d618f525457cfb");
  for(const r of api.imported_let_delimiters){
    const row=api.additional_imported.find(x=>x.qualified===r.qualified);
    add("source_let_body_exact:"+r.qualified,row.body===r.definition_body);
    const delimited=r.definition_body.split("\n").map(l=>/^\s*let\b/.test(l)?l+";":l).join("\n");
    add("semicolon_only_body_delta:"+r.qualified,delimited===r.audit_body);
    add("complete_let_value_and_continuation:"+r.qualified,!/let[^\n]*:=\s*$/.test(r.audit_body));
  }
  const parentEndpoint=input.parent_api.new_public.find(r=>r.name==="retain_same_ten_zero_exclusion");
  const endpoint=api.new_public.find(r=>r.name==="retain_same_ten_continuation");
  add("all_original_nine_binders_literal",parentEndpoint.binders===endpoint.binders&&endpoint.arity===9);
  add("original_nine_api_map_exact",api.original_nine.binders===endpoint.binders);
  add("single_original_nine_parent_call",count(component.actual,"retain_same_ten_zero_exclusion t P d p g ht old fourth start")===1);
  add("retained_parent_precedes_existing_predicate",api.new_public.find(r=>r.name==="ActualTenContinuationHistory").body.startsWith("ActualTenZeroExcludedHistory t P d p g ∧"));
  const wholeQueries=[...component.whole.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
  const parentQueries=[...input.parent_audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
  add("whole_124_distinct_queries",wholeQueries.length===124&&new Set(wholeQueries).size===124);
  add("original_103_queries_retained_in_order",JSON.stringify(wholeQueries.slice(0,103))===JSON.stringify(parentQueries));
  add("new_query_order_exact",JSON.stringify(wholeQueries.slice(103))===JSON.stringify(selected.map(r=>r.qualified)));
  add("whole_124_examples",[...component.whole.matchAll(/^example\b/gm)].length===124);
  add("raw_four_queries_41_args",api.new_public.filter(r=>r.owner.git_blob===input.raw_pin).length===4&&api.new_public.filter(r=>r.owner.git_blob===input.raw_pin).reduce((n,r)=>n+r.arity,0)===41);
  add("actual_six_queries_47_args",api.new_public.filter(r=>r.owner.git_blob===input.actual_pin).length===6&&api.new_public.filter(r=>r.owner.git_blob===input.actual_pin).reduce((n,r)=>n+r.arity,0)===47);
  add("new_21_queries_139_args",selected.length===21&&selected.reduce((n,r)=>n+r.arity,0)===139);
  add("whole_763_ordered_arguments",api.inherited.inventory.arguments===624&&selected.reduce((n,r)=>n+r.arity,0)+624===763);
  add("whole_72_full_body_checks",api.inherited.inventory.body_checks===56&&selected.filter(r=>r.kind==="def").length+56===72);
  const inputs=[input.parent_audit,component.raw_audit,component.actual_audit,component.additional];
  const imports=[...new Set(inputs.flatMap(s=>s.match(/^import .+$/gm)||[]))];
  const assembled=imports.join("\n")+"\n\n"+inputs.map(s=>s.replace(/^import .*\n/gm,"").trim()).join("\n\n")+"\n";
  add("whole_audit_exact_hoist_only_assembly",assembled===component.whole);
  for(const r of inverse.additions)add("additive_inverse_exact:"+r.path,sameId(r.body,r.identity)&&input.by_path[r.path]===r.body);
  add("no_parent_mutation",inverse.resources_and_sources_changed_in_parent===0);
  for(const [label,s]of [["raw",component.raw],["actual",component.actual]]){
    const clean=mask(s);
    add("no_admitted_proof_or_native_escape:"+label,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean));
    add("no_limit_override:"+label,!/\bmaxHeartbeats\b|\bmaxRecDepth\b/.test(clean));
    add("explicit_autoImplicit_false:"+label,s.includes("set_option autoImplicit false"));
    add("explicit_async_false:"+label,s.includes("set_option Elab.async false"));
  }
  add("raw_exact_direct_import",JSON.stringify(component.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.TwoEntryTenZeroObstructionCore"]));
  add("actual_exact_three_imports",JSON.stringify(component.actual.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.TwoEntryTenContinuationTransportCore","import P196.Direct196Nongrowth.TwoEntryActualTenZeroExclusion","import P196.Direct196Nongrowth.TwoEntryPostReturnCarryCore"]));
  add("actual_prefix_namespace_open",component.actual.includes("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection"));
  add("no_new_canonical_choice",!/\b(previous_columns|canonical_exists|Classical\.choose)\b/.test(mask(component.actual)));
  const regression=parts("theorem regression (n : Nat) : let age := 2 * n - 2; age + 2 = 2 * n := by omega");
  add("text_scanner_retains_result_let_initializer",regression.type==="let age := 2 * n - 2; age + 2 = 2 * n");
  add("text_scanner_not_Lean_execution",true,"Delimiter/binder text comparison only; Lean/parser/native unexecuted.");
  return {schema:"P196_TEN_CONTINUATION_INDEPENDENT_DATA_CHECKS_V1",
    status:checks.every(x=>x.pass)?"PASS_TEXT_DATA_ONLY_UNCOMPILED":"REVIEW_CHECK_FAILURE",
    total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,
    native_runs:0,host_actions:0,Lean_parser_runs:0,enumerations:0,provider_proofs:0};
}
return verifyTenContinuation;
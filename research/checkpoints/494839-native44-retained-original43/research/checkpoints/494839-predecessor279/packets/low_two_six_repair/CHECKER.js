function checkRepair(oldApi,api,inverse,H){
 const c=[];const add=(id,pass)=>c.push({id,pass:!!pass});
 const module="P196.W20ScalarT240.Terminal13LowTwoSixSixthActual";
 const newDs=api.own.filter(d=>d.module===module),oldDs=oldApi.own.filter(d=>d.module===module);
 const oldText=inverse.old_source_text,currentText=inverse.current_source_text;
 for(let i=0;i<newDs.length;i++){
  add("complete-type:"+newDs[i].name,newDs[i].type===oldDs[i].type);
  add("name-order:"+newDs[i].name,newDs[i].name===oldDs[i].name);
  add("changed-exactly:"+newDs[i].name,["retained_two_six","retained_six_fourth"].includes(newDs[i].name)?newDs[i].full!==oldDs[i].full:newDs[i].full===oldDs[i].full);
 }
 let forward=oldText,reverse=currentText;
 for(const e of inverse.edits){forward=forward.replace(e.old_full,e.new_full);reverse=reverse.replace(e.new_full,e.old_full);}
 add("whole-forward",forward===currentText);add("whole-reverse",reverse===oldText);
 add("import-header",currentText.split("\n\n")[0]===oldText.split("\n\n")[0]);
 for(const pattern of [/^set_option.*$/gm,/^#print axioms.*$/gm])add("operative:"+pattern.toString(),JSON.stringify(currentText.match(pattern))===JSON.stringify(oldText.match(pattern)));
 for(const s of api.whole_sources)add("source-pin:"+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const d of [...api.own,...api.called]){
  const s=api.whole_sources.find(s=>s.module===d.module);
  add("source-path:"+d.qualified_name,s.path===d.source_file);
  add("span:"+d.qualified_name,s.source_text.slice(d.span.char_start,d.span.char_end)===d.full);
  add("full-pin:"+d.qualified_name,JSON.stringify(H.pin(d.full))===JSON.stringify(d.full_pin));
  add("type-pin:"+d.qualified_name,JSON.stringify(H.pin(d.type))===JSON.stringify(d.type_pin));
  add("body-pin:"+d.qualified_name,JSON.stringify(H.pin(d.body))===JSON.stringify(d.body_pin));
  add("assembly:"+d.qualified_name,d.type+d.separator+d.body===d.full);
 }
 add("profile-type-unchanged",api.metadata_amendment.current_record.type===api.metadata_amendment.old_record.type);
 add("original-failure-bound",JSON.parse(api.native_adoption.failed_actual_receipt.text).source_git_blob===inverse.old_source.git_blob);
 add("pure-acceptance-bound",JSON.parse(api.native_adoption.pure_receipt.text).source_git_blob===inverse.accepted_pure.source.git_blob);
 return {schema:"frontier.narrow-proof-repair-comparison.v1",checks:c,pass:c.filter(x=>x.pass).length,fail:c.filter(x=>!x.pass).length,qualification:"Static source/interface/inverse checks only; the original stack overflow is not localized and no current native outcome is assumed."};
}

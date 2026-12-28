(function buildSixthCollector(old,oldWF,G,cfg){
 const groups=[];function replace(s,label,before,after){const count=s.split(before).length-1;if(count<1)throw Error("Missing "+label);const prior=G.textPin(s),out=s.split(before).join(after),occurrences_before=[];let at=0;while((at=s.indexOf(before,at))>=0){occurrences_before.push(at);at+=before.length;}const occurrences_after=occurrences_before.map((p,i)=>p+i*(after.length-before.length));groups.push({label,before,after,count,occurrences_before,occurrences_after,before_full:prior,after_full:G.textPin(out)});return out;}
 let src=old;
 const edits=[
 ["display","Carry-on-Tail624 intake01","Sixth-on-Carry625 intake02"],
 ["collector_scope","e8-carry-tail624-intake01-first-result-collector01","e8-sixth-after-carry624-intake02-first-result-collector01"],
 ["run","52141792589","52231329807"],["job","161232224993","161519625268"],
 ["head","92843566ea690f48ee2a4a56c2a3b291827c90ca","ec9913c3c661bdcdd85c6e6aea300caaf8bad9a5"],
 ["receipt_id","17990224019","18025048962"],["data_id","17990293410","18025342376"],
 ["receipt_size","(443,","(444,"],["data_size","293113962","333131892"],
 ["receipt_digest","cd5e39fded0be656356de21dd58234fc14788f8499def7fbdbc9c702d5162be1","18737280223d4c0c57788f004fea1083196179261ea6d4a5655d9b499d16ffcd"],
 ["data_digest","145bfca99b8b669fcd882ceaf76d3845b007395dea922f99bdd9b526e0cc8be0","84e3a7bc1cc66233c678915c1c8764e2ec652bfbbb0c42bfe36df062f12461f5"],
 ["output_prefix","EightCarry08AfterTail623Intake01","EightSixthAfterCarry624Intake02"],
 ["packer","484b6de37b1d756ff3831d89fb3bf15a6f3a7d4049209feaf9ac430e5f1546e2",cfg.producer.packer.sha256],
 ["controller","e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",cfg.producer.controller.sha256],
 ["source_plan","17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff",cfg.producer.result_plan.sha256],
 ["semantic_label","distinct_Carry_on_Tail624_semantic_admission_performed","distinct_Sixth_on_Carry625_semantic_admission_performed"],
 ["pack_count",'accepted["pairs"] == 624','accepted["pairs"] == 625'],
 ["actual_count",'len(modules) == 624','len(modules) == 625'],
 ["predecessor_comment","full admitted Tail623","full admitted Carry624"],
 ["successor_comment","distinct Carry-on-Tail624 admission","distinct Sixth-on-Carry625 admission"],
 ["original_master",'successor["original_master_status"] == "failed"','successor["original_master_status"] == "passed"'],
 ["acceptance_label","original624_semantic_acceptance_claimed","original625_semantic_acceptance_claimed"],
 ["producer_scope","e8-carry08-after-tail623-intake01","e8-sixth-after-carry624-intake02"],
 ["native_no_retry","original_carry_native_retried","original_sixth_native_retried"]];
 for(const [label,b,a]of edits)src=replace(src,label,b,a);
 const sourceGroups=groups.splice(0),pin=G.textPin(src);let wf=oldWF;
 const wEdits=[
 ["display","Carry-on-Tail624 intake01","Sixth-on-Carry625 intake02"],
 ["scope","e8-carry-tail624-intake01-first-result-collector01","e8-sixth-after-carry624-intake02-first-result-collector01"],
 ["path","e8_carry_tail624_intake01_first_result_collector01_v1","e8_sixth_after_carry624_intake02_first_result_collector01_v1"],
 ["source_bytes","p.stat().st_size == 34424","p.stat().st_size == "+pin.bytes],
 ["source_digest",cfg.baseline.publisher.sha256,pin.sha256],
 ["semantic_label","distinct_Carry_on_Tail624_semantic_admission_performed","distinct_Sixth_on_Carry625_semantic_admission_performed"]];
 for(const [label,b,a]of wEdits)wf=replace(wf,label,b,a);
 return{source:src,workflow:wf,source_pin:pin,workflow_pin:G.textPin(wf),derivation:{schema:"p196.e8.sixth-intake02.collector-exact-derivation.v1",source_groups:sourceGroups,workflow_groups:groups,source_before:G.textPin(old),source_after:pin,workflow_before:G.textPin(oldWF),workflow_after:G.textPin(wf),all_other_text_unchanged:true,resources_changed:false}};
})

function check(input,manifest){
 const {H,P}=Function(input.helper)(),pc=input.parser_carrier;
 const {P:AP,A}=Function(pc.slice(0,pc.indexOf("\nfunction "))+"\n;return {P,A};")();
 const records=[],put=(id,pass)=>records.push({id,pass:pass===true}),eq=(id,a,b)=>put(id,JSON.stringify(a)===JSON.stringify(b));
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),parse=k=>JSON.parse(input[k]),by={};
 for(const row of manifest.inputs){
  const body=input[row.key];put("input."+row.key+".present",typeof body==="string");if(typeof body!=="string")continue;
  const observed=H.ident(body);for(const f of["bytes","sha256","git_blob"])eq("input."+row.key+"."+f,observed[f],row.identity[f]);by[observed.git_blob]=body;
 }
 const api=parse("api"),inv=parse("inverse"),supply=parse("supply"),equations=parse("equations"),topics=parse("topics"),history=parse("history"),binding=parse("parent_binding");
 const sid=H.ident(input.source),own=api.own_declarations;
 eq("selected.source",api.selected.source,sid);eq("selected.public",api.selected.public_audit,H.ident(input.public));eq("selected.full",api.selected.full_audit,H.ident(input.full));eq("manifest.source",manifest.selected_source,sid);
 const names=[...P.scanLean(input.source).matchAll(/^(?:private )?(?:def|theorem)\s+(\w+)/gm)].map(x=>x[1]);
 eq("own.names",names,["Cell","actual_ng_cell","actual_growing_eq","EarlierQOneActualPorts","actual_earlier_q12_impossible","earlier_q_one_not_after_twelve"]);
 eq("own.count",own.length,6);
 for(const d of own){const actual=P.apiDecl(input.source,d.name,sid.git_blob);for(const f of["qualified","header","binders","type","body","args","declaration"])eq("own."+d.name+"."+f,actual[f],d[f]);}
 eq("copies.count",api.literal_private_copies.length,3);
 for(const copy of api.literal_private_copies){const owner=by[copy.owner.git_blob];put("copy."+copy.name+".owner",typeof owner==="string");if(!owner)continue;const donor=P.apiDecl(owner,copy.name,copy.owner.git_blob);eq("copy."+copy.name+".record",copy.declaration,donor.declaration);eq("copy."+copy.name+".selected",P.apiDecl(input.source,copy.name,sid.git_blob).declaration,donor.declaration);eq("copy."+copy.name+".identity",copy.identity,H.ident(copy.declaration));}
 function replay(tr,label){
  eq(label+".original_identity",H.ident(tr.original),tr.original_identity);
  let forward=tr.original;
  for(const step of tr.steps){
   eq(label+".step."+step.id+".before_identity",H.ident(forward),step.before_identity);
   eq(label+".step."+step.id+".units",step.offset_unit,"UTF16_CODE_UNITS");
   const actual=[];let p=0,j;while((j=forward.indexOf(step.before,p))>=0){actual.push(j);p=j+step.before.length;}
   eq(label+".step."+step.id+".positions",actual,step.spans.map(s=>s.before_offset));
   for(let i=step.spans.length-1;i>=0;i--){const s=step.spans[i];eq(label+".step."+step.id+".offset."+i,s.after_offset,s.before_offset+i*(step.after.length-step.before.length));forward=forward.slice(0,s.before_offset)+step.after+forward.slice(s.before_offset+step.before.length);}
   eq(label+".step."+step.id+".after_identity",H.ident(forward),step.after_identity);
  }
  eq(label+".forward",forward,tr.selected);eq(label+".selected_identity",H.ident(forward),tr.selected_identity);
  let reverse=tr.selected;
  for(const step of [...tr.steps].reverse()){
   for(let i=step.spans.length-1;i>=0;i--){const s=step.spans[i];eq(label+".reverse_span."+step.id+"."+i,reverse.slice(s.after_offset,s.after_offset+step.after.length),step.after);reverse=reverse.slice(0,s.after_offset)+step.before+reverse.slice(s.after_offset+step.after.length);}
   eq(label+".reverse_step."+step.id,H.ident(reverse),step.before_identity);
  }
  eq(label+".reverse",reverse,tr.original);
 }
 let forward=inv.source.template;
 for(const copy of inv.source.copies){eq("inverse.copy_token."+copy.name,forward.split(copy.placeholder).length-1,1);forward=forward.replace(copy.placeholder,()=>copy.declaration);}
 for(const ex of inv.source.extractions){
  const donor=P.apiDecl(by[ex.owner.git_blob],ex.declaration,ex.owner.git_blob),start=donor.body.indexOf(ex.start),end=ex.end===null?donor.body.length:donor.body.indexOf(ex.end);
  put("inverse."+ex.name+".start",start>=0);put("inverse."+ex.name+".end",end>start);eq("inverse."+ex.name+".original",ex.original,donor.body.slice(start,end));
  replay(ex,"extract."+ex.name);eq("inverse."+ex.name+".token",forward.split(ex.placeholder).length-1,1);forward=forward.replace(ex.placeholder,()=>ex.selected);
 }
 eq("inverse.forward",forward,input.source);let reverse=input.source;
 for(const ex of [...inv.source.extractions].reverse()){eq("inverse."+ex.name+".selected_once",reverse.split(ex.selected).length-1,1);reverse=reverse.replace(ex.selected,()=>ex.placeholder);}
 for(const copy of [...inv.source.copies].reverse())reverse=reverse.replace(copy.declaration,()=>copy.placeholder);
 eq("inverse.reverse",reverse,inv.source.template);eq("inverse.selected",inv.source.selected,sid);
 replay(inv.preseal_normalization,"normalization");eq("normalization.initial",inv.preseal_normalization.original,input.initial_source);eq("normalization.selected",inv.preseal_normalization.selected,input.source);eq("normalization.count",inv.preseal_normalization.steps.length,2);
 let generator=input.parent_generator;for(const e of inv.generator_reuse.spans){eq("generator.span",generator.split(e.before).length-1,1);generator=generator.replace(e.before,()=>e.after);}
 eq("generator.forward",generator,input.generator);for(const e of [...inv.generator_reuse.spans].reverse())generator=generator.replace(e.after,()=>e.before);eq("generator.reverse",generator,input.parent_generator);
 const gen=Function("return "+input.generator)()({helper:input.helper,parser_carrier:input.parser_carrier,source:input.source,parent_full:input.parent_full});
 eq("audit.public_regenerated",gen.publicBody,input.public);eq("audit.full_regenerated",gen.fullBody,input.full);
 eq("audit.public_counts",gen.public_counts,{assertions:2,arguments:27,complete_body_assertions:1,terminal_exact_rfl_subset:1});eq("audit.full_counts",gen.full_counts,{assertions:460,arguments:4652,complete_body_assertions:265,terminal_exact_rfl_subset:259});
 eq("audit.api_public",api.counts.public,gen.public_counts);eq("audit.api_full",api.counts.full,gen.full_counts);
 eq("audit.inverse_parent",inv.audits.parent,H.ident(input.parent_full));eq("audit.inverse_generator",inv.audits.generator,H.ident(input.generator));eq("audit.inverse_section",inv.audits.section,gen.section);eq("audit.inverse_section_identity",inv.audits.section_identity,H.ident(gen.section));
 const inherited=A(input.parent_full,AP),pub=A(input.public,AP),all=A(input.full,AP),expected=[...inherited,...pub];
 eq("audit.inherited",inherited.length,458);eq("audit.added",pub.length,2);eq("audit.total",all.length,460);
 for(let i=0;i<expected.length;i++)for(const f of["query","block","binders","type","proof","args"])eq("audit.literal."+i+"."+f,all[i][f],expected[i][f]);
 const map=new Map(all.map(x=>[x.query,x]));eq("audit.unique",map.size,all.length);
 for(const d of own.filter(d=>!d.header.startsWith("private "))){
  const exp=A(P.publicExample(d)+"\n\n#print axioms "+d.qualified,AP)[0],actual=map.get(d.qualified);put("audit.own."+d.name+".present",!!actual);
  if(actual)for(const f of["binders","type","proof","args"])eq("audit.own."+d.name+"."+f,actual[f],exp[f]);
 }
 eq("contracts.count",api.supplied_and_used_contracts.length,16);
 for(const d of api.supplied_and_used_contracts){
  const owner=by[d.owner];put("contract."+d.qualified+".owner",typeof owner==="string");if(typeof owner!=="string")continue;
  const actual=P.apiDecl(owner,d.name,d.owner);for(const f of["qualified","header","binders","type","body","args","declaration"])eq("contract."+d.qualified+"."+f,actual[f],d[f]);
  const found=map.get(d.qualified);put("contract."+d.qualified+".audit_present",!!found);if(!found)continue;
  if(d.qualified==="DecimalDigits.carry"){
   eq("carry.complete",norm(found.type),"DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
   eq("carry.proof",norm(found.proof),"funext n cases n <;> rfl");
  }else{const exp=A(P.publicExample(d)+"\n\n#print axioms "+d.qualified,AP)[0];for(const f of["binders","type","proof"])eq("contract."+d.qualified+".audit_"+f,norm(found[f]),norm(exp[f]));}
 }
 for(const d of api.extracted_donor_contracts){const actual=P.apiDecl(by[d.owner],d.name,d.owner);for(const f of["header","binders","type","body","args","declaration"])eq("donor."+d.name+"."+f,actual[f],d[f]);}
 const data=own.find(d=>d.name==="EarlierQOneActualPorts"),core=own.find(d=>d.name==="actual_earlier_q12_impossible"),main=own.find(d=>d.name==="earlier_q_one_not_after_twelve");
 eq("data.arity",data.arity,7);eq("core.arity",core.arity,19);eq("main.arity",main.arity,20);
 eq("main.args",main.args,["L","W","P","a","r","u","v","q","h","p","g","k","n","system","before","inside","qOne","qEight","flat","actual"]);
 eq("core.result",core.type,"False");
 eq("main.result",norm(main.type),"EarlierQOneActualPorts L W a r u v (4 + n) ∧ HighNineU11EarlierQOneAt W P q h p g (4 + n) ∧ q (3 + n) ≠ 12");
 const has=(b,s)=>norm(b).includes(norm(s)),ordered=(b,a,c)=>b.indexOf(a)>=0&&b.indexOf(c)>b.indexOf(a);
 for(const[id,span]of[
 ["bounds","5 ≤ w ∧ w < L"],["uv_values","u w = 9 ∧ v w = 0"],["uv_ordinary","carry u w = 1 ∧ carry v w = 0"],
 ["uv_reflection","carry u (W - w) = 1 ∧ carry v (W - w) = 0"],["r_profile","r w = 9 ∧ carry r w = 0 ∧ carry r (W - w) = 1"],
 ["a_value","a (w - 1) = 1 + 9 * carry a w"],["a_reflection","carry a (L - (w - 1)) = carry a w"]
 ])put("data."+id,has(data.body,span));
 for(const[id,span]of[
 ["same_system","rcases system with"],["same_bounds","⟨wFive, room"],["before_n","have atN := before (w - 4) (by omega)"],
 ["before_d","have atD := before (w - 5) (by omega)"],["uv12","u (w - 1) = 12 ∧ v (w - 1) = 6"],
 ["r5","r (w - 1) = 5 ∧ carry r (w - 1) = 1"],["actual_a_n","have aNEmitted := actual_growing_eq L a (w - 1)"],
 ["actual_a_d","have aDEmitted := actual_growing_eq L a (w - 2)"],["actual_a_e","have aEQuot := folded_carry_transition a L (w - 3)"],
 ["r_upper14","r (w - 2) ≤ 14"],["q_modes","q (w - 2) = 1 ∨ q (w - 2) = 9 ∨ q (w - 2) = 10"],
 ["actual_r15","have rFifteen : r (w - 2) = 15"],["actual_r16","have rSixteen : r (w - 2) = 16"],["q1","have qDOne : q (w - 2) = 1"],
 ["actual_uv_d","u (w - 2) = 9 ∧ v (w - 2) = 0"],["true_uv_11","carry u (w - 2) = 1 ∧ carry v (w - 2) = 1"],
 ["actual_hp9","h (w - 2) = 9 ∧ p (w - 2) = 9"],["r_two_profiles","have rDProfiles :"],
 ["e_positive","have ePositive : 0 < w - 3 := by omega"],["z_positive","have zPositive : 0 < w - 4 := by omega"],
 ["e_q8_17","have qEModes : q (w - 3) = 8 ∨ q (w - 3) = 17"],["e_u16","have uELarge : 16 ≤ u (w - 3)"],
 ["e_r17","have rELarge : 17 ≤ r (w - 3)"],["same_a_z","have aZQuot := folded_carry_transition a L (w - 4)"],
 ["same_a_e","have aEEmitted := actual_growing_eq L a (w - 3)"],["same_r15_bound","have rEUpper : r (w - 3) ≤ 15"],
 ["same_r9_bound","have rEUpper : r (w - 3) ≤ 9"],["both_actual_branches","rcases rDProfiles with nine | fourteen"]
 ])put("core."+id,has(core.body,span));
 put("core.room_before_first_cell",ordered(core.body,"⟨wFive, room","have uN :="));
 put("core.e_positive_before_cell",ordered(core.body,"have ePositive","have uE :="));
 put("core.z_positive_before_cell",ordered(core.body,"have zPositive","have aZQuot :="));
 eq("core.no_terminal_premises",/HighNineU11ZeroEntranceAt|HighNineU11TwelveAt|HighDirectFlatExitData|\bcountOne\b|\bhighExit\b|\bsameExit\b|\bwalk\b/.test(core.binders),false);
 eq("core.no_old_free_identifiers",/\b(?:old|s|i|count|savedHP|savedProfile|wUV|wR|aEarlier)\b/.test(P.scanLean(core.body)),false);
 put("main.whole_actual_first",has(main.body,"refine ⟨actual, supplied, ?_⟩"));
 put("main.same_original_call",has(main.body,"earlier_q_one_from_before_ports W P q h p g k n before inside qOne qEight flat"));
 eq("main.original_call_count",main.body.split("earlier_q_one_from_before_ports").length-1,1);
 put("main.same_actual_core",has(main.body,"system before (by omega) actual supplied"));
 eq("supply.inputs",supply.public_inputs,main.args);eq("supply.source",supply.source,sid);eq("supply.api",supply.api,H.ident(input.api));
 eq("supply.root_owner",supply.kappa_supply.owner,"Root");eq("supply.no_profile_duplicate",supply.kappa_supply.profile_derivation_duplicated,false);
 eq("supply.u11_unchanged",supply.u11_supply.endpoint_unchanged,true);eq("supply.kappa_unchanged",supply.kappa_supply.endpoint_unchanged,true);
 for(const[k,d]of[["root_profile",api.caller_contract_map.root_profile],["root_entry",api.caller_contract_map.root_supplied_entry],["u11_profile",api.caller_contract_map.u11_profile]]){
  const actual=P.apiDecl(by[d.owner],d.name,d.owner);for(const f of["header","type","body","args","declaration"])eq("caller_contract."+k+"."+f,actual[f],d[f]);
 }
 const sp=parse("supplier_peer"),ep=parse("exclusion_peer");
 eq("peer.supplier_source",sp.selected.source,H.ident(input.chronology));eq("peer.exclusion_source",ep.selected.source,H.ident(input.exclusion));
 eq("peer.supplier_pass",sp.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("peer.exclusion_pass",ep.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
 eq("peer.binding_supplier",binding.chronology_decision,H.ident(input.supplier_peer));eq("peer.binding_exclusion",binding.exclusion_decision,H.ident(input.exclusion_peer));eq("peer.binding_old_labels",binding.prior_pending_labels_changed,false);
 eq("peer.not_current_peer",binding.new_generic_source_peer,false);eq("peer.whole_records",binding.whole_records_rehashed,10);
 eq("topics.count",topics.topics.length,34);eq("equations.count",equations.deductions.length,13);eq("history.selected",history.selected_source,sid);eq("history.initial",history.initial_source,H.ident(input.initial_source));
 eq("scope.no_native",api.scope.native,0);put("scope.native_present",Object.prototype.hasOwnProperty.call(api.scope,"native"));
 for(const f of["host","provider","ref","enumeration"])eq("scope."+f,api.scope[f],0);
 for(const f of["original196_claim","whole_u11_exclusion","new_count","new_exit","new_row"])eq("scope."+f,api.scope[f],false);
 for(const[k,o]of[["supply",supply],["equations",equations],["topics",topics],["history",history],["binding",binding]]){put(k+".native_present",Object.prototype.hasOwnProperty.call(o,"native"));eq(k+".native0",o.native,0);}
 put("source.no_forbidden_tactics",!/\bby_contra\b|\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|#eval/.test(P.scanLean(input.source)));
 eq("source.import",input.source.split("\n")[0],"import P196.Direct196Nongrowth.TwoEntryEarlierQOnePortTransport");
 put("audit.namespace_before_examples",input.public.indexOf("open "+main.namespace)<input.public.indexOf("example"));
 const failed=records.filter(x=>!x.pass);
 return{schema:"p196.actual_q12_core.check_report.v1",status:failed.length?"SOURCE_CHECK_FAILURE":"SOURCE_DATA_CHECKS_PASS_UNCOMPILED",selected_source:sid,total:records.length,passed:records.length-failed.length,failed:failed.length,failures:failed,records,native:0,host:0,provider:0,ref:0};
}
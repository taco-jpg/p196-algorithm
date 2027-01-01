function verifyRR(manifest, blobs, helperText) {
  const {H,P}=Function(helperText)();
  function auditCounts(body,P){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){
   if("([{".includes(t[j]))depth++;
   else if(")]}".includes(t[j]))depth--;
   else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}
  }
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
}
  const checks=[];
  function check(name,ok,detail){checks.push({name,passed:ok===true,...(detail===undefined?{}:{detail})});}
  function eq(name,a,b){check(name,JSON.stringify(a)===JSON.stringify(b));}
  const ids=Object.fromEntries(manifest.inputs.map(x=>[x.role,x.identity]));
  function body(role){const pin=ids[role]?.git_blob; if(!pin || typeof blobs[pin]!=="string")throw Error("Missing exact input "+role);return blobs[pin];}
  function json(role){return JSON.parse(body(role));}
  for(const x of manifest.inputs){const b=blobs[x.identity.git_blob];check("input.present."+x.role,typeof b==="string");if(typeof b==="string")eq("input.identity."+x.role,H.ident(b),x.identity);}
  eq("helper.exact",H.ident(helperText),ids.helpers);
  const source=body("source"),api=json("api"),parent=json("parent_api"),ps=body("parent_source");
  const publicText=body("public"),full=body("full"),pf=body("parent_full"),gen=json("generator"),inv=json("inverse");
  const oldSource=body("rejected_source"),oldApi=json("rejected_api"),intermediate=json("intermediate_api");
  const ds=api.declarations,pds=parent.declarations,used=api.used_contracts;
  eq("selected.source",api.source,ids.source);eq("selected.public",api.public,ids.public);eq("selected.full",api.full,ids.full);eq("selected.generator",api.generator,ids.generator);
  eq("source.declaration.count",ds.length,8);eq("source.public.count",ds.filter(d=>!d.header.startsWith("private ")).length,5);
  const fields=["name","qualified","namespace","kind","header","binders","type","args","arity","body","declaration","owner","offset","opens"];
  for(const d of ds){const fresh=P.apiDecl(source,d.name,ids.source.git_blob);for(const f of fields)eq("fresh."+d.name+"."+f,d[f],fresh[f]);check("fresh.slice."+d.name,source.slice(d.offset,d.offset+d.declaration.length)===d.declaration);eq("fresh.arity."+d.name,P.binderArgs(d.binders),d.args);}
  const expectedInherited=pds.concat(parent.used_contracts);
  eq("inherited.count",used.length,367);
  expectedInherited.forEach((d,i)=>eq("inherited.literal."+i+"."+d.qualified,used[i],d));
  eq("contracts.total",ds.length+used.length,375);eq("contracts.owners",new Set(ds.concat(used).map(d=>d.owner)).size,76);
  const parentNS=ps.match(/^namespace (.+)$/m)[1], sourceNS=source.match(/^namespace (.+)$/m)[1];
  const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  eq("source.import.count",imports.length,1);eq("source.import.parent",imports[0],parent.module);
  eq("api.import.literal",api.direct_imports[0].module,imports[0]);eq("api.import.module_path",api.direct_imports[0].module_path,imports[0]);
  eq("api.import.namespace",api.direct_imports[0].namespace,parentNS);
  eq("api.import.owner",api.direct_imports[0].source,ids.parent_source);
  eq("api.module_path","P196."+sourceNS,api.module_path);eq("api.module",api.module,api.module_path);eq("api.namespace",api.namespace,sourceNS);
  check("source.parent_open",source.includes("\nopen "+parentNS+"\n"));
  check("source.rejected_parent_open_absent",!source.includes("\nopen P196."+parentNS+"\n"));
  check("source.namespace_end",source.trimEnd().endsWith("end "+sourceNS));
  eq("source.namespace.count",[...source.matchAll(/^namespace /gm)].length,1);eq("source.end.count",[...source.matchAll(/^end /gm)].length,1);
  for(const x of api.copied_private){const d=ds.find(d=>d.name===x.name),p=pds.find(d=>d.name===x.name);check("donor.literal."+x.name,d.declaration===p.declaration);eq("donor.metadata."+x.name,x.declaration,d.declaration);eq("donor.selected_offset."+x.name,x.selected_offset,d.offset);eq("donor.parent_offset."+x.name,x.parent_offset,p.offset);eq("donor.source."+x.name,x.source,ids.parent_source);}
  eq("donor.count",api.copied_private.length,3);
  const bad=inv.source_correction.before,good=inv.source_correction.after;
  eq("correction.one_old_site",oldSource.split(bad).length-1,1);
  eq("correction.one_new_site",source.split(good).length-1,1);
  check("correction.forward",oldSource.replace(bad,good)===source);check("correction.inverse",source.replace(good,bad)===oldSource);
  eq("correction.offset",oldSource.indexOf(bad),inv.source_correction.offset);
  ds.forEach((d,i)=>{const old=P.apiDecl(oldSource,d.name,ids.rejected_source.git_blob);eq("correction.header."+d.name,d.header,old.header);eq("correction.type."+d.name,d.type,old.type);eq("correction.body."+d.name,d.body,old.body);eq("correction.declaration."+d.name,d.declaration,old.declaration);});
  check("correction.public_exact",body("rejected_public").replace(bad,good)===publicText);
  check("correction.full_exact",body("rejected_full").replace(bad,good)===full);
  eq("correction.old_import_defect",oldApi.direct_imports[0].module,"P196."+imports[0]);
  eq("correction.final_api_identity",inv.metadata_correction.selected_api,ids.api);
  inv.metadata_correction.copy_offset_changes.forEach(x=>{eq("offset.before."+x.name,intermediate.copied_private.find(y=>y.name===x.name).selected_offset,x.before);eq("offset.after."+x.name,api.copied_private.find(y=>y.name===x.name).selected_offset,x.after);eq("offset.delta."+x.name,x.before-x.after,5);});
  check("construction.source_exact",inv.source_parts.map(x=>x.kind==="literal"?x.text:pds.find(d=>d.name===x.name).declaration).join("")===source);
  eq("construction.selected",inv.selected,ids.source);eq("construction.parent",inv.parent,ids.parent_source);
  const end=ds.at(-1),oldEnd=pds.at(-1),data=ds.find(d=>d.name==="SeventeenHighEighteenKappaZeroTwelveBackwardData");
  const oldData=pds.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneTwelveReversedData");
  eq("original17.args",end.args,oldEnd.args);eq("original17.binders",end.binders,oldEnd.binders);eq("original17.arity",end.arity,17);
  eq("original17.parent_type_first",end.type,inv.endpoint.prefix+oldEnd.type+inv.endpoint.suffix);
  check("original17.retained_call_once",end.body.split("have retained := seventeen_high_eighteen_kappa_zero_count_one_twelve_reversed").length-1===1);
  check("original17.first_conjunct",end.body.includes("refine ⟨retained, ?_⟩"));
  eq("data.binders",data.binders,oldData.binders);
  check("data.forward",oldData.body.replace(inv.data_adapter.spans[0].before,inv.data_adapter.spans[0].after)===data.body);
  check("data.inverse",data.body.replace(inv.data_adapter.spans[0].after,inv.data_adapter.spans[0].before)===oldData.body);
  const pub=ds.filter(d=>!d.header.startsWith("private "));
  eq("public.examples",gen.public_examples,pub.map(d=>({qualified:d.qualified,text:P.publicExample(d)})));
  check("generator.public",gen.public_prefix+gen.public_examples.map(x=>x.text).join("\n\n")+gen.public_suffix_queries===publicText);
  check("generator.full",gen.full_prefix+pf+gen.full_suffix===full);eq("generator.parent_hash",gen.parent_full,ids.parent_full);eq("generator.source_hash",gen.source,ids.source);
  const pa=P.assertionBlocks(publicText),fa=P.assertionBlocks(full),ia=P.assertionBlocks(pf);
  eq("public.assertions",pa.length,5);eq("full.assertions",fa.length,699);eq("parent.assertions",ia.length,694);
  ia.forEach((b,i)=>check("full.parent_assertion."+i,fa[i]===b));
  pub.forEach((d,i)=>{check("public.complete_assertion."+d.name,pa[i]===P.publicExample(d));check("full.appended_assertion."+d.name,fa[ia.length+i]===P.publicExample(d));});
  function header(text){let closed=false,leading=0,late=0;for(const l of P.scanLean(text).split("\n")){const t=l.trim();if(!t)continue;if(/^import\s/.test(t)){if(closed)late++;else leading++;}else if(t!=="prelude")closed=true;}return {leading,late};}
  eq("header.source",header(source),{leading:1,late:0});eq("header.public",header(publicText),{leading:1,late:0});eq("header.full",header(full),{leading:114,late:0});
  for(const [label,text] of [["source",source],["public",publicText],["full",full]]){check(label+".autoImplicit_false",/^set_option autoImplicit false$/m.test(text));check(label+".async_false",/^set_option Elab\.async false$/m.test(text));}
  check("public.own_namespace_before_example",publicText.indexOf("open "+sourceNS+"\n")<publicText.indexOf("\nexample "));
  check("full.own_namespace_before_last_section",gen.full_suffix.indexOf("open "+sourceNS+"\n")<gen.full_suffix.indexOf("\nexample "));
  const queries=text=>[...text.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  eq("source.query_order",queries(source),pub.map(d=>d.qualified));eq("public.query_order",queries(publicText),pub.map(d=>d.qualified));eq("full.query_order",queries(full),queries(pf).concat(pub.map(d=>d.qualified)));
  eq("public.counts",auditCounts(publicText,P),{assertions:5,arguments:73,terminal:3,recursive:0,constructor:0,complete_bodies:3});
  eq("full.counts",auditCounts(full,P),{assertions:699,arguments:8020,terminal:399,recursive:5,constructor:1,complete_bodies:405});
  check("no_unsupported_or_placeholder",!/\b(?:sorry|admit|axiom|by_contra|native_decide)\b/.test(P.scanLean(source)));
  const local=ds.find(d=>d.name==="actual_count_one_twelve_backward_phase");
  eq("local18.args",local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","thirteen","room","known","atW","atZ"]);
  const anchors=[
   ["same_parent","refine ⟨known, ?_⟩"],["conditional_qFTen","intro qFTen"],
   ["w_positive","have wPositive : 0 < s - 9 := by omega"],
   ["z_positive","have zPositive : 0 < s - 10 := by omega"],
   ["A_w_room","have wRoomA : s - 9 < L := by omega"],
   ["A_y_room","have yRoomA : s - 11 < L := by omega"],
   ["w_outer","have wQOuter : W - (s - 9) + 1 = W - (s - 10) := by omega"],
   ["z_outer","have zQOuter : W - (s - 10) + 1 = W - (s - 11) := by omega"],
   ["R_w","rw [mapR (s - 9) wRoomW, wNext, rTLow, rTBack] at rW"],
   ["U_w","rw [wNext, uTLow, uTBack] at uW"],["V_w","rw [wNext, vTLow, vTBack] at vW"],
   ["trueW","have trueW : TrueUVAt W u v q (s - 9) := by"],
   ["A_w","rw [mapA (s - 9) wRoomW, wNext, wPrevious] at aWForward"],
   ["both_z_quotients","rcases aZPrior with ⟨aZOrd, aZRef⟩"],
   ["A_z","rw [mapA (s - 10) zRoomW, zNext, zPrevious, aZBack] at aZForward"],
   ["both_y_quotients","rcases aYPrior with ⟨aYOrd, aYRef⟩"],
   ["R_z_bound8","have rZEight (qWEight : q (s - 9) = 8) : r (s - 10) ≤ 16 := by"],
   ["R_z_bound17","have rZSeventeen (qWSeventeen : q (s - 9) = 17) : r (s - 10) ≤ 17 := by"],
   ["trueZ","have trueZ : TrueUVAt W u v q (s - 10) := by"],
   ["qZ_bound17","have qZSeventeen (qWSeventeen : q (s - 9) = 17) : q (s - 10) ≤ 9 := by"],
   ["actual_Vbit","have vWLowOne := (wSeventeen qWSeventeen).2.2.2"],
   ["HP_three_cases","(h (s - 9) = 12 ∧ p (s - 9) = 4) ∨"],
   ["z_HP","rw [CoupledPortTransition, zNext, zHInner, gZNine] at hpZ"],
   ["z_Q_shift","rw [GrowingAdjacentTransition, zNext, zPrevious, zQOuter, zQInner] at qZ"],
   ["H12_low","have hZOne : h (s - 10) = 1 := by omega"],
   ["H12_Q","have qZModes : q (s - 10) = 4 ∨ q (s - 10) = 13 := by"],
   ["H12_high","have hZLower : 3 ≤ h (s - 10) := by"],
   ["ReversedH","have phaseW : ReversedHNineAt W P q h p g u v (s - 9) := by"],
   ["narrow_not_exclusion","have narrowed (qWSeventeen : q (s - 9) = 17) :"]
  ];
  anchors.forEach(([name,span])=>check("actual_source."+name,local.body.includes(span)));
  const eAnchors=[
   ["original_accepted","have accepted : EightAcceptedIncoming L a b := old.1.1.2.2.1"],
   ["A3","have aThree : a 3 = 12 := accepted.2.2.2.2.2.2.2"],
   ["Q4","have qFour : q 4 = 8 := by"],["A_aliases","have aTModes : a (i + 2 * count - 8) = 0 ∨ a (i + 2 * count - 8) = 9 := by"],
   ["lower_bound","have tFive : 5 ≤ i + 2 * count - 8 := by"],
   ["before_w","have atW := before (i - 10) beforeW"],["before_z","have atZ := before (i - 11) beforeZ"],
   ["room_supplier","have lastA := incoming.1.1.2.2.1"],["same_system","old.1.1.1 thirteen room current atW atZ"],
   ["same_guarded_finish","exact refined.2 qFTen"]
  ];
  eAnchors.forEach(([name,span])=>check("endpoint."+name,end.body.includes(span)));
  for(const [a,b] of [["have thirteen :","have atW :="],["have wIndex :","have atW :="],["have zIndex :","have atZ :="]])check("endpoint.order."+a,end.body.indexOf(a)>=0&&end.body.indexOf(a)<end.body.indexOf(b));
  for(const [a,b] of [["have wPositive :","have aWForward :="],["have yRoomA :","have aYPrior :="],["have wRoomW :","have rW :="],["have zRoomW :","have rZ :="]])check("local.order."+a,local.body.indexOf(a)>=0&&local.body.indexOf(a)<local.body.indexOf(b));
  const supply=json("supply"),argument=json("argument"),join=json("parent_join"),decision=json("parent_peer_decision"),receipt=json("parent_peer_receipt"),pc=json("parent_peer_complete");
  eq("supply.original17",supply.original_inputs,end.args);eq("supply.local18",supply.local_inputs,local.args);
  supply.contracts.forEach(c=>{const d=used.find(d=>d.qualified===c.qualified);check("supplier.present."+c.name,!!d);if(d){eq("supplier.owner."+c.name,d.owner,c.owner);eq("supplier.body."+c.name,H.ident(d.declaration),c.declaration_identity);}});
  eq("argument.source",argument.source,ids.source);eq("argument.topics",argument.topic_count,39);eq("argument.topic_count",argument.topics.length,39);
  eq("parent_peer.source",decision.source,ids.parent_source);eq("parent_peer.api",decision.api,ids.parent_api);eq("parent_peer.full",decision.full,ids.parent_full);
  eq("parent_peer.status",decision.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");eq("parent_peer.checks",decision.checks.passed,659);eq("parent_peer.total",decision.checks.total,659);
  eq("parent_peer.receipt_complete",receipt.complete,ids.parent_peer_complete);eq("parent_peer.receipt_decision",receipt.decision,ids.parent_peer_decision);
  const members=pc.members || pc.records;if(!Array.isArray(members))throw Error("Exact parent complete schema");
  members.forEach(m=>{const text=m.content??m.body;eq("parent_custody.member."+m.path,H.ident(text),m.identity);});
  eq("parent_later.complete",join.later.complete,ids.parent_peer_complete);eq("parent_later.receipt",join.later.receipt,ids.parent_peer_receipt);
  eq("pending_history.literal",api.parent_custody.source_peer_at_construction,"ROOT_REVIEW_PENDING");eq("later_history.not_rewritten",join.history_rewritten,false);
  eq("initial_defect.count",json("initial_defect").total,2);eq("initial_defect.passed",json("initial_defect").passed,0);
  for(const [name,obj] of [["api",api],["supply",supply],["argument",argument],["manifest",manifest]])for(const k of ["native","lean","host","provider","ref","enumeration"]){check("execution.required."+name+"."+k,Object.prototype.hasOwnProperty.call(obj.execution,k));eq("execution.zero."+name+"."+k,obj.execution[k],0);}
  const failed=checks.filter(x=>!x.passed);
  return {schema:"p196-kappa-zero-twelve-backward-check-report-v1",status:failed.length?"FAIL_DATA_SOURCE_CHECKS":"PASS_DATA_SOURCE_CHECKS_UNCOMPILED",source:ids.source,passed:checks.length-failed.length,total:checks.length,failed,checks,counts:{fresh:8,inherited:367,total_contracts:375,owners:76,public:[5,73,3],full:[699,8020,405],terminal_subset:399,topics:39,inputs:manifest.inputs.length},execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0},qualification:"Executed JavaScript comparisons and source-contract checks only. No Lean elaboration, tactic success, emitted-axiom check, global exclusion or native admission is asserted."};
}
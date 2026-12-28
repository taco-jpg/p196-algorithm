function verifyD1StrictRoomSource(input,U){
 const checks=[];
 const add=(name,pass,detail)=>{checks.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const w=role=>{const g=input.roles[role];if(!g||!input.pool[g])throw Error("Missing body role "+role);return input.pool[g];};
 const js=role=>JSON.parse(w(role).body);
 const rid=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const sameRecord=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const [g,v] of Object.entries(input.pool)){
  const r=rid(v.body);
  add("whole body "+g,g===r.computed_git_blob&&sameRecord(r,v.record));
 }
 add("whole pool count",Object.keys(input.pool).length===input.whole_body_count);
 const D=Function(w("parser").body+";return parseDH16Declaration;")();
 const {unwrap,topParts}=Function(w("shape").body+";return {unwrap,topParts};")();
 const source=w("source").body,audit=w("audit").body;
 const p=D(w("parent_source").body,input.parent_endpoint),n=D(source,input.endpoint);
 const map=js("map"),history=js("history"),inverse=js("inverse"),first=js("first_complete");
 const oldFirst=js("first_complete_before_guard_metadata");
 const leading=D(w("leading_source").body,"three_growing_leading_columns");
 add("selected source52af fixed",w("source").record.computed_git_blob==="52af635084584d455f256bbcfc630062b5fcd9e6");
 add("selected audit284b fixed",w("audit").record.computed_git_blob==="284b73374f89950291f824ed9174f436f7d7ed33");
 add("exact literal original63 header",n.header===p.header&&n.header===map.original_header);
 add("ordered63 arguments",n.args.length===63&&same(n.args,p.args)&&same(n.args,map.ordered_original_arguments));
 const resultParts=topParts(n.result,"∧");
 add("whole parent first conjunct",resultParts.length===2&&unwrap(resultParts[0])===p.result);
 add("exact appended conditional",unwrap(resultParts[1])===map.appended_conditional);
 add("complete selected result in operand map",n.result===map.selected_public_result);
 const conditionParts=topParts(map.appended_conditional,"→");
 add("four returned conditions only",conditionParts.length===5&&conditionParts[0]==="d (i+7)=17"&&conditionParts[1]==="r (i+7)=8"&&conditionParts[3]==="d (i+8)=1"&&conditionParts[4]==="i+9<L");
 const guard="_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))";
 add("literal SAME T guard and width",norm(conditionParts[2])===guard);
 add("no additional caller premise",map.new_caller_premises.length===0&&n.header===p.header);
 const expectedImports=[input.parent_module,"P196.Direct196Nongrowth.GrowingLeadingColumns"];
 add("exact two imports",same([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),expectedImports));
 add("exact four source options",same([...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 add("one public endpoint",same([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[input.endpoint]));
 const privateNames=[...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
 add("one copied and two new private declarations",same(privateNames,["admissible_last","small_four_thirteen_not_nine","small_strict_room"]));
 const last=D(source,"admissible_last"),donorLast=D(w("copy_donor").body,"admissible_last");
 add("literal admissible_last copy",last.declaration===donorLast.declaration&&last.declaration===map.copied_declarations[0].declaration);
 add("correct last-column type",norm(last.header)==="(a : Nat → Nat) (L : Nat) (ha : Admissible (L+1) a)"&&last.result==="a L=a 0");
 add("last-column symmetry exact index",last.proof.includes("ha.2.2.2.1 L (Nat.lt_succ_self L)")&&last.proof.includes("simpa only [Nat.add_sub_cancel,Nat.sub_self] using h"));
 const small1=D(source,"small_four_thirteen_not_nine"),small2=D(source,"small_strict_room");
 add("first scalar implication literal",norm(small1.header)==="(x : Nat) (h : x=4 ∨ x=13)"&&small1.result==="x≠9"&&norm(small1.proof)==="by omega");
 add("strict-order scalar implication literal",norm(small2.header)==="(j L : Nat) (hLe : j≤L) (hNe : j≠L)"&&small2.result==="j<L"&&norm(small2.proof)==="by omega");
 add("two helper map declarations",map.new_helpers.length===2&&map.new_helpers[0].declaration===small1.declaration&&map.new_helpers[1].declaration===small2.declaration);
 add("small solver bounds",same(map.new_helpers.map(x=>x.nat_values),[1,2])&&source.match(/\bomega\b/g).length===2);
 add("public solver absent",!/\b(omega|simp|simpa|aesop|decide|native_decide|unfold)\b/.test(n.proof));
 add("no proof holes or new axioms",!/\b(sorry|admit|axiom|unsafe)\b/.test(source));
 const parentCall=input.parent_module+"."+input.parent_endpoint;
 const callSection=n.proof.slice(n.proof.indexOf(parentCall)+parentCall.length,n.proof.indexOf("  refine "));
 add("parent63 application order",same(callSection.trim().split(/\s+/),p.args));
 add("whole parent returned before new implication",n.proof.includes("refine ⟨hWhole, ?_⟩")&&n.proof.includes("intro hDT hRT hGuardT hDX"));
 add("exact branch condition application",n.proof.includes("have hNext := hWhole.2 hDT hRT hGuardT hDX"));
 const parentOuter=topParts(p.result,"∧"),parentCond=topParts(parentOuter[1],"→"),profile=topParts(parentCond[parentCond.length-1],"∧");
 add("parent four conditional inlet types",parentCond.length===5&&conditionParts.slice(0,4).every((x,i)=>norm(x)===norm(parentCond[i])));
 add("complete13 parent profile",profile.length===13&&same(profile,map.parent_profile.profile_conjuncts));
 add("weak-room first projection",profile[0]==="i+9≤L"&&map.parent_profile.weak_room.projection==="hNext.1"&&n.proof.includes("hNext.1 hYNotLast"));
 const ay=topParts(profile[8],"∨");
 add("exact ninth A-phase projection",n.proof.includes("have hAYCases := hNext.2.2.2.2.2.2.2.2.1")&&map.parent_profile.a_phase.type===profile[8]);
 add("both A_Y alternatives retained",ay.length===2&&topParts(ay[0],"∧")[0]==="a (i+9)=4"&&topParts(ay[1],"∧")[0]==="a (i+9)=13");
 add("existing A carry alternatives retained",norm(ay[0]).includes("carry a (i+10)=0")&&norm(ay[1]).includes("carry a (i+10)=1")&&norm(ay[0]).includes("backCarry a (L+1) (i+9)=0")&&norm(ay[1]).includes("backCarry a (L+1) (i+9)=1"));
 add("phase evidence mapped to scalar alternatives",n.proof.includes("rcases hAYCases with hFour | hThirteen")&&n.proof.includes("exact Or.inl hFour.1")&&n.proof.includes("exact Or.inr hThirteen.1"));
 const leadingArgs=["f","a","e","L","hf","ha","he","hFG","hAG","hEG","hFA","hAE"];
 add("literal leading12 header and arguments",leading.args.length===12&&same(leading.args,leadingArgs)&&same(map.leading_call.arguments,leadingArgs)&&leading.header===map.leading_call.literal_header);
 add("literal leading result",leading.result===map.leading_call.literal_result);
 const leadParts=topParts(leading.result,"∧");
 add("leading second conjunct a0=9",leadParts.length===6&&leadParts[1]==="a 0=9");
 add("exact leading call",norm(n.proof).includes("P196.Direct196Nongrowth.GrowingLeadingColumns.three_growing_leading_columns "+leadingArgs.join(" ")));
 add("equality chain preserves orientation",norm(n.proof).includes("exact hAYNotNine ((congrArg a hLast).trans ((admissible_last a L ha).trans hLeading.2.1))"));
 add("strict order uses only inherited weak room",n.proof.includes("exact small_strict_room (i+9) L hNext.1 hYNotLast"));
 add("no F at Y equation in new proof",!/(?:nextColumns f|hFA\s*\(|f\s*\(i\+9\))/.test(n.proof));
 add("full public proof mapped literally",n.proof===map.exact_public_proof);
 const leadingIndex=js("leading_peer_index"),leadingReview=js("leading_peer_review"),parentIndex=js("parent_peer_index"),parentReview=js("parent_peer_review");
 add("leading peer selects exact source audit",sameRecord(leadingIndex.selected.source,w("leading_source").record)&&sameRecord(leadingIndex.selected.audit,w("leading_audit").record));
 add("leading source peer closed without native claim",leadingIndex.status==="PASS_SOURCE_ONLY_NO_SELECTED_CORRECTION"&&leadingReview.status==="PASS_SOURCE27_AND_MANUAL_REVIEW_NATIVE_UNRUN"&&leadingIndex.native_result===null);
 add("baseline peer selects unchanged D1",sameRecord(parentIndex.selected.source,w("parent_source").record)&&sameRecord(parentIndex.selected.audit,w("parent_audit").record)&&sameRecord(parentReview.selected.source,w("parent_source").record));
 add("baseline peer240 reused as stored body",parentIndex.status==="PASS_INDEPENDENT_SOURCE240_MANUAL15_NATIVE_PENDING"&&parentReview.status===parentIndex.status);
 const starts=[...audit.matchAll(/^example\b/gm)].map(x=>x.index),fq=input.module+"."+input.endpoint;
 add("five full imported examples",starts.length===5);
 add("exact imported selected module",same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[input.module]));
 const audits=[];
 for(let k=0;k<starts.length;k++){
  const end=k+1<starts.length?starts[k+1]:audit.indexOf("#print axioms",starts[k]);
  const block=audit.slice(starts[k],end).trim().replace(/^example\b/,"theorem audit_"+k);
  const d=D(block,"audit_"+k),extra=["hDT","hRT","hGuardT","hDX"].slice(0,k);
  const expectedHeader=p.header+(k?"\n    "+map.returned_condition_headers.slice(0,k).join("\n    "):"");
  const expectedResult=k?conditionParts.slice(k).join(" → "):n.result;
  const call=fq+" "+p.args.join(" ");
  const expectedProof=k?"("+call+").2 "+extra.join(" "):call;
  add("audit "+(63+k)+" complete header",norm(d.header)===norm(expectedHeader)&&d.args.length===63+k&&same(d.args,[...p.args,...extra]));
  add("audit "+(63+k)+" complete result",norm(d.result)===norm(expectedResult));
  add("audit "+(63+k)+" exact application",norm(d.proof)===norm(expectedProof));
  audits.push({arity:d.args.length,header:d.header,result:d.result,proof:d.proof});
 }
 add("single full public axiom query",same([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[fq]));
 add("full63 through67 audit map",same(map.full_audit_arities,[63,64,65,66,67])&&same(audits.map(x=>x.arity),map.full_audit_arities));
 let stageCount=0,positionCount=0;
 for(const pair of inverse.pairs){
  let body=inverse.pool[pair.before.computed_git_blob].body;
  for(const stage of pair.stages){
   stageCount++;positionCount+=stage.positions.length;
   add("inverse before "+stage.name,sameRecord(rid(body),stage.before));
   const old=body;let forward=body;
   for(const pos of [...stage.positions].sort((a,b)=>b.before_start-a.before_start)){
    if(forward.slice(pos.before_start,pos.before_start+pos.removed.length)!==pos.removed)throw Error("forward span "+stage.name);
    forward=forward.slice(0,pos.before_start)+pos.inserted+forward.slice(pos.before_start+pos.removed.length);
   }
   add("inverse forward "+stage.name,forward===inverse.pool[stage.after.computed_git_blob].body&&sameRecord(rid(forward),stage.after));
   let reverse=forward;
   for(const pos of [...stage.positions].sort((a,b)=>b.after_start-a.after_start)){
    if(reverse.slice(pos.after_start,pos.after_start+pos.inserted.length)!==pos.inserted)throw Error("reverse span "+stage.name);
    reverse=reverse.slice(0,pos.after_start)+pos.removed+reverse.slice(pos.after_start+pos.inserted.length);
   }
   add("inverse reverse "+stage.name,reverse===old);
   body=forward;
  }
  add("inverse complete pair "+pair.role,sameRecord(rid(body),pair.after));
 }
 for(const[g,v]of Object.entries(inverse.pool))add("inverse pooled body "+g,sameRecord(rid(v.body),v.record)&&g===v.record.computed_git_blob);
 add("complete2/3/3/4 construction",inverse.pairs.length===2&&stageCount===3&&positionCount===3&&Object.keys(inverse.pool).length===4&&same(inverse.counts,{pairs:2,stages:3,positions:3,whole_bodies:4}));
 add("computed prepublication source preserved",history.computed_prepublication_source.body===w("source_before_layout").body&&history.computed_prepublication_source.record.computed_git_blob==="3211f4c2ee50b3fc1476effff92773136087ffc3");
 add("exact one-span layout correction",history.layout_correction.positions.length===1&&history.layout_correction.positions[0].removed===":=\n  by\n  have hWhole"&&history.layout_correction.positions[0].inserted===":= by\n  have hWhole");
 add("old guard metadata body retained",sameRecord(history.metadata_history.first_complete_before_guard_correction,w("first_complete_before_guard_metadata").record)&&oldFirst.interface.returned_conditions[2]===history.metadata_history.inaccurate_guard_shorthand);
 add("corrected literal guard metadata",norm(first.interface.returned_conditions[2])===guard&&first.interface.exact_conditional_type===map.appended_conditional);
 add("late peer joined without resetting freeze",oldFirst.parent.independent_peer.startsWith("PENDING_AT_FIRST_COMPLETE")&&sameRecord(first.late_parent_peer.index,w("parent_peer_index").record)&&sameRecord(history.late_parent_peer.review,w("parent_peer_review").record));
 add("FirstComplete selected unchanged",sameRecord(first.selected.source.record,w("source").record)&&sameRecord(first.selected.audit.record,w("audit").record));
 add("one pre-dispatch interruption retained",history.pre_dispatch_history.length===1&&history.pre_dispatch_history[0].status==="ABORTED_BEFORE_DISPATCH_ON_INCOMING_PARENT_PEER_MESSAGE"&&history.pre_dispatch_history[0].comparison_invoked===false);
 add("Root relay scope exact",input.ownership.task==="p196-r179-436-one-zero-t17-r8-d1-strict-room63"&&input.ownership.fence===1&&input.ownership.scope_event===13560);
 add("source-only operation boundary",input.operations.native===0&&input.operations.finite_or_fixture===0&&input.operations.old_gates===0&&input.operations.provider_original===0&&input.operations.ref_mutations===0&&input.native_result===null&&input.observed_axioms===null&&input.object===null);
 add("manual review evidence retained",input.manual_topics.length===12&&input.helper_assessments.length===2);
 const passed=checks.filter(x=>x.pass).length,failed=checks.length-passed;
 return{schema:"p196-r179-stripstates436-d1-strict-room-source-comparison-result-v1",status:failed?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_COMPARISON_NATIVE_UNRUN",check_count:checks.length,passed,failed,checks,selected:input.selected,whole_body_count:input.whole_body_count,audits,original_arguments:63,full_audit_arities:[63,64,65,66,67],inverse:inverse.counts,new_helpers:2,max_new_nat_values:2,literal_helper_copies:1,source_comparison_invocations:1,operations:input.operations,native_result:null,object:null,observed_axioms:null};
}

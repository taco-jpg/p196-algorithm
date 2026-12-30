function checkActualOneZeroRX9EAFSource437(I,U){
 const checks=[];
 const ck=(name,ok,details=null)=>checks.push({name,pass:!!ok,...(details===null?{}:{details})});
 const norm=s=>s.replace(/\s+/g,"");
 const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const sameId=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 ck("input.schema",I.schema==="p196-actual13-rx9-eaf-complete-source-input-437-v1");
 ck("input.source_only",I.status==="FROZEN_SOURCE_ONLY_UNCOMPILED");
 for(const [sha,w]of Object.entries(I.pool)){const actual=id(w.body);ck("whole_body."+sha,sha===actual.computed_git_blob&&sameId(actual,w.record),actual);}
 const get=role=>{const sha=I.roles[role];if(!sha||!I.pool[sha])throw Error("missing role "+role);return I.pool[sha];};
 const expectedPins={source:"56d3f4826201d3dcb9cd468804f33e0005ac3f7d",audit:"c7305186cafc05ea7890e00912e14a6d33a68425",actual_parent_source:"40e43fa5693e4cb9f761f71326cab98cea300695",actual_parent_audit:"d09242fd7c5a3b95b794fc5b3e5c5fc076908e8a",rx9_source:"3b66f6b328f31b03122074faaae7acfc1a3255c1",rx9_audit:"e049309ff5f7947e76a74c17202dbd24d321e7e8",eaf_source:"bfc0e45f44508973ab6a5811da444e513ca82f00",eaf_audit:"d33e690bae3b27f170f28efec78999ae9813980a",guard_source:"13941813ec5ff023405babe9fa4880b171cf7652",be01_source:"be01accbe83174dfacc5bf3f40b4413cc4b4ba1a",rt8_source:"51ad0546c570be25a69af9a4914995ed8915cf71",utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",declaration_parser:"ffe634677926ac12ccb77c1fbb295388affd187e",span_parser:"432f5219f7ef5286d15bab731573bf3c8a0eb84c",lexical:"251952b0ae14fbfcc69f52ffee8d84aa61a7220a"};
 for(const [r,pin]of Object.entries(expectedPins))ck("selected."+r,I.roles[r]===pin&&get(r).record.computed_git_blob===pin);
 const D=Function("return ("+get("declaration_parser").body+")")();
 const span=Function("return ("+get("span_parser").body+")")();
 const X=Function("return ("+get("lexical").body+")")()();
 const eq=(a,b)=>norm(X.strip(a))===norm(X.strip(b));
 const actual=s=>s.replace(/\b(f|L|i)\b/g,x=>({f:"ff",L:"W",i:"10"}[x]))
   .replace(/\(10([+-])(\d+)\)/g,(_,op,n)=>String(op==="+"?10+Number(n):Math.max(0,10-Number(n))))
   .replace(/\b10\+(\d+)\b/g,(_,n)=>String(10+Number(n)))
   .replace(/\(W\+3\)/g,"N").replace(/\(W\+4\)/g,"(N+1)");
 const source=get("source").body,audit=get("audit").body,old=get("actual_parent_source").body;
 const d=D(source,I.endpoint),p=D(old,I.parent_endpoint),r=D(get("rx9_source").body,I.rx9_endpoint),e=D(get("eaf_source").body,I.eaf_endpoint);
 const be=D(get("be01_source").body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_no_nine");
 const rt=D(get("rt8_source").body,"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r_eight_guard_next");
 ck("original13.literal_header",d.header===p.header);
 ck("original13.explicit7",d.args.length===7&&JSON.stringify(d.args)===JSON.stringify(p.args));
 const marker="v 11=9 → q 14=9 →";
 const cut=s=>{const at=s.indexOf(marker);if(at<0||s.indexOf(marker,at+1)>=0)throw Error("actual marker");return{prefix:s.slice(0,at+marker.length),payload:s.slice(at+marker.length).trim()};};
 const oldParts=cut(p.result),newParts=cut(d.result);
 ck("original13.literal_arrows_lets",newParts.prefix===oldParts.prefix);
 const pieces=X.split(newParts.payload,"∧");
 ck("result.two_top_level_conjuncts",pieces.length===2);
 ck("result.whole40e43",eq(pieces[0],oldParts.payload));
 const nested=X.split(pieces[1],"→");
 ck("result.same_SH_SK",nested.length===3&&eq(nested[0],"s 14=1")&&eq(nested[1],"s 15=0"));
 const inner=X.split(nested[2],"∧");
 ck("result.common_and_consequences",inner.length===2);
 const rp=X.split(r.result,"∧"),ep=X.split(e.result,"∧");
 ck("raw.same63_header",r.header===e.header&&r.args.length===63&&e.args.length===63);
 ck("raw.whole_common_be01",eq(rp[0],be.result)&&eq(ep[0],be.result));
 ck("result.literal_actual_common",eq(inner[0],actual(rp[0])));
 const ra=X.split(rp[1],"→"),ea=X.split(ep[1],"→");
 ck("raw.same_three_returned_conditions",ra.length===4&&ea.length===4&&ra.slice(0,3).every((x,k)=>eq(x,ea[k])));
 const branch=X.split(inner[1],"→");
 ck("result.DT_RT_only",branch.length===3&&eq(branch[0],"d 17=17")&&eq(branch[1],"r 17=8"));
 const additions=X.split(branch[2],"∧");
 ck("result.two_complete_new_bodies",additions.length===2&&eq(additions[0],actual(ra[3]))&&eq(additions[1],actual(ea[3])));
 ck("result.no_new_caller_guard",!nested.slice(0,2).some(x=>x.includes("Guard"))&&!branch.slice(0,2).some(x=>x.includes("Guard")));
 for(const name of I.copied_helpers)ck("literal_helper."+name,span(source,name)===span(old,name));
 const newHelper=span(source,"scalar_actual_guard_seventeen");
 ck("new_helper.one_Nat_exact",norm(newHelper)===norm("private theorem scalar_actual_guard_seventeen (W : Nat) (hRoom : 18<W) : 17<W+4 ∧ W+4-1-17=W+4-18 := by omega"));
 const allPrivate=[...source.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]);
 ck("helpers.exact_six_plus_one",JSON.stringify(allPrivate)===JSON.stringify([...I.copied_helpers,"scalar_actual_guard_seventeen"]));
 const frame=s=>s.slice(0,s.indexOf("  have hWholeActual :="));
 ck("frame.entire_literal_prefix",frame(d.proof)===frame(p.proof));
 const call=(proof,fq,end)=>{const at=proof.indexOf(fq);if(at<0||proof.indexOf(fq,at+fq.length)>=0)throw Error("call uniqueness "+fq);const stop=proof.indexOf(end,at+fq.length);if(stop<0)throw Error("call end "+fq);return X.atoms(proof.slice(at+fq.length,stop));};
 const donor=call(p.proof,"P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineExceptionalOneZeroNextColumnUpstream.three_growing_zero_following_a9_v_nine_exceptional_one_zero_next_column_upstream","\n  exact hUpstream.2");
 const rxCall=call(d.proof,I.rx9_module+"."+I.rx9_endpoint,"\n  have hEAF :=");
 const efCall=call(d.proof,I.eaf_module+"."+I.eaf_endpoint,"\n  refine ⟨hRX9.1");
 ck("raw_calls.exact63_counts",donor.length===63&&rxCall.length===63&&efCall.length===63);
 for(let k=0;k<63;k++){ck("raw_RX9_operand."+String(k+1).padStart(2,"0"),rxCall[k]===donor[k]);ck("raw_EAF_operand."+String(k+1).padStart(2,"0"),efCall[k]===donor[k]);}
 const parentCall=call(d.proof,I.parent_module+"."+I.parent_endpoint,"\n  refine ⟨hWholeActual");
 const actual15=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"];
 ck("old_actual.exact15_operands",JSON.stringify(parentCall)===JSON.stringify(actual15));
 const bp=X.split(be.result,"∧");
 ck("room.be01_retains_RT8",eq(bp[0],rt.result));
 const rta=X.split(X.split(rt.result,"∧")[1],"→");
 ck("room.DT_before_guard",eq(rta[0],"d (i+7)=17")&&eq(X.split(rta.slice(1).join(" → "),"∧")[0],"i+8<L"));
 ck("room.exact_projection",d.proof.includes("have hRoom18 : 18<W := (hRX9.1.1.2 hDT).1"));
 const order=["have hRX9 :=","intro hDT hRT","have hRoom18 :","rcases scalar_actual_guard_seventeen","have hGuardT := hGuards 17","rw [hMirror17] at hGuardT","change _root_.Direct196Nongrowth.DoubleLowGuard (s 17)","exact ⟨hRX9.2 hDT hRT hGuardT,hEAF.2 hDT hRT hGuardT⟩"].map(x=>d.proof.indexOf(x));
 ck("guard17.after_established_room",order.every((n,k)=>n>=0&&(k===0||n>order[k-1])));
 ck("guard17.literal_mirrored_ports",norm(d.proof).includes(norm("change _root_.Direct196Nongrowth.DoubleLowGuard (s 17) (carry s 17+backCarry s (N+1) 18) (carry v 17+backCarry v (N+1) 18) at hGuardT")));
 const guardDecl=D(get("guard_source").body,"actual_seven_step_guards_public");
 ck("guard_export.same_all_columns",guardDecl.result.includes("∀ i, i<W+4 →")&&guardDecl.result.includes("carry v (W+4-1-i)")&&guardDecl.header.includes("hPal : Palindrome (orbit 196 (t+7))"));
 ck("guard_export.used_literal_prefix",d.proof.includes("actual_seven_step_guards_public\n      t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));
 ck("public.no_solver",!/\b(?:omega|aesop|simp_all|native_decide)\b/.test(d.proof));
 const imports=[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 ck("imports.exact_three",JSON.stringify(imports)===JSON.stringify([I.parent_module,I.rx9_module,I.eaf_module]));
 const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("source.no_admission_shortcut",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(code));
 const ex=[...audit.matchAll(/^example\b/gm)].map(x=>x.index);
 ck("audit.three_complete_examples",ex.length===3);
 const parsed=ex.map((start,k)=>{let end=ex[k+1]??audit.indexOf("#print axioms",start);const doc=audit.lastIndexOf("\n/--",end);if(doc>start)end=doc;return D(audit.slice(start,end).replace(/^example/,"theorem audit_"+k),"audit_"+k);});
 const expectResults=[
 d.result,
 oldParts.prefix+"\n s 14=1 → s 15=0 → ("+actual(r.result)+") ∧ ("+actual(e.result)+")",
 oldParts.prefix+"\n s 14=1 → s 15=0 → d 17=17 → r 17=8 → ("+actual(ra[3])+") ∧ ("+actual(ea[3])+")"
 ];
 for(let k=0;k<3;k++){
  ck("audit."+k+".literal_original_header",parsed[k].header===p.header);
  ck("audit."+k+".complete_result",eq(parsed[k].result,expectResults[k]));
  const fq=I.module+"."+I.endpoint,at=parsed[k].proof.indexOf(fq);
  ck("audit."+k+".selected_callee_once",at>=0&&parsed[k].proof.indexOf(fq,at+fq.length)<0);
  const tail=parsed[k].proof.slice(at+fq.length),args=X.atoms(tail.split("\n  have hNew :=")[0].split("\n  exact (hActual.2")[0]);
  ck("audit."+k+".all15_operands",JSON.stringify(args)===JSON.stringify(actual15));
 }
 ck("audit.full17_whole_raw_pair",parsed[1].proof.includes("have hNew := hActual.2 hSHOne hSKZero")&&parsed[1].proof.includes("exact (hNew.2 hDT hRT).1")&&parsed[1].proof.includes("exact (hNew.2 hDT hRT).2"));
 ck("audit.full19_complete_new_pair",parsed[2].proof.includes("exact (hActual.2 hSHOne hSKZero).2 hDT hRT"));
 ck("audit.full_axiom_query",audit.trim().endsWith("#print axioms "+I.module+"."+I.endpoint));
 for(const role of ["creation_inverse","donor_inverse"]){
  const inv=JSON.parse(get(role).body);
  ck(role+".counts",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.pairs.length===2);
  for(const [sha,w]of Object.entries(inv.pool))ck(role+".whole_body."+sha,sameId(id(w.body),w.record)&&sha===w.record.computed_git_blob);
  for(const p of inv.pairs){
   const before=inv.pool[p.before.computed_git_blob].body,after=inv.pool[p.after.computed_git_blob].body;
   let cur=before;
   for(const stage of p.stages){
    for(const q of stage.positions.slice().sort((a,b)=>b.offset-a.offset)){
      if(cur.slice(q.offset,q.offset+q.removed.length)!==q.removed)throw Error("inverse removed span");
      cur=cur.slice(0,q.offset)+q.inserted+cur.slice(q.offset+q.removed.length);
    }
   }
   ck(role+"."+p.name+".forward",cur===after);
   cur=after;
   for(const stage of p.stages.slice().reverse()){
    for(const q of stage.positions.slice().sort((a,b)=>b.offset-a.offset)){
      if(cur.slice(q.offset,q.offset+q.inserted.length)!==q.inserted)throw Error("inverse inserted span");
      cur=cur.slice(0,q.offset)+q.removed+cur.slice(q.offset+q.inserted.length);
    }
   }
   ck(role+"."+p.name+".reverse",cur===before);
  }
 }
 const map=JSON.parse(get("operand_map").body);
 ck("map.selected",sameId(map.selected.source,get("source").record)&&sameId(map.selected.audit,get("audit").record));
 ck("map.original13_no_new_assumptions",map.original_caller_arity===13&&map.new_caller_assumptions.length===0);
 ck("map.full15_17_19",JSON.stringify(map.full_audit_arities)===JSON.stringify([15,17,19]));
 ck("map.two63_calls",map.raw_calls.length===2&&map.raw_calls.every(x=>JSON.stringify(x.operands)===JSON.stringify(donor)));
 ck("map.whole_result",map.actual_result===d.result&&eq(map.old_actual_result,oldParts.payload));
 ck("map.guard_export_body",map.actual_guard.literal_export===span(get("guard_source").body,"actual_seven_step_guards_public"));
 ck("map.manual_topics_complete",Array.isArray(map.manual_topics)&&map.manual_topics.length===15&&map.manual_topics.every(x=>typeof x.topic==="string"&&typeof x.assessment==="string"));
 for(const role of ["actual_parent_peer_index","actual_parent_peer_review","rx9_peer_index","rx9_peer_review","eaf_peer_index","eaf_peer_review"]){
  const v=JSON.parse(get(role).body);
  ck("closed_peer."+role,v.status?.includes("PASS")||v.status?.includes("SOURCE")||v.status?.includes("CLOSED"),{status:v.status,record:get(role).record});
 }
 ck("operations.no_native_or_replay",Object.values(I.operations).every(x=>x===0));
 ck("status.no_native_claim",I.native_result===null&&I.object===null&&I.observed_axioms===null);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-actual13-rx9-eaf-author-source-checks-437-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_UNCOMPILED",checker_kind:"NEW_AUTHOR_BYTE_INTERFACE_COMPARISON_WITH_MANUAL_MATHEMATICAL_ASSESSMENTS",selected:{source:get("source").record,audit:get("audit").record},checks,passed:checks.length-failed.length,failed:failed.length,failures:failed,manual_topics:I.manual_topics,qualification:"No Lean elaboration, native compilation, imported audit execution, ancestor proof replay or old source gate was performed.",native_result:null,object:null,observed_axioms:null,check_count:checks.length};
}

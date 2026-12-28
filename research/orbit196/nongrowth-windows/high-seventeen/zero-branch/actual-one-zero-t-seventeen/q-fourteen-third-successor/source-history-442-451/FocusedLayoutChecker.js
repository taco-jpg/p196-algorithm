function checkActualQ14ThirdFocused433(I,F,U){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=(w,label)=>{if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error(label+" identity");return w.body;};
 const source=I.pool[I.roles.source].body,audit=I.pool[I.roles.audit].body,C=I.config;
 const P=Function(I.pool[I.roles.declaration_parser].body+";return declaration;")();
 const actual=P(source,C.endpoint),donor=P(I.pool[I.roles.actual_parent_source].body,C.parent_endpoint),map=JSON.parse(I.pool[I.roles.operand_map].body);
 const first=JSON.parse(auth(F.first_result,"first result"));
 ok("first539 result preserved537 pass2 failed",first.count===539&&first.passed===537&&first.failures.length===2&&first.failures.map(x=>x.name).join("|")==="literal entire actual frame|map original header and complete result");
 ok("selected source unchanged",id(source).computed_git_blob==="773831035ca289ce723d349bc890066e84a3fdaf");
 ok("selected audit unchanged",id(audit).computed_git_blob==="2b07b01deb1e4af7979f1a041aedcbe7330d881c");
 const x=actual.proof.indexOf("  have hWholeActual :="),y=donor.proof.indexOf("  have hWholeActual :=");
 ok("actual and parent entire frame byte-identical",x>=0&&y>=0&&actual.proof.slice(0,x)===donor.proof.slice(0,y));
 ok("metadata difference exactly one terminal newline",actual.proof.slice(0,x)===C.copied_frame+"\n");
 ok("map full header and full result remain exact",map.original_actual_header===actual.header&&map.complete_result===actual.result);
 ok("metadata proof difference exactly two leading spaces",map.complete_public_proof==="  "+actual.proof);
 const V=JSON.parse(auth(F.inverse,"focused inverse")),old=auth(F.old_checker,"old checker"),next=auth(F.corrected_checker,"corrected checker");
 let current=old,count=0;const oldText=old;
 for(const stage of V.pairs[0].stages){
   if(id(current).computed_git_blob!==stage.before)throw Error("inverse before");
   for(const p of stage.positions){
     if(current.slice(p.before_start,p.before_start+p.removed.length)!==p.removed||p.before_start!==p.after_start)throw Error("inverse removed span");
     const before=current;current=current.slice(0,p.before_start)+p.inserted+current.slice(p.before_start+p.removed.length);
     if(current.slice(p.after_start,p.after_start+p.inserted.length)!==p.inserted)throw Error("inverse inserted span");
     const reverse=current.slice(0,p.after_start)+p.removed+current.slice(p.after_start+p.inserted.length);
     ok("checker positioned span "+(++count)+" reversible",reverse===before);
   }
   if(id(current).computed_git_blob!==stage.after||current!==V.pool[stage.after].body)throw Error("inverse after");
 }
 ok("exact two checker-only expectations",count===2&&current===next&&V.counts.pairs===1&&V.counts.stages===2&&V.counts.positions===2);
 ok("first replacement only terminal newline",next===oldText.replace("P.proof.slice(0,prefixEnd)===C.copied_frame","P.proof.slice(0,prefixEnd)===C.copied_frame+\"\\n\"").replace("M.complete_public_proof===P.proof","M.complete_public_proof===\"  \"+P.proof"));
 ok("corrected main not invoked or whole rerun",F.corrected_main_invocations===0&&F.full_comparison_replays===0&&V.corrected_main_invocations===0&&V.whole_comparison_replays===0);
 ok("no source or audit edit",F.selected_source_edits===0&&V.selected_source_edits===0);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-actual13-q14-third-focused-layout-checks-v1",status:failures.length?"FAIL_FOCUSED_LAYOUT":"PASS_FOCUSED_LAYOUT_ONLY",checks,count:checks.length,passed:checks.length-failures.length,failures,
 corrected_original_observations:2,prior_passed_preserved:537,effective_original_observations:539,
 selected:I.selected,operations:{focused_source_comparison:1,corrected_main:0,whole_replay:0,ancestor_gate:0,native:0,finite_search:0},native_result:null};
}

function checkActualQ14ThirdSource433(I,U){
 "use strict";
 const checks=[];
 const ok=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const norm=s=>String(s).replace(/\s+/g,"").trim();
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const same=(a,b)=>JSON.stringify(pin(a))===JSON.stringify(pin(b));
 const get=role=>{const sha=I.roles[role],w=I.pool[sha];if(!w)throw Error("Missing complete role "+role);return w.body;};
 for(const [sha,w] of Object.entries(I.pool)){
   const observed=identity(w.body);
   ok("complete body "+sha,observed.computed_git_blob===sha&&same(observed,w.record),observed);
 }
 ok("complete body count",Object.keys(I.pool).length===I.whole_body_count);
 const parse=Function(get("declaration_parser")+";return declaration;")();
 const rawParse=Function(get("raw_parser")+";return parseDH16Declaration;")();
 const L=Function(get("lexical")+";return q14ThreeLexical437;")()();
 const C=I.config,source=get("source"),audit=get("audit");
 const P=parse(source,C.endpoint),Parent=parse(get("actual_parent_source"),C.parent_endpoint);
 const R=rawParse(get("raw_source"),C.raw_endpoint);
 const M=JSON.parse(get("operand_map")),FC=JSON.parse(get("first_complete"));
 ok("selected first source identity",identity(source).computed_git_blob==="773831035ca289ce723d349bc890066e84a3fdaf");
 ok("selected first audit identity",identity(audit).computed_git_blob==="2b07b01deb1e4af7979f1a041aedcbe7330d881c");
 ok("literal seven named original parameters",P.header===Parent.header&&P.args.length===7&&JSON.stringify(P.args)===JSON.stringify(Parent.args));
 ok("original13 prefix retained",P.result.startsWith(C.parent_result_prefix)&&Parent.result.startsWith(C.parent_result_prefix));
 const parentPayload=Parent.result.slice(C.parent_result_prefix.length).trim();
 const payload=P.result.slice(C.parent_result_prefix.length).trim(),components=L.split(payload,"∧");
 ok("whole actual result first",components.length===2&&norm(L.strip(components[0]))===norm(parentPayload));
 ok("whole parent metadata literal",C.parent_payload===parentPayload&&M.whole_actual_parent_payload===parentPayload);
 const branches=L.split(components[1],"→");
 const inlets=["s 14=1","s 15=0","d 17=17","r 17=8","q 18=14"];
 ok("exact five further returned selections",branches.length===6);
 inlets.forEach((x,j)=>ok("returned selection "+(j+1),norm(L.strip(branches[j]))===norm(x)));
 const resultFields=L.split(branches[5],"∧");
 ok("derived guard and whole raw profile",resultFields.length===2&&norm(L.strip(resultFields[0]))===norm(C.guard21)&&norm(L.strip(resultFields[1]))===norm(C.actual_profile));
 const rawResults=L.split(R.result,"∧"),rawBranches=L.split(rawResults[1],"→"),rawProfile=L.strip(rawBranches[rawBranches.length-1]);
 function instantiate(s){
  return s.replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\bi\b/g,"10")
   .replace(/\(\s*10\s*\+\s*(\d+)\s*\)/g,(_,n)=>String(10+Number(n)))
   .replace(/\b10\s*\+\s*(\d+)\b/g,(_,n)=>String(10+Number(n)))
   .replace(/\(\s*W\s*\+\s*3\s*\)/g,"N").replace(/\(\s*W\s*\+\s*4\s*\)/g,"(N+1)");
 }
 ok("exact complete raw profile input",C.raw_profile===rawProfile);
 ok("definitional actual profile",C.actual_profile===instantiate(rawProfile));
 ok("thirteen profile fields retained",L.split(C.actual_profile,"∧").length===13);
 ok("raw original63 interface",R.args.length===63&&C.raw_operands.length===63);
 const callFQ=C.raw_module+"."+C.raw_endpoint;
 const callTerms=L.call(P.proof,callFQ,"  intro hDT hRT hQX");
 ok("one new raw supplier call",P.proof.split(callFQ).length-1===1&&callTerms.length===63);
 C.raw_operands.forEach((x,j)=>{
   ok("raw operand "+(j+1)+" "+R.args[j],x.position===j+1&&x.name===R.args[j]&&norm(callTerms[j])===norm(x.term));
 });
 const donorMap=JSON.parse(get("actual_parent_map"));
 ok("raw dictionary unchanged from reviewed actual parent",JSON.stringify(C.raw_operands)===JSON.stringify(donorMap.raw_operands));
 const parentFQ=C.parent_module+"."+C.parent_endpoint;
 const actualTerms=L.call(P.proof,parentFQ,"  refine ⟨hWholeActual");
 const expectedActual=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"];
 ok("one exact full15 actual parent application",P.proof.split(parentFQ).length-1===1&&JSON.stringify(actualTerms)===JSON.stringify(expectedActual));
 ok("whole parent returned without reconstruction",P.proof.includes("refine ⟨hWholeActual, ?_⟩"));
 const prefixEnd=P.proof.indexOf("  have hWholeActual :="),donorEnd=Parent.proof.indexOf("  have hWholeActual :=");
 ok("literal entire actual frame",P.proof.slice(0,prefixEnd)===Parent.proof.slice(0,donorEnd)&&P.proof.slice(0,prefixEnd)===C.copied_frame+"\n");
 const helperNames=["scalar_actual_zero_room","scalar_guard_sixteen","scalar_guard_low_one","scalar_actual_guard_thirteen","scalar_actual_guards_fourteen_fifteen","scalar_nine_ten_eleven_low","scalar_actual_guard_seventeen"];
 ok("literal seven helper names",JSON.stringify(C.copied_helpers.map(x=>x.name))===JSON.stringify(helperNames));
 C.copied_helpers.forEach(x=>ok("literal helper "+x.name,rawParse(source,x.name).declaration===rawParse(get("actual_parent_source"),x.name).declaration&&rawParse(source,x.name).declaration===x.declaration));
 const newHelper=rawParse(source,"scalar_actual_guard_twenty_one");
 ok("new one-Nat helper",newHelper.header==="(W : Nat) (hRoom : 20<W)"&&norm(newHelper.result)===norm("18<W ∧ 21<W+4 ∧ W+4-1-21=W+4-22")&&norm(newHelper.proof)===norm("by omega"));
 ok("exact new helper body",newHelper.declaration===C.new_helper.declaration&&C.new_helper.Nat_values===1);
 ok("exact eight private declarations",[...source.matchAll(/^private (?:theorem|def) (\w+)/gm)].length===8);
 ok("obsolete guard20 helper not copied",!source.includes("private theorem scalar_actual_guard_twenty ("));
 ok("same retained second branch projection",norm(P.proof).includes(norm("have hSecond := hWholeActual.2 hSHOne hSKZero hDT hRT hQX")));
 ok("existing guard20 projection",norm(P.proof).includes(norm("have hGuardZ : _root_.Direct196Nongrowth.DoubleLowGuard (s 20) (carry s 20+backCarry s (N+1) 21) (carry v 20+backCarry v (N+1) 21) := hSecond.1")));
 ok("existing strict20 room projection",norm(P.proof).includes(norm("have hRoom20 : 20<W := hSecond.2.1")));
 ok("guard21 one-Nat supplier supplied internally",norm(P.proof).includes(norm("rcases scalar_actual_guard_twenty_one W hRoom20 with ⟨hRoom18,hGuardRoom21,hMirror21⟩")));
 ok("guard17 literal donor construction",norm(P.proof).includes(norm("rcases scalar_actual_guard_seventeen W hRoom18 with ⟨hGuardRoom17,hMirror17⟩"))&&norm(P.proof).includes(norm("have hGuardT := hGuards 17 hGuardRoom17")));
 ok("guard21 actual exporter invocation",norm(P.proof).includes(norm("have hGuardK := hGuards 21 hGuardRoom21")));
 ok("exact guard21 mirror rewrite",P.proof.includes("rw [hMirror21] at hGuardK"));
 const exactChange="change _root_.Direct196Nongrowth.DoubleLowGuard (s 21) (carry s 21+backCarry s (N+1) 22) (carry v 21+backCarry v (N+1) 22) at hGuardK";
 ok("guard21 same S/V reflected index22",norm(P.proof).includes(norm(exactChange)));
 const parentFields=L.split(L.split(L.split(parentPayload,"∧")[1],"→").at(-1),"∧");
 ok("parent guard20 is first returned group",norm(L.strip(parentFields[0]))===norm("_root_.Direct196Nongrowth.DoubleLowGuard (s 20) (carry s 20+backCarry s (N+1) 21) (carry v 20+backCarry v (N+1) 21)"));
 ok("parent strict20 room is first second-profile field",norm(L.split(parentFields[1],"∧")[0])===norm("20<W"));
 const expectedRawConditions=["d (i+7)=17","r (i+7)=8","_root_.Direct196Nongrowth.DoubleLowGuard (s (i+7)) (carry s (i+7)+backCarry s (L+4) (i+8)) (carry v (i+7)+backCarry v (L+4) (i+8))","q (i+8)=14","_root_.Direct196Nongrowth.DoubleLowGuard (s (i+10)) (carry s (i+10)+backCarry s (L+4) (i+11)) (carry v (i+10)+backCarry v (L+4) (i+11))","_root_.Direct196Nongrowth.DoubleLowGuard (s (i+11)) (carry s (i+11)+backCarry s (L+4) (i+12)) (carry v (i+11)+backCarry v (L+4) (i+12))"];
 ok("raw six returned conditions",rawBranches.length===7);
 expectedRawConditions.forEach((x,j)=>ok("raw returned condition "+(j+1),norm(L.strip(rawBranches[j]))===norm(x)));
 const exporter=rawParse(get("actual_guard_source"),"actual_seven_step_guards_public");
 const expectedExporter="∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (v i) (carry v i+carry v (W+4-1-i)) (carry (nextColumns v (W+4)) i+carry (nextColumns v (W+4)) (W+4-1-i))";
 ok("literal exporter domain and mirror",norm(exporter.result)===norm(expectedExporter));
 ok("exact exporter invocation remains in frame",norm(P.proof).includes(norm("actual_seven_step_guards_public t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal")));
 ok("same actual seven-step frame",norm(P.proof).includes(norm("have hSameActual : iterPairs (columnSum f W) W 7=(W+4,s)")));
 ok("no21 strict room added as caller or local premise",!/\b(?:have|intro)\s+\w+\s*:\s*21\s*<\s*W\b/.test(P.proof)&&!P.header.includes("21"));
 ok("exact raw result application",norm(P.proof).endsWith(norm("exact ⟨hGuardK,hQThird.2 hDT hRT hGuardT hQX hGuardZ hGuardK⟩")));
 ok("Q14third is the only new63 supplier",!P.proof.includes("have hDOne :=")&&!P.proof.includes("have hQSecond :=")&&!P.proof.includes("have hQFourteen :=")&&!P.proof.includes("have hQSeventeen :="));
 ok("public no omega/unfold",!/\b(?:omega|unfold|aesop|native_decide)\b/.test(P.proof));
 ok("source no admitted proof",!/\b(?:sorry|admit|axiom)\b/.test(source.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"")));
 ok("exact two imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify([C.parent_module,C.raw_module]));
 ok("source print count0",!source.includes("#print axioms"));
 ok("audit query exact once",audit.split("#print axioms "+C.module+"."+C.endpoint).length-1===1);
 const expectedOptions=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 ok("source/audit options literal",expectedOptions.every(x=>source.includes(x)&&audit.includes(x)));
 const marks=[...audit.matchAll(/^example\b/gm)];
 const examples=marks.map((m,j)=>{
   let block=audit.slice(m.index,j+1<marks.length?marks[j+1].index:audit.length);
   const stop=block.search(/^(?:\/--|#print)/m);if(stop>=0)block=block.slice(0,stop);
   return parse(block.replace(/^example\b/,"theorem authored_audit_"+j),"authored_audit_"+j);
 });
 ok("five complete audits",examples.length===5);
 const firstIntro="intro hPal hF7 hF8 hF9 hF10 hF11";
 const baseCall=C.module+"."+C.endpoint+" t W f ht hf hRoom hPrefix hPal hF7 hF8 hF9 hF10 hF11";
 const call15=baseCall+" hVNine hQExceptional";
 const expectedTypes=[P.result,P.result,C.parent_result_prefix+C.new_branch,C.parent_result_prefix+C.new_branch,C.parent_result_prefix+C.new_branch];
 const expectedProofs=[
   firstIntro+" exact "+baseCall,
   firstIntro+" dsimp only intro hVNine hQExceptional exact "+call15,
   firstIntro+" dsimp only intro hVNine hQExceptional hSHOne hSKZero have hActual := "+call15+" exact hActual.2 hSHOne hSKZero",
   firstIntro+" dsimp only intro hVNine hQExceptional hSHOne hSKZero hDT hRT have hActual := "+call15+" exact hActual.2 hSHOne hSKZero hDT hRT",
   firstIntro+" dsimp only intro hVNine hQExceptional hSHOne hSKZero hDT hRT hQX have hActual := "+call15+" exact hActual.2 hSHOne hSKZero hDT hRT hQX"
 ];
 examples.forEach((e,j)=>{
   ok("audit "+j+" literal original named header",e.header===P.header&&JSON.stringify(e.args)===JSON.stringify(P.args));
   ok("audit "+j+" complete full type",norm(e.result)===norm(expectedTypes[j]));
   ok("audit "+j+" complete applied proof",norm(e.proof)===norm(expectedProofs[j]));
 });
 ok("audited full application arities",JSON.stringify(C.audit_arities)===JSON.stringify([13,15,17,19,20]));
 ok("map original header and complete result",M.original_actual_header===P.header&&M.complete_result===P.result&&M.complete_public_proof==="  "+P.proof);
 ok("map all raw operands and one call",JSON.stringify(M.raw_operands)===JSON.stringify(C.raw_operands)&&M.new_original63_supplier_calls===1);
 ok("first complete selected bodies",FC.source_body===source&&FC.audit_body===audit);
 ok("first complete selected identities",same(FC.selected.source,identity(source))&&same(FC.selected.audit,identity(audit)));
 for(const role of ["creation","donor_inverse"]){
   const V=JSON.parse(get(role));let stages=0,positions=0;
   for(const [sha,w] of Object.entries(V.pool))ok(role+" body "+sha,identity(w.body).computed_git_blob===sha&&same(identity(w.body),w.record));
   for(const p of V.pairs){
     let current=V.pool[p.before.computed_git_blob].body;
     for(const s of p.stages){
       stages++;ok(role+" "+p.role+" before",identity(current).computed_git_blob===s.before);
       const before=current;let assembled="",cursor=0;
       for(const e of s.positions){
         positions++;ok(role+" "+p.role+" removed span",before.slice(e.before_start,e.before_start+e.removed.length)===e.removed);
         assembled+=before.slice(cursor,e.before_start);ok(role+" "+p.role+" inserted position",assembled.length===e.after_start);assembled+=e.inserted;cursor=e.before_start+e.removed.length;
       }
       assembled+=before.slice(cursor);
       ok(role+" "+p.role+" forward exact",identity(assembled).computed_git_blob===s.after&&assembled===V.pool[s.after].body);
       let reversed=assembled;
       for(const e of [...s.positions].reverse()){
         ok(role+" "+p.role+" reverse span",reversed.slice(e.after_start,e.after_start+e.inserted.length)===e.inserted);
         reversed=reversed.slice(0,e.after_start)+e.removed+reversed.slice(e.after_start+e.inserted.length);
       }
       ok(role+" "+p.role+" reverse exact",reversed===before);current=assembled;
     }
     ok(role+" "+p.role+" final selected",same(identity(current),p.after)&&current===(p.role==="source"?source:audit));
   }
   ok(role+" exact2/2/2 counts",V.pairs.length===2&&stages===2&&positions===2);
   ok(role+" correct pooled body count",Object.keys(V.pool).length===(role==="creation"?3:4));
   ok(role+" unchanged dependencies",V.dependency_edits===0&&V.selected_changes_after_first_complete===0);
 }
 const parentPeer=JSON.parse(get("actual_parent_peer_review")),rawAuthor=JSON.parse(get("raw_author_review")),late=JSON.parse(get("late_closure"));
 ok("actual parent source peer closed unchanged",parentPeer.status==="PASS_SOURCE_ONLY_NO_SELECTED_CORRECTION_WITH_EXPLICIT_RECOVERY_HISTORY"&&I.roles.actual_parent_peer_review==="5954cd710505a2870e9b8f94701bfdb368011d42"&&parentPeer.comparison_counts.recovered_prefix_observations===175&&parentPeer.comparison_counts.focused_tail_observations===46);
 ok("parent peer first failed entry retained",parentPeer.comparison_counts.original_failed_entries===1&&parentPeer.comparison_counts.corrected_whole_checker_entries===0&&parentPeer.comparison_counts.first_pass_claim===false);
 ok("raw third author246 effective source closure",rawAuthor.status==="AUTHOR246_EFFECTIVE_SOURCE_CLOSED_NATIVE_PENDING"&&rawAuthor.comparison.effective_original_observations===246&&I.roles.raw_author_review==="51c5c6aa7975954283896a22778174e785ab296c");
 ok("raw author245/1 and focused9 retained",rawAuthor.comparison.first_pass===245&&rawAuthor.comparison.first_failure===1&&rawAuthor.comparison.focused_observations===9&&rawAuthor.comparison.focused_failures===0&&rawAuthor.comparison.corrected_main_invocations===0&&rawAuthor.comparison.full_comparison_replays===0);
 ok("late status only no source edit",late.selected_source_changes===0&&late.original_first_complete.computed_git_blob===I.roles.first_complete&&I.dependency_closure.raw_peer==="PENDING_AT_SOURCE_INPUT_FREEZE");
 ok("historical pending source annotation literal",source.includes("pending at this creation boundary; later exact closures must be separate."));
 ok("actual frame selected extraction pair",I.roles.actual_frame_source==="f8b2e52e616d32cd71439a7c6c9f443739cb92e7"&&I.roles.actual_guard_source==="13941813ec5ff023405babe9fa4880b171cf7652");
 ok("fifteen manual topics",I.manual_topics.length===15);
 ok("source-only freeze operations",Object.values(I.operations).every(v=>v===0)&&I.native_result===null&&I.object===null&&I.observed_axioms===null);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-actual13-q14-third-source-checks-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_NATIVE_PENDING",
 checks,failures,count:checks.length,passed:checks.length-failures.length,
 selected:I.selected,original_actual:13,full_applications:C.audit_arities,raw_calls:1,raw_operands:63,
 copied_helpers:7,new_helpers:1,new_Nat_values:1,manual_topics:15,whole_bodies:Object.keys(I.pool).length,
 inverse:{creation:{pairs:2,stages:2,positions:2,pooled_bodies:3},donor:{pairs:2,stages:2,positions:2,pooled_bodies:4}},
 operations:{source_comparison:1,ancestor_gate:0,native:0,finite_search:0,fixture:0,actual_reader:0,decoder:0,provider_original:0,ref_mutation:0},
 native_result:null,object:null,observed_axioms:null,
 qualification:"One new source/interface comparison. Full parent proofs and closed gates were not rerun; no Lean compilation or native admission is claimed."};
}

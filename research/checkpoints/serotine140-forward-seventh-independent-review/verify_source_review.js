function reviewForwardSeventh(input,U,gitBlob){
 const checks=[],check=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b,U)};};
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob_sha1||a.git_blob)===(b.git_blob_sha1||b.git_blob);
 const declarations=t=>{
   const all=[...t.matchAll(/^(private )?theorem (\w+)/gm)];
   return all.map((m,i)=>{
     let end=i+1<all.length?all[i+1].index:t.length;
     for(const marker of ["\n#print axioms ","\nend ","\n/-- "]){const pos=t.indexOf(marker,m.index);if(pos>=0&&pos<end)end=pos+1;}
     const assignment=t.indexOf(" := by",m.index+m[0].length);
     return{name:m[2],private:!!m[1],header:m[0],index:m.index,raw_type:t.slice(m.index+m[0].length,assignment+1),body:t.slice(m.index,end).trimEnd()+"\n"};
   });
 };
 const {cfg,source,audit,baseline_source,baseline_audit,prior_report,prior_report_content,delta,api,foundation,boundary_source,boundary_review}=input;
 const s=source.content,a=audit.content,old=baseline_source.content,oldAudit=baseline_audit.content;
 check("candidate source complete UTF-8/SHA/Git identity",samePin(pin(s),{bytes:52881,sha256:"bcce7fcbb3cb3e14cd2635ea475c38eca045ab47cac8cb60764ad3e0a54795b3",git_blob_sha1:"f1d6bbd6014bfc140c027e0bde8a3cdc1842b8b0"}));
 check("candidate audit complete UTF-8/SHA/Git identity",samePin(pin(a),{bytes:4390,sha256:"d9ad45a6950f3da7dceebac411277aff5fa3c356480a1fecb2a83685edb323c9",git_blob_sha1:"b7d1ff3e631d096f0d938a4d0a0d33c4bee79ac2"}));
 check("candidate source/audit paired origin",source.commit===cfg.pair&&audit.commit===cfg.pair);
 check("baseline source matches genuine a392 review identity",samePin(pin(old),prior_report.source)&&prior_report.reviewed_commit===cfg.baseline);
 check("baseline audit matches genuine a392 review identity",samePin(pin(oldAudit),prior_report.audit));
 check("genuine a392 full report retained exact",samePin(pin(prior_report_content),{bytes:43850,sha256:"5db775fcd564fb16adf63d88cee49f3eaa9bb0118ca19f65a5ac42952d59c4a2",git_blob_sha1:"b31ac4c789393242297096a0fc6f92d81b5444d5"}));
 check("genuine prior review source-only status retained",prior_report.schema==="p196-independent-source-api-review-v1"&&prior_report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior_report.checks_failed===0&&prior_report.blockers.length===0);
 check("author candidate source pin exact",samePin(pin(s),delta.candidate)&&delta.candidate.commit===cfg.pair);
 check("author API source/audit exact",samePin(pin(s),api.source)&&samePin(pin(a),api.audit));
 let forward=old;
 check("exact seven whole-source substitutions",delta.patches.length===7);
 for(const [i,p] of delta.patches.entries()){
   const pos=forward.indexOf(p.old);check("forward substitution "+(i+1)+" exact unique sequential offset",pos>=0&&pos===p.offset&&forward.lastIndexOf(p.old)===pos,{label:p.label,offset:p.offset,before:pin(p.old),after:pin(p.new)});
   if(pos>=0)forward=forward.slice(0,pos)+p.new+forward.slice(pos+p.old.length);
 }
 check("whole forward exactly reconstructs candidate",forward===s);
 let inverse=s;
 for(const [ri,p] of [...delta.patches].reverse().entries()){
   const pos=inverse.indexOf(p.new);check("inverse substitution "+(7-ri)+" exact unique sequential offset",pos>=0&&pos===p.offset&&inverse.lastIndexOf(p.new)===pos);
   if(pos>=0)inverse=inverse.slice(0,pos)+p.old+inverse.slice(pos+p.new.length);
 }
 check("whole inverse exactly reconstructs reviewed baseline",inverse===old);
 check("complete old2821-byte audit is exact prefix",pin(oldAudit).bytes===2821&&a.startsWith(oldAudit));
 check("author audit append reconstructs complete audit",oldAudit+delta.audit_append===a);
 const blocks=declarations(s),oldBlocks=declarations(old),pubs=blocks.filter(x=>!x.private),oldPubs=oldBlocks.filter(x=>!x.private);
 const names=["nine_step_nine_nine_one_sixth_eighteen_forces_initial_upper_sixth","nine_step_nine_nine_eighteen_sixth_tail_cases","nine_step_nine_nine_eighteen_seventh_tail_profile"],endpoints=names.map(n=>cfg.module+"."+n);
 check("exact ordered three public endpoints",JSON.stringify(pubs.map(x=>x.name))===JSON.stringify(names));
 check("prior source exactly two endpoints",oldPubs.length===2);
 const auditBlocks=[...a.matchAll(/^example\b/gm)].map(m=>{
   const start=m.index+m[0].length,tail=a.slice(start),match=/ :=[ \t]*(?:by[ \t]*\n|\n)/.exec(tail);
   if(!match)throw Error("audit full-type delimiter missing");
   const end=start+match.index+1,ax=a.indexOf("\n#print axioms",end);
   return{raw_type:a.slice(start,end),proof:a.slice(end+2,ax).trim().replace(/^by\s+exact\s+/,"").split(/\s+/)};
 });
 check("exact three complete expanded audit examples",auditBlocks.length===3);
 const callerNames=["s","L","ha","hL","hclock","hheads","hthird","_hterminal","hs3","hs4","hq3"];
 const oldCaller=oldPubs[0].raw_type.slice(0,oldPubs[0].raw_type.indexOf("\n    s 5 = 1"));
 const full_public_types={},full_expanded_types={},raw_separator_types={},raw_indented_types={},type_identities={};
 for(let i=0;i<3;i++){
   const p=pubs[i],e=auditBlocks[i],fq=endpoints[i],call=p.raw_type.slice(0,p.raw_type.indexOf("\n    s 5 = 1"));
   check("public "+(i+1)+" original11 caller block exact",call===oldCaller,pin(call));
   check("public "+(i+1)+" whole source/audit type exact",p.raw_type===e.raw_type,pin(p.raw_type));
   check("public "+(i+1)+" author full source type exact",api.full_public_source_types[p.name]===p.header+p.raw_type.trimEnd());
   check("public "+(i+1)+" author full imported type exact",api.full_audit_types[i]===e.raw_type.replace(/^\n/,"").trimEnd());
   const expectedName=i<2?p.name:fq;
   check("public "+(i+1)+" imported application exact11 arguments",JSON.stringify(e.proof)===JSON.stringify([expectedName,...callerNames]));
   if(i<2){
     check("old public "+(i+1)+" type byte-identical",p.raw_type===oldPubs[i].raw_type);
     check("old public "+(i+1)+" genuine review canonical type exact",prior_report.full_public_types[fq]===p.raw_type.trim());
   }
   full_public_types[fq]=p.raw_type.trim();full_expanded_types[fq]=e.raw_type.trim();raw_separator_types[fq]=p.raw_type;raw_indented_types[fq]=p.raw_type.replace(/^\n/,"").replace(/ $/,"");
   type_identities[fq]={raw_with_separator:pin(p.raw_type),raw_indented:pin(raw_indented_types[fq]),canonical_trimmed:pin(p.raw_type.trim())};
 }
 check("author explicit argument inventory exact",JSON.stringify(api.original_explicit_callers)===JSON.stringify(callerNames));
 check("first public proof body exact",pubs[0].body===oldPubs[0].body);
 check("second public proof only projection2-to2.1",oldPubs[1].body.replace(" hfirst hfinal).2\n"," hfirst hfinal).2.1\n")===pubs[1].body);
 check("third public uses joint core projection2.2 with conclusion guard",pubs[2].body.endsWith("  intro hfirst hfinal hseventh\n  exact (nine_step_detailed_terminal_trace s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hfirst hfinal).2.2 hseventh\n"));
 const oldPrivate=oldBlocks.filter(x=>x.private),unchanged=oldPrivate.filter(x=>x.name!=="nine_step_detailed_terminal_trace");
 check("exact32 retained private helpers",unchanged.length===32&&delta.retained_private_helpers===32);
 for(const p of unchanged){const now=blocks.find(x=>x.name===p.name);check("complete retained private helper "+p.name,!!now&&now.body===p.body,{name:p.name,...pin(p.body)});}
 const added=blocks.filter(x=>x.private&&!oldBlocks.some(b=>b.name===x.name));
 const expectedNew=["following_column_laws","first_nine_width_eight","second_nine_width_nine","nine_bit_quotient","seventh_second_value","seventh_third_value","seventh_fourth_value","seventh_fifth_value","seventh_fifth_small","seventh_sixth_value","two_high_seventh_cuts","terminal_seventh_support","terminal_seventh_parameters","two_nines_force_seventh_cut","small_with_bit_quotient","seventh_three_quotients","seventh_sixth_linear","sixth_five_from_linear","fifth_sixth_tail_cuts"];
 check("exact19 new private helpers",JSON.stringify(added.map(x=>x.name))===JSON.stringify(expectedNew)&&delta.new_private_helpers===19);
 const helperInventory=added.map(p=>({name:p.name,type:p.raw_type.trim(),...pin(p.body)}));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 for(const [name,t] of [["source",s],["audit",a]])check(name+" exact strict options",JSON.stringify(t.match(/^set_option .+$/gm))===JSON.stringify(options));
 const imports=old.match(/^import .+$/gm);
 check("only new import is same GrowingBoundary module",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify([...imports,"import P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"]));
 check("all old open namespaces retained",JSON.stringify(s.match(/^open .+$/gm))===JSON.stringify(old.match(/^open .+$/gm)));
 check("audit imports exact current module",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+cfg.module]));
 check("audit opens exact module for two inherited unqualified applications",a.includes("open "+cfg.module+"\n"));
 for(const [name,t] of [["source",s],["audit",a]])check(name+" ordered three axiom commands exact",JSON.stringify([...t.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(endpoints));
 check("source no holes unsafe new axioms or native evaluation",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s|^#(?:eval|reduce)\b/m.test(s));
 check("audit no holes or native evaluation",!/\b(?:sorry|admit|native_decide|unsafe)\b|^#(?:eval|reduce)\b/m.test(a));
 const oldCore=oldPrivate.find(x=>x.name==="nine_step_detailed_terminal_trace").body,core=blocks.find(x=>x.name==="nine_step_detailed_terminal_trace").body;
 const marker="  intro hfirst hfinal\n",oldStart=oldCore.indexOf(marker),newStart=core.indexOf(marker);
 const oldEnd=oldCore.indexOf("  change E 0 = 1 ∧ 7 ≤ L"),newEnd=core.indexOf("  have hTailResult");
 const common=oldCore.slice(oldStart,oldEnd);
 check("entire previously reviewed actual proof prefix exact",oldStart>=0&&newStart>=0&&oldEnd>oldStart&&newEnd>newStart&&common===core.slice(newStart,newEnd),pin(common));
 const snippets=[
 ["same actual rows","let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2"],
 ["same actual widths","let W : Nat → Nat := fun k => (iterPairs s L k).1"],
 ["original terminal case result retained","refine ⟨hE0, hTailResult, ?_⟩"],
 ["seventh input remains conclusion guard","intro hseventh\n  let U : Nat → Nat := fun k => R k 6"],
 ["symmetry-derived L>=8","first_nine_width_eight s L ha hLseven hs0 hseventh"],
 ["actual width monotonic induction","have hWlower (k : Nat) : L ≤ W k := by\n    induction k with"],
 ["actual seventh laws","following_column_laws (R k) (W k) 5 (hr k)\n      (Nat.lt_of_lt_of_le (by decide : 6 < 8) (hW8 k))"],
 ["actual F0 forced","rw [hU0, hE0, nine_bit_quotient (F 0) (hF 0)] at h"],
 ["U1 actual emitted9","rw [hU0, hl06, hF0one] at h"],
 ["actual E1/F1 equality","rw [hU1, nine_bit_quotient (F 1) (hF 1)] at h"],
 ["actual U2 profile","seventh_second_value (F 1) (U 2) (hF 1) h"],
 ["actual U3 profile","seventh_third_value (F 1) (F 2) (U 3) (hF 1) (hF 2) h"],
 ["actual U4 profile","seventh_fourth_value (F 1) (F 2) (U 4) (hF 1) (hF 2) hh"],
 ["actual U5 profile","seventh_fifth_value (F 1) (F 2) (F 4) (U 5)\n      (hF 1) (hF 2) (hF 4) h"],
 ["boundary input low7=0","change (U 1 + carry (R 1) 6) / 10 = 0\n    rw [hU1, hl16]"],
 ["actual growing next width","have hW2 : W 2 = W 1 + 1 := by\n    change nextWidth (R 1) (W 1) = W 1 + 1"],
 ["exact boundary call on row1 index6","GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero\n        (R 1) (W 1) (hr 1) hg1 6\n        (Nat.lt_of_lt_of_le (by decide : 6 < 8) (hW8 1)) hU1 hl17 hF1"],
 ["exact output-cut transport","change carry (R 2) ((W 1 + 1) - 7) = 0 at h\n    change carry (R 2) (W 2 - 7) = 0\n    rw [hW2]\n    exact h"],
 ["U5<=8 uses cross-row implication","(hF 1) (hF 2) (hF 4) hport hU5"],
 ["E5 actual quotient zero","(hu 5).1.symm.trans (small_with_bit_quotient (U 5) (F 5) hU5small (hF 5))"],
 ["Z6=5 from existing linear formula","rw [hE2one, hE4one, hE5zero] at h\n    exact sixth_five_from_linear (Z 6) h"],
 ["same terminal cuts selected","fifth_sixth_tail_cuts (Z 6) (E 7) (E 8) hz6five htail"],
 ["U6 exact linear formula","seventh_sixth_linear (F 1) (F 2) (F 4) (F 5) (U 5) (U 6) hU5 hh"],
 ["terminal support uses actual seventh/eighth cuts","hU6bound (hF 6) (hF 7) (hF 8) (hu 6).1.symm hU7 hF7cut hU8 hF8cut"],
 ["linked parameters from same actual formula","(hF 1) (hF 2) (hF 4) (hF 5) hU6linear hU6support"],
 ["extra ninth-width guard stays conclusion-side","intro heighth\n  let V : Nat → Nat := fun k => R k 7"],
 ["actual next-column laws at7","following_column_laws (R k) (W k) 6 (hr k)\n      (Nat.lt_of_lt_of_le (by decide : 7 < 8) (hW8 k))"],
 ["same first two next-column emissions","two_nines_force_seventh_cut (F 1) (G 2) (V 2) (hF 1) hV2 hG2cut"],
 ["derived final width and coefficient","exact ⟨second_nine_width_nine s L ha hLeight hs0 heighth, hF1one, hU6eighteen⟩"]
 ];
 for(const [name,text] of snippets)check(name,core.includes(text));
 check("boundary API invoked once",(s.match(/GrowingNineUpperCutBoundary\.growing_nine_zero_low_upper_one_forces_next_upper_zero/g)||[]).length===1);
 check("boundary current source paired repaired identity",samePin(pin(boundary_source.content),boundary_review.source)&&boundary_review.reviewed_commit==="76077e9430c63e577964f1cc8cbce99c4023e75c"&&boundary_review.checks_failed===0&&boundary_review.blockers.length===0);
 const boundaryType="(q : Nat → Nat) (L : Nat) (ha : Admissible L q)\n    (hc : carry q L = 1) (k : Nat) (hk : k < L)\n    (hq : q k = 9) (hl : carry q (k + 1) = 0)\n    (hu : carry q (L - (k + 1)) = 1) :\n    carry (nextColumns q L) ((L + 1) - (k + 1)) = 0";
 check("current boundary exact nine-argument mathematical API",boundary_review.full_public_type===boundaryType);
 check("accepted Foundation actual source identity",samePin(pin(foundation.content),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob_sha1:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
 const following=added.find(x=>x.name==="following_column_laws").body;
 check("row-law helper uses all actual Foundation interfaces",["folded_carry_transition q W (k + 1)","folded_emission_no_overflow q W (k + 1)","folded_delay_update q W k","folded_emission_overflow q W (k + 1)"].every(x=>following.includes(x)));
 check("row-law helper retains exact two reflected index equalities",following.includes("W - 1 - (k + 1) = W - (k + 2)")&&following.includes("W - 1 - k = W - (k + 1)"));
 const newType=pubs[2].raw_type;
 check("new prefix guards remain conclusion-side",newType.includes("s 5 = 1 → (iterPairs s L 6).2 4 = 18 → s 6 = 9 →"));
 check("new linked E/Z/F/U conclusion exact",newType.includes("8 ≤ L ∧ E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧\n      E 7 = 1 ∧ E 8 = 1 ∧ F 2 = 0 ∧ F 4 = 1 ∧ F 5 = F 1 ∧\n      U 6 = 9 + 9 * F 1 ∧ (s 7 = 9 → 9 ≤ L ∧ F 1 = 1 ∧ U 6 = 18)"));
 check("no new canonical196 or first-hit caller premise",!/\b(?:Canonical|orbit|FirstHit|first_hit)\b/.test(newType));
 return{schema:"p196-independent-source-api-static-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module:cfg.module,endpoints,full_public_types,full_expanded_types,raw_separator_types,raw_indented_types,type_identities,original_argument_block:oldCaller,argument_identity:pin(oldCaller),new_helper_inventory:helperInventory,retained_helper_inventory:unchanged.map(x=>({name:x.name,...pin(x.body)})),reused_actual_prefix:pin(common),native_calls:0};
}

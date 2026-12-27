function checkEarlierTwo22(input,H){
 const checks=[],ck=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),strip=s=>s.replace(/\s/g,"");
 const docs=new Map(input.docs.map(d=>[d.module,d])),src=input.subject.text,M="P196.W20ScalarT240.";
 for(const d of input.docs){
  ck("whole-source-pin:"+d.module,same(H.pin(d.text),d.pin),d.pin);
  ck("full-readback:"+d.module,d.remote_full_readback===true,null);
 }
 const ownNames=[...src.matchAll(/^(?:private )?(?:def|theorem) ([^\s(:]+)/gm)].map(x=>x[1]);
 ck("complete-own-list",same(ownNames,input.api.own.map(x=>x.name)),ownNames);
 ck("own-count",input.api.own.length===7,7);
 ck("public-count",input.api.own.filter(x=>!x.full.startsWith("private ")).length===1,1);
 ck("single-public-print",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["caps_earlier_two22_excluded"]),null);
 ck("no-trusted-proof-escape",!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(src),null);
 for(const r of [...input.api.own,...input.api.called]){
  const d=docs.get(r.module),i=d.text.indexOf(r.full),q=r.qualified_name;
  ck("whole-declaration:"+q,i>=0&&d.text.indexOf(r.full,i+1)<0,r.full_pin);
  ck("source-owner:"+q,same(r.source,d.pin),r.source);
  ck("type-body-reconstruction:"+q,r.type+r.separator+r.body===r.full,null);
  ck("full-pin:"+q,same(H.pin(r.full),r.full_pin),r.full_pin);
  ck("type-pin:"+q,same(H.pin(r.type),r.type_pin),r.type_pin);
  ck("body-pin:"+q,same(H.pin(r.body),r.body_pin),r.body_pin);
  ck("byte-start:"+q,H.utf8(d.text.slice(0,i)).length===r.start_byte,r.start_byte);
  ck("byte-end:"+q,r.start_byte+H.pin(r.full).bytes===r.end_byte,r.end_byte);
 }
 const own=n=>input.api.own.find(x=>x.name===n),cal=(n,m)=>input.api.called.find(x=>x.name===n&&x.module===M+m);
 const sequenceOne=own("oneSequence").body,sequenceTwo=own("twoSequence").body;
 ck("one-sequence-order",same([...sequenceOne.matchAll(/\boneTree(\d+)\b/g)].map(x=>+x[1]),Array.from({length:32},(_,j)=>j+22)),null);
 ck("two-sequence-order",same([...sequenceTwo.matchAll(/\btwoTree(\d+)\b/g)].map(x=>+x[1]),Array.from({length:32},(_,j)=>j+22)),null);
 ck("depth-definition",strip(own("fullDepth").body)==="15-(j+1)/4",null);
 ck("guard-definition",strip(own("guardSequence").body)==="oneGuard(22+j)q",null);
 const imports=[...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 ck("exact-explicit-imports",same(imports,[...Array.from({length:31},(_,j)=>M+"Terminal22Preimage171EarlierStep"+(j+22)),M+"ActualThreeForestSequence",M+"Terminal22Selected16ShorterGuardSupport"]),imports);
 const steps=[];
 for(let s=22;s<=52;s++){
  const n=s+1,j=s-22,k=15-Math.floor((j+1)/4),next=15-Math.floor((j+2)/4);
  const one=cal("oneStep"+s,"Terminal22Preimage171EarlierStep"+s);
  const two=cal("twoStep"+s,"Terminal22Preimage171EarlierStep"+s);
  ck("retained-one-step-type:"+s,strip(one.type)==="theoremoneStep"+s+":forestStepClaim"+s+"oneAt"+s+"oneTree"+n+"(oneGuard"+n+")",one.type_pin);
  ck("retained-two-step-type:"+s,strip(two.type)==="theoremtwoStep"+s+":projectedForestStepClaim"+s+"twoAt"+s+"oneTree"+n+"twoTree"+n+"(oneGuard"+n+")",two.type_pin);
  ck("one-members-alias:"+s,strip(cal("oneAt"+s,"Terminal22Preimage171EarlierTree"+s).body)==="forestMembersoneTree"+s,null);
  ck("two-members-alias:"+s,strip(cal("twoAt"+s,"Terminal22Preimage171EarlierTree"+s).body)==="forestMemberstwoTree"+s,null);
  ck("exact-step-assembly:"+s,src.includes("change StepClaim "+s+" oneTree"+s+" twoTree"+s+" (.leaf .empty)\n        oneTree"+n+" twoTree"+n+" (.leaf .empty) (oneGuard "+n+")\n      refine ⟨oneStep"+s+",twoStep"+s+",?_⟩\n      intro c\n      rfl"),null);
  ck("phase-depth-recurrence:"+s,next===k-(s%4===0?1:0)&&k>=3&&k<=15&&s<=52,{source_depth:k,target_depth:next});
  ck("actual-guard-depth:"+s,next-2===15-Math.floor((n-21)/4)-2,{phase:n,one_depth:next-2});
  steps.push({phase:s,target:n,full_depth:k,next_full_depth:next,one_depth:k-2,two_depth:k-1,next_one_depth:next-2,next_two_depth:next-1,one_step:one.full_pin,two_step:two.full_pin,third_source:".leaf .empty",third_proof:"intro c; rfl; no predicate evaluation"});
 }
 const t=own("caps_earlier_two22_excluded").type;
 const binders=[...t.matchAll(/\((width|rows|hc|b|hb|hw15|h27|h36|hentry)\s*:/g)].map(x=>x[1]);
 ck("public-premises-exact",same(binders,["width","rows","hc","b","hb","hw15","h27","h36","hentry"]),binders);
 ck("arbitrary-actual-two-entry",t.includes("(rows.getD (b+22) []).take 14∈forestMembers twoTree22"),null);
 ck("no-code-case-provider-premise",!/\b(?:CaseFacts|caseCarry|code|ProviderCertificate|saved)\b/.test(t),null);
 ck("same-row-guard-supplier",src.includes("Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36"),null);
 ck("actual-start-only-two",src.includes("exact Or.inr (Or.inl hentry)"),null);
 ck("one-sequence-call",src.includes("caps_sequence width rows hc b hb\n    22 31 (by decide) fullDepth oneSequence twoSequence\n    (fun _ => (.leaf .empty : Forest)) guardSequence\n    hdepth hnext hsteps hguards hstart"),null);
 ck("same-phase-guard-normalization",src.includes("have hs : 22+(j+1)-21=(j+1)+1 := by omega")&&src.includes("Terminal22Selected16ShorterProviders.thirdDepth,hs] using hg"),null);
 ck("all-three-final-branches",src.includes("rcases hfinal with hOne | hTwo | hThree")&&src.includes("simpa only [empty_one53] using hOne")&&src.includes("simpa only [empty_two53] using hTwo")&&src.includes("· cases hThree"),null);
 ck("empty-one-source-proof",strip(own("empty_one53").body)==="byrfl",null);
 ck("empty-two-source-proof",strip(own("empty_two53").body)==="byrfl",null);
 for(const mod of ["Terminal22Preimage171EarlierTree53","Terminal22PersistentThreeColumnFourCutTree53"]){
  ck("empty-added-one:"+mod,strip(cal("aTree53",mod).body)===".empty",null);
  ck("empty-added-two:"+mod,strip(cal("bTree53",mod).body)===".empty",null);
 }
 ck("empty-base-prior",strip(cal("priorTree53","Terminal22PersistentTwoColumnFourCutTree53").body)===".leaf.empty",null);
 ck("empty-base-added",strip(cal("aTree53","Terminal22PersistentTwoColumnFourCutTree53").body)===".empty",null);
 ck("empty-base-two",strip(cal("twoTree53","Terminal22PersistentTwoColumnFourCutTree53").body)===".empty",null);
 ck("cover-preserves-same-row-three-depths",cal("Cover","ActualThreeForestSequence").full.includes("(rows.getD (b+s) []).take (k-2)")&&cal("Cover","ActualThreeForestSequence").full.includes("(rows.getD (b+s) []).take (k-1)")&&cal("Cover","ActualThreeForestSequence").full.includes("(rows.getD (b+s) []).take k"),null);
 ck("sequence-actual-caps-bounds",cal("caps_sequence","ActualThreeForestSequence").type.includes("(hend : start+steps≤53)")&&cal("caps_sequence","ActualThreeForestSequence").type.includes("3≤depth j ∧ depth j≤width"),null);
 for(const r of input.imports.called_paths)ck("complete-called-import-path:"+r.name,Array.isArray(r.path)&&r.path[0]===input.subject.module&&r.path.at(-1)===r.module&&r.path.slice(0,-1).every((m,i)=>(input.imports.reachable_import_metadata[m]||[]).includes(r.path[i+1])),r.path);
 ck("no-import-cycle",input.imports.cycles.length===0,null);
 return{schema:"p196-earlier-two22-author-static-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_NOT_INVOKED",subject:input.subject.pin,checks,counts:{checks:checks.length,own:input.api.own.length,called:input.api.called.length,full_sources:input.docs.length,retained_step_pairs:31,printed_endpoints:1},exact_sequence_bindings:steps,scope:{static_source_comparisons_only:true,source_compiler_calls:0,finite_certificate_evaluations:0,transition_or_classifier_calls:0,old4238_retries:0,host_probes:0}};
}

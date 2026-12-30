function checkEarlierOne22(input,H){
 const checks=[];const ck=(name,pass,details=null)=>{checks.push({name,pass:!!pass,details});if(!pass)throw Error("CHECK_FAILED:"+name);};
 const src=input.source, refs=input.references, api=input.api, steps=input.schedule;
 const map=new Map([{...src,module:api.source_identities[0].module},...refs].map(d=>[d.module,d]));
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("one new source declaration",(src.text.match(/^theorem /gm)||[]).length===1);
 ck("one new axiom-print command",(src.text.match(/^#print axioms /gm)||[]).length===1);
 ck("no source axiom/sorry/native decision",!/\b(?:sorry|admit|native_decide)\b|^axiom\b/m.test(src.text));
 ck("no new finite decision term",!src.text.includes("decide +kernel"));
 ck("source full identity",equal(H.pin(src.text),src.pin),src.pin);
 ck("public premises match existing phase36 endpoint after exact entry relocation",
  api.own[0].type===api.called.find(r=>r.name==="caps_earlier_one36_excluded").type
   .replace("theorem caps_earlier_one36_excluded","theorem caps_earlier_one22_excluded")
   .replace("(b+36) []).take 10∈forestMembers oneTree36","(b+22) []).take 13∈forestMembers oneTree22"));
 ck("generic actual transport used fourteen times",(src.text.match(/exact caps_forest_forward_mem/g)||[]).length===14);
 ck("exact final suffix application",src.text.includes("exact Terminal22Selected16ResidualPhase36Reuse.caps_earlier_one36_excluded\n    width rows hc b hb hw15 h27 h36 at36"));
 ck("actual guard supplier called once",src.text.includes("have guards := Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36"));
 ck("entry oneAt22 is definitional",src.text.includes("have at22 : (rows.getD (b+22) []).take 13∈oneAt22 := hentry"));
 ck("base source identity unchanged",input.earlier_index.records.some(r=>r.pin.git_blob===input.original_actual.pin.git_blob));
 ck("old actual has no arbitrary one22 endpoint",
   (input.original_actual.text.match(/^theorem (\S+)/gm)||[]).join("\n")===
   ["theorem caps_forced_one_forward_mem","theorem caps_forced_two_forward_mem","theorem caps_preimage171_earlier_codes_excluded"].join("\n"));
 ck("old endpoint retains CaseFacts and unequal-carry scope",
   input.original_actual.text.includes("(hcase : CaseFacts rows b (0 : Fin 4))")&&
   input.original_actual.text.includes("highCarry (b+23) (rows.getD (b+23) []) 12 ≠"));
 for(const d of refs)ck("reference identity "+d.module,equal(H.pin(d.text),d.pin),d.pin);
 for(const r of [...api.own,...api.called]){
  const d=map.get(r.module);ck("API source "+r.qualified_name,!!d&&equal(d.pin,r.source));
  ck("API full interval "+r.qualified_name,d.text.slice(r.char_start,r.char_end)===r.full);
  ck("API bytes "+r.qualified_name,H.utf8(d.text.slice(0,r.char_start)).length===r.byte_start&&H.utf8(d.text.slice(0,r.char_end)).length===r.byte_end);
  ck("API reconstruction "+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("API full hash "+r.qualified_name,equal(H.pin(r.full),r.full_pin));
  ck("API signature hash "+r.qualified_name,equal(H.pin(r.type),r.type_pin));
  ck("API body hash "+r.qualified_name,equal(H.pin(r.body),r.body_pin));
 }
 ck("exact natural advance API",api.called.find(r=>r.name==="advance").full==="def advance (t : Nat) : Nat := if t % 4 = 0 then 1 else 0");
 ck("exact shorter depth API",api.called.find(r=>r.name==="thirdDepth").full==="def thirdDepth (s : Nat) : Nat := 15-(s-21)/4");
 ck("all fourteen phases exactly represented",equal(steps.map(r=>r.source_phase),Array.from({length:14},(_,i)=>i+22)));
 for(const r of steps){
  const {source_phase:s,target_phase:t,source_depth:k,target_depth:n}=r;
  ck("phase increment "+s,t===s+1);
  ck("source phase bound "+s,s<=52);
  ck("source positive and within width15 "+s,k>0&&k<=15);
  ck("advance and destination depth "+s,r.advance===(s%4===0?1:0)&&n===k-r.advance);
  ck("actual guard depth "+s,n===15-Math.floor((t-21)/4)-2);
  ck("target guard range "+s,t>=23&&t<=53);
  const called=api.called.find(x=>x.name==="oneStep"+s);
  ck("finite step signature "+s,called.type===`theorem oneStep${s} :\n    forestStepClaim ${s} oneAt${s} oneTree${t} (oneGuard ${t})`);
  const doc=map.get(called.module),old=input.earlier_index.records.find(x=>x.module===called.module);
  ck("unchanged retained step source "+s,equal(doc.pin,old.pin));
  ck("same actual transport arguments "+s,src.text.includes(`exact caps_forest_forward_mem width rows hc b hb\n      ${s} (by decide) ${k} (by decide) (by omega)\n      oneAt${s} oneTree${t} (oneGuard ${t}) at${s} hg${t} oneStep${s}`));
  ck("same target row guard "+s,src.text.includes(`have hg${t} : oneGuard ${t} ((rows.getD (b+${t}) []).take ${n})=true :=\n    guards ${t} (by decide) (by decide)`));
  ck("same target membership "+s,src.text.includes(`have at${t} : (rows.getD (b+${t}) []).take ${n}∈oneAt${t} := by`));
  ck("aggregate imports retained finite step "+s,input.finite.text.includes("import "+called.module+"\n"));
 }
 for(let s=22;s<=36;s++){
  const a=api.called.find(r=>r.name==="oneAt"+s),t=api.called.find(r=>r.name==="oneTree"+s);
  ck("definitional membership "+s,a.full===`def oneAt${s} : List (List Nat) :=\n  forestMembers oneTree${s}`);
  ck("same persistent forest "+s,t.full===`def oneTree${s} : Forest :=\n  .join Terminal22PersistentThreeColumnFourCut.oneTree${s} (.leaf aTree${s})`);
  ck("unchanged tree source "+s,equal(map.get(t.module).pin,input.earlier_index.records.find(r=>r.module===t.module).pin));
 }
 ck("suffix source imports exact EarlierFinite",refs.find(d=>d.module.endsWith("ResidualPhase36Reuse")).text.includes("import P196.W20ScalarT240.Terminal22Preimage171EarlierFinite\n"));
 ck("new imports preserve actual suffix and guard",equal((src.text.match(/^import .+$/gm)||[]),["import P196.W20ScalarT240.Terminal22Selected16ResidualPhase36Reuse","import P196.W20ScalarT240.Terminal22Selected16ShorterGuardSupport"]));
 return {schema:"p196-earlier-one22-source-static-comparison-v1",status:"AUTHOR_STATIC_CHECKS_PASS_NOT_NATIVE",counts:{checks:checks.length,failed:0,own_declarations:1,called_api:api.counts.called,correspondence_api:api.counts.correspondence,actual_transports:14,prints:1,reference_texts:refs.length},source:src.pin,checks,stage_bindings:steps,qualification:{source_invocations:0,finite_predicate_evaluations:0,model_calls:0,native_calls:0,existing_dependency_status:"UNCHANGED_PENDING_RECEIPTS"}};
}

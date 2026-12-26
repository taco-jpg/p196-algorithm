function reviewFullReturn(input,U){
 const checks=[];const ck=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw new Error(name);};
 const A=JSON.parse(input.api),T=JSON.parse(input.types),I=JSON.parse(input.inverse),C=JSON.parse(input.correspondence);
 const texts={generic:input.generic,numeric:input.numeric,api:input.api,types:input.types,generic_audit:input.generic_audit,numeric_audit:input.numeric_audit};
 const id=t=>U.rawIdentity(U.utf8Encode(t)).computed_git_blob;
 const count=(s,p)=>(s.match(p)||[]).length;
 ck("Six bound complete files",I.files.length===6);
 for(const f of I.files){
  ck("Exact selected bytes "+f.filename, texts[f.key]===f.after&&id(f.after)===f.selected_git_blob);
  let t=f.before;
  for(const s of f.stages){
   ck("Forward input "+f.filename+":"+s.name,id(t)===s.before_git_blob);
   for(const z of [...s.spans].sort((a,b)=>b.offset-a.offset)){ck("Exact forward span "+f.filename,t.slice(z.offset,z.offset+z.before.length)===z.before);t=t.slice(0,z.offset)+z.after+t.slice(z.offset+z.before.length);}
   ck("Forward output "+f.filename+":"+s.name,id(t)===s.after_git_blob);
  }
  ck("Whole forward "+f.filename,t===f.after);
  for(const s of [...f.stages].reverse()){
   for(const z of [...s.spans].sort((a,b)=>b.offset-a.offset)){ck("Exact inverse span "+f.filename,t.slice(z.offset,z.offset+z.after.length)===z.after);t=t.slice(0,z.offset)+z.before+t.slice(z.offset+z.after.length);}
  }
  ck("Whole inverse "+f.filename,t===f.before);
 }
 ck("Literal complete endpoint types agree",JSON.stringify(A.public_endpoints)===JSON.stringify(T.endpoints));
 ck("Full arities23/10/10",JSON.stringify(A.explicit_argument_counts)==="[23,10,10]"&&A.total_explicit_arguments===43);
 for(const e of A.public_endpoints){const s=e.module.includes("ZeroGapActual")?input.numeric:input.generic;ck("Literal endpoint "+e.name,s.includes(e.header+" := by"));ck("Source identity "+e.name,id(s)===e.source_git_blob);}
 for(const [n,d]of Object.entries(A.full_support_definitions))ck("Literal support definition "+n,(n==="CanonicalFourIncomingReturn"?input.numeric:input.generic).includes(d));
 ck("Eight support definitions",Object.keys(A.full_support_definitions).length===8);
 const prior=A.imported_support_definitions.find(x=>x.name==="CanonicalFourIncoming").definition;
 const selected=A.full_support_definitions.CanonicalFourIncomingReturn.replace("def CanonicalFourIncomingReturn ","def CanonicalFourIncoming ");
 ck("All prior canonical fields retained as exact prefix",selected.startsWith(prior+" ∧\n    FourIncomingReturn "));
 ck("No new canonical construction",!/\b(?:canonical_exists|canonical_unique|representation_next)\b/.test(input.numeric));
 ck("Each existing numeric endpoint called once",count(input.numeric,/have hparent := four_reverse_add_ten_five_nine_nine_refinement/g)===1&&count(input.numeric,/have hparent := actual196_ten_five_nine_nine_refinement/g)===1);
 ck("Exact four column transport",Array.from({length:4},(_,i)=>input.numeric.includes(`((hda ${i} (by omega)).symm.trans h${i})`)).every(Boolean));
 ck("Generic parent and clock called once",count(input.generic,/have hold := four_incoming_ten_five_nine_nine_refinement/g)===1&&count(input.generic,/have hclock := two_incoming_two_eleven_clock/g)===1);
 ck("Growing alternative returned unchanged",input.generic.includes("· exact Or.inl hG")&&A.full_support_definitions.FourIncomingReturn.includes("(carry a A = 1 ∧ GrowingProfile a A) ∨"));
 ck("Same prior profiles and clock retained",input.generic.includes("exact Or.inr ⟨haNG, hbNG, hBAeq, haProfile, hbSaved, hCBeq, hclockSaved, htailNew⟩"));
 ck("Four prior alternatives dispatched",input.generic.includes("rcases htail with hcase | hcase | hcase | hcase"));
 ck("Thirteen explicit ordinary scalar helpers",count(input.generic,/^private theorem /gm)===13);
 ck("Exact two audit files",input.generic_audit===A.full_imported_audit_sources.generic&&input.numeric_audit===A.full_imported_audit_sources.numeric);
 ck("All three full examples",count(input.generic_audit,/^example$/gm)===1&&count(input.numeric_audit,/^example$/gm)===2);
 ck("Three source axiom requests",count(input.generic,/^#print axioms /gm)===1&&count(input.numeric,/^#print axioms /gm)===2);
 ck("No holes, axioms or unsafe evaluation in selected Lean",![input.generic,input.numeric,input.generic_audit,input.numeric_audit].some(s=>/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(s)));
 ck("Ten source project closure",A.external_project_closure.length===8&&A.project_closure_count_including_new===10&&new Set([...A.external_project_closure.map(x=>x.module),...A.ordered_sources.map(x=>x.module)]).size===10);
 ck("Exact new direct imports",A.ordered_sources.every((x,i)=>JSON.stringify((i?input.numeric:input.generic).split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)))===JSON.stringify(x.direct_imports)));
 ck("Source reviewed clock39 adopted",A.external_project_closure.some(x=>x.source_git_blob==="f4de3950ad419966cf4a3fd31883364412727d14"&&x.peer_index==="40618380328bbea0a8316159cf978448aefb1345"));
 ck("No extra caller age or width",A.mathematical_scope.actual_age_premise===4&&A.mathematical_scope.target_width_minimum===4&&A.mathematical_scope.additional_caller_premises.length===0);
 ck("Saved correspondence only",C.selected_saved_queries===12&&C.selected_existing_states===68&&C.retained_oldest_states===60&&C.retained_third_states===5&&C.excluded_third_states===3&&C.new_queries===0&&C.new_candidate_enumerations===0);
 const head=s=>(s.q[1]===4&&s.low[2]===0&&s.high[1]===0)||(s.q[1]===13&&s.low[2]===1&&s.high[1]===1);
 const third=s=>(s.q[2]===5&&s.low[3]===0&&s.high[2]===0)||(s.q[2]===14&&s.low[3]===1&&s.high[2]===1);
 const split=(s,lo,hi)=>(s.q[3]===lo&&s.low[4]===0&&s.high[3]===0)||(s.q[3]===hi&&s.low[4]===1&&s.high[3]===1);
 let n=0;
 for(const q of C.retained)for(const s of q.states){
  let good=s.q[0]===10&&s.low[1]===1&&s.high[0]===1&&head(s);
  if(q.target[2]===9){good&&=third(s);const d=q.target[3];if(d===12)good&&=split(s,7,16);else if(d===9)good&&=split(s,4,13);else if(d===13)good&&=split(s,8,17);else if(d===14)good&&=(s.q[2]===5&&s.low[3]===0&&s.high[2]===0&&s.q[3]===9&&s.low[4]===0&&s.high[3]===0&&s.high[4]===0)||(s.q[3]===18&&s.low[4]===1&&s.high[3]===1);else good=false;}
  else good&&=q.target[2]===13&&q.target[3]===8&&s.q[2]===18&&s.low[3]===1&&s.high[2]===1&&s.q[3]===9&&s.low[4]===1&&s.high[3]===0&&s.high[4]===0;
  if(!good)throw new Error("Saved oldest profile mismatch");n++;
 }
 ck("All60 saved oldest rows satisfy exact correlated profiles",n===60);
 ck("No native or global occurrence claim",A.native.executed===false&&A.native.accepted===false&&A.mathematical_scope.no_occurrence_claim&&A.mathematical_scope.no_global_196_verdict);
 return{schema:"p196-root179-independent-full10599-source-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks_passed:checks.length,checks,source_pair:["592998463bf78db2cf24dadb191c16ffbb95f2d3","aa9491c08507011e66ab3bc598e81cdfc8b4dfde"],native:false};
}

module.exports = function review(input,H){
 const {source,original_source,audit,api,dependencies:D,closure,known_accepted,delta,finite,ports,private_headers,pending_source,pending_review,author_reproduction}=input;
 const observations=[],check=(name,pass,detail)=>observations.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob),word=w=>w.join(","),norm=xs=>[...new Set(xs.map(word))].sort();
 check("whole_current_source_and_audit",pin(H(source),api.source_pin)&&pin(H(audit),api.audit_pin));
 check("whole_original_source_and_exact_reversible_two_body_delta",pin(H(original_source),delta.old_source_pin)&&pin(H(source),delta.new_source_pin)&&delta.frames.length===2&&delta.frames.reduce((s,f)=>s.replace(f.before,f.after),original_source)===source&&[...delta.frames].reverse().reduce((s,f)=>s.replace(f.after,f.before),source)===original_source);
 for(const f of delta.frames)check("same_header:"+f.after.match(/theorem (\w+)/)[1],f.before.split(" := by")[0]===f.after.split(" := by")[0]&&original_source.split(f.before).length===2&&source.split(f.after).length===2);
 check("direct_original_head_theorems_reused",source.includes("exact NormalizationBridge.outer_small_no_overflow q K ad small")&&source.includes("exact OverflowNormalizationNine.outer_large_overflow q K ad large"));
 const ep=api.endpoints[0],preds=api.predicates,ng=preds.find(x=>x.short_name==="SameNongrowingFiveStep"),gr=preds.find(x=>x.short_name==="SameGrowingFiveStep"),hist=preds.find(x=>x.short_name==="SelectedAZeroCOneHistory");
 check("full202_type_six_original_inputs",api.endpoints.length===1&&H(ep.raw_type).bytes===202&&pin(H(ep.raw_type),ep.raw_type_pin)&&source.includes(ep.declaration+" := by")&&eq(ep.caller_order,["k","W","digits","hW","can","word"])&&audit.includes("example"+ep.raw_type+" := by\n  exact "+ep.short_name+" "+ep.caller_order.join(" ")));
 check("one_public_endpoint_four_imported_examples", (source.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example\b/gm)||[]).length===4&&source.includes("#print axioms "+ep.short_name)&&audit.includes("#print axioms "+ep.name));
 for(const pred of preds){
  check("complete_history_definition:"+pred.short_name,pin(H(pred.declaration),pred.pin)&&source.includes(pred.declaration)&&original_source.includes(pred.declaration)&&audit.includes(pred.body.trim()));
 }
 check("complete_definition_sizes",eq(preds.map(x=>x.pin.bytes),[755,801,1000]));
 const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 check("no_proof_escape_or_custom_axiom",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by)\b/.test(clean+" "+audit));
 check("all21_private_headers_read_and_bound",private_headers.length===21&&private_headers.every(h=>source.includes(h))&&(source.match(/^private theorem /gm)||[]).length===21);
 for(const [key,s]of Object.entries(D.full_supplier_sources))check("whole_primary_supplier:"+key,pin(H(s.body),s.pin));
 for(const h of D.complete_imported_interfaces){
  const sup=Object.values(D.full_supplier_sources).find(s=>s.module===h.defining_module);
  check("complete_imported_header:"+h.name,!!sup&&pin(sup.pin,h.source_pin)&&sup.body.includes(h.complete_header)&&pin(H(h.complete_header),h.header_pin));
 }
 check("four_original_private_bindings",eq(D.private_name_bindings.declarations,["actual_predecessor","ng_cell","high_transition","growing_emission"])&&source.includes("Lean.mkPrivateNameCore supplier (supplier ++ n.getId)")&&D.full_supplier_sources.UpperSmall.body.includes(D.private_name_bindings.private_NgCell_body));
 const pending=D.pending_dependencies[0];
 check("one_explicit_pending_cut_with_whole_type",D.pending_dependencies.length===1&&pending.source_body===pending_source&&pin(H(pending_source),pending.source_pin)&&pending.source_pin.git_blob==="008f69269f52c8932dc151e7508f2596d960dd1b"&&pending_source.includes(pending.endpoint.complete_header+" := by")&&pin(H(pending.endpoint.complete_header),pending.endpoint.pin)&&pending.native_status!=="PASS");
 check("prior_C1_review_reused_without_new_certificate_credit",pending_review.checks_passed===159&&pending_review.checks_failed===0&&pending_review.source.git_blob==="008f69269f52c8932dc151e7508f2596d960dd1b");
 const known=new Map(known_accepted.map(x=>[x.module,x]));
 check("all109_exact_accepted_identity_pairs",closure.providers.length===109&&closure.providers.every(x=>{const y=known.get(x.module);return y&&pin(x.source,y.source)&&pin(x.object,y.object)&&eq(x.imports,y.imports);}));
 const map=new Map(closure.providers.map(x=>[x.module,x])),seen=new Set(),stack=new Set(),holes=[],cycles=[];
 map.set(pending.module,{module:pending.module,imports:Array.from(pending_source.matchAll(/^import (\S+)/gm)).map(m=>m[1])});
 function walk(m){if(["Lean","Std","Init"].includes(m)||/^(Lean|Std|Init)\./.test(m))return;if(stack.has(m)){cycles.push(m);return;}if(seen.has(m))return;seen.add(m);const x=map.get(m);if(!x){holes.push(m);return;}stack.add(m);x.imports.forEach(walk);stack.delete(m);}
 D.direct_imports.forEach(walk);
 check("complete110_reachable_closure_no_holes_cycles",seen.size===110&&holes.length===0&&cycles.length===0&&closure.accepted_provider_count===109&&D.accepted_provider_count===109);
 check("direct_imports_match_source",eq(Array.from(source.matchAll(/^import (\S+)/gm)).map(m=>m[1]).filter(x=>x!=="Lean"),D.direct_imports));
 for(const [name,r]of Object.entries(D.original_accepted_receipts)){
  const pr=map.get(r.module);
  check("original_outer_receipt:"+name,!!pr&&r.status==="STANDALONE_ACCEPTED_MODULE"&&r.stage_receipts.length===3&&r.stage_receipts.every(x=>x.status==="PASS")&&pr.source.bytes===r.source_bytes&&pr.source.sha256===r.source_sha256&&pr.object.bytes===r.object.bytes&&pr.object.sha256===r.object.sha256&&Object.values(r.observed_axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
 }
 function inverse(target){
  let ng=[{w:[],lo:0,hi:0}];
  for(const y of target){const next=[];for(const s of ng)for(let q=0;q<=18;q++)for(let r=0;r<2;r++)
    if(Math.floor((q+r)/10)===s.hi&&(q+s.lo)%10+(q+r)%10===y)next.push({w:[...s.w,q],lo:Math.floor((q+s.lo)/10),hi:r});
    ng=next;}
  let grow=[];
  if(target.length&&target[0]>=1&&target[0]<=10){
    const first=target[0]<=9?target[0]+9:9;grow=[{w:[first],lo:Math.floor(first/10),hi:1,prev:first}];
    for(const y of target.slice(1)){const next=[];for(const s of grow)for(let q=0;q<=18;q++)for(let r=0;r<2;r++)
      if(Math.floor((s.prev+r)/10)===s.hi&&(q+s.lo)%10+(s.prev+r)%10===y)next.push({w:[...s.w,q],lo:Math.floor((q+s.lo)/10),hi:r,prev:q});
      grow=next;}
    grow=grow.filter(s=>[0,1].some(r=>Math.floor((s.prev+r)/10)===s.hi));
  }
  return {nongrowing:ng.filter(s=>(s.w[0]??0)>0).map(s=>s.w),growing:grow.map(s=>s.w)};
 }
 const invResults=[];
 for(const row of finite.rows){
  const found=inverse(row.current),all=[...found.nongrowing,...found.growing],name="inverse_"+row.name.toLowerCase();
  check("complete_inverse:"+row.name,eq(norm(found.nongrowing),norm(row.ng))&&eq(norm(found.growing),norm(row.g)));
  check("literal_Lean_inverse:"+row.name,source.includes("private theorem "+name+" :")&&source.includes("SevenColumn.prefixPredecessors ["+row.current.join(",")+"]")&&source.includes("["+[...row.ng,...row.g].map(w=>"["+w.join(",")+"]").join(",")+"] := by decide"));
  invResults.push({target:row.current,nongrowing:found.nongrowing,growing:found.growing});
 }
 function portStates(q,target,mode){
  const low=[0];for(const x of q)low.push(Math.floor((x+low[low.length-1])/10));
  const valid=[];for(let bits=0;bits<32;bits++){
   const high=[mode,...Array.from({length:5},(_,i)=>(bits>>i)&1)];
   if(!q.every((x,i)=>Math.floor((x+high[i+1])/10)===high[i]))continue;
   const emitted=q.map((x,i)=>(x+low[i])%10+(mode===0?(x+high[i+1])%10:i===0?1:(q[i-1]+high[i])%10));
   if(eq(emitted,target))valid.push(high);
  }return{low,high:valid};
 }
 const portResults=[];
 for(const row of ports.rows){
  const out=portStates(row.source,row.target,row.mode),expected=row.name==="b"?[[1,0,0,1,1,0],[1,0,0,1,1,1]]:[row.high];
  check("independent_complete_physical_ports:"+row.name,eq(out.low,row.low)&&eq(norm(out.high),norm(expected)));
  const start=source.indexOf("private theorem ports_"+row.name),next=source.indexOf("\nprivate theorem",start+1),body=source.slice(start,next<0?undefined:next);
  check("full_port_lemma_words_and_vectors:"+row.name,body.includes("wordPrefix q 5=["+row.source.join(",")+"]")&&body.includes("6=["+row.low.join(",")+"]")&&body.includes("6=["+row.high.join(",")+"]"));
  if(row.mode===0)for(let i=0;i<5;i++){
   const x=row.source[i],a=row.low[i+1],lo=row.low[i],hi=row.high[i],b=row.high[i+1],y=row.target[i];
   const balance=y+10*(a+hi)===2*x+lo+b;
   check("NG_cell_specialization:"+row.name+":"+i,balance&&body.includes("selectedCOneUpper[ng_cell] q K "+i+" "+lo+" "+hi+" "+y)&&body.includes("change "+y+"+10*(DecimalDigits.carry q "+(i+1)+"+"+hi+")="));
  }
  portResults.push({name:row.name,source:row.source,target:row.target,mode:row.mode,...out});
 }
 check("B_terminal_bit_is_actual_and_both_values_retained",gr.body.includes("wordPrefix (fun i => DecimalDigits.carry (columnSum earlier K) (K-i)) 6=high")&&hist.body.includes("n=DecimalDigits.carry (columnSum b K) (K-5)")&&source.includes("let n := DecimalDigits.carry q (K-5)")&&portResults.find(x=>x.name==="b").high.length===2);
 check("H_selected_upper_cut_uses_correct_growing_delay",source.includes("(q 2+DecimalDigits.carry q (K-3))%10 at emission")&&source.includes("change nextColumns q K 3=6 at output3")&&portResults.find(x=>x.name==="h").high.length===1);
 check("width6_7_8_fail_reflection_on_same_actual_R",source.includes("have notSix : W≠6")&&source.includes("have notSeven : W≠7")&&source.includes("have notEight : W≠8")&&18!==14&&2!==14&&17!==14);
 check("both_modes_keep_full_canonicality_maps_and_widths",ng.body.includes("Canonical (orbit 196 k) current W")&&ng.body.includes("Canonical (orbit 196 (k-1)) earlier W")&&gr.body.includes("Canonical (orbit 196 (k-1)) earlier K")&&[ng,gr].every(p=>p.body.includes("(∀ i, i<W → nextColumns")&&p.body.includes("nextWidth"))&&gr.body.includes("8≤K ∧ K+1=W ∧ K=W-1"));
 check("exact_original_NG_and_G_relations",ng.body.includes("SevenColumn.NoOverflow target (wordPrefix (columnSum earlier W) 5) 0 0")&&gr.body.includes("SevenColumn.OverflowTail target.tail (segment (columnSum earlier K) 1 4)")&&source.includes("have raw := actual_overflowTail q K 1 4 ad")&&source.includes("rw [targetTail,sourceHead,low1] at raw"));
 const roots=pending.dead_words,f=finite.rows.find(x=>x.name==="F"),a=finite.rows.find(x=>x.name==="A"),retain=xs=>xs.filter(w=>!roots.some(r=>eq(r,w)));
 check("F_exact_two_survivors",eq(retain([...f.ng,...f.g]),[[1,9,15,6,9],[12,6,4,18,18]]));
 check("A_exact_H_survivor",eq(retain([...a.ng,...a.g]),[[10,8,16,9,9]]));
 check("all_seven_cuts_at_same_actual_predecessor_own_width",(source.match(/SelectedAZeroCOneExclusions\.actual_dead_word_impossible/g)||[]).length===7&&(source.match(/\(k-1\) K earlier \(by omega\) earlierCan dead/g)||[]).length===7&&source.includes("Admissible K (columnSum earlier K) ∧ 8≤K"));
 check("bad_E_branch_uses_same_accepted_outer_one_bound",source.includes("actual196_outer_one_tail\n      (k-1) earlier K earlierCan head")&&source.includes("change columnSum earlier K 1=17 at second"));
 check("canonical_clock_chain_and_two_terminal_times",hist.body.includes("SameNongrowingFiveStep (k-1) W e f")&&hist.body.includes("SameNongrowingFiveStep (k-2) W f a")&&hist.body.includes("SameGrowingFiveStep (k-3) W K a h")&&hist.body.includes("SameGrowingFiveStep (k-2) W K f b")&&hist.body.includes("Canonical (orbit 196 (k-4)) h K")&&hist.body.includes("Canonical (orbit 196 (k-3)) b K"));
 check("source_word_projection_is_ninth_same_NG_field",(source.match(/Step\.2\.2\.2\.2\.2\.2\.2\.2\.1/g)||[]).length===3&&ng.body.split(" ∧").length===12);
 check("clock_bound_reuses_actual_E_width",source.includes("actual_width_five_three\n    (k-1) W e (by omega) eCan")&&hist.body.includes("9≤W ∧ 4≤k"));
 check("one_displayed_growth_per_arm",hist.body.split("SameGrowingFiveStep").length===3&&hist.body.includes("((∃ (a h : Nat → Nat) (K : Nat)")&&hist.body.includes("(∃ (b : Nat → Nat) (K n : Nat)"));
 check("author98_checks_separate",author_reproduction.status==="PASS"&&author_reproduction.passed===98&&author_reproduction.new_independent_review_credit===0);
 const failed=observations.filter(x=>!x.pass);
 return{schema:"p196-root95-distinct-R-fork-observations-v1",status:failed.length?"SOURCE_API_FINDING":"SOURCE_API_PASS_NATIVE_PENDING",passed:observations.length-failed.length,failed:failed.length,observations,independent_inverse_data:invResults,independent_physical_data:portResults,source:H(source),audit:H(audit),definitions:preds.map(x=>({name:x.name,pin:x.pin})),dependency_status:{accepted:109,pending:1,reachable:110,holes,cycles},qualifications:["Fresh source/API and scalar-equation review of Receiver's complete formalization; Root supplied the earlier mathematical outline and identified the accepted large-head supplier, which is disclosed.","No new generic soundness or accepted-provider proof credit. C1's prior159/0 review is reused as a pending dependency receipt.","Author98/0 is reproduced separately and not counted here.","Neither this review nor its returned reproduction is Lean compilation, new-object kernel replay, or axiom acceptance."],native_invocations:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,live_ref_mutations:0,p196_resolved:false};
};

function compareSixActual(H,inputs,binding,apis,related){
 const checks=[],declarations=[],guards=[],transports=[];
 const ck=(id,pass)=>checks.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=s=>s.replace(/\s+/g," ").trim();
 const A=inputs.six.text,U=inputs.shared.text;
 function parse(s,module){
  const ms=[...s.matchAll(/^(?:(private|protected)\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)];
  return ms.map((m,i)=>{
   let e=ms[i+1]?.index??s.length;
   for(const mark of["\n#print axioms","\nend "]){const j=s.indexOf(mark,m.index);if(j>=0&&j<e)e=j;}
   const full=s.slice(m.index,e).trimEnd()+"\n";
   let k=full.indexOf(" := by");if(k<0)k=full.indexOf(" :=");if(k>=0)k++;
   const t=k<0?full:full.slice(0,k),b=k<0?"":full.slice(k);
   return{module,name:m[3],kind:m[2],visibility:m[1]||"public",full_type:t,full_body:b,complete:H.pin(full),type:H.pin(t),body:H.pin(b)};
  });
 }
 for(const[key,r]of Object.entries(inputs)){
  ck("source_pin:"+key,eq(H.pin(r.text),r.pin));
  const ds=parse(r.text,r.module);declarations.push(...ds);
  const clean=r.text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("no_escape:"+key,!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(clean));
  ck("options:"+key,clean.includes("set_option autoImplicit false")&&clean.includes("set_option Elab.async false"));
  ck("namespace:"+key,r.text.includes("namespace "+r.module.replace(/^P196\./,""))&&r.text.includes("end "+r.module.replace(/^P196\./,"")));
  for(const m of r.text.matchAll(/^#print axioms (\w+)$/gm))ck("print:"+key+":"+m[1],ds.some(x=>x.name===m[1]&&x.kind==="theorem"&&x.visibility==="public"));
 }
 ck("eight_declarations",declarations.length===8);
 const select=n=>declarations.find(x=>x.name===n);
 const prior=n=>apis.prior_declarations.find(x=>x.name===n);
 for(const d of declarations.filter(x=>x.visibility==="public")){
  const a=apis.selected_public_apis.find(x=>x.module===d.module&&x.name===d.name);
  ck("public_api_type:"+d.name,!!a&&a.full_type===d.full_type);
  ck("public_api_body:"+d.name,!!a&&norm(a.full_body)===norm(d.full_body));
 }
 const main=select("caps_phase20_low_twelve_twelfth_not_six");
 const originalNames=["width","rows","hc","b","hb","hw11","h20","hA","hB","hC","hD","h18","hN","h21","h27","h36"];
 const binderNames=s=>[...s.matchAll(/^    \((\w+) :/gm)].map(x=>x[1]);
 const fullBinderNames=s=>[...s.matchAll(/\((width|rows|hc|b|hb|hw11|h20|hA|hB|hC|hD|h18|hN|h21|h27|h36) :/g)].map(x=>x[1]);
 ck("original16",eq(fullBinderNames(main.full_type),originalNames)&&eq(binding.original_public_type.binders,originalNames));
 ck("original_type_exact",main.full_type===binding.original_public_type.current);
 ck("prior_four_to_six_type",binding.original_public_type.previous.replace("not_four","not_six").replace("≠ 4 ","≠ 6 ")===main.full_type);
 ck("internal_width_only",main.full_type.includes("(hw11 : 11 ≤ width)")&&!/hw1[234]/.test(main.full_type));
 const shared=select("caps_phase36_one_two_six_suffix_impossible");
 const sharedNames=[...shared.full_type.matchAll(/\((width|rows|hc|b|hb|hw11|hcover36|h37|h45|h49|h536) :/g)].map(x=>x[1]);
 ck("shared11_binders",eq(sharedNames,["width","rows","hc","b","hb","hw11","hcover36","h37","h45","h49","h536"]));
 const covers=[
  {label:"short",name:"caps_phase21_six_bad_twelfth_impossible",start:21,end:36,k:12,pre:"s",guard:"shortGuard",step:"shortStep"},
  {label:"long",name:"caps_phase21_six_bad_thirteenth_impossible",start:21,end:53,k:13,pre:"l",guard:"lateGuard",step:"longStep"},
  {label:"third",name:"caps_phase21_six_remaining_impossible",start:21,end:36,k:14,pre:"t",guard:"lateGuard",step:"thirdStep"},
  {label:"shared",name:"caps_phase36_one_two_six_suffix_impossible",start:36,end:53,k:11,pre:"shared",guard:"lateGuard",step:"sharedStep"}
 ];
 for(const c of covers){
  const d=select(c.name),s=d.full_body,depth=p=>c.k-(Math.floor((p-1)/4)-Math.floor((c.start-1)/4));
  ck(c.label+":same_rows",s.includes("let Q (s : Nat) := rows.getD (b+s) []"));
  ck(c.label+":crop_bound",s.includes("exact (retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj"));
  ck(c.label+":actual_head",s.includes("have original := caps_head_domain width rows hc (b+s) (base_phase_lt240 b s hb hs)")&&s.includes("rw [ports] at original\n    exact original"));
  ck(c.label+":length_api",s.includes("(caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length"));
  ck(c.label+":guard_count",(s.match(/  have guard\d+ :/g)||[]).length===c.end-c.start);
  ck(c.label+":transport_count",(s.match(/exact caps_tree_forward_mem /g)||[]).length===c.end-c.start);
  for(let p=c.start+1;p<=c.end;p++){
   const k=depth(p),q="((Q "+p+").take "+k+")",pw=p<=48?4:p<=52?3:2;
   const terms=[
    p===27?"decide ("+q+".getD 6 0≠10)":"true",
    p===36?"((decide ("+q+".getD 4 0=15) && decide ("+q+".getD 5 0=15)) && decide ("+q+".getD 6 0=0))":"true"
   ];
   if(c.guard==="lateGuard")terms.push(
    p===37?"decide ("+q+".take 6=[12,11,4,7,12,6])":"true",
    p===45?"decide ("+q+".take 4=[4,5,12,14])":"true",
    p===49?"decide ("+q+".take 3∈[[10,8,8],[10,8,9]])":"true",
    p===53?"decide ("+q+".getD 2 0≠6)":"true",
    p>=45?"decide ("+q+".take "+pw+"∈Terminal53.terminalDomain "+p+")":"true",
    p===53?"decide (("+q+".getD 1 0,"+q+".getD 2 0)∈Terminal53CarryDomain.pairDomain)":"true",
    p===53?"decide (CyclicPrefixPhysical.cyclicPrefixChainB 12 53 ("+q+".take 5)=true)":"true"
   );
   const expr=terms.reduce((a,b)=>"("+a+" && "+b+")","decide (headDigit "+q+"∈headDomain "+p+")");
   const a=s.indexOf("  have guard"+p+" : "),b=p===c.end?s.indexOf("  have reach"+c.start,a):s.indexOf("  have head"+(p+1)+" ",a);
   const block=s.slice(a,b).trimEnd()+"\n";
   ck(c.label+":whole_guard:"+p,a>=0&&b>a&&block.includes("    change ("+expr+")=true\n"));
   ck(c.label+":head_port:"+p,s.includes("  have head"+p+" : headDigit "+q+"∈headDomain "+p+" :=\n    actualHead "+p+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n"));
   const proof=p===27?"(And.intro head27 seventh)":p===36?"(And.intro head36 (And.intro (And.intro fifth sixth) seventh))":p===37?"(And.intro head37 fixedPrefix)":p===45?"(And.intro (And.intro head45 fixedPrefix) terminalPrefix)":p===49?"(And.intro (And.intro head49 fixed49) terminalPrefix)":p===53?"(And.intro (And.intro (And.intro (And.intro head53 notSix) terminalPrefix) actualPair) physicalFive)":p>=45?"(And.intro head"+p+" terminalPrefix)":"head"+p;
   ck(c.label+":guard_projection:"+p,block.endsWith("    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using "+proof+"\n"));
   const fields=p===27?[[6,"h27"]]:p===36?[[4,"h36"],[5,"h3615"],[6,"h360"]]:p===53?[[2,"h536"]]:[];
   for(const[j,h]of fields)ck(c.label+":field_crop:"+p+":"+j,block.includes("rw [crop "+p+" "+k+" "+j+" (by decide) hw"+k+" (by decide)]\n      exact "+h)&&j<k);
   if(p===37||p===45||p===49)ck(c.label+":fixed_prefix:"+p,block.includes("rw [List.take_take]\n      exact h"+p)&&k>=(p===37?6:p===45?4:3));
   if(p>=45)ck(c.label+":terminal_prefix:"+p,block.includes("rw [List.take_take]\n      exact terminal "+p+" (by decide) (by decide)")&&k>=pw);
   if(p===53){
    ck(c.label+":same_pair53",block.includes("rw [crop 53 "+k+" 1 (by decide) hw"+k+" (by decide),\n        crop 53 "+k+" 2 (by decide) hw"+k+" (by decide)]\n      exact pair53"));
    ck(c.label+":physical_five",block.includes("have physicalFive : CyclicPrefixPhysical.cyclicPrefixChainB 12 53 ("+q+".take 5)=true := by\n      rw [List.take_take]\n      exact cyclic53")&&k>=5);
   }
   guards.push({cover:c.label,phase:p,depth:k,full_guard:block,pin:H.pin(block)});
   const t=p-1,k0=depth(t);
   const call="exact caps_tree_forward_mem width rows hc b hb "+t+" (by decide)\n      "+k0+" (by decide) hw"+k0+" "+c.pre+"At"+t+" "+c.pre+"Tree"+p+" ("+c.guard+" "+p+")\n      reach"+t+" guard"+p+" "+c.step+t;
   const full="  have reach"+p+" : (Q "+p+").take "+k+"∈"+c.pre+"At"+p+" := by\n    "+call+"\n";
   ck(c.label+":transport:"+t,s.includes(full));
   ck(c.label+":width:"+t,t<=52&&k0>0&&k===k0-(t%4===0?1:0)&&k0<=c.k);
   const authored=binding.transports.find(x=>x.cover===c.label&&x.source_phase===t);
   const expected={cover:c.label,source_phase:t,target_phase:p,source_depth:k0,target_depth:k,
    source_prefix:"(rows.getD (b+"+t+") []).take "+k0,target_prefix:"(rows.getD (b+"+p+") []).take "+k,
    inward_carry:"(norm ((rows.getD (b+"+t+") []).drop "+k0+").reverse (scalarCarry (b+"+t+"))).2",
    guard:c.guard+" "+p,certificate:c.step+t,complete_call:call};
   ck(c.label+":binding:"+t,!!authored&&Object.entries(expected).every(([key,val])=>eq(authored[key],val)));
   transports.push({...expected,full_application:full,pin:H.pin(full)});
  }
  if(c.guard==="lateGuard"){
   ck(c.label+":terminal_api",s.includes("have terminal := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb"));
   ck(c.label+":pair_api",s.includes("have pair53 := Terminal53CarryDomain.caps_phase53_pair_domain width rows hc b hb")&&s.includes("change ((Q 53).getD 1 0,(Q 53).getD 2 0)∈Terminal53CarryDomain.pairDomain at pair53"));
   ck(c.label+":physical_api",s.includes("have cyclic53 := Terminal20TwelfthSixBoundary.caps_fifth_necessary width rows hc b hb hw5")&&s.includes("change CyclicPrefixPhysical.cyclicPrefixChainB 12 53 ((Q 53).take 5)=true at cyclic53"));
  }
 }
 ck("79_exact",transports.length===79&&guards.length===79&&binding.transport_count===79&&binding.transports.length===79);
 const short=select(covers[0].name).full_body,long=select(covers[1].name).full_body,third=select(covers[2].name).full_body;
 const fragments=[
 ["short_seed",short,"rw [h21]\n    exact contains_mem _ _ (seedShort w hmem hbad)"],
 ["long_seed",long,"have reach21 : (Q 21).take 13∈lAt21 :=\n    contains_mem _ _ (seedLong ((Q 21).take 13) h21 hbad)"],
 ["third_seed",third,"rw [h21]\n    exact contains_mem _ _ (seedThird q hq r)"],
 ["short_empty",short,"simpa only [sAt36, sTree36, members, List.not_mem_nil] using reach36"],
 ["long_empty",long,"simpa only [lAt53, lTree53, members, List.not_mem_nil] using reach53"],
 ["third_same_branch",third,"simpa only [Terminal21TwelfthSixThirdToShared.third36_eq_branchSix] using reach36"],
 ["third_shared",third,"have shared36 : (Q 36).take 11∈sharedAt36 := branchSixIntoShared _ branch36"],
 ["third_suffix",third,"exact Terminal36TwelfthOneTwoSixSuffix.caps_phase36_one_two_six_suffix_impossible\n    width rows hc b hb hw11 shared36 h37 h45 h49 h536"],
 ["shared_source",shared.full_body,"have reach36 : (Q 36).take 11∈sharedAt36 := hcover36"],
 ["shared_final_cover",shared.full_body,"simpa only [Terminal36TwelfthOneTwoSixFinalCover.final_cover_eq] using reach53"],
 ["shared_impossible",shared.full_body,"exact Terminal20TwelfthOneTwoSixBoundary.caps_late_impossible\n    width rows hc b hb hw6 finalCover"],
 ["origin",A,"width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36\n  have hV5"],
 ["same_survivor",A,"rcases surviving with ⟨_,_,h3615,h360,h37,h45,h49,h536⟩"],
 ["internal13",A,"have hw13 : 13≤width := width_successor_of_ne 12 width hw12 not12"],
 ["internal14",A,"have hw14 : 14≤width := width_successor_of_ne 13 width hw13 not13"],
 ["tail12",A,"change (rows.getD (b+20) []).getD 11 0=scalar (b+20) at tail"],
 ["tail13",A,"change v=scalar (b+20) at tail"],
 ["tail_exclusion",A,"exact excluded (tail ▸ sourceChoice)"],
 ["source12",A,"simpa only [back.1,h6] using take_succ_getD (Q 20) 11"],
 ["source13",A,"simpa only [prefix12,source20] using take_succ_getD (Q 20) 12"],
 ["source14",A,"simpa only [prefix13,source20Long] using take_succ_getD (Q 20) 13"],
 ["actual_inward13",A,"let inward13 := (norm ((Q 20).drop 13).reverse (scalarCarry (b+20))).2"],
 ["actual_edge13",A,"change partialEdgeB 20 ((Q 20).take 13) ((Q 21).take 12) inward13=true at edge13"],
 ["actual_inward14",A,"let inward14 := (norm ((Q 20).drop 14).reverse (scalarCarry (b+20))).2"],
 ["actual_edge14",A,"change partialEdgeB 20 ((Q 20).take 14) ((Q 21).take 13) inward14=true at edge14"],
 ["short_actual_image",A,"rw [eq13]\n    exact shortImage V C"],
 ["short_inverse",A,"apply shortSource V C\n    rw [←eq13,crop11]\n    exact wgood"],
 ["long_actual_image",A,"rw [eq14]\n    apply longImage V U D sourceChoice\n    rw [←eq14,crop13]\n    exact wgood"],
 ["third_actual_extension",A,"have extended21 : (Q 21).take 14=(Q 21).take 13 ++ [r] :=\n    take_succ_getD (Q 21) 13"],
 ["remaining_call",A,"exact caps_phase21_six_remaining_impossible\n    width rows hc b hb hw14 ((Q 21).take 13) good R extended21\n    h27 h36 h3615 h360 h37 h45 h49 h536"],
 ["seed_contract",related.seed.text,"theorem seedThird (q : List Nat) (hq : q∈goodLong) (r : Fin 19) :\n    contains (q ++ [r.val]) tTree21=true"],
 ["third_bridge_type",related.third.text,"theorem third36_eq_branchSix : tAt36=branchSix36"],
 ["final_bridge_type",related.final.text,"theorem final_cover_eq : sharedAt53=Terminal20TwelfthOneTwoSixBoundary.at53"]
 ];
 for(const[id,s,t]of fragments)ck("flow:"+id,s.includes(t));
 for(const[name,n,body]of[
  ["V",19,"⟨v,Nat.lt_succ_of_le (bounds13.1 v vmem)⟩"],
  ["C",2,"⟨inward13,Nat.lt_succ_of_le bounds13.2⟩"],
  ["W",19,"⟨w,Nat.lt_succ_of_le (bounds21.1 w wmem)⟩"],
  ["U",19,"⟨u,Nat.lt_succ_of_le (bounds14.1 u umem)⟩"],
  ["D",2,"⟨inward14,Nat.lt_succ_of_le bounds14.2⟩"],
  ["R",19,"⟨r,Nat.lt_succ_of_le (bounds21Third.1 r rmem)⟩"]
 ])ck("actual_bound:"+name,A.includes("let "+name+" : Fin "+n+" := "+body));
 ck("tree_api_true_target",prior("caps_tree_forward_mem").full_type.includes("(hguard : guard ((rows.getD (b+(s+1)) []).take (k-advance s)) = true)"));
 ck("actual_carry_api",prior("caps_window_partial_edge").full_type.includes("(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2 = true"));
 ck("short_source_api",apis.selected_public_apis.some(x=>x.name==="shortSource"&&x.full_type.includes("v.val ∈ sourceChoices")));
 ck("branch_source_api",apis.selected_public_apis.some(x=>x.name==="branchSixIntoShared"&&x.full_type==="theorem branchSixIntoShared (q : List Nat) (hq : q∈branchSix36) : q∈sharedAt36 "));
 for(const[key,r]of Object.entries(related))ck("related_pin:"+key,eq(H.pin(r.text),r.pin));
 const correctedApis=apis.prior_declarations.map(x=>["headDigit","caps_head_data"].includes(x.name)?{...x,source_module:"P196.W20ScalarT240.OuterHead",module:"P196.W20ScalarT240.OuterHead",artifact_path:"api/OuterHead.lean.txt",original_attribution:x.source_module}:x);
 for(const name of["headDigit","caps_head_data"]){
  const a=correctedApis.find(x=>x.name===name);
  ck("OuterHead_attribution:"+name,a.source.git_blob==="77b486505348da592d8383aae5a6f94d5a94be3a"&&related.outer.text.includes(a.full_type+a.full_body.trimEnd()));
 }
 return{schema:"p196-six-shared-two-actual-independent-source-api-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",
  inputs:Object.fromEntries(Object.entries(inputs).map(([k,r])=>[k,r.pin])),checks,declarations,guards,transports,
  counts:{sources:2,declarations:declarations.length,public_endpoints:declarations.filter(x=>x.visibility==="public").length,actual_transports:transports.length,whole_boolean_guards:guards.length,original_binders:16,shared_binders:sharedNames.length},
  attribution_correction:{names:["headDigit","caps_head_data"],actual_module:"P196.W20ScalarT240.OuterHead",source:related.outer.pin,original_artifact:"api/ExceptionalHead.lean.txt",corrected_alias:"api/OuterHead.lean.txt",effect:"Attribution only; source declarations, imports and graph unchanged."},
  qualification:"Source/API-only independent comparison of the two actual adapters. No finite-data review duplication, transition or census recomputation, Lean elaboration, kernel, fixture, original payload, native invocation or ref action. Both sources remain NOT_INVOKED."};
}
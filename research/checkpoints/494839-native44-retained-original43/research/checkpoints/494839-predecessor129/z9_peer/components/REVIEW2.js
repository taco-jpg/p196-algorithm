function compareZ9Actual(H,files,inventory){
 const checks=[],guards=[],transports=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const M="P196.W20ScalarT240.Terminal20TwelveTwelfthNineCut",T="P196.W20ScalarT240.Terminal20TwelveTwelfthNineTransport",main=files[M],src=files[T],decl=(m,n)=>inventory.declarations.find(x=>x.module===m&&x.name===n),api=n=>inventory.called_apis.find(x=>x.name===n);
 const md=decl(M,"caps_phase20_low_twelve_twelfth_not_nine"),sd=decl(T,"caps_phase21_nine_bad_twelfth_impossible"),ld=decl(T,"caps_phase21_nine_long_impossible");
 const names=["width","rows","hc","b","hb","hw11","h20","hA","hB","hC","hD","h18","hN","h21","h27","h36"];
 ck("original16",eq([...md.full_type.matchAll(/\((width|rows|hc|b|hb|hw11|h20|hA|hB|hC|hD|h18|hN|h21|h27|h36) :/g)].map(x=>x[1]),names));
 ck("original_hw11_target",md.full_type.includes("(hw11 : 11 ≤ width)")&&md.full_type.endsWith("(rows.getD (b+20) []).getD 11 0 ≠ 9 "));
 for(let z=0;z<2;z++){
  const d=z?ld:sd,s=d.full_body,label=z?"long":"short",n=z?13:12,end=z?53:36,pre=z?"l":"s";
  ck(label+":same_row",s.includes("let Q (s : Nat) := rows.getD (b+s) []"));
  ck(label+":crop_bound",s.includes("exact (retainedLowTenth% getD_take_before) (Q s) k j\n      (by rw [hlen s hs]; exact hk) hj"));
  ck(label+":head_port",s.includes("have original := caps_head_domain width rows hc (b+s) (base_phase_lt240 b s hb hs)")&&s.includes("rw [ports] at original\n    exact original"));
  ck(label+":counts",(s.match(/  have guard\d+ :/g)||[]).length===end-21&&(s.match(/exact caps_tree_forward_mem /g)||[]).length===end-21);
  for(let p=22;p<=end;p++){
   const k=n-Math.floor((p-21)/4),q="((Q "+p+").take "+k+")";
   const terms=[p===22?"decide ("+q+".getD 10 0=9)":"true",p===27?"decide ("+q+".getD 6 0≠10)":"true",p===36?"((decide ("+q+".getD 4 0=15) && decide ("+q+".getD 5 0=15)) && decide ("+q+".getD 6 0=0))":"true"];
   if(z)terms.push(p===37?"decide ("+q+".take 6=[12,11,4,7,12,6])":"true",p===45?"decide ("+q+".take 4=[4,5,12,14])":"true",p===53?"cyclicPrefixChainB 12 53 ("+q+".take 5)":"true");
   const expr=terms.reduce((a,b)=>"("+a+" && "+b+")","decide (headDigit "+q+"∈headDomain "+p+")");
   const a=s.indexOf("  have guard"+p+" : "),b=p===end?s.indexOf("  have reach21",a):s.indexOf("  have head"+(p+1)+" ",a),block=s.slice(a,b).trimEnd()+"\n";
   ck(label+":guard_parentheses:"+p,a>=0&&b>a&&block.includes("    change ("+expr+")=true\n"));
   ck(label+":actual_head:"+p,s.includes("  have head"+p+" : headDigit "+q+"∈headDomain "+p+" :=\n    actualHead "+p+" "+k+" (by decide) (by decide) hw"+k+"\n      (by rcases hb with rfl | rfl | rfl <;> decide)\n"));
   const proof=p===22?"(And.intro head"+p+" eleventh)":p===27?"(And.intro head"+p+" seventh)":p===36?"(And.intro head36 (And.intro (And.intro fifth sixth) seventh))":p===37||p===45?"(And.intro head"+p+" fixedPrefix)":p===53?"(And.intro head53 physical)":"head"+p;
   ck(label+":guard_projection:"+p,block.endsWith("    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using "+proof+"\n"));
   const fields=p===22?[[10,"h22"]]:p===27?[[6,"h27"]]:p===36?[[4,"h36"],[5,"h3615"],[6,"h360"]]:[];
   for(const[j,h]of fields)ck(label+":actual_crop:"+p+":"+j,block.includes("rw [crop "+p+" "+k+" "+j+" (by decide) hw"+k+" (by decide)]\n      exact "+h));
   if(p===37||p===45)ck(label+":actual_prefix:"+p,block.includes("rw [List.take_take]\n      exact h"+p));
   if(p===53)ck("physical_bool",block.includes("have physical : cyclicPrefixChainB 12 53 ("+q+".take 5)=true := by\n      rw [List.take_take]\n      exact necessary53")&&!block.includes("decide (cyclicPrefixChainB"));
   guards.push({cover:label,phase:p,depth:k,full_guard:block,pin:H.pin(block)});
   const t=p-1,k0=n-Math.floor((t-21)/4),application="  have reach"+p+" : (Q "+p+").take "+k+"∈"+pre+"At"+p+" := by\n    exact caps_tree_forward_mem width rows hc b hb "+t+" (by decide)\n      "+k0+" (by decide) hw"+k0+" "+pre+"At"+t+" "+pre+"Tree"+p+" ("+label+"Guard "+p+")\n      reach"+t+" guard"+p+" "+label+"Step"+t+"\n";
   ck(label+":transport:"+t,s.includes(application));ck(label+":width:"+t,t<=52&&k0>0&&k===k0-(t%4===0?1:0));
   transports.push({cover:label,source_phase:t,source_depth:k0,target_phase:p,target_depth:k,full_application:application,pin:H.pin(application)});
  }
  ck(label+":empty",s.includes("simpa only ["+pre+"At"+end+", "+pre+"Tree"+end+", members, List.not_mem_nil] using reach"+end));
 }
 ck("seed_short",sd.full_body.includes("rw [h21]\n    exact contains_mem _ _ (seedShort w hbad)"));
 ck("seed_long",ld.full_body.includes("contains_mem _ _ (List.all_eq_true.mp seedLong _ h21)"));
 ck("necessary53",ld.full_body.includes("have necessary53 := Terminal20TwelfthSixBoundary.caps_fifth_necessary\n    width rows hc b hb hw5"));
 ck("h22_both",[sd,ld].every(d=>d.full_type.includes("(h22 : (rows.getD (b+22) []).getD 10 0=9)")));
 ck("no_added_terminal_premise",!ld.full_type.includes("h53")&&!ld.full_type.includes("h49")&&!ld.full_type.includes("Terminal53"));
 const snippets=[
 ["profile_forward","have forward := profile.2.2.2"],
 ["nine_projection","rcases nine with ⟨_,zero12,_,_,next22,p21⟩\n      exact ⟨zero12,by simpa only [core21] using p21,next22⟩"],
 ["survivor","rcases surviving with ⟨_,_,h3615,h360,h37,h45,_,_⟩"],
 ["internal13","have hw13 : 13≤width := width_successor_of_ne 12 width hw12 not12"],
 ["internal14","have hw14 : 14≤width := width_successor_of_ne 13 width hw13 not13"],
 ["tail12","change (rows.getD (b+20) []).getD 11 0=scalar (b+20) at tail"],
 ["tail13","change v=scalar (b+20) at tail"],
 ["carry13","let inward13 := (norm ((Q 20).drop 13).reverse (scalarCarry (b+20))).2"],
 ["edge13","change partialEdgeB 20 ((Q 20).take 13) ((Q 21).take 12) inward13=true at edge13"],
 ["carry14","let inward14 := (norm ((Q 20).drop 14).reverse (scalarCarry (b+20))).2"],
 ["edge14","change partialEdgeB 20 ((Q 20).take 14) ((Q 21).take 13) inward14=true at edge14"],
 ["carry_step","change highCarry (b+20) (Q 20) 12=(v+inward13)/10 at s12"],
 ["zero_carry","have carryZero : (V.val+C.val)/10=0 := s12.symm.trans zero12"],
 ["inverse","have vchoices : v∈sourceChoices := shortInverse V C carryZero targetGood"],
 ["image","exact longImage V X D vchoices"],
 ["final","exact caps_phase21_nine_long_impossible\n    width rows hc b hb hw13 imageLong h22 h27 h36 h3615 h360 h37 h45"],
 ["crop_bound","(retainedLowTenth% getD_take_before) (Q 21) 12 11\n      (by rw [hlen 21 (by decide)]; exact hw12) (by decide)"]
 ];
 for(const[id,t]of snippets)ck("main:"+id,main.includes(t));
 for(const[name,body]of [["V","⟨v,Nat.lt_succ_of_le (bounds13.1 v vmem)⟩"],["C","⟨inward13,Nat.lt_succ_of_le bounds13.2⟩"],["X","⟨x,Nat.lt_succ_of_le (bounds14.1 x xmem)⟩"],["D","⟨inward14,Nat.lt_succ_of_le bounds14.2⟩"]])ck("bounded:"+name,main.includes("let "+name+" : Fin "+(["C","D"].includes(name)?2:19)+" := "+body));
 ck("no_other_new_branch",!/(?:Terminal53Profile|caps_phase53_pair_domain|Terminal20TwelfthOneTwoSix|Terminal20TwelveWidthFourteen|Terminal20TwelveTwelfthFourCut)/.test(main+src));
 ck("tree_api",api("caps_tree_forward_mem").full_type.includes("(hguard : guard ((rows.getD (b+(s+1)) []).take (k-advance s)) = true)"));
 ck("carry_api",api("high_carry_step").full_type.replace(/\s/g,"").includes("highCarrytQj=(Q.getDj0+highCarrytQ(j+1))/10"));
 ck("pending_profile",api("FiveTwelfthForward").full_body.includes("a 20 11=9 ∧ c 20 12=0 ∧ a 21 10=9 ∧ c 21 11=1 ∧ a 22 10=9")&&api("caps_phase20_low_twelve_five_twelfth").status==="REUSED_PENDING_SOURCE_NOT_ACCEPTED");
 return{schema:"p196-z9-independent-actual-row-guard-api-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks,original_main:md,actual_short:sd,actual_long:ld,guards,transports,counts:{original_binders:16,actual_steps:transports.length,whole_boolean_guards:guards.length},qualification:"Complete actual-row source/API comparison. No Lean elaboration, kernel, transition, census, original payload or native invocation. All54 owned sources and3 reused suppliers remain NOT_INVOKED."};
}
